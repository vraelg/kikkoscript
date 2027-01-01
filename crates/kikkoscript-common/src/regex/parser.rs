use alloc::{
    boxed::Box,
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use super::ast::{
    node_has_internal_backtracking, Anchor, BuiltinClass, CharAtom, CharSet, CompositeCharClass,
    QuantMode, RegexFlags, RuleArg, RxNode,
};

// -----------------------------------------------------------------------------
// Parser
// -----------------------------------------------------------------------------

const MAX_RX_PARSE_DEPTH: usize = 64;
const MAX_POS_SLOTS_PER_SCOPE: u16 = 256;

/// Compact 256-bit mask tracking which positional capture slots (`0..256`) are
/// visible for `$N` backreferences at the current parse point in the active scope.
#[derive(Clone, Copy, Default)]
pub(super) struct PosSlotMask([u64; 4]);

impl PosSlotMask {
    #[inline]
    fn contains(self, slot: usize) -> bool {
        slot < MAX_POS_SLOTS_PER_SCOPE as usize
            && ((self.0[slot >> 6] >> (slot & 63)) & 1) != 0
    }

    #[inline]
    fn insert(&mut self, slot: u16) {
        let s = slot as usize;
        if s < MAX_POS_SLOTS_PER_SCOPE as usize {
            self.0[s >> 6] |= 1u64 << (s & 63);
        }
    }

    #[inline]
    fn union_with(&mut self, other: Self) {
        for i in 0..4 {
            self.0[i] |= other.0[i];
        }
    }

    #[inline]
    fn count(self) -> u32 {
        self.0.iter().map(|w| w.count_ones()).sum()
    }
}

pub(super) struct RxParser<'a> {
    pub(super) src: &'a str,
    pub(super) pos: usize,
    pub(super) flags: RegexFlags,
    pub(super) depth: usize,
    pub(super) sym_literal: Option<&'a str>,
    pub(super) params: &'a [String],
    pub(super) in_capture_markers: usize,
    /// Depth inside `[...]` non-capturing groups (used to give PCRE-aware hints on `[a-z]`).
    pub(super) in_bracket_group: usize,
    /// Next Raku S05 static positional capture slot in the active capture scope.
    /// Resets to `entry_slot` across `|` / `||` branches (resuming at max branch width),
    /// advances monotonically across `&` branches so distinct branches allocate disjoint
    /// slots, and resets to `0` inside nested `(...)` capture groups.
    pub(super) next_pos_slot: u16,
    /// Positional capture slots currently visible to `$N` backreferences in the active
    /// scope (isolated across unordered `&` branches, `|` / `||` branches, and `~` goals).
    pub(super) bound_pos_slots: PosSlotMask,
    /// Named captures (`$<name>=...`, non-silent `<name>` subrules, `<sym>`, or
    /// non-silent `<builtin>`) bound earlier in the active rule scope for validating
    /// `$<name>` named capture backreferences.
    pub(super) bound_named_caps: BTreeSet<&'a str>,
    /// Append-only undo trail recording only newly inserted names in `bound_named_caps`
    /// so single-branch expressions perform zero clones/rollbacks and multi-branch
    /// alternations or unordered conjunctions roll back in O(delta log N).
    pub(super) bound_named_trail: Vec<&'a str>,
}

impl<'a> RxParser<'a> {
    #[inline]
    fn bind_named_cap(&mut self, name: &'a str) {
        if self.bound_named_caps.insert(name) {
            self.bound_named_trail.push(name);
        }
    }

    #[inline]
    fn rollback_named_caps(&mut self, mark: usize) {
        while self.bound_named_trail.len() > mark {
            if let Some(name) = self.bound_named_trail.pop() {
                self.bound_named_caps.remove(name);
            }
        }
    }

    #[inline]
    fn drain_named_caps_since(&mut self, mark: usize, dst: &mut Vec<&'a str>) {
        while self.bound_named_trail.len() > mark {
            if let Some(name) = self.bound_named_trail.pop() {
                self.bound_named_caps.remove(name);
                dst.push(name);
            }
        }
    }
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        Some(ch)
    }

    pub(super) fn skip_ws_and_comments(&mut self) -> bool {
        let next = skip_ws_and_comments_from(self.src, self.pos);
        let moved = next > self.pos;
        self.pos = next;
        moved
    }

    /// Parses zero or more consecutive inline regex adverbs (`:a`, `:!a`,
    /// `:a:i`, `:a :!i`, etc., separated by optional whitespace and `;;` comments)
    /// into `flags`. Returns `Ok(true)` if at least one adverb was consumed.
    fn parse_inline_adverbs(&mut self, flags: &mut RegexFlags) -> Result<bool, String> {
        let mut had_any = false;
        loop {
            let save_pos = self.pos;
            self.skip_ws_and_comments();
            match try_parse_one_adverb(self.src, self.pos, flags)? {
                Some(next_pos) => {
                    self.pos = next_pos;
                    had_any = true;
                }
                None => {
                    self.pos = save_pos;
                    break;
                }
            }
        }
        Ok(had_any)
    }

    pub(super) fn parse_alt(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        if self.depth >= MAX_RX_PARSE_DEPTH {
            return Err("Regex nesting exceeded maximum parser depth".to_string());
        }
        self.depth += 1;
        let res = (|| {
            // Parse `||` (lowest precedence, ordered) over `|` (longest-match),
            // `&&` (sequential conjunction), and `&` (declarative LTM conjunction).
            // Raku S05 `capnames`: every `||` branch starts from the same entry slot,
            // and slots after the alternation resume at `max(branch_end_slots)`.
            let entry_slot = self.next_pos_slot;
            let entry_bound = self.bound_pos_slots;
            let mark = self.bound_named_trail.len();
            let mut ordered = vec![self.parse_ltm_alt(stop)?];
            let mut max_slot = self.next_pos_slot;
            let mut union_bound = self.bound_pos_slots;
            let mut union_delta: Vec<&'a str> = Vec::new();
            let mut multi = false;
            loop {
                self.skip_ws_and_comments();
                if self.rest().starts_with("||") {
                    if !multi {
                        self.drain_named_caps_since(mark, &mut union_delta);
                        multi = true;
                    }
                    self.pos += 2;
                    self.next_pos_slot = entry_slot;
                    self.bound_pos_slots = entry_bound;
                    ordered.push(self.parse_ltm_alt(stop)?);
                    max_slot = max_slot.max(self.next_pos_slot);
                    union_bound.union_with(self.bound_pos_slots);
                    self.drain_named_caps_since(mark, &mut union_delta);
                } else {
                    break;
                }
            }
            if multi {
                for name in union_delta {
                    self.bind_named_cap(name);
                }
            }
            self.next_pos_slot = max_slot;
            self.bound_pos_slots = union_bound;
            if ordered.len() == 1 {
                Ok(ordered.pop().unwrap())
            } else {
                Ok(RxNode::AltOrdered(ordered))
            }
        })();
        self.depth -= 1;
        res
    }

    fn parse_ltm_alt(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        let entry_slot = self.next_pos_slot;
        let entry_bound = self.bound_pos_slots;
        let mark = self.bound_named_trail.len();
        let mut branches = vec![self.parse_seq_conj(stop)?];
        let mut max_slot = self.next_pos_slot;
        let mut union_bound = self.bound_pos_slots;
        let mut union_delta: Vec<&'a str> = Vec::new();
        let mut multi = false;
        loop {
            self.skip_ws_and_comments();
            if self.rest().starts_with('|') && !self.rest().starts_with("||") {
                if !multi {
                    self.drain_named_caps_since(mark, &mut union_delta);
                    multi = true;
                }
                self.pos += 1;
                self.next_pos_slot = entry_slot;
                self.bound_pos_slots = entry_bound;
                branches.push(self.parse_seq_conj(stop)?);
                max_slot = max_slot.max(self.next_pos_slot);
                union_bound.union_with(self.bound_pos_slots);
                self.drain_named_caps_since(mark, &mut union_delta);
            } else {
                break;
            }
        }
        if multi {
            for name in union_delta {
                self.bind_named_cap(name);
            }
        }
        self.next_pos_slot = max_slot;
        self.bound_pos_slots = union_bound;
        if branches.len() == 1 {
            Ok(branches.pop().unwrap())
        } else {
            Ok(RxNode::AltLongest(branches))
        }
    }

    fn parse_seq_conj(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        let mut branches = vec![self.parse_ltm_conj(stop)?];
        loop {
            self.skip_ws_and_comments();
            if self.rest().starts_with("&&&") {
                return Err(
                    "Unexpected `&&&` in regex (use `&` for declarative conjunction or `&&` for sequential conjunction)"
                        .to_string(),
                );
            }
            if self.rest().starts_with("&&") {
                self.pos += 2;
                branches.push(self.parse_ltm_conj(stop)?);
            } else {
                break;
            }
        }
        if branches.len() == 1 {
            Ok(branches.pop().unwrap())
        } else {
            Ok(RxNode::ConjOrdered {
                branches,
                pure_span_preds: Vec::new(),
            })
        }
    }

    fn parse_ltm_conj(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        let entry_bound = self.bound_pos_slots;
        let mark = self.bound_named_trail.len();
        let mut branches = vec![self.parse_seq(stop)?];
        let mut union_bound = self.bound_pos_slots;
        let mut union_delta: Vec<&'a str> = Vec::new();
        let mut multi = false;
        loop {
            self.skip_ws_and_comments();
            if self.rest().starts_with('&') && !self.rest().starts_with("&&") {
                if !multi {
                    self.drain_named_caps_since(mark, &mut union_delta);
                    multi = true;
                }
                self.pos += 1;
                // Isolate positional capture visibility across unordered `&` branches
                // while letting `next_pos_slot` advance monotonically so sibling
                // branches allocate disjoint slots.
                self.bound_pos_slots = entry_bound;
                branches.push(self.parse_seq(stop)?);
                union_bound.union_with(self.bound_pos_slots);
                self.drain_named_caps_since(mark, &mut union_delta);
            } else {
                break;
            }
        }
        if multi {
            for name in union_delta {
                self.bind_named_cap(name);
            }
        }
        self.bound_pos_slots = union_bound;
        if branches.len() == 1 {
            Ok(branches.pop().unwrap())
        } else {
            Ok(RxNode::ConjLongest {
                branches,
                pure_span_preds: Vec::new(),
                fallback_driver_idx: 0,
            })
        }
    }

    fn is_seq_boundary(&self, stop: Option<char>) -> bool {
        let Some(ch) = self.peek() else {
            return true;
        };
        if Some(ch) == stop {
            if ch == ')' && self.in_capture_markers > 0 && self.rest().starts_with(")>") {
                // `)>` closes a `<( ... )>` capture marker, not an enclosing `(...)`.
                return false;
            }
            if ch == '>'
                && self.rest().starts_with(">>")
                && self.rest()[2..].trim_start().starts_with('>')
            {
                // `>>` is a right word boundary before the closing `>` of `<?before ...>`.
                return false;
            }
            return true;
        }
        ch == '|' || ch == '&'
    }

    fn parse_goal_or_quantified(&mut self, stop: Option<char>) -> Result<(RxNode, bool), String> {
        let open = self.parse_quantified()?;
        let ws_after_open = self.skip_ws_and_comments();
        if self.peek() != Some('~') || stop == Some('~') {
            return Ok((open, ws_after_open));
        }
        if matches!(open, RxNode::Commit | RxNode::CommitRule) {
            return Err("Goal operator `~` cannot use `::` or `:::` as opener".to_string());
        }
        if self.depth >= MAX_RX_PARSE_DEPTH {
            return Err("Regex nesting exceeded maximum parser depth".to_string());
        }
        self.bump(); // '~'
        let ws_after_tilde = self.skip_ws_and_comments();
        if self.is_seq_boundary(stop) || self.peek() == Some('~') {
            return Err(
                "Goal operator `~` requires a closing goal atom after `~` (e.g. `'(' ~ ')' <expr>`)"
                    .to_string(),
            );
        }
        let before_goal_bound = self.bound_pos_slots;
        let mark = self.bound_named_trail.len();
        let goal = self.parse_quantified()?;
        let goal_bound = self.bound_pos_slots;
        self.bound_pos_slots = before_goal_bound;
        let mut goal_delta: Vec<&'a str> = Vec::new();
        self.drain_named_caps_since(mark, &mut goal_delta);
        if matches!(goal, RxNode::Commit | RxNode::CommitRule) {
            return Err("Goal operator `~` cannot use `::` or `:::` as closing goal".to_string());
        }
        let ws_after_goal = self.skip_ws_and_comments();
        if self.is_seq_boundary(stop) || self.peek() == Some('~') {
            return Err(
                "Goal operator `~` requires a body pattern after the closing goal (e.g. `'(' ~ ')' <expr>`)"
                    .to_string(),
            );
        }
        self.depth += 1;
        let inner_res = self.parse_goal_or_quantified(stop);
        self.depth -= 1;
        let (inner, ws_after_inner) = inner_res?;
        self.bound_pos_slots.union_with(goal_bound);
        for name in goal_delta {
            self.bind_named_cap(name);
        }
        if matches!(inner, RxNode::Commit | RxNode::CommitRule) {
            return Err("Goal operator `~` cannot use bare `::` or `:::` as body".to_string());
        }
        let sigspace = self.flags.sigspace && (ws_after_open || ws_after_tilde || ws_after_goal);
        let has_backtracking = node_has_internal_backtracking(&open, self.flags)
            || node_has_internal_backtracking(&inner, self.flags)
            || node_has_internal_backtracking(&goal, self.flags);
        Ok((
            RxNode::Goal {
                open: Box::new(open),
                goal: Box::new(goal),
                inner: Box::new(inner),
                sigspace,
                has_backtracking,
            },
            ws_after_inner,
        ))
    }

    fn parse_seq(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        self.parse_seq_inner(stop, false)
    }

    fn parse_seq_inner(
        &mut self,
        stop: Option<char>,
        leading_ws_already_skipped: bool,
    ) -> Result<RxNode, String> {
        let mut items: Vec<RxNode> = Vec::new();
        let mut had_leading_ws = if leading_ws_already_skipped {
            false
        } else {
            self.skip_ws_and_comments()
        };

        while !self.is_seq_boundary(stop) {
            if self.peek() == Some('~') {
                return Err(
                    "Goal operator `~` requires a preceding opener atom (e.g. `'(' ~ ')' <expr>`)"
                        .to_string(),
                );
            }
            // Mid-sequence / per-branch inline modifiers (`:i`, `:!i`, `:a`, `:!a`,
            // `:r`, `:!r`, `:s`, `:!s`, `:token`, `:!token`, `:rule`, `:!rule`).
            if self.peek() == Some(':') && !self.rest().starts_with("::") {
                let old_flags = self.flags;
                let mut new_flags = old_flags;
                if self.parse_inline_adverbs(&mut new_flags)? {
                    let ws_after_mod = self.skip_ws_and_comments();
                    let emitted_pre_mod_ws =
                        !items.is_empty() && had_leading_ws && old_flags.sigspace;
                    if emitted_pre_mod_ws {
                        items.push(RxNode::SigSpace);
                    }
                    if self.is_seq_boundary(stop) {
                        if !items.is_empty()
                            && !emitted_pre_mod_ws
                            && ws_after_mod
                            && new_flags.sigspace
                        {
                            if new_flags.ascii != old_flags.ascii {
                                items.push(RxNode::WithFlags {
                                    flags: new_flags,
                                    body: Box::new(RxNode::SigSpace),
                                });
                            } else {
                                items.push(RxNode::SigSpace);
                            }
                        }
                        had_leading_ws = false;
                        break;
                    }
                    if self.depth >= MAX_RX_PARSE_DEPTH {
                        return Err("Regex nesting exceeded maximum parser depth".to_string());
                    }
                    self.depth += 1;
                    self.flags = new_flags;
                    let tail_res = self.parse_seq_inner(stop, true);
                    self.flags = old_flags;
                    self.depth -= 1;
                    let tail = tail_res?;

                    let need_post_mod_ws = !items.is_empty()
                        && !emitted_pre_mod_ws
                        && ws_after_mod
                        && new_flags.sigspace;
                    let tail_node = if need_post_mod_ws {
                        match tail {
                            RxNode::Empty => RxNode::SigSpace,
                            RxNode::Seq(mut xs) => {
                                xs.insert(0, RxNode::SigSpace);
                                RxNode::Seq(xs)
                            }
                            other => RxNode::Seq(vec![RxNode::SigSpace, other]),
                        }
                    } else {
                        tail
                    };
                    if !matches!(tail_node, RxNode::Empty) {
                        if new_flags != old_flags {
                            items.push(RxNode::WithFlags {
                                flags: new_flags,
                                body: Box::new(tail_node),
                            });
                        } else {
                            items.push(tail_node);
                        }
                    }
                    had_leading_ws = false;
                    break;
                }
            }
            // In `:s` / `:rule` mode, whitespace between items inserts `SigSpace`.
            if self.flags.sigspace && had_leading_ws && !items.is_empty() {
                items.push(RxNode::SigSpace);
            }
            let (atom, trailing_ws) = self.parse_goal_or_quantified(stop)?;
            items.push(atom);
            had_leading_ws = trailing_ws;
        }

        // In `:s` / `:rule` mode, trailing whitespace after an atom inside a
        // rule or group also inserts `SigSpace` (matching Raku `rule` semantics
        // so `<pair>+` automatically skips inter-item whitespace and comments).
        if self.flags.sigspace && had_leading_ws && !items.is_empty() {
            items.push(RxNode::SigSpace);
        }

        match items.len() {
            0 => Ok(RxNode::Empty),
            1 => Ok(items.pop().unwrap()),
            _ => Ok(RxNode::Seq(items)),
        }
    }

    fn parse_quantified(&mut self) -> Result<RxNode, String> {
        let atom = self.parse_atom()?;
        if matches!(atom, RxNode::Commit | RxNode::CommitRule) {
            return Ok(atom);
        }
        // Quantifiers attach directly (or after whitespace only for `**`, `%`, `%%`).
        let saved = self.pos;
        self.skip_ws_and_comments();
        let (min, max) = if self.rest().starts_with("**") {
            self.pos += 2;
            self.skip_ws_and_comments();
            self.parse_range_quant()?
        } else {
            self.pos = saved;
            match self.peek() {
                Some('+') => {
                    self.bump();
                    (1, None)
                }
                Some('*') => {
                    self.bump();
                    (0, None)
                }
                Some('?') => {
                    self.bump();
                    (0, Some(1))
                }
                _ => return Ok(atom),
            }
        };

        let mode = match self.peek() {
            Some('?') => {
                self.bump();
                QuantMode::Lazy
            }
            // Distinguish postfix ratchet modifier `:` from cut operator `::`
            // and immediately attached inline adverbs (`:a`, `:!i`, ...).
            Some(':')
                if !self.rest().starts_with("::")
                    && !self
                        .rest()
                        .as_bytes()
                        .get(1)
                        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'!') =>
            {
                self.bump();
                QuantMode::Ratchet
            }
            _ if self.flags.ratchet => QuantMode::Ratchet,
            _ => QuantMode::Greedy,
        };

        // Optional Raku separator `%` or `%%`
        let sep_saved = self.pos;
        self.skip_ws_and_comments();
        let (sep, trailing_sep) = if self.rest().starts_with("%%") {
            self.pos += 2;
            self.skip_ws_and_comments();
            let raw_sep = self.parse_atom()?;
            let s = if self.flags.sigspace {
                RxNode::Seq(vec![RxNode::SigSpace, raw_sep, RxNode::SigSpace])
            } else {
                raw_sep
            };
            (Some(Box::new(s)), true)
        } else if self.rest().starts_with('%') {
            self.pos += 1;
            self.skip_ws_and_comments();
            let raw_sep = self.parse_atom()?;
            let s = if self.flags.sigspace {
                RxNode::Seq(vec![RxNode::SigSpace, raw_sep, RxNode::SigSpace])
            } else {
                raw_sep
            };
            (Some(Box::new(s)), false)
        } else {
            self.pos = sep_saved;
            (None, false)
        };

        let body_backtracks = node_has_internal_backtracking(&atom, self.flags);
        let sep_backtracks = sep
            .as_deref()
            .is_some_and(|s| node_has_internal_backtracking(s, self.flags));
        Ok(RxNode::Quant {
            body: Box::new(atom),
            min,
            max,
            mode,
            sep,
            trailing_sep,
            body_backtracks,
            sep_backtracks,
        })
    }

    fn parse_range_quant(&mut self) -> Result<(usize, Option<usize>), String> {
        let min = self.parse_usize()?;
        let saved = self.pos;
        self.skip_ws_and_comments();
        if self.rest().starts_with("..") {
            self.pos += 2;
            self.skip_ws_and_comments();
            if self.peek() == Some('*') {
                self.bump();
                Ok((min, None))
            } else {
                let max = self.parse_usize()?;
                if max < min {
                    return Err(format!("Quantifier range `{}..{}` has max < min", min, max));
                }
                Ok((min, Some(max)))
            }
        } else {
            self.pos = saved;
            Ok((min, Some(min)))
        }
    }

    fn parse_usize(&mut self) -> Result<usize, String> {
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                self.bump();
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(format!(
                "Expected integer count at byte {}",
                self.pos
            ));
        }
        self.src[start..self.pos]
            .parse::<usize>()
            .map_err(|_| "Quantifier count overflow".to_string())
    }

    fn parse_atom(&mut self) -> Result<RxNode, String> {
        let Some(ch) = self.peek() else {
            return Err("Unexpected end of regex".to_string());
        };
        match ch {
            '\'' | '"' => self.parse_quoted_literal(ch),
            '.' => {
                self.bump();
                Ok(RxNode::AnyChar)
            }
            ':' => {
                if self.rest().starts_with(":::") {
                    self.pos += 3;
                    Ok(RxNode::CommitRule)
                } else if self.rest().starts_with("::") {
                    self.pos += 2;
                    Ok(RxNode::Commit)
                } else {
                    Err("Unexpected `:` in regex (use `::` for alternation cut, `:::` for rule cut, or `':'` for literal)".to_string())
                }
            }
            '^' => {
                self.bump();
                if self.peek() == Some('^') {
                    self.bump();
                    Ok(RxNode::Anchor(Anchor::StartOfLine))
                } else {
                    Ok(RxNode::Anchor(Anchor::StartOfString))
                }
            }
            '$' => {
                if self.rest().starts_with("$<") {
                    self.parse_named_capture()
                } else if self
                    .rest()
                    .as_bytes()
                    .get(1)
                    .is_some_and(|b| b.is_ascii_digit())
                {
                    self.bump(); // '$'
                    let idx = self.parse_usize()?;
                    if !self.bound_pos_slots.contains(idx) {
                        let bound_count = self.bound_pos_slots.count();
                        return Err(if bound_count == 0 {
                            format!(
                                "Capture backreference `${}` refers to positional capture group ${}, but no `(...)` capture group precedes it in the current scope (for rule parameters, declare named parameters like `token name($delim) {{ ... $delim ... }}`)",
                                idx, idx
                            )
                        } else if idx >= self.next_pos_slot as usize {
                            format!(
                                "Capture backreference `${}` refers to positional capture group ${}, but only {} `(...)` capture group(s) precede it in the current scope",
                                idx, idx, bound_count
                            )
                        } else {
                            format!(
                                "Capture backreference `${}` refers to positional capture group ${}, which is not bound in this branch",
                                idx, idx
                            )
                        });
                    }
                    Ok(RxNode::Backref(idx))
                } else if self
                    .rest()
                    .chars()
                    .nth(1)
                    .is_some_and(|c| c.is_alphabetic() || c == '_')
                {
                    self.bump(); // '$'
                    let idx = self.parse_param_name_after_dollar()?;
                    Ok(RxNode::ParamRef(idx))
                } else {
                    self.bump();
                    if self.peek() == Some('$') {
                        self.bump();
                        Ok(RxNode::Anchor(Anchor::EndOfLine))
                    } else {
                        Ok(RxNode::Anchor(Anchor::EndOfString))
                    }
                }
            }
            '\\' => self.parse_escape_atom(),
            '[' => {
                self.bump();
                let saved_flags = self.flags;
                let mut group_flags = saved_flags;
                let had_inline_adverb = self.parse_inline_adverbs(&mut group_flags)?;
                self.flags = group_flags;
                self.in_bracket_group += 1;
                let inner_res = self.parse_alt(Some(']'));
                self.in_bracket_group -= 1;
                self.flags = saved_flags;
                let inner = inner_res?;
                if self.bump() != Some(']') {
                    return Err("Unclosed `[` group in regex".to_string());
                }
                if had_inline_adverb && group_flags != saved_flags {
                    Ok(RxNode::WithFlags {
                        flags: group_flags,
                        body: Box::new(inner),
                    })
                } else {
                    Ok(inner)
                }
            }
            '(' => {
                self.bump();
                if self.peek() == Some('?') {
                    let rest = self.rest();
                    let hint = if rest.starts_with("?:") {
                        "PCRE non-capturing group `(?:...)` is not valid in Raku S05 regex syntax; use `[...]` for non-capturing groups"
                    } else if rest.starts_with("?=") {
                        "PCRE lookahead `(?=...)` is not valid in Raku S05 regex syntax; use `<?before ...>`"
                    } else if rest.starts_with("?!") {
                        "PCRE negative lookahead `(?!...)` is not valid in Raku S05 regex syntax; use `<!before ...>`"
                    } else if rest.starts_with("?<=") {
                        "PCRE lookbehind `(?<=...)` is not valid in Raku S05 regex syntax; use `<?after ...>`"
                    } else if rest.starts_with("?<!") {
                        "PCRE negative lookbehind `(?<!...)` is not valid in Raku S05 regex syntax; use `<!after ...>`"
                    } else if rest.starts_with("?P<") || rest.starts_with("?<") {
                        "PCRE named capture `(?<name>...)` is not valid in Raku S05 regex syntax; use `$<name>=(...)`"
                    } else {
                        "PCRE group modifier `(?...)` is not valid in Raku S05 regex syntax; use `[:i ...]` for inline adverbs, `[...]` for non-capturing groups, `$<name>=(...)` for named captures, or `<?before ...>` / `<!before ...>` for lookarounds"
                    };
                    return Err(hint.to_string());
                }
                let my_slot = self.next_pos_slot;
                if my_slot >= MAX_POS_SLOTS_PER_SCOPE {
                    return Err(format!(
                        "Regex exceeds maximum of {} positional capture groups per scope",
                        MAX_POS_SLOTS_PER_SCOPE
                    ));
                }
                let saved_flags = self.flags;
                let mut group_flags = saved_flags;
                let had_inline_adverb = self.parse_inline_adverbs(&mut group_flags)?;
                // Raku S05 hierarchical capture scope: nested `(...)` starts its own
                // child numbering from 0 and does not shift enclosing slot indices.
                let resume_slot = my_slot + 1;
                let saved_bound = self.bound_pos_slots;
                self.next_pos_slot = 0;
                self.bound_pos_slots = PosSlotMask::default();
                self.flags = group_flags;
                let inner_res = self.parse_alt(Some(')'));
                self.flags = saved_flags;
                self.next_pos_slot = resume_slot;
                self.bound_pos_slots = saved_bound;
                let inner = inner_res?;
                if self.bump() != Some(')') {
                    return Err("Unclosed `(` capture group in regex".to_string());
                }
                self.bound_pos_slots.insert(my_slot);
                let body = if had_inline_adverb && group_flags != saved_flags {
                    RxNode::WithFlags {
                        flags: group_flags,
                        body: Box::new(inner),
                    }
                } else {
                    inner
                };
                Ok(RxNode::PosCapture(my_slot, Box::new(body)))
            }
            ')' if self.in_capture_markers > 0 && self.rest().starts_with(")>") => {
                self.pos += 2;
                self.in_capture_markers -= 1;
                Ok(RxNode::CaptureEnd)
            }
            '>' if self.rest().starts_with(">>") => {
                self.pos += 2;
                Ok(RxNode::Anchor(Anchor::RightWordBoundary))
            }
            '<' if self.rest().starts_with("<<") => {
                self.pos += 2;
                Ok(RxNode::Anchor(Anchor::LeftWordBoundary))
            }
            '<' => self.parse_angle_assertion(),
            c if c.is_alphanumeric() || c == '_' => {
                let mut lit = String::new();
                while let Some(nc) = self.peek() {
                    if nc.is_alphanumeric() || nc == '_' {
                        // Stop before a quantified last character so `ab+` quantifies only `b`.
                        let next_pos = self.pos + nc.len_utf8();
                        let next_ch = self.src[next_pos..].chars().next();
                        if !lit.is_empty() && matches!(next_ch, Some('+' | '*' | '?')) {
                            break;
                        }
                        self.bump();
                        lit.push(nc);
                    } else {
                        break;
                    }
                }
                Ok(RxNode::Literal(lit))
            }
            '{' => Err(
                "Unexpected `{` in regex: Raku S05 uses `** n..m` (or `** n`) instead of PCRE `{n,m}` quantifiers; quote a literal brace with `'{'`"
                    .to_string(),
            ),
            '-' if self.in_bracket_group > 0 => Err(
                "Unexpected `-` inside `[...]` group: in Raku S05 regex syntax, `[...]` is a non-capturing group rather than a character class; use `<[a..z]>` (or `<-[a..z]>` for negated classes), or quote a literal hyphen with `'-'`"
                    .to_string(),
            ),
            other => Err(format!(
                "Unexpected character `{}` in regex (quote literal punctuation with `'{}'`)",
                other, other
            )),
        }
    }

    fn parse_hex_escape(&mut self) -> Result<char, String> {
        if self.peek() == Some('[') {
            self.bump(); // '['
            let start = self.pos;
            while let Some(c) = self.peek() {
                if c.is_ascii_hexdigit() {
                    self.bump();
                } else {
                    break;
                }
            }
            let hex = &self.src[start..self.pos];
            if hex.is_empty() || hex.len() > 6 {
                return Err(format!("Invalid Unicode hex escape `\\x[{}]`", hex));
            }
            if self.bump() != Some(']') {
                return Err("Expected closing `]` in `\\x[...]` hex escape".to_string());
            }
            let code = u32::from_str_radix(hex, 16)
                .map_err(|_| format!("Invalid hex code point `{}`", hex))?;
            char::from_u32(code)
                .ok_or_else(|| format!("Invalid Unicode scalar value `U+{:04X}`", code))
        } else {
            let start = self.pos;
            for _ in 0..2 {
                match self.bump() {
                    Some(c) if c.is_ascii_hexdigit() => {}
                    _ => {
                        return Err(
                            "Expected two hex digits after `\\x` (or `\\x[HHHH]` for Unicode)"
                                .to_string(),
                        )
                    }
                }
            }
            let hex = &self.src[start..self.pos];
            let code = u32::from_str_radix(hex, 16)
                .map_err(|_| format!("Invalid hex escape `\\x{}`", hex))?;
            char::from_u32(code).ok_or_else(|| format!("Invalid char `\\x{}`", hex))
        }
    }

    fn parse_quoted_string_raw(&mut self, quote: char) -> Result<String, String> {
        self.bump(); // opening quote
        let mut out = String::new();
        while let Some(c) = self.bump() {
            if c == quote {
                return Ok(out);
            }
            if c == '\\' {
                let Some(esc) = self.bump() else {
                    return Err("Unterminated escape inside quoted regex literal".to_string());
                };
                match esc {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    '0' => out.push('\0'),
                    'e' => out.push('\x1B'),
                    'f' => out.push('\x0C'),
                    'x' => out.push(self.parse_hex_escape()?),
                    '\\' => out.push('\\'),
                    '\'' => out.push('\''),
                    '"' => out.push('"'),
                    other => out.push(other),
                }
            } else {
                out.push(c);
            }
        }
        Err(format!("Unterminated `{}` literal in regex", quote))
    }

    fn parse_quoted_literal(&mut self, quote: char) -> Result<RxNode, String> {
        Ok(RxNode::Literal(self.parse_quoted_string_raw(quote)?))
    }

    fn parse_escape_atom(&mut self) -> Result<RxNode, String> {
        self.bump(); // '\'
        let Some(c) = self.bump() else {
            return Err("Trailing backslash in regex".to_string());
        };
        Ok(match c {
            'd' => RxNode::CharBuiltin(BuiltinClass::Digit),
            'D' => RxNode::NegBuiltin(BuiltinClass::Digit),
            'w' => RxNode::CharBuiltin(BuiltinClass::Word),
            'W' => RxNode::NegBuiltin(BuiltinClass::Word),
            's' => RxNode::CharBuiltin(BuiltinClass::Space),
            'S' => RxNode::NegBuiltin(BuiltinClass::Space),
            'h' => RxNode::CharBuiltin(BuiltinClass::HSpace),
            'H' => RxNode::NegBuiltin(BuiltinClass::HSpace),
            'v' => RxNode::CharBuiltin(BuiltinClass::VSpace),
            'V' => RxNode::NegBuiltin(BuiltinClass::VSpace),
            'b' => RxNode::Anchor(Anchor::WordBoundary),
            'B' => RxNode::Anchor(Anchor::NonWordBoundary),
            'N' => RxNode::NotNewline,
            'R' => RxNode::LogicalNewline,
            'n' => RxNode::Literal("\n".to_string()),
            'r' => RxNode::Literal("\r".to_string()),
            't' => RxNode::Literal("\t".to_string()),
            '0' => RxNode::Literal("\0".to_string()),
            'e' => RxNode::Literal("\x1B".to_string()),
            'f' => RxNode::Literal("\x0C".to_string()),
            'x' => RxNode::Literal(self.parse_hex_escape()?.to_string()),
            other => RxNode::Literal(other.to_string()),
        })
    }

    fn parse_named_capture(&mut self) -> Result<RxNode, String> {
        if self.depth >= MAX_RX_PARSE_DEPTH {
            return Err("Regex nesting exceeded maximum parser depth".to_string());
        }
        self.depth += 1;
        let res = (|| {
            self.pos += 2; // "$<"
            let start = self.pos;
            while let Some(c) = self.peek() {
                if c == '>' {
                    break;
                }
                if c.is_alphanumeric() || c == '_' || c == '-' {
                    self.bump();
                } else {
                    return Err(format!("Invalid character `{}` in `$<name>` capture", c));
                }
            }
            let name = &self.src[start..self.pos];
            if name.is_empty() {
                return Err("Empty capture name in `$<>`".to_string());
            }
            if self.bump() != Some('>') {
                return Err("Expected `>` closing `$<name>` capture".to_string());
            }
            let after_gt = self.pos;
            self.skip_ws_and_comments();
            if self.peek() == Some('=') {
                self.bump();
                self.skip_ws_and_comments();
                let body = self.parse_quantified()?;
                self.bind_named_cap(name);
                Ok(RxNode::NamedCapture(name.to_string(), Box::new(body)))
            } else {
                self.pos = after_gt;
                if self.bound_named_caps.contains(name) {
                    Ok(RxNode::NamedBackref(name.to_string()))
                } else {
                    Err(format!(
                        "Named capture backreference `$<{}>` refers to capture `$<{}>`, which is not bound by a preceding `$<{}>=...` or non-silent `<{}>` in the current scope (or add `=` to define a named capture)",
                        name, name, name, name
                    ))
                }
            }
        })();
        self.depth -= 1;
        res
    }

    fn parse_angle_assertion(&mut self) -> Result<RxNode, String> {
        if self.depth >= MAX_RX_PARSE_DEPTH {
            return Err("Regex nesting exceeded maximum parser depth".to_string());
        }
        self.depth += 1;
        let res = self.parse_angle_assertion_inner();
        self.depth -= 1;
        res
    }

    fn parse_angle_assertion_inner(&mut self) -> Result<RxNode, String> {
        self.bump(); // '<'

        // Raku capture-start marker `<(`
        if self.peek() == Some('(') {
            self.bump();
            self.in_capture_markers += 1;
            return Ok(RxNode::CaptureStart);
        }

        self.skip_ws_and_comments();

        // Raku proto dispatch `<*>`
        if self.peek() == Some('*') {
            self.bump();
            self.skip_ws_and_comments();
            if self.bump() != Some('>') {
                return Err("Expected closing `>` in `<*>` proto dispatch".to_string());
            }
            return Ok(RxNode::ProtoDispatch);
        }

        // Zero-width assertions & silent/negated subrules: `<?...>`, `<!...>`
        if matches!(self.peek(), Some('?' | '!')) {
            let positive = self.bump() == Some('?');
            self.skip_ws_and_comments();
            let name_start = self.pos;
            while let Some(c) = self.peek() {
                if c.is_alphanumeric() || c == '_' || c == '-' {
                    self.bump();
                } else {
                    break;
                }
            }
            let kw = self.src[name_start..self.pos].to_string();
            if kw.is_empty() {
                return Err("Expected assertion or rule name after `<?` or `<!`".to_string());
            }
            if kw == "before" {
                self.skip_ws_and_comments();
                let saved_flags = self.flags;
                let mut group_flags = saved_flags;
                let had_inline_adverb = self.parse_inline_adverbs(&mut group_flags)?;
                let saved_slot = self.next_pos_slot;
                let saved_bound = self.bound_pos_slots;
                let mark = self.bound_named_trail.len();
                // Lookahead inherits current flags cleanly; captures created inside are rewound on exit.
                self.flags = group_flags;
                let body_res = self.parse_alt(Some('>'));
                self.flags = saved_flags;
                self.next_pos_slot = saved_slot;
                self.bound_pos_slots = saved_bound;
                self.rollback_named_caps(mark);
                let inner = body_res?;
                if self.bump() != Some('>') {
                    return Err("Expected closing `>` in `<?before ...>` / `<!before ...>`".to_string());
                }
                let body = if had_inline_adverb && group_flags != saved_flags {
                    RxNode::WithFlags {
                        flags: group_flags,
                        body: Box::new(inner),
                    }
                } else {
                    inner
                };
                return Ok(RxNode::Lookahead {
                    positive,
                    body: Box::new(body),
                });
            }
            if kw == "after" {
                self.skip_ws_and_comments();
                let saved_flags = self.flags;
                let mut group_flags = saved_flags;
                let had_inline_adverb = self.parse_inline_adverbs(&mut group_flags)?;
                let saved_slot = self.next_pos_slot;
                let saved_bound = self.bound_pos_slots;
                let mark = self.bound_named_trail.len();
                self.flags = group_flags;
                let body_res = self.parse_alt(Some('>'));
                self.flags = saved_flags;
                self.next_pos_slot = saved_slot;
                self.bound_pos_slots = saved_bound;
                self.rollback_named_caps(mark);
                let inner = body_res?;
                if self.bump() != Some('>') {
                    return Err("Expected closing `>` in `<?after ...>` / `<!after ...>`".to_string());
                }
                let body = if had_inline_adverb && group_flags != saved_flags {
                    RxNode::WithFlags {
                        flags: group_flags,
                        body: Box::new(inner),
                    }
                } else {
                    inner
                };
                return Ok(RxNode::Lookbehind {
                    positive,
                    body: Box::new(body),
                });
            }
            if kw == "eq" {
                self.skip_ws_and_comments();
                if self.bump() != Some('(') {
                    return Err("Expected `($param, 'value')` or `($a, $b)` after `<?eq` / `<!eq`".to_string());
                }
                self.skip_ws_and_comments();
                if self.bump() != Some('$') {
                    return Err("Expected `$param` rule parameter reference as first argument of `<?eq(...)>`".to_string());
                }
                let index = self.parse_param_name_after_dollar()?;
                self.skip_ws_and_comments();
                if self.bump() != Some(',') {
                    return Err("Expected `,` in `<?eq($param, ...)>`".to_string());
                }
                self.skip_ws_and_comments();
                let rhs = match self.peek() {
                    Some(q @ ('\'' | '"')) => RuleArg::Lit(self.parse_quoted_string_raw(q)?),
                    Some('$') => {
                        self.bump();
                        RuleArg::Param(self.parse_param_name_after_dollar()?)
                    }
                    _ => {
                        return Err(
                            "Expected quoted string literal or `$param` as second argument of `<?eq(...)>`"
                                .to_string(),
                        );
                    }
                };
                self.skip_ws_and_comments();
                if self.bump() != Some(')') {
                    return Err("Expected closing `)` in `<?eq(...)>`".to_string());
                }
                self.skip_ws_and_comments();
                if self.bump() != Some('>') {
                    return Err("Expected closing `>` in `<?eq(...)>`".to_string());
                }
                return Ok(RxNode::ParamEq {
                    index,
                    rhs,
                    positive,
                });
            }
            let args = self.parse_optional_rule_args()?;
            self.skip_ws_and_comments();
            if self.bump() != Some('>') {
                return Err(format!("Expected closing `>` after `<{}{}`", if positive { "?" } else { "!" }, kw));
            }
            if args.is_empty() && kw == "sym" {
                if let Some(sym_lit) = self.sym_literal {
                    return Ok(RxNode::Lookahead {
                        positive,
                        body: Box::new(RxNode::Literal(sym_lit.to_string())),
                    });
                }
            }
            if args.is_empty() {
                if let Some(cls) = BuiltinClass::from_name(&kw) {
                    let node = RxNode::Builtin(cls);
                    return Ok(RxNode::Lookahead {
                        positive,
                        body: Box::new(node),
                    });
                }
            }
            return Ok(RxNode::Subrule {
                name: kw,
                silent: true,
                zero_width: true,
                negated: !positive,
                args,
            });
        }

        // Silent (non-capturing) consuming subrule `<.rule>` / `<.ws>` / `<.sym>` (Raku S05).
        if self.peek() == Some('.') {
            self.bump();
            self.skip_ws_and_comments();
            let name_start = self.pos;
            while let Some(c) = self.peek() {
                if c.is_alphanumeric() || c == '_' || c == '-' {
                    self.bump();
                } else {
                    break;
                }
            }
            let name = self.src[name_start..self.pos].to_string();
            if name.is_empty() {
                return Err("Expected rule name after `<.`".to_string());
            }
            let args = self.parse_optional_rule_args()?;
            self.skip_ws_and_comments();
            if self.bump() != Some('>') {
                return Err(format!("Expected closing `>` after `<.{}`", name));
            }
            if name == "sym" && args.is_empty() {
                if let Some(sym_lit) = self.sym_literal {
                    return Ok(RxNode::Literal(sym_lit.to_string()));
                }
            }
            if name == "ws" && args.is_empty() {
                return Ok(RxNode::SigSpace);
            }
            return Ok(RxNode::Subrule {
                name,
                silent: true,
                zero_width: false,
                negated: false,
                args,
            });
        }

        let negated = if self.peek() == Some('-') {
            self.bump();
            self.skip_ws_and_comments();
            true
        } else if self.peek() == Some('+') {
            self.bump();
            self.skip_ws_and_comments();
            false
        } else {
            false
        };

        // Custom or composite character class `<[a..z _]>`, `<-[\n]>`, `<[\x20..\x7E] - ["\\]>`
        if self.peek() == Some('[') {
            let first = self.parse_bracket_char_set()?;
            return self.finish_char_class(negated, CharAtom::Set(first));
        }

        // Named built-in class or grammar subrule `<ident>`, `<digit>`, `<alpha + [_]>`, `<alpha-[a]>`, `<val('lambda')>`
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c == '-' {
                // Stop before `-` when the prefix is already a single-char builtin
                // and `-` introduces composite class subtraction (e.g., `<alpha-[a]>` or `<alnum-digit>`).
                let prefix = &self.src[start..self.pos];
                if BuiltinClass::from_name(prefix).is_some_and(BuiltinClass::is_single_char) {
                    let after_dash = &self.src[self.pos + 1..];
                    if after_dash.starts_with('[')
                        || after_dash.starts_with(|ch: char| ch.is_whitespace())
                        || after_dash.starts_with(|ch: char| ch.is_ascii_alphabetic())
                            && BuiltinClass::from_name(
                                after_dash
                                    .split(|ch: char| !ch.is_ascii_alphanumeric())
                                    .next()
                                    .unwrap_or(""),
                            )
                            .is_some_and(BuiltinClass::is_single_char)
                    {
                        break;
                    }
                }
                self.bump();
            } else if c.is_alphanumeric() || c == '_' {
                self.bump();
            } else {
                break;
            }
        }
        let name = &self.src[start..self.pos];
        if name.is_empty() {
            return Err("Empty `<...>` assertion in regex".to_string());
        }

        // Check for composite character class arithmetic (`<alpha + [_ -]>`, `<space - [\r]>`).
        let saved = self.pos;
        self.skip_ws_and_comments();
        if matches!(self.peek(), Some('+' | '-')) {
            let Some(cls) = BuiltinClass::from_name(name) else {
                return Err(format!(
                    "Cannot use character-class arithmetic on non-builtin `{}`",
                    name
                ));
            };
            if !cls.is_single_char() {
                return Err(format!(
                    "Cannot use multi-character class `<{}>` inside composite character class",
                    name
                ));
            }
            return self.finish_char_class(negated, CharAtom::Builtin(cls));
        }
        self.pos = saved;

        let args = self.parse_optional_rule_args()?;
        self.skip_ws_and_comments();
        if self.bump() != Some('>') {
            return Err(format!("Expected closing `>` after `<{}`", name));
        }

        if args.is_empty() && name == "sym" && !negated {
            if let Some(sym_lit) = self.sym_literal {
                self.bind_named_cap("sym");
                return Ok(RxNode::NamedCapture(
                    "sym".to_string(),
                    Box::new(RxNode::Literal(sym_lit.to_string())),
                ));
            }
        }
        if args.is_empty() {
            if let Some(cls) = BuiltinClass::from_name(name) {
                if negated {
                    if !cls.is_single_char() {
                        return Err(format!("Cannot negate multi-character class `<-{}>`", name));
                    }
                    return Ok(RxNode::NegBuiltin(cls));
                } else {
                    if cls != BuiltinClass::Ws {
                        self.bind_named_cap(name);
                    }
                    return Ok(RxNode::Builtin(cls));
                }
            }
        }
        if negated {
            return Err(format!("Negated subrule `<-{}>` is not supported (use `<!{}>` for negative assertion)", name, name));
        }
        self.bind_named_cap(name);
        Ok(RxNode::Subrule {
            name: name.to_string(),
            silent: false,
            zero_width: false,
            negated: false,
            args,
        })
    }

    fn parse_param_name_after_dollar(&mut self) -> Result<usize, String> {
        if self.peek().is_some_and(|c| c.is_ascii_digit()) {
            let idx = self.parse_usize()?;
            return Err(format!(
                "Positional `${}` is reserved for capture backreferences; declare named rule parameters instead (e.g. `token name($delim) {{ ... $delim ... }}`)",
                idx
            ));
        }
        let start = self.pos;
        match self.peek() {
            Some(c) if c.is_alphabetic() || c == '_' => {
                self.bump();
            }
            _ => {
                return Err(
                    "Expected named rule parameter after `$` (e.g. `$delim`)".to_string(),
                );
            }
        }
        while let Some(c) = self.peek() {
            if c.is_alphanumeric() || c == '_' {
                self.bump();
            } else if c == '-' {
                let next_pos = self.pos + 1;
                if self.src[next_pos..]
                    .chars()
                    .next()
                    .is_some_and(|nc| nc.is_alphanumeric())
                {
                    self.bump();
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        let name = &self.src[start..self.pos];
        if let Some(idx) = self.params.iter().position(|p| p == name) {
            Ok(idx)
        } else if self.params.is_empty() {
            Err(format!(
                "Unknown rule parameter `${}` (this regex/rule declares no parameters; declare parameters on a grammar rule header such as `token rule-name(${}) {{ ... }}`)",
                name, name
            ))
        } else {
            let declared = self
                .params
                .iter()
                .map(|p| format!("${}", p))
                .collect::<Vec<_>>()
                .join(", ");
            Err(format!(
                "Unknown rule parameter `${}` (declared parameters: {})",
                name, declared
            ))
        }
    }

    fn parse_optional_rule_args(&mut self) -> Result<Vec<RuleArg>, String> {
        if self.peek() != Some('(') {
            return Ok(Vec::new());
        }
        self.bump(); // '('
        let mut args = Vec::new();
        loop {
            self.skip_ws_and_comments();
            if self.peek() == Some(')') {
                self.bump();
                break;
            }
            let arg = match self.peek() {
                Some(q @ ('\'' | '"')) => RuleArg::Lit(self.parse_quoted_string_raw(q)?),
                Some('$') => {
                    self.bump();
                    RuleArg::Param(self.parse_param_name_after_dollar()?)
                }
                Some(other) => {
                    return Err(format!(
                        "Expected quoted literal or `$param` rule parameter in subrule arguments, found `{}`",
                        other
                    ))
                }
                None => return Err("Unterminated subrule argument list `(`".to_string()),
            };
            args.push(arg);
            self.skip_ws_and_comments();
            match self.peek() {
                Some(',') => {
                    self.bump();
                }
                Some(')') => {
                    self.bump();
                    break;
                }
                other => {
                    return Err(format!(
                        "Expected `,` or `)` in subrule argument list, found `{:?}`",
                        other
                    ))
                }
            }
        }
        Ok(args)
    }

    fn finish_char_class(&mut self, negated: bool, first: CharAtom) -> Result<RxNode, String> {
        let mut terms = vec![(true, first)];
        loop {
            self.skip_ws_and_comments();
            let is_add = match self.peek() {
                Some('+') => {
                    self.bump();
                    true
                }
                Some('-') => {
                    self.bump();
                    false
                }
                Some('>') => {
                    self.bump();
                    break;
                }
                other => {
                    return Err(format!(
                        "Expected `+`, `-`, or `>` in character class, found `{:?}`",
                        other
                    ))
                }
            };
            self.skip_ws_and_comments();
            let atom = if self.peek() == Some('[') {
                CharAtom::Set(self.parse_bracket_char_set()?)
            } else {
                let start = self.pos;
                while let Some(c) = self.peek() {
                    if c.is_alphanumeric() || c == '_' {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let bname = &self.src[start..self.pos];
                let Some(cls) = BuiltinClass::from_name(bname) else {
                    return Err(format!(
                        "Unknown built-in class `{}` inside composite character class",
                        bname
                    ));
                };
                if !cls.is_single_char() {
                    return Err(format!(
                        "Multi-character class `<{}>` cannot be combined inside composite character class",
                        bname
                    ));
                }
                CharAtom::Builtin(cls)
            };
            terms.push((is_add, atom));
        }

        if terms.len() == 1 {
            if let (_, CharAtom::Set(mut set)) = terms.pop().unwrap() {
                set.negated = negated;
                return Ok(RxNode::Class(set));
            }
        }
        Ok(RxNode::CompositeClass(CompositeCharClass {
            negated,
            terms,
        }))
    }

    fn parse_bracket_char_set(&mut self) -> Result<CharSet, String> {
        self.bump(); // '['
        let mut chars = Vec::new();
        let mut ranges = Vec::new();

        loop {
            // In Raku `<[ ... ]>`, unescaped spaces/tabs/newlines are ignored.
            while let Some(c) = self.peek() {
                if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
                    self.bump();
                } else {
                    break;
                }
            }
            let Some(ch) = self.peek() else {
                return Err("Unterminated `<[...]` character class in regex".to_string());
            };
            if ch == ']' {
                self.bump();
                break;
            }
            let first = self.parse_class_char()?;
            // Skip insignificant whitespace before `..` so `<[a .. z]>` and
            // `<[\x20 .. \x7E]>` work just like `<[a..z]>`.
            let saved_ws_pos = self.pos;
            while let Some(c) = self.peek() {
                if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.rest().starts_with("..") {
                self.pos += 2;
                while let Some(c) = self.peek() {
                    if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
                        self.bump();
                    } else {
                        break;
                    }
                }
                if self.peek() == Some(']') {
                    return Err("Missing range end before `]` in character class".to_string());
                }
                let end = self.parse_class_char()?;
                if end < first {
                    return Err(format!(
                        "Character range `{}..{}` is reversed in character class",
                        first, end
                    ));
                }
                ranges.push((first, end));
            } else {
                self.pos = saved_ws_pos;
                chars.push(first);
            }
        }

        Ok(CharSet {
            negated: false,
            chars,
            ranges,
        })
    }

    fn parse_class_char(&mut self) -> Result<char, String> {
        let Some(c) = self.bump() else {
            return Err("Unexpected end inside character class".to_string());
        };
        if c == '\\' {
            let Some(esc) = self.bump() else {
                return Err("Trailing backslash inside character class".to_string());
            };
            Ok(match esc {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                's' => ' ',
                '0' => '\0',
                'e' => '\x1B',
                'f' => '\x0C',
                'x' => self.parse_hex_escape()?,
                other => other,
            })
        } else {
            Ok(c)
        }
    }
}

pub(super) fn skip_ws_and_comments_from(src: &str, mut pos: usize) -> usize {
    let bytes = src.as_bytes();
    loop {
        while pos < bytes.len() {
            let b = bytes[pos];
            if b.is_ascii_whitespace() {
                pos += 1;
            } else if b >= 0x80 {
                let ch = src[pos..].chars().next().unwrap();
                if ch.is_whitespace() {
                    pos += ch.len_utf8();
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        if pos + 1 < bytes.len() && bytes[pos] == b';' && bytes[pos + 1] == b';' {
            pos += 2;
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            if pos < bytes.len() && bytes[pos] == b'\n' {
                pos += 1;
            }
            continue;
        }
        break;
    }
    pos
}

/// Attempts to parse one inline regex adverb (`:a`, `:!a`, `:ignorecase`, ...)
/// starting strictly at `pos` (where `src[pos..]` starts with `:` and not `::`).
pub(super) fn try_parse_one_adverb(
    src: &str,
    pos: usize,
    flags: &mut RegexFlags,
) -> Result<Option<usize>, String> {
    let rest = &src[pos..];
    if !rest.starts_with(':') || rest.starts_with("::") {
        return Ok(None);
    }
    let bytes = src.as_bytes();
    let mut cur = pos + 1;
    let negated = if cur < bytes.len() && bytes[cur] == b'!' {
        cur += 1;
        true
    } else {
        false
    };
    let name_start = cur;
    if cur < bytes.len() && bytes[cur].is_ascii_alphabetic() {
        while cur < bytes.len() && (bytes[cur].is_ascii_alphanumeric() || bytes[cur] == b'_') {
            cur += 1;
        }
    }
    if cur == name_start {
        if negated {
            return Err("Expected regex adverb name after `:!`".to_string());
        }
        return Ok(None);
    }
    let name = &src[name_start..cur];
    flags.apply_adverb(name, negated).map_err(|e| e.to_string())?;
    Ok(Some(cur))
}

/// Folds zero or more leading inline regex adverbs (`:a`, `:!a`, `:a:i`,
/// `:a :!i`, etc., skipping leading whitespace and `;;` comments) into `base_flags`.
///
/// When at least one leading adverb is folded, the returned pattern slice starts
/// after the folded adverbs and any immediately following whitespace/comments;
/// otherwise `src` is returned verbatim.
pub(super) fn parse_leading_regex_adverbs(
    src: &str,
    base_flags: RegexFlags,
) -> Result<(RegexFlags, &str), String> {
    let mut flags = base_flags;
    let mut pos = skip_ws_and_comments_from(src, 0);
    let mut had_any = false;
    loop {
        let next_pos = if had_any {
            skip_ws_and_comments_from(src, pos)
        } else {
            pos
        };
        match try_parse_one_adverb(src, next_pos, &mut flags)? {
            Some(after) => {
                pos = after;
                had_any = true;
            }
            None => {
                if had_any {
                    return Ok((flags, &src[next_pos..]));
                }
                return Ok((base_flags, src));
            }
        }
    }
}



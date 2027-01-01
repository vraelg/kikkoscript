;;;; Canonical KikkoScript-in-KikkoScript syntax highlighting grammar.
;;;;
;;;; Dogfooded across `kk lsp` (resilient broken-buffer `semanticTokens/range`
;;;; and `semanticTokens/full` fallback), `kk repl` (ANSI output styling), and
;;;; `kk doc` (ANSI terminal preview and HTML snippet highlighting).

;;; Self-hosted Raku S05 tokenizing grammar for KikkoScript source code.
;;;
;;; Uses `:a` (strict ASCII character classes) for compact Hybrid LTM-DFA
;;; compilation, parameterized heredoc states (`in-dheredoc($delim)` and
;;; `in-sheredoc($delim)`) for multi-line triple-quoted strings, and a total
;;; `<fallback>` branch so broken or partial buffers advance without stalling.
grammar KK-Highlight do
    flags #{:a}

    ;; Helper for backslash escape sequences inside strings and regexes.
    token esc { '\\' \N }

    ;; Fallback single-character consumer ensuring total forward progress.
    token fallback { \N }

    ;; Ground-mode token dispatcher with Longest-Token Matching and fallback.
    proto token tok { <*> || <fallback> }

    ;; Comments, documentation headers, shebang lines, and reader discards.
    multi token tok:sym<shebang> { '#!' \N* }
    multi token tok:sym<doc-comment> { ';;;' \N* }
    multi token tok:sym<comment> { ';;' [ <-[;\n]> \N* ]? }
    multi token tok:sym<discard> { '#_' }

    ;; Multi-line triple-or-more quoted string openers (push heredoc state).
    multi token tok:sym<dheredoc-open> { '"""' '"'* }
    multi token tok:sym<sheredoc-open> { '\'\'\'' '\''* }

    ;; Single-line interpolated and raw strings (tolerate unclosed quotes at EOL).
    multi token tok:sym<str> { '"' [ <esc> | <-["\\\n]> ]* [ '"' | '\\' ]? }
    multi token tok:sym<raw-str> { '\'' [ '\\' <['\\]> | <-['\n]> ]* '\''? }

    ;; Ad-hoc Raku S05 regex literals.
    multi token tok:sym<rx-adhoc> { '/' [ '\\' \N | <-[\x20\t\r\n;/\\]> ] <!after [ <alnum> | ')' | ']' | '}' | '%' ] '/' [ '\\' \N | \N ]> [ '\\' \N | '\'' [ '\\' \N | <-['\\\n]> ]* '\'' | <-[/\\\n]> ]* '/'? }

    ;; Boolean literals and language keywords (respecting kebab-case boundaries).
    multi token tok:sym<bool> { [ 'true' | 'false' ] >> <!before '-' <alnum>> }
    multi token tok:sym<keyword> { [ 'if-let' | 'if-not' | 'if' | 'else' | 'cond' <!after [ '.' | 'match' \h+ ] 'cond'> <?before \h+ 'do' <!before <alnum> | '_' | '-' <alnum>> \s+ '|'> | 'cond' <!after [ '.' | [ 'match' | 'if' | 'if-not' | 'when' | 'unless' | 'while' | 'and' | 'or' ] [ \h+ 'not' ]? \h+ ] 'cond'> <?before \h+ 'do' <!before <alnum> | '_' | '-' <alnum>> \h* [ ';;' | $$ ]> | 'when-match' | 'when-pipe' | 'when' | 'some-pipe' | 'unless' | 'do' | 'end' | 'match' | 'with' | 'for' | 'in' | 'while' | 'where' | 'module' | 'use' | 'type' | 'record' | 'opaque' | 'trait' | 'impl' | 'effect' | 'can' | 'handle' | 'handler' | 'on-effect' | 'on-raise' | 'on-warn' | 'on-restart' | 'raise' | 'warn' | 'restart' | 'resume' | 'defer' | 'mut' | 'macro' | 'quote' | 'grammar' | 'actions' | 'proto' | 'multi' | 'token' | 'rule' | 'regex' | 'and' | 'or' | 'mod' | 'rem' | 'not' | 'as' | 'is' | '@pub' ] >> <!before '-' <alnum>> }

    ;; Placeholder lambda arguments (`%`, `%1`..`%16`) and keyword symbols (`:net.tls/verify`, `:net.tls`, `:name`).
    multi token tok:sym<placeholder> { '%' <digit>* }
    multi token tok:sym<kw-sym> { ':' <[a..z A..Z _]> [ '-' <alnum> | <alnum> | '_' ]* [ '.' <[a..z A..Z _]> [ '-' <alnum> | <alnum> | '_' ]* ]* [ '/' <[a..z A..Z _]> [ '-' <alnum> | <alnum> | '_' ]* ]? }

    ;; Capitalized type, trait, effect, and constructor labels (`Title-Kebab`).
    multi token tok:sym<label> { <[A..Z]> [ '-' <alnum> | <alnum> | '_' ]* }

    ;; Numeric literals: hex, binary, octal, decimal, exact `Rat`, and floats.
    multi token tok:sym<num-hex> { '0' <[xX]> <xdigit> [ '_' | <xdigit> ]* }
    multi token tok:sym<num-bin> { '0' <[bB]> <[01]> [ '_' | <[01]> ]* }
    multi token tok:sym<num-oct> { '0' <[oO]> <[0..7]> [ '_' | <[0..7]> ]* }
    multi token tok:sym<num-dec> { '0' <[dD]> <digit> [ '_' | <digit> ]* }
    multi token tok:sym<num> { <digit> [ '_' | <digit> ]* [ '.' <digit> [ '_' | <digit> ]* ]? [ <[eE]> <[+-]>? <digit> [ '_' | <digit> ]* ]? }

    ;; Multi-character and single-character operators.
    multi token tok:sym<op> { '|?>' | '..=' | '|>' | '->' | '=>' | '::' | ':=' | '~~' | '++' | '..' | '==' | '!=' | '<=' | '>=' | '**' | <[=<>~+*/|&.-]> }

    ;; Lowercase kebab-case identifiers.
    multi token tok:sym<ident> { <[a..z _]> [ '-' <alnum> | <alnum> | '_' ]* }

    ;; Structural punctuation and horizontal whitespace.
    multi token tok:sym<punct> { <[(){}\[\],;@#]> }
    multi token tok:sym<ws> { <space>+ }

    ;; Parameterized multi-line interpolated heredoc mode (`"""..."""`).
    token dheredoc-close($delim) { $delim '"'* }
    token dheredoc-body($delim) { [ <!before $delim> [ <esc> | \N ] ]+ }
    token in-dheredoc($delim) { <dheredoc-close($delim)> || <dheredoc-body($delim)> }

    ;; Parameterized multi-line verbatim heredoc mode (`'''...'''`).
    token sheredoc-close($delim) { $delim '\''* }
    token sheredoc-body($delim) { [ <!before $delim> \N ]+ }
    token in-sheredoc($delim) { <sheredoc-close($delim)> || <sheredoc-body($delim)> }
end

KK-Highlight

; Consumer 4b (Wave 7, Stage-3 Exp #15): Pure-`.kk` KikkoScript Style & Security Linter
;
; Analyzes KikkoScript source files purely in KikkoScript itself, exercising:
; - `std.ii` + `std.spec` for `.ii` linter configuration parsing and validation.
; - Wave 6 Raku S05 `grammar` with `~` goal-matching (`'(' ~ ')'`, `'[' ~ ']'`,
;   `'{' ~ '}'`, `'"' ~ '"'`) for delimiter-balance checking with `FAILGOAL`
;   opener diagnostics, plus `&` / `&&` conjunction for naming-convention rules.
; - `std.stream` + `trait Arith` (with custom `impl Arith for Lint-Stats`) for
;   single-pass finding aggregation and severity scoring.
; - `impl To-String for Lint-Finding` for structured report formatting.

use std.ii.{ parse, stringify-pretty, get-kw, as-int, as-bool }
use std.pred.{ in-range }
use std.spec.{ matching, spec-all, spec-by, validate, explain-str }
use std.stream.{ collect, filtering, mapping, then-flow, sink-both, to-sum, to-count }

type Severity =
    | Sev-Error
    | Sev-Warn

record Lint-Config = {
    max-line-len :: Int,
    forbid-mut :: Bool,
    forbid-shell :: Bool,
    forbid-comment-bang :: Bool,
    check-naming :: Bool,
}

record Lint-Finding = {
    line :: Int,
    rule :: Keyword,
    severity :: Severity,
    message :: String,
}

impl To-String for Lint-Finding do
    to-string = f -> do
        sev = match f.severity do
            | Sev-Error -> "error"
            | Sev-Warn -> "warn"
        end
        "line ${f.line} [${sev} ${f.rule}]: ${f.message}"
    end
end

record Lint-Stats = {
    errors :: Int,
    warnings :: Int,
    score :: Int,
}

impl Arith for Lint-Stats do
    zero = Lint-Stats { errors = 0, warnings = 0, score = 0 }
    one = Lint-Stats { errors = 1, warnings = 1, score = 1 }
    add = a b -> Lint-Stats {
        errors = a.errors + b.errors,
        warnings = a.warnings + b.warnings,
        score = a.score + b.score,
    }
    sub = a b -> Lint-Stats {
        errors = a.errors - b.errors,
        warnings = a.warnings - b.warnings,
        score = a.score - b.score,
    }
    mul = a b -> Lint-Stats {
        errors = a.errors * b.errors,
        warnings = a.warnings * b.warnings,
        score = a.score * b.score,
    }
end

record Lint-Report = {
    passed :: Bool,
    error-count :: Int,
    warning-count :: Int,
    penalty-score :: Int,
    findings :: List[Lint-Finding],
    rendered :: String,
    ii-summary :: String,
}

; Structural delimiter-balance grammar using Wave 6 `~` goal matching so unclosed
; parens, brackets, braces, or strings pinpoint the exact opening line and column.
grammar Balance-Grammar do
    token TOP { ^ <chunk>* $ }
    token chunk { <comment> | <str> | <paren> | <brack> | <brace> | <other> }
    token comment { ';' <-[\n]>* }
    token str { '"' ~ '"' [ '\\' . | <-["\\]> ]* }
    token paren { '(' ~ ')' <chunk>* }
    token brack { '[' ~ ']' <chunk>* }
    token brace { '{' ~ '}' <chunk>* }
    token other { <-[;()\[\]{}"]>+ }
end

; Binding-name grammar using Wave 6 `&` and `&&` conjunction to detect
; snake_case or camelCase identifiers where canonical `kebab-case` is required.
grammar Naming-Grammar do
    rule TOP { ^ <binding-name> '=' .* $ }
    ; Matches an identifier that starts lowercase AND contains either `_` or uppercase
    ; (demonstrating LTM `&` and sequential `&&` conjunction).
    token has-underscore { <[a..z]> <[a..zA..Z0..9-]>* '_' <[a..zA..Z0..9_-]>* }
    token has-upper { <[a..z]> <[a..z0..9-]>* <[A..Z]> <[a..zA..Z0..9_-]>* }
    token binding-name { [ <has-underscore> | <has-upper> ] & <[a..z]> <[a..zA..Z0..9_-]>+ && <!before 'if'> <[a..zA..Z0..9_-]>+ }
end

config-spec = spec-all :lint/config [
    spec-by :lint/max-line-len .max-line-len (matching :lint/line-range "max-line-len (40..240)" (in-range 40 240)),
]

parse-lint-config :: String -> Result[Lint-Config, String]
parse-lint-config = raw-ii -> match parse raw-ii do
    | Err e -> Err e
    | Ok doc -> do
        cfg = Lint-Config {
            max-line-len = get-kw :lint/max-line-len doc |> option-and-then as-int |> option-or 100,
            forbid-mut = get-kw :lint/forbid-mut doc |> option-and-then as-bool |> option-or true,
            forbid-shell = get-kw :lint/forbid-shell doc |> option-and-then as-bool |> option-or true,
            forbid-comment-bang = get-kw :lint/forbid-comment-bang doc |> option-and-then as-bool |> option-or true,
            check-naming = get-kw :lint/check-naming doc |> option-and-then as-bool |> option-or true,
        }
        match validate config-spec cfg do
            | Ok valid -> Ok valid
            | Err _ -> Err (explain-str config-spec cfg)
        end
    end
end

; Extracts the `;` comment portion of a line (outside quotes), if any.
line-comment-part = line -> match regex-match /^ <-[;"]>* ';' $<body>=(.*) $/ line do
    | Some m -> map-get "body" m.captures
    | None -> None
end

lint-line :: Lint-Config -> (Int, String) -> List[Lint-Finding]
lint-line = cfg (line-no, raw-line) -> do
    trimmed = str-trim raw-line
    f-len = if str-display-width raw-line > cfg.max-line-len do
        [Lint-Finding {
            line = line-no,
            rule = :lint/line-too-long,
            severity = Sev-Warn,
            message = "Line width ${str-display-width raw-line} exceeds limit ${cfg.max-line-len}",
        }]
    else
        []
    end

    f-mut = if cfg.forbid-mut and (trimmed ~~ /^ 'mut' \s+ /) do
        [Lint-Finding {
            line = line-no,
            rule = :lint/mut-in-pure,
            severity = Sev-Warn,
            message = "Avoid `mut` in pure modules; prefer tail recursion or `run-state`",
        }]
    else
        []
    end

    f-shell = if cfg.forbid-shell and not (str-starts-with ";" trimmed) and str-contains "exec-shell" trimmed do
        [Lint-Finding {
            line = line-no,
            rule = :lint/exec-shell,
            severity = Sev-Error,
            message = "Avoid `exec-shell`; use shell-free `std.os.cmd` or `exec-proc`",
        }]
    else
        []
    end

    f-bang = if cfg.forbid-comment-bang do
        match line-comment-part raw-line do
            | Some body if str-contains "!" body and not (str-contains "!=" body) -> [Lint-Finding {
                line = line-no,
                rule = :lint/comment-exclamation,
                severity = Sev-Error,
                message = "Avoid exclamation marks in comments",
            }]
            | _ -> []
        end
    else
        []
    end

    f-naming = if cfg.check-naming and not (str-starts-with ";" trimmed) and is-ok (grammar-parse-result Naming-Grammar "TOP" trimmed) do
        [Lint-Finding {
            line = line-no,
            rule = :lint/non-kebab-ident,
            severity = Sev-Warn,
            message = "Use canonical `kebab-case` for value bindings",
        }]
    else
        []
    end

    f-len ++ f-mut ++ f-shell ++ f-bang ++ f-naming
end

finding-stats = f -> match f.severity do
    | Sev-Error -> Lint-Stats { errors = 1, warnings = 0, score = 5 }
    | Sev-Warn -> Lint-Stats { errors = 0, warnings = 1, score = 1 }
end

lint-source :: Lint-Config -> String -> Lint-Report
lint-source = cfg src -> do
    lines = str-lines src
    numbered = enumerate-from 1 lines
    line-findings = flat-map (lint-line cfg) numbered

    balance-findings = match grammar-parse-result Balance-Grammar "TOP" src do
        | Ok _ -> []
        | Err pe -> [Lint-Finding {
            line = pe.line,
            rule = :lint/unclosed-delim,
            severity = Sev-Error,
            message = pe.message,
        }]
    end

    all-findings = line-findings ++ balance-findings
    (stats, _total-n) = collect (sink-both (mapping finding-stats to-sum) to-count) identity all-findings

    rendered = if is-empty all-findings do
        "ok: 0 findings"
    else
        map to-string all-findings |> str-join "\n"
    end

    ii-doc = II-Map {
        (II-Keyword :lint/passed) (II-Bool (stats.errors == 0))
        (II-Keyword :lint/errors) (II-Int stats.errors)
        (II-Keyword :lint/warnings) (II-Int stats.warnings)
        (II-Keyword :lint/score) (II-Int stats.score)
    }

    Lint-Report {
        passed = stats.errors == 0,
        error-count = stats.errors,
        warning-count = stats.warnings,
        penalty-score = stats.score,
        findings = all-findings,
        rendered = rendered,
        ii-summary = stringify-pretty ii-doc,
    }
end

default-config-ii = '''
    #:lint{
        :max-line-len 88
        :forbid-mut true
        :forbid-shell true
        :forbid-comment-bang true
        :check-naming true
    }
    '''

mod do
    @pub { parse-config, lint, default-config }
    parse-config = raw -> parse-lint-config raw
    lint = (cfg, src) -> lint-source cfg src
    default-config = default-config-ii
end

;;;; Pure zero-`mut` declarative CLI argument parser and help generator (`std.cli`).
;;;;
;;;; Import with `use std.cli.{..}` or `use std.cli.{ parse-args, parse-env-args, format-help, has-flag, get-opt, get-opt-or, get-opts, get-arg, get-int-opt, get-enum-opt, get-key-val-opts }`.
;;;; Lazily loaded (together with `std.os` for `Os-Args`) when a script references `std.cli`.

;;; Specification of a boolean command-line flag (`--verbose`, `-v`).
record Flag-Spec = {
    name :: String,
    short :: Option[String],
    help :: String,
}

;;; Specification of a value-taking command-line option (`--output FILE`, `-o FILE`).
record Opt-Spec = {
    name :: String,
    short :: Option[String],
    value-name :: String,
    required :: Bool,
    multiple :: Bool,
    default :: Option[String],
    help :: String,
}

;;; Specification of a positional argument (`FILE`).
record Arg-Spec = {
    name :: String,
    required :: Bool,
    variadic :: Bool,
    help :: String,
}

;;; Field payload of a declarative CLI command or subcommand specification.
record Cmd-Info = {
    name :: String,
    version :: String,
    about :: String,
    flags :: List[Flag-Spec],
    opts :: List[Opt-Spec],
    args :: List[Arg-Spec],
    subcommands :: List[Cmd-Spec],
    subcommand-required :: Bool,
}

;;; Declarative specification of a CLI command or subcommand.
type Cmd-Spec =
    | Cmd-Spec Cmd-Info

;;; Parsed command-line invocation produced by `parse-args` / `parse-env-args`.
record Parsed-Cli = {
    command :: List[String],
    flags :: Set[String],
    opts :: Map[String, List[String]],
    args :: List[String],
    rest :: List[String],
}

;;; Outcome of parsing CLI arguments: parsed result, auto-generated help/version
;;; text (`-h`/`--help`, `-V`/`--version`), or a user-facing validation error.
type Cli-Outcome =
    | Cli-Ok Parsed-Cli
    | Cli-Help String
    | Cli-Version String
    | Cli-Err String

std = mod do
    @pub { cli }
    cli = mod do
        @pub {
            flag-spec, opt-spec, arg-spec, default-cmd,
            format-help, parse-args, parse-env-args,
            has-flag, get-opt, get-opt-or, get-opts, get-arg,
            get-int-opt, get-enum-opt, get-key-val-opts,
        }

        ;;; Constructs a `Flag-Spec` (`--name`, optional `-short`, description).
        flag-spec :: String -> Option[String] -> String -> Flag-Spec
        flag-spec = name short help -> Flag-Spec {
            name = name,
            short = short,
            help = help,
        }

        ;;; Constructs an optional single-value `Opt-Spec` (`--name VALUE`).
        opt-spec :: String -> Option[String] -> String -> String -> Opt-Spec
        opt-spec = name short value-name help -> Opt-Spec {
            name = name,
            short = short,
            value-name = value-name,
            required = false,
            multiple = false,
            default = None,
            help = help,
        }

        ;;; Constructs a positional `Arg-Spec` (`variadic = false`).
        arg-spec :: String -> Bool -> String -> Arg-Spec
        arg-spec = name required help -> Arg-Spec {
            name = name,
            required = required,
            variadic = false,
            help = help,
        }

        ;;; Creates a minimal empty `Cmd-Spec` with the given command name and summary.
        default-cmd :: String -> String -> Cmd-Spec
        default-cmd = name about -> Cmd-Spec (Cmd-Info {
            name = name,
            version = "",
            about = about,
            flags = [],
            opts = [],
            args = [],
            subcommands = [],
            subcommand-required = true,
        })

        find-flag-long = (name, flags) -> find (f -> f.name == name) flags
        find-flag-short = (ch, flags) -> find (f -> f.short == Some ch) flags
        find-opt-long = (name, opts) -> find (o -> o.name == name) opts
        find-opt-short = (ch, opts) -> find (o -> o.short == Some ch) opts
        find-subcmd = (name, subs) -> find (sub -> match sub do | Cmd-Spec s -> s.name == name end) subs

        dedup-by-name = (get-name, xs) -> do
            go = (rem, seen, acc) -> match rem do
                | [] -> acc
                | [x, ..tail] -> do
                    nm = get-name x
                    if set-has nm seen do
                        go (tail, seen, acc)
                    else
                        go (tail, set-conj nm seen, [..acc, x])
                    end
                end
            end
            go (xs, #{}, [])
        end

        split-at-n = (n, xs) -> do
            go = (k, rem, acc) -> if k <= 0 do
                (acc, rem)
            else
                match rem do
                    | [] -> (acc, [])
                    | [x, ..rest] -> go (k - 1, rest, [..acc, x])
                end
            end
            go (n, xs, [])
        end

        pad-col = width text -> do
            len = str-len text
            if len >= width do
                text ~ "  "
            else
                text ~ (str-repeat (width - len) " ")
            end
        end

        fmt-flag-row = f -> do
            lhs = match f.short do
                | Some sh -> "-" ~ sh ~ ", --" ~ f.name
                | None -> "    --" ~ f.name
            end
            "    " ~ (pad-col 24 lhs) ~ f.help
        end

        fmt-opt-row = o -> do
            lhs = match o.short do
                | Some sh -> "-" ~ sh ~ ", --" ~ o.name ~ " <" ~ o.value-name ~ ">"
                | None -> "    --" ~ o.name ~ " <" ~ o.value-name ~ ">"
            end
            req-note = if o.required do " (required)" else "" end
            rep-note = if o.multiple do " [repeatable]" else "" end
            def-note = match o.default do
                | Some d -> " [default: " ~ d ~ "]"
                | None -> ""
            end
            "    " ~ (pad-col 24 lhs) ~ o.help ~ req-note ~ rep-note ~ def-note
        end

        ;; Internal help renderer aware of full subcommand path and inherited global options.
        format-help-with-context = (spec, cmd-path, inherited-flags, inherited-opts) -> match spec do
            | Cmd-Spec info -> do
                full-cmd = if is-empty cmd-path do info.name else str-join " " cmd-path end
                header = if str-is-empty info.about do
                    full-cmd
                else
                    full-cmd ~ " -- " ~ info.about
                end
                arg-usage = str-join " " (map (a -> do
                    suffix = if a.variadic do "..." else "" end
                    if a.required do "<" ~ a.name ~ suffix ~ ">" else "[" ~ a.name ~ suffix ~ "]" end
                end) info.args)
                sub-usage = if is-empty info.subcommands do
                    ""
                else if info.subcommand-required do
                    "<SUBCOMMAND>"
                else
                    "[SUBCOMMAND]"
                end
                usage-parts = filter (s -> not (str-is-empty s)) [full-cmd, "[OPTIONS]", sub-usage, arg-usage]
                usage = "USAGE:\n    " ~ (str-join " " usage-parts)
                sub-sec = if is-empty info.subcommands do
                    ""
                else
                    rows = map (sub -> match sub do
                        | Cmd-Spec s -> "    " ~ (pad-col 20 s.name) ~ s.about
                    end) info.subcommands
                    "\n\nSUBCOMMANDS:\n" ~ (str-join "\n" rows)
                end
                arg-sec = if is-empty info.args do
                    ""
                else
                    rows = map (a -> "    " ~ (pad-col 20 a.name) ~ a.help) info.args
                    "\n\nARGS:\n" ~ (str-join "\n" rows)
                end
                flag-rows = map fmt-flag-row info.flags
                opt-rows = map fmt-opt-row info.opts
                help-row = "    " ~ (pad-col 24 "-h, --help") ~ "Print help information"
                ver-rows = if str-is-empty info.version do
                    []
                else
                    ["    " ~ (pad-col 24 "-V, --version") ~ "Print version information"]
                end
                all-opt-rows = flag-rows ++ opt-rows ++ [help-row] ++ ver-rows
                opt-sec = "\n\nOPTIONS:\n" ~ (str-join "\n" all-opt-rows)
                local-flag-names = map .name info.flags
                local-opt-names = map .name info.opts
                vis-inh-flags = filter (f -> not (any (n -> n == f.name) local-flag-names)) inherited-flags
                vis-inh-opts = filter (o -> not (any (n -> n == o.name) local-opt-names)) inherited-opts
                global-rows = (map fmt-flag-row vis-inh-flags) ++ (map fmt-opt-row vis-inh-opts)
                global-sec = if is-empty global-rows do
                    ""
                else
                    "\n\nGLOBAL OPTIONS:\n" ~ (str-join "\n" global-rows)
                end
                str-concat [header, "\n\n", usage, sub-sec, arg-sec, opt-sec, global-sec]
            end
        end

        ;;; Renders clean, deterministic `--help` text for `spec`.
        format-help :: Cmd-Spec -> String
        format-help = spec -> match spec do
            | Cmd-Spec info -> format-help-with-context (spec, [info.name], [], [])
        end

        append-opt = (o, val, opt-map) -> match map-get o.name opt-map do
            | Some prev -> if o.multiple do
                Ok (map-assoc o.name [..prev, val] opt-map)
            else
                Err ("Option --" ~ o.name ~ " may not be specified more than once")
            end
            | None -> Ok (map-assoc o.name [val] opt-map)
        end

        is-known-flag-or-opt = (tok, info, all-flags, all-opts) -> if tok == "--" do
            true
        else if tok == "--help" or tok == "-h" do
            true
        else if (tok == "--version" or tok == "-V") and not (str-is-empty info.version) do
            true
        else if str-starts-with "--" tok and str-len tok > 2 do
            raw = str-slice 2 (str-len tok) tok
            key = match str-index-of "=" raw do
                | Some eq-idx -> str-slice 0 eq-idx raw
                | None -> raw
            end
            is-some (find-flag-long (key, all-flags)) or is-some (find-opt-long (key, all-opts))
        else if str-starts-with "-" tok and not (str-starts-with "--" tok) and str-len tok > 1 do
            chars = str-graphemes (str-slice 1 (str-len tok) tok)
            check-short = cs -> match cs do
                | [] -> true
                | [ch, ..rest-cs] -> do
                    is-flag = is-some (find-flag-short (ch, all-flags))
                        or ch == "h"
                        or (ch == "V" and not (str-is-empty info.version))
                    if is-flag do
                        check-short rest-cs
                    else if is-some (find-opt-short (ch, all-opts)) do
                        true
                    else
                        false
                    end
                end
            end
            check-short chars
        else
            false
        end

        finalize-parsed = (info, all-opts, cmd-path, flags-set, opt-map, pos-args, rest-args) -> do
            ;; Apply option defaults and verify required options (including parent options).
            check-opts = (rem, cur-opts) -> match rem do
                | [] -> Ok cur-opts
                | [o, ..tail] -> match map-get o.name cur-opts do
                    | Some _ -> check-opts (tail, cur-opts)
                    | None -> match o.default do
                        | Some d -> check-opts (tail, map-assoc o.name [d] cur-opts)
                        | None -> if o.required do
                            Err ("Missing required option `--" ~ o.name ~ "`")
                        else
                            check-opts (tail, cur-opts)
                        end
                    end
                end
            end
            match check-opts (all-opts, opt-map) do
                | Err msg -> Cli-Err msg
                | Ok final-opts -> do
                    req-count = count (filter (a -> a.required) info.args)
                    has-variadic = any (a -> a.variadic) info.args
                    if not (is-empty info.subcommands) and info.subcommand-required and is-empty pos-args do
                        Cli-Err ("Expected a subcommand for `" ~ info.name ~ "` (run with `--help` for usage)")
                    else if count pos-args < req-count do
                        missing-name = match list-get (count pos-args) info.args do
                            | Some a -> a.name
                            | None -> "ARG"
                        end
                        Cli-Err ("Missing required argument `<" ~ missing-name ~ ">`")
                    else if not has-variadic and count pos-args > count info.args do
                        extra = match list-get (count info.args) pos-args do
                            | Some s -> s
                            | None -> ""
                        end
                        Cli-Err ("Unexpected argument: " ~ extra)
                    else
                        Cli-Ok (Parsed-Cli {
                            command = cmd-path,
                            flags = flags-set,
                            opts = final-opts,
                            args = pos-args,
                            rest = rest-args,
                        })
                    end
                end
            end
        end

        parse-with-path = (spec, cmd-path, argv, init-flags, init-opts, inherited-flags, inherited-opts) -> match spec do
            | Cmd-Spec info -> do
                all-flags = dedup-by-name (.name, info.flags ++ inherited-flags)
                all-opts = dedup-by-name (.name, info.opts ++ inherited-opts)
                step = (rem, flags-set, opt-map, pos-args) -> match rem do
                    | [] -> finalize-parsed (info, all-opts, cmd-path, flags-set, opt-map, pos-args, [])
                    | ["--", ..tail] -> do
                        has-variadic = any (a -> a.variadic) info.args
                        (filled-pos, extra-rest) = if has-variadic do
                            (pos-args ++ tail, [])
                        else
                            cap = max 0 (count info.args - count pos-args)
                            (take-pos, rem-rest) = split-at-n (cap, tail)
                            (pos-args ++ take-pos, rem-rest)
                        end
                        finalize-parsed (info, all-opts, cmd-path, flags-set, opt-map, filled-pos, extra-rest)
                    end
                    | ["-h" | "--help", .._] ->
                        Cli-Help (format-help-with-context (spec, cmd-path, inherited-flags, inherited-opts))
                    | ["-V" | "--version", .._] if not (str-is-empty info.version) ->
                        Cli-Version (info.name ~ " " ~ info.version)
                    | [tok, ..tail] if str-starts-with "--" tok -> do
                        raw = str-slice 2 (str-len tok) tok
                        match str-index-of "=" raw do
                            | Some eq-idx -> do
                                key = str-slice 0 eq-idx raw
                                val = str-slice (eq-idx + 1) (str-len raw) raw
                                match find-opt-long (key, all-opts) do
                                    | Some o -> match append-opt (o, val, opt-map) do
                                        | Ok next-opts -> step (tail, flags-set, next-opts, pos-args)
                                        | Err msg -> Cli-Err msg
                                    end
                                    | None -> match find-flag-long (key, all-flags) do
                                        | Some _ -> Cli-Err ("Flag '--" ~ key ~ "' does not take a value")
                                        | None -> if key == "help" or (key == "version" and not (str-is-empty info.version)) do
                                            Cli-Err ("Flag '--" ~ key ~ "' does not take a value")
                                        else
                                            Cli-Err ("Unknown option `--" ~ key ~ "`")
                                        end
                                    end
                                end
                            end
                            | None -> match find-flag-long (raw, all-flags) do
                                | Some f -> step (tail, set-conj f.name flags-set, opt-map, pos-args)
                                | None -> match find-opt-long (raw, all-opts) do
                                    | Some o -> match tail do
                                        | [val, ..tail2] -> if is-known-flag-or-opt (val, info, all-flags, all-opts) do
                                            Cli-Err ("Option '--" ~ o.name ~ "' requires a value (got '" ~ val ~ "')")
                                        else
                                            match append-opt (o, val, opt-map) do
                                                | Ok next-opts -> step (tail2, flags-set, next-opts, pos-args)
                                                | Err msg -> Cli-Err msg
                                            end
                                        end
                                        | [] -> Cli-Err ("Option `--" ~ o.name ~ "` requires a value")
                                    end
                                    | None -> Cli-Err ("Unknown flag `--" ~ raw ~ "`")
                                end
                            end
                        end
                    end
                    | [tok, ..tail] if str-starts-with "-" tok and str-len tok > 1 -> do
                        chars = str-graphemes (str-slice 1 (str-len tok) tok)
                        consume-short = (cs, fs, om, rem-argv) -> match cs do
                            | [] -> step (rem-argv, fs, om, pos-args)
                            | [ch, ..rest-cs] -> match find-flag-short (ch, all-flags) do
                                | Some f -> consume-short (rest-cs, set-conj f.name fs, om, rem-argv)
                                | None -> match find-opt-short (ch, all-opts) do
                                    | Some o -> if is-empty rest-cs do
                                        match rem-argv do
                                            | [val, ..tail2] -> if is-known-flag-or-opt (val, info, all-flags, all-opts) do
                                                Cli-Err ("Option '--" ~ o.name ~ "' requires a value (got '" ~ val ~ "')")
                                            else
                                                match append-opt (o, val, om) do
                                                    | Ok next-opts -> step (tail2, fs, next-opts, pos-args)
                                                    | Err msg -> Cli-Err msg
                                                end
                                            end
                                            | [] -> Cli-Err ("Option `-" ~ ch ~ "` requires a value")
                                        end
                                    else
                                        match append-opt (o, str-join "" rest-cs, om) do
                                            | Ok next-opts -> step (rem-argv, fs, next-opts, pos-args)
                                            | Err msg -> Cli-Err msg
                                        end
                                    end
                                    | None -> if ch == "h" do
                                        Cli-Help (format-help-with-context (spec, cmd-path, inherited-flags, inherited-opts))
                                    else if ch == "V" and not (str-is-empty info.version) do
                                        Cli-Version (info.name ~ " " ~ info.version)
                                    else
                                        Cli-Err ("Unknown short flag `-" ~ ch ~ "`")
                                    end
                                end
                            end
                        end
                        consume-short (chars, flags-set, opt-map, tail)
                    end
                    | [tok, ..tail] -> if is-empty pos-args and not (is-empty info.subcommands) do
                        match find-subcmd (tok, info.subcommands) do
                            | Some sub -> parse-with-path (sub, [..cmd-path, tok], tail, flags-set, opt-map, all-flags, all-opts)
                            | None -> if info.subcommand-required do
                                Cli-Err ("Unknown subcommand `" ~ tok ~ "`")
                            else
                                step (tail, flags-set, opt-map, [..pos-args, tok])
                            end
                        end
                    else
                        step (tail, flags-set, opt-map, [..pos-args, tok])
                    end
                end
                step (argv, init-flags, init-opts, [])
            end
        end

        ;;; Parses `argv` purely against `spec`, returning `Cli-Ok`, `Cli-Help`,
        ;;; `Cli-Version`, or `Cli-Err`.
        parse-args :: Cmd-Spec -> List[String] -> Cli-Outcome
        parse-args = spec argv -> match spec do
            | Cmd-Spec info -> parse-with-path (spec, [info.name], argv, #{}, {}, [], [])
        end

        ;;; Reads `Os-Args ()` from the host and parses them against `spec`.
        parse-env-args :: Cmd-Spec -> Cli-Outcome can Os-Args
        parse-env-args = spec -> parse-args spec (Os-Args ())

        ;;; Returns `true` if boolean flag `name` was set.
        has-flag :: String -> Parsed-Cli -> Bool
        has-flag = name parsed -> set-has name parsed.flags

        ;;; Returns the last value supplied for option `name`, or `None`.
        get-opt :: String -> Parsed-Cli -> Option[String]
        get-opt = name parsed -> map-get name parsed.opts |?> list-last

        ;;; Returns the last value supplied for option `name`, or `fallback`.
        get-opt-or :: String -> String -> Parsed-Cli -> String
        get-opt-or = name fallback parsed -> option-or fallback (get-opt name parsed)

        ;;; Returns all values supplied for repeated option `name` in order.
        get-opts :: String -> Parsed-Cli -> List[String]
        get-opts = name parsed -> match map-get name parsed.opts do
            | Some vs -> vs
            | None -> []
        end

        ;;; Returns the 0-based positional argument at `idx`, or `None`.
        get-arg :: Int -> Parsed-Cli -> Option[String]
        get-arg = idx parsed -> list-get idx parsed.args

        ;;; Extracts option `name` and parses it as a base-10 integer, returning
        ;;; `Ok None` when absent, `Ok (Some n)` when valid, or `Err msg` on parse failure.
        get-int-opt :: String -> Parsed-Cli -> Result[Option[Int], String]
        get-int-opt = name parsed -> match get-opt name parsed do
            | None -> Ok None
            | Some raw -> match parse-int raw do
                | Ok n -> Ok (Some n)
                | Err _ -> Err ("Option `--" ~ name ~ "` expects an integer (got `" ~ raw ~ "`)")
            end
        end

        ;;; Extracts option `name` and verifies its value appears in `allowed`,
        ;;; returning `Ok None` when absent, `Ok (Some val)` when permitted, or
        ;;; `Err msg` listing the accepted values.
        get-enum-opt :: String -> List[String] -> Parsed-Cli -> Result[Option[String], String]
        get-enum-opt = name allowed parsed -> match get-opt name parsed do
            | None -> Ok None
            | Some raw -> if any (v -> v == raw) allowed do
                Ok (Some raw)
            else
                Err ("Option `--" ~ name ~ "` must be one of [" ~ str-join ", " allowed ~ "] (got `" ~ raw ~ "`)")
            end
        end

        ;;; Extracts all values of repeatable option `name` as `KEY=VALUE` pairs,
        ;;; splitting on the first `"="` and rejecting missing `"="` or empty keys.
        get-key-val-opts :: String -> Parsed-Cli -> Result[List[(String, String)], String]
        get-key-val-opts = name parsed -> do
            parse-entry = acc raw -> match str-split-once "=" raw do
                | Some (k, v) if not (str-is-empty k) -> Ok [..acc, (k, v)]
                | Some (_, _) -> Err ("Option `--" ~ name ~ "` entry `" ~ raw ~ "` must have a non-empty key before `=`")
                | None -> Err ("Option `--" ~ name ~ "` entry `" ~ raw ~ "` must have the form `KEY=VALUE`")
            end
            try-reduce parse-entry [] (get-opts name parsed)
        end
    end
end

;;;; Pure zero-`mut` POSIX path manipulation library (`std.path`).
;;;;
;;;; Import with `use std.path.{..}` or `use std.path.{ join, dirname, basename, ext, normalize, relative, is-abs }`.
;;;; Lazily loaded when a script references `std.path`.

std = mod do
    @pub { path }
    path = mod do
        @pub {
            is-abs, normalize, join, join-all, split,
            dirname, basename, ext, stem, with-ext, relative,
        }

        ;;; Returns `true` when `p` begins with `/` (an absolute POSIX path).
        is-abs :: String -> Bool
        is-abs = p -> str-starts-with "/" p

        ;; Internal O(N) helper collapsing `.` and `..` segments cleanly via
        ;; right-to-left parent-skip cancellation and O(1) amortized CoW append.
        collapse-segments = (abs, segs) -> do
            push-ups = (n, acc) -> if n <= 0 do acc else push-ups (n - 1, [..acc, ".."]) end
            step = (remaining, skip, acc) -> match remaining do
                | [] -> list-reverse (if abs do acc else push-ups (skip, acc) end)
                | ["" | ".", ..rest] -> step (rest, skip, acc)
                | ["..", ..rest] -> step (rest, skip + 1, acc)
                | [seg, ..rest] -> if skip > 0 do
                    step (rest, skip - 1, acc)
                else
                    step (rest, 0, [..acc, seg])
                end
            end
            step (list-reverse segs, 0, [])
        end

        ;;; Normalizes a POSIX path by collapsing duplicate `/` separators and
        ;;; resolving `.` and `..` segments purely lexically (no filesystem IO).
        normalize :: String -> String
        normalize = p -> if str-is-empty p do
            "."
        else
            abs = is-abs p
            segs = collapse-segments (abs, str-split "/" p)
            joined = str-join "/" segs
            if abs do
                "/" ~ joined
            else if str-is-empty joined do
                "."
            else
                joined
            end
        end

        ;;; Joins two POSIX path segments (`a` and `b`) and normalizes the result.
        ;;; If `b` is absolute, returns `normalize b`.
        join :: String -> String -> String
        join = a b -> if is-abs b do
            normalize b
        else if str-is-empty a do
            normalize b
        else if str-is-empty b do
            normalize a
        else
            normalize (a ~ "/" ~ b)
        end

        ;;; Joins a list of POSIX path segments left-to-right and normalizes the result.
        join-all :: List[String] -> String
        join-all = parts -> match parts do
            | [] -> "."
            | [first, ..rest] -> reduce (acc seg -> join acc seg) (normalize first) rest
        end

        ;; Internal helper finding the last `needle` scalar index in `s`.
        last-scalar-index = (needle, s) -> do
            chars = str-scalars s
            go = (idx, last-idx, rem) -> match rem do
                | [] -> last-idx
                | [ch, ..rest] if ch == needle -> go (idx + 1, Some idx, rest)
                | [_, ..rest] -> go (idx + 1, last-idx, rest)
            end
            go (0, None, chars)
        end

        ;; Collapses consecutive `/` separators and strips trailing slashes
        ;; while preserving root `/`.
        collapse-slashes = p -> do
            parts = filter (s -> not (str-is-empty s)) (str-split "/" p)
            joined = str-join "/" parts
            if is-abs p do "/" ~ joined else joined end
        end

        ;;; Splits a POSIX path into `(dirname, basename)`.
        split :: String -> (String, String)
        split = p -> if str-is-empty p do
            (".", "")
        else
            cleaned = collapse-slashes p
            if cleaned == "/" do
                ("/", "")
            else
                match last-scalar-index ("/", cleaned) do
                    | None -> (".", cleaned)
                    | Some 0 -> ("/", str-scalar-slice 1 (str-scalar-len cleaned) cleaned)
                    | Some idx -> (
                        str-scalar-slice 0 idx cleaned,
                        str-scalar-slice (idx + 1) (str-scalar-len cleaned) cleaned,
                    )
                end
            end
        end

        ;;; Returns the parent directory component of `p`.
        dirname :: String -> String
        dirname = p -> (split p).0

        ;;; Returns the final file or directory name component of `p`.
        basename :: String -> String
        basename = p -> (split p).1

        ;; Internal helper finding the last `.` scalar index in a basename that
        ;; introduces a non-empty extension (excluding `.`, `..`, dotfiles like
        ;; `.bashrc`, and trailing dots like `foo.`).
        last-dot-index = name -> if str-is-empty name or name == "." or name == ".." do
            None
        else
            len = str-scalar-len name
            match last-scalar-index (".", name) do
                | Some idx if idx > 0 and idx + 1 < len -> Some idx
                | _ -> None
            end
        end

        ;;; Returns the file extension of `p` including the leading `.` (e.g. `Some ".kk"`),
        ;;; or `None` when the basename has no extension (including dotfiles like `.bashrc`).
        ext :: String -> Option[String]
        ext = p -> do
            b = basename p
            match last-dot-index b do
                | Some idx -> Some (str-scalar-slice idx (str-scalar-len b) b)
                | None -> None
            end
        end

        ;;; Returns the basename of `p` without its final extension.
        stem :: String -> String
        stem = p -> do
            b = basename p
            match last-dot-index b do
                | Some idx -> str-scalar-slice 0 idx b
                | None -> b
            end
        end

        ;;; Replaces or appends extension `new-ext` on `p` (automatically adds a
        ;;; leading `.` when `new-ext` is non-empty and omits it).
        ;;; Preserves empty paths, `/`, `.`, and `..` basenames unchanged.
        with-ext :: String -> String -> String
        with-ext = new-ext p -> do
            (d, b) = split p
            if str-is-empty b or b == "." or b == ".." do
                p
            else
                base-stem = stem b
                suffix = if str-is-empty new-ext do
                    ""
                else if str-starts-with "." new-ext do
                    new-ext
                else
                    "." ~ new-ext
                end
                file = base-stem ~ suffix
                if d == "." and not (str-starts-with "./" p) do
                    file
                else if d == "/" do
                    "/" ~ file
                else
                    d ~ "/" ~ file
                end
            end
        end

        ;; Drops common leading segments from two normalized segment lists.
        drop-common-prefix = (xs, ys) -> match (xs, ys) do
            | ([a, ..ra], [b, ..rb]) if a == b -> drop-common-prefix (ra, rb)
            | _ -> (xs, ys)
        end

        ;;; Computes a lexical relative POSIX path from `base` to `target`.
        ;;; Returns `normalize target` when one path is absolute and the other
        ;;; is relative, or when `base` ascends above the current directory
        ;;; further than `target` shares in common.
        relative :: String -> String -> String
        relative = base target -> do
            nb = normalize base
            nt = normalize target
            if is-abs nb != is-abs nt do
                nt
            else
                to-segs = p -> if p == "/" or p == "." do
                    []
                else
                    filter (s -> not (str-is-empty s)) (str-split "/" p)
                end
                (rem-base, rem-target) = drop-common-prefix (to-segs nb, to-segs nt)
                if any (s -> s == "..") rem-base do
                    nt
                else
                    ups = map (_ -> "..") rem-base
                    all-segs = ups ++ rem-target
                    if is-empty all-segs do "." else str-join "/" all-segs end
                end
            end
        end
    end
end

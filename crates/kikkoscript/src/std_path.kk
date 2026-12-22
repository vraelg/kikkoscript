;;;; Pure zero-`mut` POSIX path manipulation library (`std.path`).
;;;;
;;;; Import with `use std.path.{..}` or `use std.path.{ join, dirname, basename, ext, normalize, relative, is-abs }`.
;;;; Lazily loaded when a script references `std.path`.

std = mod do
    @pub { path }
    path = mod do
        @pub {
            is-abs, path-is-abs,
            normalize, path-normalize,
            join, path-join,
            join-all, path-join-all,
            split, path-split,
            dirname, path-dirname,
            basename, path-basename,
            ext, path-ext,
            stem, path-stem,
            with-ext, path-with-ext,
            relative, path-relative,
        }

        ;;; Returns `true` when `p` begins with `/` (an absolute POSIX path).
        is-abs :: String -> Bool
        is-abs = p -> str-starts-with "/" p

        ;;; Alias for `is-abs`.
        path-is-abs :: String -> Bool
        path-is-abs = is-abs

        ; Internal O(N) helper collapsing `.` and `..` segments cleanly via
        ; right-to-left parent-skip cancellation and O(1) amortized CoW append.
        collapse-segments = (abs, segs) -> do
            push-ups = (n, acc) -> if n <= 0 do acc else push-ups (n - 1, [..acc, ".."]) end
            step = (remaining, skip, acc) -> match remaining do
                | [] -> list-reverse (if abs do acc else push-ups (skip, acc) end)
                | ["", ..rest] -> step (rest, skip, acc)
                | [".", ..rest] -> step (rest, skip, acc)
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

        ;;; Alias for `normalize`.
        path-normalize :: String -> String
        path-normalize = normalize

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

        ;;; Alias for `join`.
        path-join :: String -> String -> String
        path-join = join

        ;;; Joins a list of POSIX path segments left-to-right and normalizes the result.
        join-all :: List[String] -> String
        join-all = parts -> match parts do
            | [] -> "."
            | [first, ..rest] -> reduce (acc seg -> join acc seg) (normalize first) rest
        end

        ;;; Alias for `join-all`.
        path-join-all :: List[String] -> String
        path-join-all = join-all

        ; Internal helper finding the last `/` scalar index in `p`.
        last-slash-index = p -> do
            chars = str-scalars p
            go = (idx, last-idx, rem) -> match rem do
                | [] -> last-idx
                | ["/", ..rest] -> go (idx + 1, Some idx, rest)
                | [_, ..rest] -> go (idx + 1, last-idx, rest)
            end
            go (0, None, chars)
        end

        ; Strips trailing `/` characters except when the entire path is `/`.
        strip-trailing-slashes = p -> do
            go = s -> if str-scalar-len s > 1 and str-ends-with "/" s do
                go (str-scalar-slice 0 (str-scalar-len s - 1) s)
            else
                s
            end
            go p
        end

        ;;; Splits a POSIX path into `(dirname, basename)`.
        split :: String -> (String, String)
        split = p -> if str-is-empty p do
            (".", "")
        else
            cleaned = strip-trailing-slashes p
            if cleaned == "/" do
                ("/", "")
            else
                match last-slash-index cleaned do
                    | None -> (".", cleaned)
                    | Some 0 -> ("/", str-scalar-slice 1 (str-scalar-len cleaned) cleaned)
                    | Some idx -> (
                        str-scalar-slice 0 idx cleaned,
                        str-scalar-slice (idx + 1) (str-scalar-len cleaned) cleaned,
                    )
                end
            end
        end

        ;;; Alias for `split`.
        path-split :: String -> (String, String)
        path-split = split

        ;;; Returns the parent directory component of `p`.
        dirname :: String -> String
        dirname = p -> do
            (d, _) = split p
            d
        end

        ;;; Alias for `dirname`.
        path-dirname :: String -> String
        path-dirname = dirname

        ;;; Returns the final file or directory name component of `p`.
        basename :: String -> String
        basename = p -> do
            (_, b) = split p
            b
        end

        ;;; Alias for `basename`.
        path-basename :: String -> String
        path-basename = basename

        ; Internal helper finding the last `.` scalar index in a basename (`> 0`).
        last-dot-index = name -> do
            chars = str-scalars name
            go = (idx, last-idx, rem) -> match rem do
                | [] -> last-idx
                | [".", ..rest] -> go (idx + 1, Some idx, rest)
                | [_, ..rest] -> go (idx + 1, last-idx, rest)
            end
            match go (0, None, chars) do
                | Some 0 -> None
                | other -> other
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

        ;;; Alias for `ext`.
        path-ext :: String -> Option[String]
        path-ext = ext

        ;;; Returns the basename of `p` without its final extension.
        stem :: String -> String
        stem = p -> do
            b = basename p
            match last-dot-index b do
                | Some idx -> str-scalar-slice 0 idx b
                | None -> b
            end
        end

        ;;; Alias for `stem`.
        path-stem :: String -> String
        path-stem = stem

        ;;; Replaces or appends extension `new-ext` on `p` (automatically adds a
        ;;; leading `.` when `new-ext` is non-empty and omits it).
        with-ext :: String -> String -> String
        with-ext = new-ext p -> do
            (d, b) = split p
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

        ;;; Alias for `with-ext`.
        path-with-ext :: String -> String -> String
        path-with-ext = with-ext

        ; Drops common leading segments from two normalized segment lists.
        drop-common-prefix = (xs, ys) -> match (xs, ys) do
            | ([a, ..ra], [b, ..rb]) if a == b -> drop-common-prefix (ra, rb)
            | _ -> (xs, ys)
        end

        ;;; Computes a lexical relative POSIX path from `base` to `target`.
        ;;; When one path is absolute and the other is relative, returns `normalize target`.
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
                ups = map (_ -> "..") rem-base
                all-segs = ups ++ rem-target
                if is-empty all-segs do "." else str-join "/" all-segs end
            end
        end

        ;;; Alias for `relative`.
        path-relative :: String -> String -> String
        path-relative = relative
    end
end

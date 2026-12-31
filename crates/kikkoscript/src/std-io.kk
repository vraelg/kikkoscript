;;;; Standard I/O, TTY inspection, echo-off password prompts, and clean
;;;; `defer`-unwinding exit effects (`std.io`).
;;;;
;;;; Import with `use std.io.{..}` or
;;;; `use std.io.{ print, println, eprint, eprintln, flush, read-line, read-stdin, read-stdin-bytes, read-password, read-password-secret, is-tty, exit, with-io-buffer }`.
;;;; Lazily loaded when a script references `std.io` or its stream/exit effects.

effect Write
effect Write-Err
effect Flush
effect Read-Line
effect Read-Stdin
effect Read-Stdin-Bytes
effect Read-Password
effect Read-Password-Secret
effect Is-Tty
effect Exit

std = module do
    @pub { io }
    io = module do
        @pub {
            print, println, eprint, eprintln, flush,
            read-line, read-stdin, read-stdin-bytes, read-password, read-password-secret,
            is-tty, exit, with-io-buffer,
        }

        ;;; Writes a value to standard output without a trailing newline.
        print :: To-String[a] => a -> () can Write
        print = val -> Write (to-string val)

        ;;; Writes a value to standard output followed by a newline.
        println :: To-String[a] => a -> () can Write
        println = val -> Write (to-string val ~ "\n")

        ;;; Writes a value to standard error without a trailing newline.
        eprint :: To-String[a] => a -> () can Write-Err
        eprint = val -> Write-Err (to-string val)

        ;;; Writes a value to standard error followed by a newline.
        eprintln :: To-String[a] => a -> () can Write-Err
        eprintln = val -> Write-Err (to-string val ~ "\n")

        ;;; Flushes standard output and standard error buffers.
        flush :: () -> () can Flush
        flush = () -> Flush ()

        ;;; Reads the next UTF-8 line from standard input (`None` on EOF).
        read-line :: () -> Option[String] can Read-Line
        read-line = () -> Read-Line ()

        ;;; Reads all remaining UTF-8 text from standard input up to the host byte cap.
        read-stdin :: () -> Result[String, String] can Read-Stdin
        read-stdin = () -> Read-Stdin ()

        ;;; Reads all remaining raw bytes from standard input up to the host byte cap.
        read-stdin-bytes :: () -> Result[Bytes, String] can Read-Stdin-Bytes
        read-stdin-bytes = () -> Read-Stdin-Bytes ()

        ;;; Reads a password or passphrase from an interactive terminal with echo
        ;;; disabled, writing `prompt` to standard error (`Ok None` on EOF,
        ;;; `Err msg` if stdin is not a TTY or exceeds the host byte cap).
        read-password :: String -> Result[Option[String], String] can Read-Password
        read-password = prompt -> Read-Password prompt

        ;;; Reads a password or passphrase from an interactive terminal with echo
        ;;; disabled directly into a zeroize-on-drop `Secret-Bytes` buffer,
        ;;; writing `prompt` to standard error (`Ok None` on EOF, `Err msg` if
        ;;; stdin is not a TTY or exceeds the host byte cap).
        read-password-secret :: String -> Result[Option[Secret-Bytes], String] can Read-Password-Secret
        read-password-secret = prompt -> Read-Password-Secret prompt

        ;;; Returns `true` if `:stdin`, `:stdout`, or `:stderr` is attached to an interactive TTY.
        is-tty :: Keyword -> Bool can Is-Tty
        is-tty = stream -> Is-Tty stream

        ;;; Cleanly terminates the program with exit status `code` (`0..=255`),
        ;;; unwinding every active `defer` block in exact LIFO order first.
        exit = (code :: Int) -> Exit code

        ;;; Pure zero-`mut` test handler capturing `Write` / `Write-Err` / `Flush`,
        ;;; answering `Is-Tty` with `false`, and replaying `stdin-lines` for
        ;;; `Read-Line` / `Read-Stdin` / `Read-Stdin-Bytes` / `Read-Password` /
        ;;; `Read-Password-Secret` (returning `(result, stdout-text, stderr-text)`).
        with-io-buffer = stdin-lines thunk -> do
            runner = do
                on-effect k do
                    | Write s -> state -> do
                        (lines, out, err) = state
                        (k.resume ()) (lines, out ~ to-string s, err)
                    end
                    | Write-Err s -> state -> do
                        (lines, out, err) = state
                        (k.resume ()) (lines, out, err ~ to-string s)
                    end
                    | Flush () -> state -> (k.resume ()) state
                    | Read-Line () -> state -> do
                        (lines, out, err) = state
                        match lines do
                            | [] -> (k.resume None) ([], out, err)
                            | [head, ..tail] -> (k.resume (Some head)) (tail, out, err)
                        end
                    end
                    | Read-Stdin () -> state -> do
                        (lines, out, err) = state
                        (k.resume (Ok (str-join "\n" lines))) ([], out, err)
                    end
                    | Read-Stdin-Bytes () -> state -> do
                        (lines, out, err) = state
                        (k.resume (Ok (bytes-from-str (str-join "\n" lines)))) ([], out, err)
                    end
                    | Read-Password prompt -> state -> do
                        (lines, out, err) = state
                        err2 = err ~ prompt
                        match lines do
                            | [] -> (k.resume (Ok None)) ([], out, err2)
                            | [head, ..tail] -> (k.resume (Ok (Some head))) (tail, out, err2)
                        end
                    end
                    | Read-Password-Secret prompt -> state -> do
                        (lines, out, err) = state
                        err2 = err ~ prompt
                        match lines do
                            | [] -> (k.resume (Ok None)) ([], out, err2)
                            | [head, ..tail] -> (k.resume (Ok (Some (secret-from-str head)))) (tail, out, err2)
                        end
                    end
                    | Is-Tty _ -> state -> (k.resume false) state
                end
                res = thunk ()
                state -> do
                    (_, out, err) = state
                    (res, out, err)
                end
            end
            runner (stdin-lines, "", "")
        end
    end
end

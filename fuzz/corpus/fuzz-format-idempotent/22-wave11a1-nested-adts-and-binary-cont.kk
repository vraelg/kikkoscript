m = module do
    @pub { run, format-report, mk-continue, mk-abort }

    opaque type Coop-Sig =
        | Sig-Continue
        | Sig-Abort
        | Sig-Foreign

    type Slot[a] =
        | Slot-Empty
        | Slot-Full a

    mk-continue = -> Sig-Continue
    mk-abort = -> Sig-Abort

    run = sig -> do
        type Local-Step[t] =
            | Step-Done t
            | Step-Retry
            | Step-Fail String

        step = match sig do
            | Sig-Continue -> Step-Done 42
            | Sig-Abort
            | Sig-Foreign -> Step-Retry
        end

        match step do
            | Step-Done n -> Slot-Full n
            | Step-Retry -> Slot-Empty
            | Step-Fail _ -> Slot-Empty
        end
    end

    format-report = opt -> match opt do
        | Slot-Empty -> "empty"
        | Slot-Full n ->
            "slot value = " ~ to-string n ~ "\n"
            ~ "status = ok"
    end
end

(m.format-report (m.run (m.mk-continue ())), m.format-report (m.run (m.mk-abort ())))

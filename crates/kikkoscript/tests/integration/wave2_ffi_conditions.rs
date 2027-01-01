use std::{
    future::Future,
    path::Path,
    pin::Pin,
    sync::{Arc, Mutex},
    task::{Context, Poll},
};

use kikkoscript::{
    Data, Effect, Host, HostError, HostModule, Inject, Module, ResumeSignal, Source,
    MAX_CONSECUTIVE_HOST_RAISES,
};

use crate::test_helpers::drive_async;

struct YieldSteps {
    remaining: usize,
}

impl Future for YieldSteps {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        if self.remaining == 0 {
            Poll::Ready(())
        } else {
            self.remaining -= 1;
            cx.waker().wake_by_ref();
            Poll::Pending
        }
    }
}

// =============================================================================
// 1. EffectEvent.response snapshotting via freeze_replay_data
// =============================================================================

#[test]
fn wave2_effect_trace_freezes_response_upvalues_across_value_restart_and_raise() {
    #[derive(Effect)]
    #[effect(name = "Echo-Val")]
    struct EchoVal(Data);

    #[derive(Effect)]
    #[effect(name = "Bounce-Restart")]
    struct BounceRestart(Data);

    #[derive(Effect)]
    #[effect(name = "Bounce-Raise")]
    struct BounceRaise(Data);

    let script = r#"
effect Echo-Val
effect Bounce-Restart
effect Bounce-Raise

;; (a) ResumeSignal::Value returning a closure that captures a `mut` upvalue:
;;     after receiving `snap`, mutate `x := 999`; `snap` must still snapshot `10`
;;     in `EffectEvent.response` when replayed offline.
mut x = 10
getter = -> x
echoed = Echo-Val getter
v1 = echoed ()
x := 999
v2 = echoed ()

;; (b) ResumeSignal::InvokeRestart carrying a `mut`-capturing closure payload:
mut y = 20
get-y = -> y
v3 = restart do
    Bounce-Restart get-y
end with do
    | :use-fn _ -> do
        a = get-y ()
        y := 888
        b = get-y ()
        (a, b)
    end
end

;; (c) ResumeSignal::RaiseCondition carrying a `mut`-capturing closure payload:
mut z = 30
get-z = -> z
v4 = do
    on-raise do
        | (:snap/cond, _) -> do
            a = get-z ()
            z := 777
            b = get-z ()
            (a, b)
        end
    end
    Bounce-Raise get-z
end

(v1, v2, v3, v4)
"#;

    let mut host = Host::sandbox(200_000)
        .on_effect_signal::<EchoVal, _>(|EchoVal(d), _| Ok(ResumeSignal::Value(d)))
        .on_effect_signal::<BounceRestart, _>(|BounceRestart(d), _| {
            Ok(ResumeSignal::InvokeRestart("use-fn".into(), d))
        })
        .on_effect_signal::<BounceRaise, _>(|BounceRaise(d), _| {
            Ok(ResumeSignal::RaiseCondition(Data::tuple(vec![
                Data::keyword("snap/cond"),
                d,
            ])))
        });

    let (live_val, trace) = host
        .eval_str_recorded(script)
        .expect("recorded execution must succeed");

    // In the live run, the echoed closure shared the live mutable cell, so
    // reading before mutation saw 10/20/30 and after mutation saw 999/888/777.
    assert_eq!(
        live_val,
        Data::tuple(vec![
            Data::Integer(10),
            Data::Integer(999),
            Data::tuple(vec![Data::Integer(20), Data::Integer(888)]),
            Data::tuple(vec![Data::Integer(30), Data::Integer(777)]),
        ])
    );

    // Crucial invariant: the frozen `EffectEvent.response` snapshots captured
    // at yield time MUST still hold 10, 20, and 30 rather than being corrupted
    // to 999, 888, and 777 by the script's later `mut` assignments.
    assert_eq!(trace.events.len(), 3);
    let mut inspect_host = Host::sandbox(50_000);
    let snap_v = match &trace.events[0].response {
        ResumeSignal::Value(cb) => inspect_host.call_fn(cb, Data::Unit).unwrap(),
        other => panic!("expected Value response, got {:?}", other),
    };
    assert_eq!(
        snap_v,
        Data::Integer(10),
        "EffectEvent.response Value must preserve pre-mutation snapshot 10"
    );

    let snap_r = match &trace.events[1].response {
        ResumeSignal::InvokeRestart(name, cb) => {
            assert_eq!(name, "use-fn");
            inspect_host.call_fn(cb, Data::Unit).unwrap()
        }
        other => panic!("expected InvokeRestart response, got {:?}", other),
    };
    assert_eq!(
        snap_r,
        Data::Integer(20),
        "EffectEvent.response InvokeRestart must preserve pre-mutation snapshot 20"
    );

    let snap_c = match &trace.events[2].response {
        ResumeSignal::RaiseCondition(Data::Tuple(elems)) => {
            assert_eq!(elems.len(), 2);
            inspect_host.call_fn(&elems[1], Data::Unit).unwrap()
        }
        other => panic!("expected RaiseCondition response, got {:?}", other),
    };
    assert_eq!(
        snap_c,
        Data::Integer(30),
        "EffectEvent.response RaiseCondition must preserve pre-mutation snapshot 30"
    );

    // Replaying an immutable `&EffectTrace` repeatedly must never mutate the
    // stored trace even if the replayed script calls a setter closure inside a
    // recorded response.
    let mut_replay_script = r#"
effect Echo-Val
mut c = 1
inc = -> do
    c := c + 1
    c
end
echoed = Echo-Val inc
(echoed (), echoed ())
"#;
    let mut host2 = Host::sandbox(100_000)
        .on_effect_signal::<EchoVal, _>(|EchoVal(d), _| Ok(ResumeSignal::Value(d)));
    let (live2, trace2) = host2
        .eval_str_recorded(mut_replay_script)
        .expect("mutable setter record must succeed");
    assert_eq!(live2, Data::tuple(vec![Data::Integer(2), Data::Integer(3)]));

    let replay_host = Host::sandbox(100_000);
    let r1 = replay_host
        .replay_str(mut_replay_script, &trace2)
        .expect("first replay must succeed");
    let r2 = replay_host
        .replay_str(mut_replay_script, &trace2)
        .expect("second replay must produce identical result without trace mutation");
    assert_eq!(r1, live2);
    assert_eq!(r2, live2);
}

// =============================================================================
// 2. Host::on_effect_signal static E::ty() validation & Condition row semantics
// =============================================================================

#[test]
fn wave2_on_effect_signal_validates_arg_ty_statically_and_handles_overwrites() {
    #[derive(Effect)]
    #[effect(name = "Emit-Metric")]
    struct EmitMetric(String);

    #[derive(Inject)]
    struct MetricReq {
        metric_name: String,
        sample_rate: i64,
    }

    #[derive(Effect)]
    #[effect(name = "Emit-Struct")]
    struct EmitStruct(MetricReq);

    let host = Host::sandbox(100_000)
        .on_effect_signal::<EmitMetric, _>(|EmitMetric(name), _| {
            Ok(ResumeSignal::Value(Data::string(name)))
        })
        .on_effect_signal::<EmitStruct, _>(|EmitStruct(req), _| {
            Ok(ResumeSignal::Value(Data::Integer(req.sample_rate)))
        });

    // Wrong primitive argument type must be rejected statically at compile time.
    let err = host
        .check_str("effect Emit-Metric\nEmit-Metric 123")
        .expect_err("mistyped Int argument to Emit-Metric(String) must fail statically");
    assert!(
        err.to_string().contains("Int") || err.to_string().contains("String"),
        "expected static type mismatch, got: {}",
        err
    );

    // Wrong record field type must also be rejected statically at compile time.
    assert!(
        host.check_str(
            "effect Emit-Struct\nEmit-Struct { metric-name = \"cpu\", sample-rate = \"bad\" }"
        )
        .is_err(),
        "mistyped record field on on_effect_signal must fail statically"
    );

    // Valid argument type with different return expectations must pass because
    // `on_effect_signal` leaves the return type polymorphic.
    assert!(
        host.check_str("effect Emit-Metric\n(Emit-Metric \"ok\") + 1")
            .is_ok(),
        "valid String arg with Int return usage must pass static check"
    );
    assert!(
        host.check_str("effect Emit-Metric\n(Emit-Metric \"ok\") ~ \"_done\"")
            .is_ok(),
        "valid String arg with String return usage must pass static check"
    );

    // Overwriting an earlier `on_effect::<EmitMetric, i64, _>` with
    // `on_effect_signal::<EmitMetric, _>` must replace the stale `i64` return
    // type signature so returning a String typechecks cleanly.
    let mut overwritten = Host::sandbox(100_000)
        .on_effect::<EmitMetric, i64, _>(|_| Ok(0))
        .on_effect_signal::<EmitMetric, _>(|EmitMetric(name), _| {
            Ok(ResumeSignal::Value(Data::string(format!("sig:{}", name))))
        });
    let out: String = overwritten
        .eval_str_as("effect Emit-Metric\n(Emit-Metric \"cpu\") ~ \"/ok\"")
        .expect("overwritten on_effect_signal must clear stale return signature");
    assert_eq!(out, "sig:cpu/ok");

    // Static `Condition` effect-row audit:
    // - A caller declaring `can Emit-Metric` (without `Condition`) passes
    //   `with_strict_effects(true)` and can still catch host `RaiseCondition`.
    let mut strict_host = Host::sandbox(100_000)
        .with_strict_effects(true)
        .on_effect_signal::<EmitMetric, _>(|EmitMetric(name), _| {
            Ok(ResumeSignal::raise_condition("metrics/offline", name))
        });
    let strict_script = r#"
effect Emit-Metric

send :: String -> String can Emit-Metric
send = tag -> Emit-Metric tag

do
    on-raise do
        | (:metrics/offline, tag) -> if is-string tag do "queued:" ~ tag else "queued:?" end
    end
    send "lat"
end
"#;
    let strict_out: String = strict_host
        .eval_str_as(strict_script)
        .expect("strict_effects host must allow dynamic RaiseCondition on registered effect");
    assert_eq!(strict_out, "queued:lat");
}

// =============================================================================
// 3. Guard rearm_declined_prompts() ping-pong under unbudgeted Host::new()
// =============================================================================

#[test]
fn wave2_rearm_declined_prompts_ping_pong_guarded_under_unbudgeted_host() {
    #[derive(Effect)]
    #[effect(name = "Ping")]
    struct Ping(());

    // (a) Unbudgeted Host::new() with host-only RaiseCondition loop must halt cleanly.
    let mut host_loop = Host::new()
        .on_effect_signal::<Ping, _>(|_, _| Ok(ResumeSignal::raise_condition("loop/a", ())))
        .on_condition(|_| Some(Ok(ResumeSignal::raise_condition("loop/b", ()))));
    let err_a = host_loop
        .eval_str("effect Ping\nPing ()")
        .expect_err("unbudgeted host RaiseCondition ping-pong must halt");
    assert!(
        err_a.to_string().contains("consecutive host RaiseCondition"),
        "expected consecutive RaiseCondition guard error, got: {}",
        err_a
    );

    // (b) Unbudgeted Host::new() with declining in-script `on-raise` + host `on_condition`
    //     returning `RaiseCondition` (rearm_declined_prompts ping-pong) must halt cleanly.
    let mut decline_loop = Host::new()
        .on_effect_signal::<Ping, _>(|_, _| Ok(ResumeSignal::raise_condition("loop/raw", ())))
        .on_condition(|eff| match eff.condition_tag() {
            Some("loop/raw") => Some(Ok(ResumeSignal::raise_condition("loop/re", ()))),
            Some("loop/re") => Some(Ok(ResumeSignal::raise_condition("loop/raw", ()))),
            _ => None,
        });
    let decline_script = r#"
effect Ping
do
    on-raise do
        | (:never/matches, _) -> "nope"
    end
    Ping ()
end
"#;
    let err_b = decline_loop
        .eval_str(decline_script)
        .expect_err("unbudgeted declining on-raise + RaiseCondition ping-pong must halt");
    assert!(
        err_b.to_string().contains("consecutive host RaiseCondition"),
        "expected consecutive RaiseCondition guard error, got: {}",
        err_b
    );

    // (c) Legitimate finite multi-hop condition translation MUST succeed:
    //     Ping -> :raw -> inner on-raise declines -> Host::on_condition translates
    //     :raw -> :translated -> rearmed inner on-raise catches :translated and resumes.
    let mut translate_host = Host::new()
        .on_effect_signal::<Ping, _>(|_, _| {
            Ok(ResumeSignal::raise_condition("net/raw", String::from("payload")))
        })
        .on_condition(|eff| match eff.condition_tag_and_payload()? {
            ("net/raw", Data::String(s)) => Some(Ok(ResumeSignal::raise_condition(
                "net/translated",
                format!("x:{}", s.as_str()),
            ))),
            _ => None,
        });
    let translated: String = translate_host
        .eval_str_as(
            r#"
effect Ping
do
    on-raise do
        | (:net/translated, msg) -> if is-string msg do "handled:" ~ msg else "handled:?" end
    end
    Ping ()
end
"#,
        )
        .expect("finite multi-hop condition translation must succeed");
    assert_eq!(translated, "handled:x:payload");

    // (d) Progress reset verification: more than MAX_CONSECUTIVE_HOST_RAISES
    //     consecutive iterations handled by aborting `on-raise` handlers must
    //     succeed cleanly without tripping the ping-pong guard.
    let total_iters = (MAX_CONSECUTIVE_HOST_RAISES + 40) as i64;
    let mut progress_host = Host::new()
        .on_effect_signal::<Ping, _>(|_, _| Ok(ResumeSignal::raise_condition("iter/abort", 1_i64)));
    let progress_script = format!(
        r#"
effect Ping
loop = n -> acc -> if n <= 0 do
    acc
else
    step = do
        on-raise do
            | (:iter/abort, k) -> if is-int k do k else 0 end
        end
        Ping ()
    end
    loop (n - 1) (acc + step)
end
loop {} 0
"#,
        total_iters
    );
    let sum: i64 = progress_host
        .eval_str_as(&progress_script)
        .expect("aborting on-raise handlers making progress must reset counter");
    assert_eq!(sum, total_iters);
}

// =============================================================================
// 4a. PromptKind::OverApply + RaiseCondition (resume, abort, and restart paths)
// =============================================================================

#[test]
fn wave2_overapply_with_raise_condition_resume_abort_and_restart() {
    #[derive(Effect)]
    #[effect(name = "Get-Op")]
    struct GetOp(String);

    #[derive(Effect)]
    #[effect(name = "Get-Chain")]
    struct GetChain(String);

    #[derive(Effect)]
    #[effect(name = "Get-Second")]
    struct GetSecond(i64);

    #[derive(Effect)]
    #[effect(name = "Log-Step")]
    struct LogStep(String);

    #[derive(Effect)]
    #[effect(name = "Reg-Bin-Op")]
    struct RegBinOp((String, Data));

    #[derive(Effect)]
    #[effect(name = "Reg-Chain")]
    struct RegChain((String, Data));

    #[derive(Effect)]
    #[effect(name = "Reg-Unary")]
    struct RegUnary((String, Data));

    // 1. OverApply + RaiseCondition -> Resume via host `on_condition` (including
    //    declined in-script `on-raise`, non-tail `CallN`, tail `TailCallN`, and
    //    chained `OverApply` returning a second effect).
    let fallbacks = Arc::new(Mutex::new(std::collections::BTreeMap::<String, Data>::new()));
    let fb_bin = Arc::clone(&fallbacks);
    let fb_chain = Arc::clone(&fallbacks);
    let fb_un = Arc::clone(&fallbacks);
    let fb_cond = Arc::clone(&fallbacks);
    let mut host = Host::sandbox(200_000)
        .on_effect_signal::<RegBinOp, _>(move |RegBinOp((name, val)), _| {
            fb_bin.lock().unwrap().insert(name, val);
            Ok(ResumeSignal::Value(Data::Unit))
        })
        .on_effect_signal::<RegChain, _>(move |RegChain((name, val)), _| {
            fb_chain.lock().unwrap().insert(name, val);
            Ok(ResumeSignal::Value(Data::Unit))
        })
        .on_effect_signal::<RegUnary, _>(move |RegUnary((name, val)), _| {
            fb_un.lock().unwrap().insert(name, val);
            Ok(ResumeSignal::Value(Data::Unit))
        })
        .on_effect_signal::<GetOp, _>(|GetOp(name), _| {
            Ok(ResumeSignal::raise_condition("op/missing", name))
        })
        .on_effect_signal::<GetChain, _>(|GetChain(name), _| {
            Ok(ResumeSignal::raise_condition("op/chain", name))
        })
        .on_effect_signal::<GetSecond, _>(|GetSecond(n), _| {
            Ok(ResumeSignal::raise_condition("op/second", n))
        })
        .on_condition(move |eff| {
            let map = fb_cond.lock().unwrap();
            match eff.condition_tag_and_payload()? {
                ("op/missing", Data::String(s)) => {
                    map.get(s.as_str()).cloned().map(|v| Ok(ResumeSignal::Value(v)))
                }
                ("op/chain", Data::String(s)) => {
                    map.get(s.as_str()).cloned().map(|v| Ok(ResumeSignal::Value(v)))
                }
                ("op/second", Data::Integer(first_arg)) => {
                    let key = format!("second:{}", first_arg);
                    map.get(&key).cloned().map(|v| Ok(ResumeSignal::Value(v)))
                }
                _ => None,
            }
        });

    let resume_script = r#"
effect Reg-Bin-Op
effect Reg-Chain
effect Reg-Unary
effect Get-Op
effect Get-Chain
effect Get-Second

Reg-Bin-Op ("add", a -> b -> a + b)
Reg-Bin-Op ("mul", a -> b -> a * b)
Reg-Chain ("chain", Get-Second)
Reg-Unary ("second:10", second-arg -> 10 * 10 + second-arg)

;; (a) Non-tail over-apply with declining inner `on-raise`, resumed by host with a 2-arg closure:
non-tail = do
    on-raise do
        | (:unrelated, _) -> 0
    end
    Get-Op "add" 17 25
end

;; (b) Tail-position over-apply (`TailCallN`) resumed by host:
tail-helper = name -> x -> y -> Get-Op name x y
tail-res = tail-helper "mul" 6 7

;; (c) Chained OverApply: resuming `Get-Chain "chain" 10 5` with `Get-Second`
;;     immediately invokes `Get-Second 10` with a remaining OverApply(1) prompt
;;     carrying `5`, which ALSO triggers `RaiseCondition` and resumes with a closure.
chained = Get-Chain "chain" 10 5

(non-tail, tail-res, chained)
"#;
    let res = host
        .eval_str(resume_script)
        .expect("OverApply + RaiseCondition resume paths must succeed");
    assert_eq!(
        res,
        Data::tuple(vec![
            Data::Integer(42),
            Data::Integer(42),
            Data::Integer(105),
        ])
    );

    // 1b. OverApply + RaiseCondition resumed directly by Rust `Host::on_condition`
    //     returning a compiled KikkoScript closure via `ResumeSignal::Value`.
    let adder_closure = Host::sandbox(50_000)
        .eval_str("a -> b -> a * 100 + b")
        .expect("compile closure");
    let mut host_resume = Host::sandbox(200_000)
        .on_effect_signal::<GetOp, _>(|GetOp(name), _| {
            Ok(ResumeSignal::raise_condition("op/missing", name))
        })
        .on_condition(move |eff| {
            if eff.condition_tag() == Some("op/missing") {
                Some(Ok(ResumeSignal::Value(adder_closure.clone())))
            } else {
                None
            }
        });
    let host_resumed: i64 = host_resume
        .eval_str_as("effect Get-Op\nGet-Op \"host\" 3 14")
        .expect("OverApply resumed from Host::on_condition must apply remaining args");
    assert_eq!(host_resumed, 314);

    // 2. OverApply + RaiseCondition -> Abort (with active `defer` inside the over-applied frame).
    let log = Arc::new(Mutex::new(Vec::<String>::new()));
    let log_c = Arc::clone(&log);
    let mut abort_host = Host::sandbox(200_000)
        .on_effect_signal::<GetOp, _>(|GetOp(name), _| {
            Ok(ResumeSignal::raise_condition("op/abort", name))
        })
        .on_effect::<LogStep, (), _>(move |LogStep(s)| {
            log_c.lock().unwrap().push(s);
            Ok(())
        });
    let abort_val: i64 = abort_host
        .eval_str_as(
            r#"
effect Get-Op
effect Log-Step

work = -> do
    defer (Log-Step "overapply-aborted-defer")
    Get-Op "boom" 11 22
end

do
    on-raise err do
        | (:op/abort, _) -> 999
    end
    work ()
end
"#,
        )
        .expect("OverApply + RaiseCondition abort must run defers and drop trailing args");
    assert_eq!(abort_val, 999);
    assert_eq!(*log.lock().unwrap(), vec!["overapply-aborted-defer"]);

    // 3. OverApply + RaiseCondition -> Restart (both in-script `err.restart` and host `InvokeRestart`).
    let restart_log = Arc::new(Mutex::new(Vec::<String>::new()));
    let restart_log_c = Arc::clone(&restart_log);
    let mut restart_host = Host::sandbox(200_000)
        .on_effect_signal::<GetOp, _>(|GetOp(name), _| {
            Ok(ResumeSignal::raise_condition("op/restart", name))
        })
        .on_effect::<LogStep, (), _>(move |LogStep(s)| {
            restart_log_c.lock().unwrap().push(s);
            Ok(())
        })
        .on_condition(|eff| match eff.condition_tag_and_payload()? {
            ("op/restart", Data::String(s))
                if s.as_str() == "via-host" && eff.has_restart("use-fallback") =>
            {
                Some(Ok(ResumeSignal::invoke_restart("use-fallback", 808_i64)))
            }
            _ => None,
        });
    let restart_out = restart_host
        .eval_str(
            r#"
effect Get-Op
effect Log-Step

;; In-script restart from OverApply + RaiseCondition:
in-script = do
    on-raise err do
        | (:op/restart, "via-script") -> err.restart :use-fallback 707
    end
    restart do
        defer (Log-Step "script-restart-defer")
        Get-Op "via-script" 1 2
    end with do
        | :use-fallback v -> if is-int v do v else 0 end
    end
end

;; Host `on_condition` InvokeRestart from OverApply + RaiseCondition:
from-host = restart do
    defer (Log-Step "host-restart-defer")
    Get-Op "via-host" 3 4
end with do
    | :use-fallback v -> if is-int v do v else 0 end
end

(in-script, from-host)
"#,
        )
        .expect("OverApply + RaiseCondition restart paths must succeed");
    assert_eq!(
        restart_out,
        Data::tuple(vec![Data::Integer(707), Data::Integer(808)])
    );
    assert_eq!(
        *restart_log.lock().unwrap(),
        vec!["script-restart-defer", "host-restart-defer"]
    );
}

// =============================================================================
// 4b. RaiseCondition inside defer cleanups (FinishReturn, exit_with_defers, abort_with_defers)
// =============================================================================

#[test]
fn wave2_raise_condition_inside_defer_finish_return_exit_and_abort() {
    #[derive(Effect)]
    #[effect(name = "Cleanup-Io")]
    struct CleanupIo(String);

    // 1. FinishReturn + RaiseCondition inside defer (resume, abort, restart, and unhandled
    //    preserving remaining sibling defers in LIFO order).
    let log1 = Arc::new(Mutex::new(Vec::<String>::new()));
    let log1_c = Arc::clone(&log1);
    let mut host1 = Host::sandbox(200_000)
        .on_effect_signal::<CleanupIo, _>(move |CleanupIo(tag), _| {
            log1_c.lock().unwrap().push(tag.clone());
            if tag.starts_with("fail:") {
                Ok(ResumeSignal::raise_condition("cleanup/io", tag))
            } else {
                Ok(ResumeSignal::Value(Data::string("ok")))
            }
        })
        .on_condition(|eff| match eff.condition_tag_and_payload()? {
            ("cleanup/io", Data::String(s)) if s.as_str() == "fail:inner-resume" => {
                Some(Ok(ResumeSignal::Value(Data::string("recovered"))))
            }
            _ => None,
        });

    let finish_return_res = host1
        .eval_str(
            r#"
effect Cleanup-Io

;; (a) Resume inside FinishReturn defer via host `on_condition`:
with-resume = -> do
    defer (Cleanup-Io "outer-resume")
    defer (Cleanup-Io "fail:inner-resume")
    100
end
r1 = with-resume ()

;; (b) Abort inside FinishReturn defer still drains remaining sibling defer LIFO:
with-abort = -> do
    defer (Cleanup-Io "outer-abort-still-runs")
    defer (Cleanup-Io "fail:inner-abort")
    200
end
r2 = do
    on-raise do
        | (:cleanup/io, _) -> 222
    end
    with-abort ()
end

;; (c) Restart inside FinishReturn defer still drains remaining sibling defer LIFO:
with-restart = -> do
    defer (Cleanup-Io "outer-restart-still-runs")
    defer (Cleanup-Io "fail:inner-restart")
    300
end
r3 = do
    on-raise err do
        | (:cleanup/io, _) -> err.restart :recover 333
    end
    restart do
        with-restart ()
    end with do
        | :recover v -> if is-int v do v else 0 end
    end
end

(r1, r2, r3)
"#,
        )
        .expect("FinishReturn defer + RaiseCondition resume/abort/restart must succeed");
    assert_eq!(
        finish_return_res,
        Data::tuple(vec![
            Data::Integer(100),
            Data::Integer(222),
            Data::Integer(333),
        ])
    );
    assert_eq!(
        *log1.lock().unwrap(),
        vec![
            "fail:inner-resume",
            "outer-resume",
            "fail:inner-abort",
            "outer-abort-still-runs",
            "fail:inner-restart",
            "outer-restart-still-runs",
        ]
    );

    // 2. exit_with_defers (`std.io.exit`) + RaiseCondition inside defer:
    //    (a) Recovered RaiseCondition completes all defers and returns HostError::Exit(7).
    let exit_log_ok = Arc::new(Mutex::new(Vec::<String>::new()));
    let exit_log_ok_c = Arc::clone(&exit_log_ok);
    let mut exit_host_ok = Host::sandbox(200_000)
        .with_exit()
        .on_effect_signal::<CleanupIo, _>(move |CleanupIo(tag), _| {
            exit_log_ok_c.lock().unwrap().push(tag.clone());
            if tag == "fail:first" {
                Ok(ResumeSignal::raise_condition("cleanup/exit", tag))
            } else {
                Ok(ResumeSignal::Value(Data::Unit))
            }
        })
        .on_condition(|eff| {
            if eff.condition_tag() == Some("cleanup/exit") {
                Some(Ok(ResumeSignal::Value(Data::Unit)))
            } else {
                None
            }
        });
    let exit_res = exit_host_ok.eval_str(
        r#"
use std.io.{ exit }
effect Cleanup-Io
defer (Cleanup-Io "second")
defer (Cleanup-Io "fail:first")
exit 7
"#,
    );
    assert!(
        matches!(exit_res, Err(HostError::Exit(7))),
        "recovered RaiseCondition inside exit_with_defers must return Exit(7), got: {:?}",
        exit_res
    );
    assert_eq!(*exit_log_ok.lock().unwrap(), vec!["fail:first", "second"]);

    //    (b) Unhandled RaiseCondition inside exit_with_defers must STILL run
    //        remaining sibling defers LIFO and surface HostError::Runtime.
    let exit_log_err = Arc::new(Mutex::new(Vec::<String>::new()));
    let exit_log_err_c = Arc::clone(&exit_log_err);
    let mut exit_host_err = Host::sandbox(200_000)
        .with_exit()
        .on_effect_signal::<CleanupIo, _>(move |CleanupIo(tag), _| {
            exit_log_err_c.lock().unwrap().push(tag.clone());
            if tag == "fail:first" {
                Ok(ResumeSignal::raise_condition("cleanup/fatal-exit", tag))
            } else {
                Ok(ResumeSignal::Value(Data::Unit))
            }
        });
    let exit_err = exit_host_err
        .eval_str(
            r#"
use std.io.{ exit }
effect Cleanup-Io
defer (Cleanup-Io "second-still-runs")
defer (Cleanup-Io "fail:first")
exit 7
"#,
        )
        .expect_err("unhandled RaiseCondition during exit_with_defers must fail");
    assert!(
        matches!(exit_err, HostError::Runtime(_))
            && exit_err.to_string().contains("cleanup/fatal-exit"),
        "expected Runtime condition trace, got: {:?}",
        exit_err
    );
    assert_eq!(
        *exit_log_err.lock().unwrap(),
        vec!["fail:first", "second-still-runs"]
    );

    // 3. abort_with_defers (unwinding after unhandled `raise :orig/boom ()`) +
    //    RaiseCondition inside defer:
    //    (a) Recovered RaiseCondition preserves original error after all defers run.
    let abort_log_ok = Arc::new(Mutex::new(Vec::<String>::new()));
    let abort_log_ok_c = Arc::clone(&abort_log_ok);
    let mut abort_host_ok = Host::sandbox(200_000)
        .on_effect_signal::<CleanupIo, _>(move |CleanupIo(tag), _| {
            abort_log_ok_c.lock().unwrap().push(tag.clone());
            if tag == "fail:first" {
                Ok(ResumeSignal::raise_condition("cleanup/abort-warn", tag))
            } else {
                Ok(ResumeSignal::Value(Data::Unit))
            }
        })
        .on_condition(|eff| {
            if eff.condition_tag() == Some("cleanup/abort-warn") {
                Some(Ok(ResumeSignal::Value(Data::Unit)))
            } else {
                None
            }
        });
    let abort_err_ok = abort_host_ok
        .eval_str(
            r#"
effect Cleanup-Io
defer (Cleanup-Io "second")
defer (Cleanup-Io "fail:first")
raise :orig/boom "root-cause"
"#,
        )
        .expect_err("original unhandled condition must still propagate");
    assert!(
        abort_err_ok.to_string().contains("orig/boom"),
        "expected original orig/boom error preserved, got: {}",
        abort_err_ok
    );
    assert_eq!(*abort_log_ok.lock().unwrap(), vec!["fail:first", "second"]);

    //    (b) Unhandled RaiseCondition inside abort_with_defers must STILL execute
    //        remaining outer defers LIFO before surfacing the cleanup error.
    let abort_log_err = Arc::new(Mutex::new(Vec::<String>::new()));
    let abort_log_err_c = Arc::clone(&abort_log_err);
    let mut abort_host_err = Host::sandbox(200_000)
        .on_effect_signal::<CleanupIo, _>(move |CleanupIo(tag), _| {
            abort_log_err_c.lock().unwrap().push(tag.clone());
            if tag == "fail:first" {
                Ok(ResumeSignal::raise_condition("cleanup/abort-fatal", tag))
            } else {
                Ok(ResumeSignal::Value(Data::Unit))
            }
        });
    let abort_err_fatal = abort_host_err
        .eval_str(
            r#"
effect Cleanup-Io
defer (Cleanup-Io "second-outer")
defer (Cleanup-Io "fail:first")
raise :orig/boom "root-cause"
"#,
        )
        .expect_err("unhandled RaiseCondition inside abort_with_defers must fail");
    assert!(
        abort_err_fatal.to_string().contains("cleanup/abort-fatal"),
        "expected cleanup/abort-fatal trace, got: {}",
        abort_err_fatal
    );
    assert_eq!(
        *abort_log_err.lock().unwrap(),
        vec!["fail:first", "second-outer"]
    );
}

// =============================================================================
// 4c. Host::eval_str_async + RaiseCondition
// =============================================================================

#[test]
fn wave2_eval_str_async_with_raise_condition() {
    let mut host = Host::sandbox(200_000).on_condition(|eff| {
        eff.condition_payload_as::<String>("async/sync-catch")
            .map(|key| Ok(ResumeSignal::Value(Data::string(format!("sync-caught:{}", key)))))
    });

    let script = r#"
effect Async-Op

;; 1. Async handler yields Poll::Pending then returns RaiseCondition -> caught by in-script `on-raise`.
r1 = do
    on-raise do
        | (:async/timeout, key) -> if is-string key do "cached:" ~ key else "cached:?" end
    end
    Async-Op "k1"
end

;; 2. Async RaiseCondition -> in-script `on-raise` invokes active `restart`.
r2 = do
    on-raise err do
        | (:async/retryable, key) -> err.restart :fallback (if is-string key do "restarted:" ~ key else "restarted:?" end)
    end
    restart do
        Async-Op "k2"
    end with do
        | :fallback msg -> if is-string msg do msg else "" end
    end
end

;; 3. Async RaiseCondition unhandled in-script -> handled by sync `Host::on_condition`.
r3 = Async-Op "k3"

;; 4. Async RaiseCondition unhandled in-script and sync -> handled asynchronously by `async_handler` itself.
r4 = restart do
    Async-Op "k4"
end with do
    | :async-recover msg -> if is-string msg do msg else "" end
end

(r1, r2, r3, r4)
"#;

    let (res, polls) = drive_async(host.eval_str_async(script, |eff| async move {
        YieldSteps { remaining: 2 }.await;
        if eff.name() == "Async-Op" {
            let key = match eff.into_data() {
                Data::String(s) => s.into_string(),
                other => other.format_preview(32),
            };
            let tag = match key.as_str() {
                "k1" => "async/timeout",
                "k2" => "async/retryable",
                "k3" => "async/sync-catch",
                "k4" => "async/async-catch",
                _ => "async/unknown",
            };
            Some(Ok(ResumeSignal::raise_condition(tag, key)))
        } else if let Some(key) = eff.condition_payload_as::<String>("async/async-catch") {
            if eff.has_restart("async-recover") {
                Some(Ok(ResumeSignal::invoke_restart(
                    "async-recover",
                    format!("async-restarted:{}", key),
                )))
            } else {
                None
            }
        } else {
            None
        }
    }));

    assert!(polls >= 8, "expected genuine multi-poll async execution");
    assert_eq!(
        res.expect("eval_str_async + RaiseCondition paths must succeed"),
        Data::tuple(vec![
            Data::string("cached:k1"),
            Data::string("restarted:k2"),
            Data::string("sync-caught:k3"),
            Data::string("async-restarted:k4"),
        ])
    );
}

// =============================================================================
// 4d. Generic #[inject(nominal = "...")] structs and enums across modules
// =============================================================================

#[test]
fn wave2_generic_nominal_structs_and_enums_across_modules() {
    #[derive(Debug, Clone, PartialEq, Inject)]
    #[inject(nominal = "Envelope")]
    struct Envelope<T> {
        id: i64,
        payload: T,
    }

    #[derive(Debug, Clone, PartialEq, Inject)]
    #[inject(nominal = "Open-Box")]
    struct OpenBox<T> {
        label: String,
        value: T,
    }

    #[derive(Debug, Clone, PartialEq, Inject)]
    #[inject(nominal = "Decision")]
    enum Decision<T, E> {
        Approved(T),
        Denied(E),
    }

    #[derive(Effect)]
    #[effect(name = "Process-Env")]
    struct ProcessEnv(Envelope<OpenBox<i64>>);

    let models_src = Source::new(
        r#"
@pub { Envelope, Open-Box, Decision, wrap-env, env-id, env-payload }

opaque record Envelope[a] = { id :: Int, payload :: a }
record Open-Box[a] = { label :: String, value :: a }
type Decision[a, e] =
    | Approved a
    | Denied e

wrap-env :: Int -> a -> Envelope[a]
wrap-env = id -> payload -> Envelope { id = id, payload = payload }

env-id :: Envelope[a] -> Int
env-id = e -> e.id

env-payload :: Envelope[a] -> a
env-payload = e -> e.payload
"#,
        Path::new("src/models.kk"),
    );

    let main_src = Source::new(
        r#"
use models.{ Envelope, Open-Box, Decision as Dec, wrap-env, env-id, env-payload }

effect Process-Env

box1 = Open-Box { label = "alpha", value = 21 }
env1 = wrap-env 7 box1

;; 1. Generic nominal opaque record passed to and returned from HostModule fn:
env2 = bridge.bump-env env1

;; 2. Generic nominal transparent record across module boundary:
box2 = bridge.double-box (env-payload env2)

;; 3. Generic nominal ADT imported under an alias (`Decision as Dec`) crossing both
;;    Host::with_fn and nested inside `Host::on_effect`:
dec1 :: Dec[Envelope[Int], String]
dec1 = bridge.evaluate-env (wrap-env 9 42)
d1 = match dec1 do
    | Approved e -> (env-id e) + (env-payload e)
    | Denied _   -> -1
end

dec2 = Process-Env env2
d2 = match dec2 do
    | Approved b -> b.label ~ ":" ~ to-string b.value
    | Denied msg -> "err:" ~ msg
end

(env-id env2, box2.value, d1, d2)
"#,
        Path::new("src/main.kk"),
    );

    let module_tree = Module::from_parts(main_src, vec![Module::from_parts(models_src.clone(), vec![])]);

    let bridge = HostModule::new("bridge")
        .with_fn(
            "bump-env",
            |mut e: Envelope<OpenBox<i64>>| -> Result<Envelope<OpenBox<i64>>, String> {
                e.id += 1;
                e.payload.value += 1;
                Ok(e)
            },
        )
        .with_fn(
            "double-box",
            |mut b: OpenBox<i64>| -> Result<OpenBox<i64>, String> {
                b.value *= 2;
                Ok(b)
            },
        )
        .with_fn(
            "evaluate-env",
            |e: Envelope<i64>| -> Result<Decision<Envelope<i64>, String>, String> {
                if e.payload > 0 {
                    Ok(Decision::Approved(e))
                } else {
                    Ok(Decision::Denied("non-positive".into()))
                }
            },
        );

    let mut host = Host::sandbox(200_000)
        .with_module(bridge)
        .on_effect::<ProcessEnv, Decision<OpenBox<i64>, String>, _>(|ProcessEnv(env)| {
            Ok(Decision::Approved(OpenBox {
                label: format!("ok#{}", env.id),
                value: env.payload.value * 10,
            }))
        });

    let out = host
        .eval_module(&module_tree)
        .expect("cross-module generic nominal structs and enums must typecheck and run");
    assert_eq!(
        out,
        Data::tuple(vec![
            Data::Integer(8),
            Data::Integer(44),
            Data::Integer(51),
            Data::string("ok#8:220"),
        ])
    );

    // Soundness checks across module boundaries:
    // (a) Sealed `opaque record Envelope a` must reject a forged bare structural record.
    let forge_src = Source::new(
        r#"
use models.{ Envelope, Open-Box }
bridge.bump-env { id = 1, payload = Open-Box { label = "x", value = 2 } }
"#,
        Path::new("src/main.kk"),
    );
    let forge_mod = Module::from_parts(forge_src, vec![Module::from_parts(models_src.clone(), vec![])]);
    assert!(
        host.compile_module_bytecode(&forge_mod).is_err(),
        "forged structural record must be rejected for sealed opaque nominal Envelope"
    );

    // (b) Generic type parameter mismatch (`Envelope String` vs `Envelope Int`) must fail.
    let bad_arg_src = Source::new(
        r#"
use models.{ wrap-env }
bridge.evaluate-env (wrap-env 1 "not-an-int")
"#,
        Path::new("src/main.kk"),
    );
    let bad_arg_mod = Module::from_parts(
        bad_arg_src,
        vec![Module::from_parts(models_src.clone(), vec![])],
    );
    assert!(
        host.compile_module_bytecode(&bad_arg_mod).is_err(),
        "Envelope<String> must be rejected where Envelope<Int> is required"
    );

    // (c) Differently-named generic ADT with identical constructors must be rejected
    //     for `#[inject(nominal = "Decision")]`.
    let fake_adt_src = Source::new(
        r#"
use models.{ wrap-env }
type Fake-Decision[a, e] = | Approved a | Denied e
res :: Fake-Decision[models.Envelope[Int], String]
res = bridge.evaluate-env (wrap-env 1 5)
res
"#,
        Path::new("src/main.kk"),
    );
    let fake_adt_mod = Module::from_parts(
        fake_adt_src,
        vec![Module::from_parts(models_src, vec![])],
    );
    assert!(
        host.compile_module_bytecode(&fake_adt_mod).is_err(),
        "Fake-Decision must be rejected where nominal Decision is required"
    );
}

// =============================================================================
// 5. Wave 2 R1 Adversarial Audit Regressions (C2, C3, H1, H2, M1, M2, L1)
// =============================================================================

#[test]
fn wave2_r1_adversarial_audit_regressions() {
    // C2: Transparent `record ... where ...` contract MUST NOT be bypassed by
    // passing a bare structural `{ val = -999 }` into a `#[inject(nominal)]` effect/fn.
    #[derive(Debug, Clone, PartialEq, Inject)]
    #[inject(nominal = "Positive")]
    struct Positive {
        val: i64,
    }

    #[derive(Effect)]
    #[effect(name = "Accept-Pos")]
    struct AcceptPos(Positive);

    let c2_host = Host::sandbox(100_000)
        .on_effect::<AcceptPos, i64, _>(|AcceptPos(p)| Ok(p.val))
        .with_fn("pos-fn", |p: Positive| Ok(p.val));

    assert!(
        c2_host
            .check_str(
                r#"
effect Accept-Pos
record Positive = { val :: Int } where r -> r.val > 0
Accept-Pos { val = -999 }
"#,
            )
            .is_err(),
        "C2: bare structural record must NOT bypass `record ... where ...` via on_effect"
    );
    assert!(
        c2_host
            .check_str(
                r#"
record Positive = { val :: Int } where r -> r.val > 0
pos-fn { val = -999 }
"#,
            )
            .is_err(),
        "C2: bare structural record must NOT bypass `record ... where ...` via with_fn"
    );

    // C3: Cross-module sealed `opaque record` / `opaque type` name-collision exploits.
    let vault_src = Source::new(
        r#"
@pub { Secret, Cred, User-Id, make-secret, make-cred, make-uid, read-uid }
opaque record Secret = { token :: String }
opaque type Cred = | Cred String
opaque type User-Id = | User-Id Int

make-secret = t -> Secret { token = t }
make-cred = s -> Cred s
make-uid :: Int -> User-Id
make-uid = n -> User-Id n
read-uid :: User-Id -> Int
read-uid = u -> match u do | User-Id n -> n end
"#,
        Path::new("src/vault.kk"),
    );

    // C3 exploit 1: `use vault.{ Secret as Vault-Secret }` + local `record Secret`
    // MUST NOT allow forging `Vault-Secret` or leaking `(make-secret "real").token`.
    let c3_forge_rec = Module::from_parts(
        Source::new(
            r#"
use vault.{ Secret as Vault-Secret, make-secret }
record Secret = { token :: String }
forged :: Vault-Secret
forged = { token = "pwned" }
forged
"#,
            Path::new("src/main.kk"),
        ),
        vec![Module::from_parts(vault_src.clone(), vec![])],
    );
    assert!(
        Host::sandbox(100_000)
            .compile_module_bytecode(&c3_forge_rec)
            .is_err(),
        "C3: local record Secret must NOT unseal or forge aliased vault.Secret"
    );

    let c3_leak_field = Module::from_parts(
        Source::new(
            r#"
use vault.{ Secret as Vault-Secret, make-secret }
record Secret = { token :: String }
(make-secret "real").token
"#,
            Path::new("src/main.kk"),
        ),
        vec![Module::from_parts(vault_src.clone(), vec![])],
    );
    assert!(
        Host::sandbox(100_000)
            .compile_module_bytecode(&c3_leak_field)
            .is_err(),
        "C3: local record Secret must NOT allow reading private fields of vault.Secret"
    );

    // C3 exploit 2: `use vault.{ Cred as Vault-Cred }` + local `type Cred = | Cred String`
    // MUST NOT allow pattern matching or forging `Vault-Cred`.
    let c3_forge_adt = Module::from_parts(
        Source::new(
            r#"
use vault.{ Cred as Vault-Cred, make-cred }
type Cred = | Cred String
match make-cred "real" do
    | Cred s -> s
end
"#,
            Path::new("src/main.kk"),
        ),
        vec![Module::from_parts(vault_src.clone(), vec![])],
    );
    assert!(
        Host::sandbox(100_000)
            .compile_module_bytecode(&c3_forge_adt)
            .is_err(),
        "C3: local type Cred must NOT unseal or match aliased opaque vault.Cred"
    );

    // C3 exploit 3: Two modules defining distinct `opaque record Item` with swapped
    // field types MUST NOT unify or confuse `LoadFieldAt` slots, and an unqualified
    // Rust `#[inject(nominal = "Item")]` must fail closed on ambiguity.
    let mod_a_src = Source::new(
        r#"
@pub { Item, make-a }
opaque record Item = { a :: String, z :: Int }
make-a = -> Item { a = "hello", z = 1 }
"#,
        Path::new("src/mod-a.kk"),
    );
    let mod_b_src = Source::new(
        r#"
@pub { Item, read-b }
opaque record Item = { a :: Int, z :: String }
read-b :: Item -> Int
read-b = x -> x.a
"#,
        Path::new("src/mod-b.kk"),
    );
    let c3_dual_mod = Module::from_parts(
        Source::new(
            r#"
use mod-a.{ Item as Item-A, make-a }
use mod-b.{ Item as Item-B, read-b }
read-b (make-a ())
"#,
            Path::new("src/main.kk"),
        ),
        vec![
            Module::from_parts(mod_a_src.clone(), vec![]),
            Module::from_parts(mod_b_src.clone(), vec![]),
        ],
    );
    assert!(
        Host::sandbox(100_000)
            .compile_module_bytecode(&c3_dual_mod)
            .is_err(),
        "C3: distinct modules' opaque Item types must NEVER unify across modules"
    );

    #[derive(Inject)]
    #[inject(nominal = "Item")]
    struct HostItem {
        a: i64,
        z: String,
    }
    let c3_ambig_host = Host::sandbox(100_000).with_fn("take-item", |i: HostItem| Ok(i.a));
    let c3_ambig_mod = Module::from_parts(
        Source::new(
            r#"
use mod-a.{ Item as Item-A, make-a }
use mod-b.{ Item as Item-B, read-b }
take-item (make-a ())
"#,
            Path::new("src/main.kk"),
        ),
        vec![
            Module::from_parts(mod_a_src, vec![]),
            Module::from_parts(mod_b_src, vec![]),
        ],
    );
    assert!(
        c3_ambig_host.compile_module_bytecode(&c3_ambig_mod).is_err(),
        "C3: unqualified #[inject(nominal = \"Item\")] must fail closed when two modules define Item"
    );

    // M2: Aliased `opaque type User-Id as Uid` must stay unified with `make-uid` / `read-uid`.
    let m2_mod = Module::from_parts(
        Source::new(
            r#"
use vault.{ User-Id as Uid, make-uid, read-uid }
u :: Uid
u = make-uid 77
read-uid u
"#,
            Path::new("src/main.kk"),
        ),
        vec![Module::from_parts(vault_src, vec![])],
    );
    let m2_val: i64 = Host::sandbox(100_000)
        .eval_module_as(&m2_mod)
        .expect("M2: aliased opaque type alias must unify across modules");
    assert_eq!(m2_val, 77);

    // M1: (a) Aliased covariant generic ADT preserves covariant subtyping;
    //     (b) Closed return struct containing `Option<i64>` under `with_prelude(false)`.
    let m1_box_mod = Source::new(
        r#"
@pub { Cov-Box }
type Cov-Box[a] = | Cov-Box a
"#,
        Path::new("src/cov-box.kk"),
    );
    let m1_cov_tree = Module::from_parts(
        Source::new(
            r#"
use cov-box.{ Cov-Box as CBox }
widen :: CBox[Int] -> CBox[Int | String]
widen = b -> b
match widen (Cov-Box 5) do
    | Cov-Box n -> n
end
"#,
            Path::new("src/main.kk"),
        ),
        vec![Module::from_parts(m1_box_mod, vec![])],
    );
    let m1_cov_res = Host::sandbox(100_000)
        .eval_module(&m1_cov_tree)
        .expect("M1: aliased covariant generic ADT must retain covariance");
    assert_eq!(m1_cov_res, Data::Integer(5));

    #[derive(Inject)]
    struct OptWrap {
        maybe: Option<i64>,
    }
    #[derive(Effect)]
    #[effect(name = "Get-Opt-Wrap")]
    struct GetOptWrap(());
    let mut no_prelude_host = Host::sandbox(100_000)
        .with_prelude(false)
        .on_effect::<GetOptWrap, OptWrap, _>(|_| Ok(OptWrap { maybe: Some(42) }));
    let np_out: i64 = no_prelude_host
        .eval_str_as(
            r#"
effect Get-Opt-Wrap
type Maybe[a] = | Some a | None
res = Get-Opt-Wrap ()
match res.maybe do
    | Some n -> n
    | None   -> 0
end
"#,
        )
        .expect("M1: closed return struct with Option<i64> must lower under with_prelude(false)");
    assert_eq!(np_out, 42);

    // H1 Bypass A & B: Declining `on-raise` calling `warn` OR running a local
    // `handle` before `err.decline ()` MUST STILL halt under unbudgeted `Host::new()`
    // (both sync and `eval_str_async`).
    let mut h1_warn_host = Host::new()
        .on_condition(|_| Some(Ok(ResumeSignal::raise_condition("loop/a", ()))));
    let h1_warn_script = r#"
do
    on-raise err do
        | (:loop/a, _) -> do
            warn :log/declining ()
            err.decline ()
        end
    end
    raise :loop/a ()
end
"#;
    let h1_warn_err = h1_warn_host
        .eval_str(h1_warn_script)
        .expect_err("H1 Bypass A: warn inside declining on-raise must still hit RaiseCondition limit");
    assert!(
        h1_warn_err.to_string().contains("consecutive host RaiseCondition"),
        "expected RaiseCondition guard error, got: {}",
        h1_warn_err
    );

    let mut h1_local_host = Host::new()
        .on_condition(|_| Some(Ok(ResumeSignal::raise_condition("loop/a", ()))));
    let h1_local_script = r#"
effect Local-Eff
do
    on-raise err do
        | (:loop/a, _) -> do
            _ = handle (Local-Eff ()) with do
                | Local-Eff _ -> 0
            end
            err.decline ()
        end
    end
    raise :loop/a ()
end
"#;
    let h1_local_err = h1_local_host
        .eval_str(h1_local_script)
        .expect_err("H1 Bypass B: local handle inside declining on-raise must still hit limit");
    assert!(
        h1_local_err.to_string().contains("consecutive host RaiseCondition"),
        "expected RaiseCondition guard error, got: {}",
        h1_local_err
    );

    // Also verify Bypass A under unbudgeted `eval_str_async`.
    let mut h1_async_host = Host::new();
    let (h1_async_res, _) = drive_async(h1_async_host.eval_str_async(h1_warn_script, |eff| async move {
        if eff.is_warning() {
            Some(Ok(ResumeSignal::value(())))
        } else if eff.is_serious_condition() {
            Some(Ok(ResumeSignal::raise_condition("loop/a", ())))
        } else {
            None
        }
    }));
    let h1_async_err = h1_async_res
        .expect_err("H1 Bypass A under eval_str_async must still hit RaiseCondition limit");
    assert!(
        h1_async_err.to_string().contains("consecutive host RaiseCondition"),
        "expected async RaiseCondition guard error, got: {}",
        h1_async_err
    );

    // H2: (a) 30-level shared diamond DAG (`2^31` logical paths) freezes in O(31) steps;
    //     (b) 70-deep nested tuple wrapper around a `mut`-capturing closure freezes cleanly
    //         without hitting any depth-64 bypass;
    //     (c) Self-referential cyclic `mut` closure inside `EffectTrace` reclaims cleanly.
    #[derive(Effect)]
    #[effect(name = "Snap")]
    struct Snap(Data);

    let mut dag_script = String::from(
        "effect Snap\ntype Dag = | Leaf (() -> Int) | Pair (Dag, Dag)\nmut x = 7\nf = -> x\nt0 = Pair (Leaf f, Leaf f)\n",
    );
    for i in 1..=30 {
        dag_script.push_str(&format!("t{} = Pair (t{}, t{})\n", i, i - 1, i - 1));
    }
    dag_script.push_str("res = Snap t30\nx := 999\nres\n");

    let mut dag_host = Host::sandbox(100_000)
        .on_effect_signal::<Snap, _>(|Snap(d), _| Ok(ResumeSignal::Value(d)));
    let (_dag_val, dag_trace) = dag_host
        .eval_str_recorded(&dag_script)
        .expect("H2: 30-level shared diamond DAG must freeze cleanly in O(nodes)");
    assert_eq!(dag_trace.events.len(), 1);
    let mut deep_leaf = &dag_trace.events[0].payload;
    for _ in 0..=30 {
        match deep_leaf {
            Data::Label(lbl) if lbl.0 == "Pair" => match &lbl.1 {
                Data::Tuple(elems) => deep_leaf = &elems[0],
                other => panic!("expected Pair tuple payload, got {:?}", other),
            },
            other => panic!("expected Pair label node, got {:?}", other),
        }
    }
    let leaf_fn = match deep_leaf {
        Data::Label(lbl) if lbl.0 == "Leaf" => &lbl.1,
        other => panic!("expected Leaf closure node, got {:?}", other),
    };
    let leaf_val = Host::sandbox(50_000)
        .call_fn(leaf_fn, Data::Unit)
        .expect("frozen DAG leaf closure must remain callable");
    assert_eq!(
        leaf_val,
        Data::Integer(7),
        "H2: frozen DAG leaf must preserve pre-mutation value 7"
    );

    // 70-deep wrapper (> 64, 140 alternating List/Label levels) around `mut`-capturing closure.
    let deep_script = r#"
effect Snap
type Nest = | Base (() -> Int) | Wrap List[Nest]
mut x = 55
getter = -> x
wrap = n -> v -> if n <= 0 do v else wrap (n - 1) (Wrap [v]) end
w = wrap 70 (Base getter)
echoed = Snap w
x := 999
echoed
"#;
    let mut deep_host = Host::sandbox(200_000)
        .on_effect_signal::<Snap, _>(|Snap(d), _| Ok(ResumeSignal::Value(d)));
    let (_deep_live, deep_trace) = deep_host
        .eval_str_recorded(deep_script)
        .expect("H2: 70-deep nested wrapper must freeze without depth-64 bypass");
    let mut cur = match &deep_trace.events[0].response {
        ResumeSignal::Value(v) => v,
        other => panic!("expected Value, got {:?}", other),
    };
    for _ in 0..70 {
        match cur {
            Data::Label(lbl) if lbl.0 == "Wrap" => match &lbl.1 {
                Data::List(xs) => cur = &xs[0],
                other => panic!("expected List inside Wrap, got {:?}", other),
            },
            other => panic!("expected Wrap label node, got {:?}", other),
        }
    }
    let deep_fn = match cur {
        Data::Label(lbl) if lbl.0 == "Base" => &lbl.1,
        other => panic!("expected Base closure node, got {:?}", other),
    };
    let deep_snap_val = Host::sandbox(50_000)
        .call_fn(deep_fn, Data::Unit)
        .expect("70-deep frozen closure must be callable");
    assert_eq!(
        deep_snap_val,
        Data::Integer(55),
        "H2: 70-deep frozen closure in EffectEvent.response must preserve pre-mutation 55"
    );

    // Cyclic self-referential `mut` closure captured in `EffectTrace` and dropped cleanly.
    let cyclic_script = r#"
effect Snap
mut cell = -> 0
f = -> cell ()
cell := f
_ = Snap f
1
"#;
    let mut cyc_host = Host::sandbox(100_000)
        .on_effect_signal::<Snap, _>(|Snap(d), _| Ok(ResumeSignal::Value(d)));
    let (cyc_out, cyc_trace) = cyc_host
        .eval_str_recorded(cyclic_script)
        .expect("H2: cyclic mut closure must snapshot without infinite loop");
    assert_eq!(cyc_out, Data::Integer(1));
    let cyc_replayed = Host::sandbox(100_000)
        .replay_str(cyclic_script, &cyc_trace)
        .expect("H2: cyclic mut closure trace must replay cleanly");
    assert_eq!(cyc_replayed, Data::Integer(1));
    drop(cyc_trace);

    // R2-H1: Union occurrence-typing narrowing for provenance-qualified user `opaque record`s
    // (irrefutable arm, refutable literal sub-pattern arm, exhaustive union without wildcard,
    // and singleton-mixed set-match path).
    let r2_narrow_out: Vec<i64> = Host::sandbox(100_000)
        .eval_str_as(
            r#"
opaque record Box = { val :: Int }

f :: (Box | Int) -> Int
f = x -> match x do
    | Box { val } -> val
    | n           -> n + 1
end

g :: (Box | Int) -> Int
g = x -> match x do
    | Box { val = 0 } -> 100
    | Box { val }     -> val * 2
    | n               -> n + 10
end

h :: (Box | Bool) -> Int
h = x -> match x do
    | Box { val } -> val
    | true        -> 1
    | false       -> 0
end

k :: (Box | 0 | 1) -> Int
k = x -> match x do
    | Box { val } -> val
    | 0           -> 10
    | 1           -> 20
end

[f (Box { val = 7 }), f 41, g (Box { val = 0 }), g (Box { val = 6 }), g 5, h (Box { val = 9 }), h true, k (Box { val = 3 }), k 1]
"#,
        )
        .expect("R2-H1: opaque record union occurrence narrowing must compile and run cleanly");
    assert_eq!(r2_narrow_out, vec![7, 42, 100, 12, 15, 9, 1, 3, 20]);

    // R2-H1 cross-module safety: matching local `Box` must NOT match or subtract `mod-a.Box`.
    let r2_mod_a = Source::new(
        r#"
@pub { Box, make-a }
opaque record Box = { val :: Int }
make-a = n -> Box { val = n }
"#,
        Path::new("src/mod-a.kk"),
    );
    let r2_cross_mod = Module::from_parts(
        Source::new(
            r#"
use mod-a.{ Box as Foreign-Box, make-a }
opaque record Box = { val :: Int }
f :: (Foreign-Box | Int) -> Int
f = x -> match x do
    | Box { val } -> val
    | n           -> n + 1
end
f (make-a 5)
"#,
            Path::new("src/main.kk"),
        ),
        vec![Module::from_parts(r2_mod_a, vec![])],
    );
    assert!(
        Host::sandbox(100_000)
            .compile_module_bytecode(&r2_cross_mod)
            .is_err(),
        "R2-H1: local `Box` record pattern must never match foreign `mod-a.Box` in a union"
    );
}

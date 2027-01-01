use std::sync::Arc;

use kikkoscript::{
    common::{
        bytecode::{decode_host_bytecode, encode_host_bytecode, BYTECODE_VERSION},
        lambda::Lambda,
        opcode::Opcode,
        Closure, Data, Source,
    },
    compile_source_checked,
    host::{Host, HostError},
    Fiber,
};

#[test]
fn wave_e_uncurry_tier1_tail_call_self_n_and_superinstructions() {
    let src = r#"
sum-to = n acc -> if n == 0 do acc else sum-to (n - 1) (acc + n) end
sum-to 10000 0
"#;
    let (lambda, _) = compile_source_checked(Source::source(src)).expect("compile");
    assert!(
        lambda.count_opcode(Opcode::TailCallSelfN) >= 1,
        "uncurried 2-arg self-recursion must emit Tier-1 TailCallSelfN"
    );
    assert_eq!(
        lambda.count_opcode(Opcode::InitRecGroup),
        0,
        "uncurried direct self-recursion must not allocate a RecGroup"
    );
    assert!(
        lambda.count_opcode(Opcode::LoadConEqJump) >= 1,
        "expected fused LoadConEqJump for `n == 0`"
    );
    assert!(
        lambda.count_opcode(Opcode::MoveSubCon) + lambda.count_opcode(Opcode::LoadSubCon) >= 1,
        "expected fused MoveSubCon or LoadSubCon for `n - 1`"
    );

    // Also verify `LoadAdd` / `LoadSub` / `LoadAddCon` / `LoadSubCon` fire when locals stay live.
    let live_src = r#"
f = a b -> (a + b) + (a - b) + (a + 1) + (b - 1) + a + b
f 10 3
"#;
    let (live_lam, _) = compile_source_checked(Source::source(live_src)).expect("compile live");
    assert!(live_lam.count_opcode(Opcode::LoadAdd) >= 1);
    assert!(live_lam.count_opcode(Opcode::LoadSub) >= 1);
    assert!(live_lam.count_opcode(Opcode::LoadAddCon) >= 1);
    assert!(live_lam.count_opcode(Opcode::LoadSubCon) >= 1);
    let live_res: i64 = Host::sandbox(100_000).eval_str_as(live_src).expect("eval live");
    assert_eq!(live_res, 46);

    // Must run 10,000 iterations strictly inside `max_frames = 32` (O(1) stack).
    let res: i64 = Host::sandbox(2_000_000)
        .with_max_frames(32)
        .eval_str_as(src)
        .expect("10,000 tail-recursive iterations in O(1) stack");
    assert_eq!(res, 50_005_000);

    // `.kkb` v2 round-trip preserves arity and all new opcodes deterministically.
    assert_eq!(BYTECODE_VERSION, 2);
    let encoded = encode_host_bytecode(&lambda, &[]).expect("encode .kkb v2");
    let (decoded, _) = decode_host_bytecode(&encoded).expect("decode .kkb v2");
    assert_eq!(*decoded, *lambda);
    let mut fiber = Fiber::init(Closure::wrap(decoded))
        .with_max_frames(32)
        .with_step_budget(2_000_000);
    assert_eq!(fiber.eval().expect("run decoded v2"), Data::Integer(50_005_000));
}

#[test]
fn wave_e_partial_application_paps_host_call_fn_and_par_purity() {
    let src = r#"
add3 = a b c -> a + b * 10 + c * 100
sum-to = n acc -> if n == 0 do acc else sum-to (n - 1) (acc + n) end
p1 = add3 1
p2 = add3 1 2
g = sum-to 5
[add3 1 2 3, p1 2 3, p2 3, (add3 1) 2 3, g 10]
"#;
    let res: Vec<i64> = Host::sandbox(500_000).eval_str_as(src).expect("PAP eval");
    assert_eq!(res, vec![321, 321, 321, 321, 25]);

    // Comparing closures / PAPs with `==` is statically rejected by `trait Eq`.
    let pap_eq_err = Host::sandbox(500_000)
        .eval_str("add3 = a b c -> a + b + c\np1 = add3 1\np1 == (add3 1)")
        .expect_err("comparing closures/PAPs with == must be statically rejected");
    assert!(
        format!("{pap_eq_err}").contains("Eq"),
        "expected Eq error on closure equality, got: {pap_eq_err}"
    );

    // Host::call_fn works incrementally across multi-arg closures via PAPs.
    let mut host = Host::sandbox(500_000);
    let add3_val = host
        .eval_str("a b c -> a + b * 10 + c * 100")
        .expect("eval add3");
    let pap1 = host.call_fn(&add3_val, Data::Integer(4)).expect("pap1");
    let pap2 = host.call_fn(&pap1, Data::Integer(5)).expect("pap2");
    let final_val = host.call_fn(&pap2, Data::Integer(6)).expect("final");
    assert_eq!(final_val, Data::Integer(654));

    // Forged Closure with `partial_args.len() >= lambda.arity` must be rejected.
    if let Data::Closure(mut bad) = pap1.clone() {
        bad.partial_args.push(Data::Integer(2));
        bad.partial_args.push(Data::Integer(3)); // 3 == arity 3 -> invalid
        let bad_data = Data::Closure(bad);
        let err = host
            .call_fn(&bad_data, Data::Integer(9))
            .expect_err("forged over-full partial_args must fail verification");
        assert!(matches!(err, HostError::Runtime(ref t) if t.kind() == "Bytecode"));
    } else {
        panic!("expected PAP Closure from call_fn");
    }

    // Impure HostFn smuggled in `partial_args` must be rejected by `Host::par_call`.
    let apply2 = host.eval_str("f x -> f x").expect("eval apply2");
    let impure_cb = Data::impure_host_fn("impure", Ok);
    let tainted_pap = host.call_fn(&apply2, impure_cb).expect("tainted pap");
    let par_err = host
        .par_call::<i64, i64>(&tainted_pap, vec![1, 2, 3])
        .expect_err("impure HostFn in partial_args must be rejected by par_call");
    assert!(matches!(par_err, HostError::Runtime(ref t) if t.kind() == "Concurrency"));
}

#[test]
fn wave_e_over_application_effects_continuations_restarts_and_defers() {
    // 1. Over-application across closures, tail calls, effects, continuations, and restarts.
    let src = r#"
id = x -> x
add = a b -> a + b
mk-adder = a -> b -> a + b
effect Get-Fn

r1 = id add 10 32
r2 = mk-adder 20 22

r3 = do
    on-effect k do
        | Get-Fn () -> k.resume (x -> x + 1)
    end
    Get-Fn () 41
end

r4 = do
    on-effect k do
        | Get-Fn () -> k.resume (n -> n)
    end
    x = Get-Fn () 10
    x + 32
end

;; Over-applied tail recursion loop (1,500 iterations in O(1) stack).
loop-over = n acc -> if n == 0 do acc else id loop-over (n - 1) (acc + n) end
r5 = loop-over 1500 0

;; Over-applied `resume`: `handle` body returns a closure, handler calls `(k.resume 10) 32`.
effect Ask
r6-fn = do
    on-effect k do
        | Ask () -> do
            v = (k.resume 10) 32
            x -> v + x
        end
    end
    a = Ask ()
    b -> a + b
end
r6 = r6-fn 0

;; Over-applied call aborted by a restart must still execute `defer` cleanups LIFO.
mut log = []
effect Boom
r7 = do
    on-restart do
        | :recover v -> if is-int v do v else 0 end
    end
    on-effect k do
        | Boom () -> k.restart :recover 99
    end
    id (x -> do
        defer do log := log ++ ["inner"] end
        Boom ()
    end) 1 2
end

([r1, r2, r3, r4, r5, r6, r7], log)
"#;
    let res: (Vec<i64>, Vec<String>) = Host::sandbox(2_000_000)
        .with_max_frames(64)
        .eval_str_as(src)
        .expect("over-application suite");
    assert_eq!(
        res,
        (
            vec![42, 42, 42, 42, 1_125_750, 42, 99],
            vec!["inner".to_string()],
        )
    );

    // 2. Over-applied effect yielded to Rust host (`Fiber::eval_with_handler`) and resumed with a closure.
    let mut host = Host::sandbox(500_000);
    let inc_fn = host.eval_str("x -> x + 1").expect("compile inc");
    let (eff_lam, _) = compile_source_checked(Source::source(
        r#"
effect Get-Host-Fn
Get-Host-Fn () 41
"#,
    ))
    .expect("compile host effect script");
    let mut fiber = Fiber::init(Closure::wrap(eff_lam)).with_step_budget(500_000);
    let host_res = fiber
        .eval_with_handler(|eff| {
            assert_eq!(eff.name(), "Get-Host-Fn");
            Ok(inc_fn.clone())
        })
        .expect("host resumed over-applied effect");
    assert_eq!(host_res, Data::Integer(42));
}

#[test]
fn wave_e_uncurry_preserves_partial_side_effects_and_contracts() {
    // Side effect between outer and inner lambda MUST fire on partial application.
    let src = r#"
mut fired = false
mk = a -> do
    fired := true
    b -> a + b
end
f = mk 10
before = fired
res = f 32
(before, res)
"#;
    let out: (bool, i64) = Host::sandbox(500_000).eval_str_as(src).expect("side effects");
    assert_eq!(out, (true, 42));

    // Boundary contract on first parameter MUST fire on partial application before second arg.
    let contract_src = r#"
type Pos = Int where x -> x > 0
f = (a :: Pos) b -> a + b
do
    on-raise err do
        | _ -> "caught-early"
    end
    _ = f (-1)
    "missed"
end
"#;
    let caught: String = Host::sandbox(500_000)
        .eval_str_as(contract_src)
        .expect("early contract check");
    assert_eq!(caught, "caught-early");
}

#[test]
fn wave_e_guarded_field_at_small_record_16_and_fallback() {
    let src = r#"
record Wide = {
    f01 :: Int, f02 :: Int, f03 :: Int, f04 :: Int,
    f05 :: Int, f06 :: Int, f07 :: Int, f08 :: Int,
    f09 :: Int, f10 :: Int, f11 :: Int, f12 :: Int,
}
record P1 = { x :: Int }
record P2 = { a :: Int, x :: Int }
w = Wide {
    f01 = 1, f02 = 2, f03 = 3, f04 = 4,
    f05 = 5, f06 = 6, f07 = 7, f08 = 8,
    f09 = 9, f10 = 10, f11 = 11, f12 = 12,
}
read-wide = (r :: Wide) -> r.f01 + r.f12
open-x = r -> r.x
(read-wide w, open-x (P1 { x = 7 }), open-x (P2 { a = 0, x = 8 }))
"#;
    let (lambda, _) = compile_source_checked(Source::source(src)).expect("compile");
    assert!(
        lambda.count_opcode(Opcode::LoadFieldAt) + lambda.count_opcode(Opcode::FieldAt) >= 2,
        "closed 12-field nominal record accesses must emit guarded FieldAt/LoadFieldAt"
    );
    let out: (i64, i64, i64) = Host::sandbox(500_000).eval_str_as(src).expect("eval");
    assert_eq!(out, (13, 7, 8));

    // Guarded FieldAt with deliberately wrong slot falls back cleanly to `rec.get(key)`.
    let mut lam = Lambda::empty();
    let mut map = std::collections::BTreeMap::new();
    map.insert("x".to_string(), Data::Integer(99));
    lam.constants.push(Data::record(map));
    lam.constants.push(Data::string("x"));
    lam.emit(Opcode::Con);
    lam.emit_u16(0);
    lam.emit(Opcode::FieldAt);
    lam.emit_u16(9); // wrong slot index
    lam.emit_u16(1); // expected key "x"
    assert!(lam.verify_detailed().is_ok());
    let mut fiber = Fiber::init(Closure::wrap(Arc::new(lam)));
    assert_eq!(fiber.eval().expect("guarded fallback"), Data::Integer(99));
}

#[test]
fn wave_e_move_add_con_preserves_vaporization_cow_linearity() {
    // 1. Dead-local numeric `acc + 1` fuses to `Opcode::MoveAddCon`.
    let add_src = r#"
count-up = n acc -> if n == 0 do acc else count-up (n - 1) (acc + 1) end
count-up 4000 0
"#;
    let (add_lambda, _) = compile_source_checked(Source::source(add_src)).expect("compile add");
    assert!(
        add_lambda.count_opcode(Opcode::MoveAddCon) >= 1,
        "dead-local `acc + 1` must fuse to MoveAddCon"
    );
    let total: i64 = Host::sandbox(2_000_000)
        .with_max_frames(32)
        .eval_str_as(add_src)
        .expect("MoveAddCon numeric loop must run inside 32 frames");
    assert_eq!(total, 4000);

    // 2. Dead-local string `acc ~ "a"` emits `Move` + `Concat`, preserving FBIP CoW linearity.
    let src = r#"
build = n acc -> if n == 0 do acc else build (n - 1) (acc ~ "a") end
str-len (build 4000 "")
"#;
    let (lambda, _) = compile_source_checked(Source::source(src)).expect("compile");
    assert!(
        lambda.count_opcode(Opcode::Move) >= 1 && lambda.count_opcode(Opcode::Concat) >= 1,
        "dead-local `acc ~ \"a\"` must emit Move + Concat preserving FBIP CoW"
    );

    // O(N) memory budget (~64 KiB): O(N^2) cloning over 4,000 iterations would need ~8 MiB.
    let len: i64 = Host::sandbox(2_000_000)
        .with_max_frames(32)
        .with_memory_budget(64 * 1024)
        .eval_str_as(src)
        .expect("Move + Concat FBIP CoW must run inside 64 KiB budget");
    assert_eq!(len, 4000);
}

#[test]
fn wave_e_zero_panic_fiber_decoding_on_raw_malformed_bytecode() {
    let cases: Vec<(&str, Vec<u8>)> = vec![
        ("invalid opcode 255", vec![255]),
        ("truncated Con", vec![Opcode::Con as u8, 0]),
        ("oob Con", vec![Opcode::Con as u8, 99, 0]),
        ("truncated Jump", vec![Opcode::Jump as u8, 1, 2]),
        ("truncated FieldAt", vec![Opcode::FieldAt as u8, 0, 0, 0]),
        ("CallN argc 0", vec![Opcode::CallN as u8, 0]),
        ("TailCallN argc 0", vec![Opcode::TailCallN as u8, 0, 0, 0]),
        (
            "InitRecGroup huge count",
            vec![Opcode::InitRecGroup as u8, 0xFF, 0xFF],
        ),
        ("oob Load", vec![Opcode::Load as u8, 50, 0]),
        ("oob LoadCap", vec![Opcode::LoadCap as u8, 50, 0]),
        ("oob TakeCap", vec![Opcode::TakeCap as u8, 50, 0]),
        ("truncated MoveAdd", vec![Opcode::MoveAdd as u8, 0, 0]),
        ("truncated TakeField", vec![Opcode::TakeField as u8, 0, 0]),
        ("truncated TakeFieldAt", vec![Opcode::TakeFieldAt as u8, 0, 0, 0, 0]),
    ];

    for (label, code) in cases {
        let mut lam = Lambda::empty();
        lam.code = code;
        let mut fiber = Fiber::init(Closure::wrap(Arc::new(lam))).with_step_budget(100);
        let err = fiber
            .eval()
            .expect_err(&format!("malformed case `{}` must return Err, never panic", label));
        assert_eq!(
            err.kind(),
            "Bytecode",
            "case `{}` returned unexpected error kind: {}",
            label,
            err
        );
    }
}

#[test]
fn wave10_tuple_worker_wrapper_move_add_and_same_closure_suspend_soundness() {
    // 1. Tuple-parameter self-recursion flattens to `TailCallSelfN` + `MoveAdd`
    //    (both zero-capture and capturing outer variables, plus non-tail tuple recursion).
    let src = r#"
make-summer = offset -> do
    go = (n, acc) -> if n <= 0 do acc + offset else go (n - 1, acc + n) end
    go
end
tree = (n, k) -> if n <= 1 do k else tree (n - 1, k) + tree (n - 2, k) end
s = make-summer 7
(s (2000, 0), tree (10, 2))
"#;
    let (lambda, _) = compile_source_checked(Source::source(src)).expect("compile worker-wrapper");
    assert!(
        lambda.count_opcode(Opcode::TailCallSelfN) >= 1,
        "tuple-parameter tail self-recursion must emit flattened TailCallSelfN"
    );
    assert!(
        lambda.count_opcode(Opcode::CallSelfN) >= 2,
        "tuple-parameter non-tail self-recursion must emit flattened CallSelfN"
    );
    assert!(
        lambda.count_opcode(Opcode::MoveAdd) >= 1,
        "dead-local `acc + n` must fuse into MoveAdd"
    );
    let res: (i64, i64) = Host::sandbox(2_000_000)
        .with_max_frames(64)
        .eval_str_as(src)
        .expect("worker-wrapper eval");
    assert_eq!(res, (2_001_007, 178));

    // 2. First-class self-reference falls back cleanly without breaking ABI.
    let escape_src = r#"
apply = (g, pair) -> g pair
f = (n, acc) -> if n <= 0 do acc else apply (f, (n - 1, acc + n)) end
(f (10, 0), f (5, 0))
"#;
    let esc: (i64, i64) = Host::sandbox(500_000)
        .eval_str_as(escape_src)
        .expect("escaped tuple self-recursion");
    assert_eq!(esc, (55, 15));

    // 3. `Suspend::closure == None` across CallSelf + non-self TailCall + effect
    //    continuation capture + restart + defer cleanup.
    let suspend_src = r#"
effect Ping
mut log = []
helper = x -> x + 100
deep = n -> if n == 0 do
    helper (Ping ())
else
    defer do log := log ++ [n] end
    if n == 2 do
        on-effect k do | Ping () -> k.resume 5 end
        deep (n - 1)
    else
        deep (n - 1)
    end
end
r1 = deep 4

r2 = do
    on-restart do | :escape v -> if is-int v do v else 0 end end
    rec-abort = n -> if n == 0 do
        on-effect k do | Ping () -> k.restart :escape 77 end
        Ping ()
    else
        rec-abort (n - 1)
    end
    rec-abort 5
end
(r1, r2, log)
"#;
    let (r1, r2, log): (i64, i64, Vec<i64>) = Host::sandbox(1_000_000)
        .eval_str_as(suspend_src)
        .expect("mixed CallSelf / TailCall / continuation / restart / defer");
    assert_eq!(r1, 105);
    assert_eq!(r2, 77);
    assert_eq!(log, vec![1, 2, 3, 4]);

    // 4. Crafted `MoveAdd(0, 0)` (duplicate local operand) safely raises Reference error.
    let mut bad = Lambda::empty();
    bad.decls = 1;
    bad.constants.push(Data::Integer(42));
    bad.emit(Opcode::Con);
    bad.emit_u16(0);
    bad.emit(Opcode::Save);
    bad.emit_u16(0);
    bad.emit(Opcode::MoveAdd);
    bad.emit_u16(0);
    bad.emit_u16(0);
    assert!(bad.verify_detailed().is_ok());
    let mut fiber = Fiber::init(Closure::wrap(Arc::new(bad)));
    let err = fiber
        .eval()
        .expect_err("duplicate-slot MoveAdd(0, 0) must fail cleanly on second move");
    assert_eq!(err.kind(), "Reference");
}

#[test]
fn wave10_cross_construct_vaporization_linearity_and_soundness() {
    // 1. Seam 1: Multi-clause match & guarded match clear failed-arm locals (O(N) budget).
    let match_multi_src = r#"
build = (xs, n) -> match (xs, n) do
    | (xs, 0) -> xs
    | (xs, n) -> build (xs ++ [n], n - 1)
end
count (build ([], 3000))
"#;
    let n1: i64 = Host::sandbox(5_000_000)
        .with_memory_budget(512 * 1024)
        .eval_str_as(match_multi_src)
        .expect("multi-clause xs-first must stay O(N) within 512 KiB");
    assert_eq!(n1, 3000);

    let match_guard_src = r#"
build = (xs, n) -> match (xs, n) do
    | (xs, n) if n <= 0 -> xs
    | (xs, n) -> build (xs ++ [n], n - 1)
end
count (build ([], 3000))
"#;
    let n2: i64 = Host::sandbox(5_000_000)
        .with_memory_budget(512 * 1024)
        .eval_str_as(match_guard_src)
        .expect("guarded match xs-first must stay O(N) within 512 KiB");
    assert_eq!(n2, 3000);

    // Seam 1 soundness: a closure escaping from a failing guard must keep its captured binding.
    let guard_capture_src = r#"
mut saved = () -> 0
v = match (42, 1) do
    | (x, n) if do
        saved := () -> x
        n == 0
    end -> 0
    | (_, _) -> 99
end
(v, saved ())
"#;
    let (v, cap): (i64, i64) = Host::sandbox(500_000)
        .eval_str_as(guard_capture_src)
        .expect("captured guard binding must survive failed arm");
    assert_eq!((v, cap), (99, 42));

    // 2. Seam 2: RecordUpdate field move (`TakeFieldAt`) runs O(N) within 512 KiB.
    let rec_src = r#"
record St = { xs :: List[Int] }
build = (n, st) -> if n <= 0 do st else build (n - 1, St { ..st, xs = st.xs ++ [n] }) end
list-len ((build (3000, St { xs = [] })).xs)
"#;
    let (rec_lam, _) = compile_source_checked(Source::source(rec_src)).expect("compile rec");
    assert!(
        rec_lam.count_opcode(Opcode::TakeFieldAt) + rec_lam.count_opcode(Opcode::TakeField) >= 1,
        "dead-base record update must emit TakeFieldAt/TakeField"
    );
    let n3: i64 = Host::sandbox(5_000_000)
        .with_memory_budget(512 * 1024)
        .eval_str_as(rec_src)
        .expect("RecordUpdate field move must stay O(N) within 512 KiB");
    assert_eq!(n3, 3000);

    // Seam 2 soundness: aliased record, double-read, and missing-field condition preserve purity.
    let rec_sound_src = r#"
record St = { xs :: List[Int], tag :: Int }
make-aliased = () -> do
    base = St { xs = [1, 2], tag = 10 }
    upd = st -> St { ..st, xs = st.xs ++ [3] }
    next = upd base
    (base.xs, next.xs)
end
double-read = st -> St { ..st, xs = st.xs ++ st.xs }
dr = double-read (St { xs = [7, 8], tag = 1 })
(make-aliased (), dr.xs)
"#;
    let ((old_xs, new_xs), dr_xs): ((Vec<i64>, Vec<i64>), Vec<i64>) = Host::sandbox(500_000)
        .eval_str_as(rec_sound_src)
        .expect("aliased and double-read TakeField soundness");
    assert_eq!(old_xs, vec![1, 2]);
    assert_eq!(new_xs, vec![1, 2, 3]);
    assert_eq!(dr_xs, vec![7, 8, 7, 8]);

    // Missing-field condition on untyped record update must expose intact prior fields.
    let missing_field_src = r#"
record BoxA = { a :: List[Int] }
update-open = r -> do
    on-raise do
        | (:std/missing-field, info) -> info.record.a
        | _ -> []
    end
    BoxA { ..r, a = r.a ++ [99], b = r.missing }
    []
end
update-open (BoxA { a = [1, 2] })
"#;
    let intact_a: Vec<i64> = Host::sandbox(500_000)
        .with_typecheck(false)
        .eval_str_as(missing_field_src)
        .expect("missing-field condition must see intact record.a");
    assert_eq!(intact_a, vec![1, 2]);

    // 3. Seam 3 + inter-procedural combination: `on-raise`, `on-effect`, `on-restart`,
    //    `RecordUpdate` + `TakeFieldAt` + helper call all stay O(N) within 4 MiB
    //    (O(N^2) list copying over 3,000 iterations would require ~108 MiB).
    let combined_src = r#"
effect Tick
record St = { xs :: List[Int] }
append-one = (xs, x) -> xs ++ [x]
step = (st, n) -> do
    on-restart do | :abort -> St { xs = [] } end
    on-raise do | _ -> St { xs = [] } end
    on-effect k do | Tick () -> k.resume () end
    Tick ()
    St { ..st, xs = append-one (st.xs, n) }
end
build = (n, st) -> if n <= 0 do st else build (n - 1, step (st, n)) end
count ((build (3000, St { xs = [] })).xs)
"#;
    let n4: i64 = Host::sandbox(25_000_000)
        .with_memory_budget(4 * 1024 * 1024)
        .eval_str_as(combined_src)
        .expect("combined on-restart/on-raise/on-effect/RecordUpdate/helper must stay O(N)");
    assert_eq!(n4, 3000);

    // Seam 3 soundness: live-after-handle and handler-captured outer list.
    let handle_sound_src = r#"
effect Boom
xs = [1, 2]
r1 = do
    on-raise do | _ -> [] end
    xs ++ [3]
end
r2 = do
    on-restart do | :orig -> xs end
    on-effect k do | Boom () -> k.restart :orig () end
    _ = xs ++ [4]
    Boom ()
    []
end
(xs, r1, r2)
"#;
    let (orig, r1, r2): (Vec<i64>, Vec<i64>, Vec<i64>) = Host::sandbox(500_000)
        .eval_str_as(handle_sound_src)
        .expect("Seam 3 live/captured soundness");
    assert_eq!(orig, vec![1, 2]);
    assert_eq!(r1, vec![1, 2, 3]);
    assert_eq!(r2, vec![1, 2]);

    // `mut` local mutated inside `handle` and read afterward stays shared via UpvalueCell.
    let mut_handle_src = r#"
mut xs = [1, 2]
r = do
    on-raise do | _ -> [] end
    xs := xs ++ [3]
    xs
end
(r, xs)
"#;
    let (r3, after_xs): (Vec<i64>, Vec<i64>) = Host::sandbox(500_000)
        .eval_str_as(mut_handle_src)
        .expect("mut local mutated inside handle must remain observable after handle");
    assert_eq!(r3, vec![1, 2, 3]);
    assert_eq!(after_xs, vec![1, 2, 3]);

    // 4. Unused-prelude pruning keeps pure self-contained `.kkb` v2 bundles compact.
    let bc = Host::new()
        .with_typecheck(true)
        .compile_bytecode(Source::source("1 + 2"))
        .expect("compile self-contained");
    let bytes = bc.to_bytes().expect("encode .kkb");
    assert!(
        bytes.len() < 1024,
        "self-contained script must prune unused prelude dep (got {} bytes)",
        bytes.len()
    );
    let val = Host::new().run_bytecode(bc).expect("run pruned bytecode");
    assert_eq!(val, Data::Integer(3));
}

#[test]
fn wave10_audit_regressions_module_cache_poisoning_and_moved_mut_rec_group() {
    use kikkoscript::{
        common::{effect::EXIT_EFFECT_ID, Upvalue, UpvalueCell},
        CompiledModule, Module, ModuleCache,
    };

    // 1. Audit Finding 1 (Critical): externally poisoned `ModuleCache::insert` with
    //    unverified/underflowing `init_lambda` MUST be caught at link time, never skipped.
    let helper = Module::from_parts(Source::named("@pub { val }\nval = 42", "helper.kk"), vec![]);
    let module = Module::from_parts(
        Source::named("use helper.{ val }\nval", "main.kk"),
        vec![helper],
    );

    let host = Host::new();
    let mut cache = ModuleCache::new();
    let _ = host
        .compile_module_bytecode_with_cache(&module, &mut cache)
        .expect("initial clean compile");

    let orig = cache.values().next().expect("cached helper").clone();
    let mut evil = Lambda::with_arity(1);
    evil.emit(Opcode::Del); // pops arg (h=0)
    evil.emit(Opcode::Del); // stack underflow
    evil.emit(Opcode::Return);
    evil.emit_u16(0);
    assert!(evil.verify_callable_detailed(0).is_err());

    cache.insert(Arc::new(CompiledModule {
        interface: orig.interface.clone(),
        init_lambda: Arc::new(evil),
        init_effects: Default::default(),
    }));

    let err = host
        .compile_module_bytecode_with_cache(&module, &mut cache)
        .expect_err("poisoned ModuleCache entry must be rejected by linker verifier");
    assert!(
        err.to_string().contains("verifier"),
        "expected linker verifier failure, got: {}",
        err
    );

    // 2. Audit Finding 1 defense-in-depth: `Lambda::contains_builtin_std_effect`
    //    must inspect `Data::Closure` capture cells and `rec_groups`.
    let forged_eff = Data::effect(EXIT_EFFECT_ID, "Exit");
    let cap_cell = UpvalueCell::new(Some(forged_eff));
    let mut inner = Lambda::with_arity(1);
    inner.emit(Opcode::Return);
    inner.emit_u16(0);
    let mut closure = Closure::wrap(Arc::new(inner));
    closure.captures.push(Upvalue::Strong(cap_cell));
    let mut outer = Lambda::empty();
    outer.constants.push(Data::Closure(Box::new(closure)));
    assert!(
        outer.contains_builtin_std_effect(),
        "contains_builtin_std_effect must detect reserved std.* effects hidden in Closure captures"
    );

    // 3. Audit Finding 2 (High): moved outer `mut` function reassigned inside `on-raise`
    //    to a Tier-2 recursive closure must NOT be wiped by `InitRecGroup` after prologue Save.
    let rec_mut_src = r#"
mut f = x -> x + 100
do
    on-raise do | _ -> -1 end
    before = f 5
    f := x -> do
        h = () -> f (x - 1)
        if x <= 0 do 0 else h () end
    end
    before + f 2
end
"#;
    let r1: i64 = Host::sandbox(500_000)
        .eval_str_as(rec_mut_src)
        .expect("moved outer mut closure reassigned to Tier-2 recursive closure");
    assert_eq!(r1, 105);

    let untaken_rec_mut_src = r#"
mut f = x -> x + 100
do
    on-raise do | _ -> -1 end
    if false do
        f := x -> do
            h = () -> f (x - 1)
            if x <= 0 do 0 else h () end
        end
        ()
    else
        ()
    end
    f 5
end
"#;
    let r2: i64 = Host::sandbox(500_000)
        .eval_str_as(untaken_rec_mut_src)
        .expect("moved outer mut closure with untaken Tier-2 reassignment branch");
    assert_eq!(r2, 105);
}

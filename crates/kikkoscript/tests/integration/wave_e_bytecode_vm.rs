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
sum-to = n acc -> if n == 0 then acc else sum-to (n - 1) (acc + n)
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
sum-to = n acc -> if n == 0 then acc else sum-to (n - 1) (acc + n)
p1 = add3 1
p2 = add3 1 2
g = sum-to 5
([add3 1 2 3, p1 2 3, p2 3, (add3 1) 2 3, g 10], (p1 == (add3 1), p1 == (add3 2)))
"#;
    let res: (Vec<i64>, (bool, bool)) =
        Host::sandbox(500_000).eval_str_as(src).expect("PAP eval");
    assert_eq!(res, (vec![321, 321, 321, 321, 25], (true, false)));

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

; Over-applied tail recursion loop (1,500 iterations in O(1) stack).
loop-over = n acc -> if n == 0 then acc else id loop-over (n - 1) (acc + n)
r5 = loop-over 1500 0

; Over-applied `resume`: `handle` body returns a closure, handler calls `(k.resume 10) 32`.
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

; Over-applied call aborted by a restart must still execute `defer` cleanups LIFO.
mut log = []
effect Boom
r7 = do
    on-restart do
        | :recover v -> v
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
count-up = n acc -> if n == 0 then acc else count-up (n - 1) (acc + 1)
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
build = n acc -> if n == 0 then acc else build (n - 1) (acc ~ "a")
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

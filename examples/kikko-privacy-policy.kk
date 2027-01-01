;;;; Example 3: Kikko OS Declarative Privacy & Security Policy (Two-Layer Pattern)
;;;;
;;;; Demonstrates the Isaac-Clayton-faithful architecture for Kikko security/privacy
;;;; controls WITHOUT hardcoding OS/hardware flags into KikkoScript's `#![no_std]`
;;;; core standard library:
;;;;
;;;;   Layer 1 (Pure Data + Contracts): Declared nominal `record`s, typed ADTs, and
;;;;   Nickel-style `where` boundary contracts model MAC randomization, hardware
;;;;   kill-switches, RAM wipe on shutdown, and OpenBSD-style `pledge` promise sets —
;;;;   directly deserializable by Rust via `#[derive(Inject)]` or serializable as
;;;;   JSON via `std.json`.
;;;;
;;;;   Layer 2 (Host-Defined Algebraic Effects): Imperative enforcement actions
;;;;   (`Pledge`, `Apply-Privacy-Policy`) are host-granted capabilities — static in
;;;;   the script's effect row, denied by default on `Host::sandbox`, and 100%
;;;;   mockable in pure unit tests via `handle`.

use std.json.{ stringify-pretty }

type Mac-Addr = String where /^ <xdigit> ** 2 (':' <xdigit> ** 2) ** 5 $/

type Mac-Policy =
    | Keep-Mac
    | Random-Mac
    | Fixed-Mac Mac-Addr

type Hardware-Switch =
    | Hardware-Blocked
    | Hardware-Allowed

type Ram-Wipe-Mode =
    | No-Ram-Wipe
    | Zero-On-Shutdown

record Privacy-Policy = {
    profile :: String,
    pledge :: List[String],
    webcam :: Hardware-Switch,
    microphone :: Hardware-Switch,
    fingerprint :: Hardware-Switch,
    ram-wipe :: Ram-Wipe-Mode,
    mac-policy :: Mac-Policy,
}

effect Pledge
effect Apply-Privacy-Policy

mac-policy-to-json = pol -> match pol do
    | Keep-Mac -> Json-Str "keep"
    | Random-Mac -> Json-Str "random"
    | Fixed-Mac mac -> Json-Obj {
        "mode" (Json-Str "fixed")
        "address" (Json-Str mac)
    }
end

switch-to-json = sw -> match sw do
    | Hardware-Blocked -> Json-Str "blocked"
    | Hardware-Allowed -> Json-Str "allowed"
end

ram-wipe-to-json = mode -> match mode do
    | No-Ram-Wipe -> Json-Str "none"
    | Zero-On-Shutdown -> Json-Str "zero-on-shutdown"
end

policy-to-json = policy -> Json-Obj {
    "profile" (Json-Str policy.profile)
    "pledge" (Json-Arr (map Json-Str policy.pledge))
    "webcam" (switch-to-json policy.webcam)
    "microphone" (switch-to-json policy.microphone)
    "fingerprint" (switch-to-json policy.fingerprint)
    "ram_wipe" (ram-wipe-to-json policy.ram-wipe)
    "mac_policy" (mac-policy-to-json policy.mac-policy)
}

build-travel-policy = fixed-mac -> do
    validated-mac :: Mac-Addr = fixed-mac
    Privacy-Policy {
        profile = "travel-hardened",
        pledge = ["stdio", "rpath"],
        webcam = Hardware-Blocked,
        microphone = Hardware-Blocked,
        fingerprint = Hardware-Blocked,
        ram-wipe = Zero-On-Shutdown,
        mac-policy = Fixed-Mac validated-mac,
    }
end

apply-profile = policy -> do
    _ = Pledge policy.pledge
    rendered = stringify-pretty (policy-to-json policy)
    _ = Apply-Privacy-Policy rendered
    rendered
end

travel = build-travel-policy "02:ab:cd:ef:12:34"
apply-profile travel

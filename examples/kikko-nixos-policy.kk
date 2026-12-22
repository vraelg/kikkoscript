; Consumer 1 (Wave 7): Realistic Kikko NixOS Fleet Policy & Firewall Evaluator
;
; Exercises Wave 1-6 features end to end in a real downstream workload:
; - `std.ii`: inert `.ii` manifest parsing with `#:kikko{...}` namespaced maps,
;   `#_` discards, `'''...'''` Nix heredocs, `#inst` timestamps, exact `Rat`
;   quotas, and custom `#mib` / `#cores` tags resolved via `parse-strict`.
; - Raku S05 `grammar`: Wave 6 `~` goal-matching (`'[' ~ ']'`, `'{' ~ '}'`) for
;   automatic `FAILGOAL` opener diagnostics plus `&` and `&&` conjunction rules
;   reduced via `std.grammar.parse-with-result-map`.
; - `std.spec`: data-driven `spec-keys`, `spec-all`, `spec-by`, `coll-bounded`,
;   `matching`, `validate`, `explain-str`, and `assert-spec` (`:use-value`).
; - `trait Arith` + `std.stream`: single-pass `sink-both` / `to-sum` / `to-count`
;   rollups over `Int`, exact `Rat`, and a custom `impl Arith for Quota`.
; - `std.os.cmd`: shell-free `Exec-Proc` verification with `..spread` flags.

use std.grammar.{ parse-with-result-map }
use std.ii.{
    parse-strict, format, stringify-pretty,
    get-kw, as-string, as-bool, as-int, as-rat, as-list, as-map, as-keyword,
}
use std.os.{ cmd }
use std.pred.{ in-range }
use std.spec.{
    matching, spec-all, spec-by, spec-keys, coll-bounded, one-of-spec,
    in-range-spec, validate, explain-str, assert-spec,
}
use std.stream.{ collect, filtering, mapping, then-flow, sink-both, to-sum, to-count }

type Proto =
    | Proto-Tcp
    | Proto-Udp

record Quota = {
    cpu :: Rat,
    mem-mib :: Int,
    rules :: Int,
}

impl Arith for Quota do
    zero = Quota { cpu = 0.0, mem-mib = 0, rules = 0 }
    one = Quota { cpu = 1.0, mem-mib = 1, rules = 1 }
    add = a b -> Quota {
        cpu = a.cpu + b.cpu,
        mem-mib = a.mem-mib + b.mem-mib,
        rules = a.rules + b.rules,
    }
    sub = a b -> Quota {
        cpu = a.cpu - b.cpu,
        mem-mib = a.mem-mib - b.mem-mib,
        rules = a.rules - b.rules,
    }
    mul = a b -> Quota {
        cpu = a.cpu * b.cpu,
        mem-mib = a.mem-mib * b.mem-mib,
        rules = a.rules * b.rules,
    }
end

impl To-String for Quota do
    to-string = q -> "Quota(cpu=${q.cpu}, mem=${q.mem-mib}MiB, rules=${q.rules})"
end

record Firewall-Rule = {
    action :: Keyword,
    proto :: Proto,
    ports :: List[Int],
    unit :: String,
}

record Host-Policy = {
    name :: String,
    tier :: Keyword,
    enabled :: Bool,
    quota :: Quota,
    rules :: List[Firewall-Rule],
    nix-extra :: String,
}

record Fleet-Eval-Report = {
    fleet :: String,
    active-hosts :: Int,
    total-cpu :: Rat,
    total-mem-mib :: Int,
    total-rules :: Int,
    total-ports :: Int,
    quota-summary :: String,
    nix-expr :: String,
    ii-summary :: String,
    verify-exit :: Int,
    warnings-count :: Int,
}

; Raku S05 grammar for firewall rules such as:
;   allow tcp [443, 8443] { unit = api-gateway }
; Exercises Wave 6 `~` goal matching (`'[' ~ ']'`, `'{' ~ '}'`), LTM `&`,
; and sequential `&&` conjunction.
grammar Firewall-Grammar do
    rule TOP { ^ <stmt> $ }
    rule stmt { <action> <proto> <port-list> <block> }
    token action { 'allow' | 'deny' }
    token proto { 'tcp' | 'udp' }
    rule port-list { '[' ~ ']' [ <port>+ % ',' ] }
    token port { <digit>+ }
    rule block { '{' ~ '}' [ 'unit' '=' <safe-unit> ] }
    ; LTM `&` enforces both identifier syntax and bounded length 3..24.
    token bounded-ident { <[a..z]> <[a..z0..9-]>+ & <[a..z]> <[a..z0..9-]> ** 2..23 }
    ; Sequential `&&` verifies prefix guard before matching the bounded identifier.
    token safe-unit { <!before 'root-'> <[a..z0..9-]>+ && <bounded-ident> }
end

type Rule-Ast =
    | Ast-Action Keyword
    | Ast-Proto Proto
    | Ast-Port Int
    | Ast-Ports List[Int]
    | Ast-Unit String
    | Ast-Rule Firewall-Rule
    | Ast-Ignore

parse-firewall-rule :: String -> Result[Firewall-Rule, Parse-Error]
parse-firewall-rule = text -> do
    actions = {
        "action" (ctx -> if ctx.text == "allow" then Ast-Action :fw/allow else Ast-Action :fw/deny)
        "proto" (ctx -> if ctx.text == "tcp" then Ast-Proto Proto-Tcp else Ast-Proto Proto-Udp)
        "port" (ctx -> match parse-int ctx.text do
            | Ok n -> Ast-Port n
            | Err _ -> Ast-Port 0
        end)
        "port-list" (ctx -> do
            ps = match map-get "port" ctx.made do
                | Some nodes -> keep (node -> match node do
                    | Ast-Port n -> Some n
                    | _ -> None
                end) nodes
                | None -> []
            end
            Ast-Ports ps
        end)
        "safe-unit" (ctx -> Ast-Unit ctx.text)
        "block" (ctx -> match map-get "safe-unit" ctx.made do
            | Some [Ast-Unit u, .._] -> Ast-Unit u
            | _ -> Ast-Unit ""
        end)
        "stmt" (ctx -> do
            act = match map-get "action" ctx.made do
                | Some [Ast-Action k, .._] -> k
                | _ -> :fw/deny
            end
            pr = match map-get "proto" ctx.made do
                | Some [Ast-Proto p, .._] -> p
                | _ -> Proto-Tcp
            end
            ps = match map-get "port-list" ctx.made do
                | Some [Ast-Ports xs, .._] -> xs
                | _ -> []
            end
            u = match map-get "block" ctx.made do
                | Some [Ast-Unit name, .._] -> name
                | _ -> ""
            end
            Ast-Rule (Firewall-Rule {
                action = act,
                proto = pr,
                ports = ps,
                unit = u,
            })
        end)
        "TOP" (ctx -> match map-get "stmt" ctx.made do
            | Some [first-stmt, .._] -> first-stmt
            | _ -> Ast-Ignore
        end)
    }
    match parse-with-result-map Firewall-Grammar "TOP" actions (_ -> Ast-Ignore) text do
        | Ok (Ast-Rule r) -> Ok r
        | Ok _ -> Err (Parse-Error {
            kind = "reduce",
            offset = 0,
            line = 1,
            col = 1,
            rule = "TOP",
            expected = ["stmt"],
            found = text,
            committed = false,
            message = "Rule did not reduce to Firewall-Rule",
        })
        | Err err -> Err err
    end
end

; Custom `.ii` tag handlers for `#cores` (exact Rat) and `#mib` (positive Int).
ii-tag-handlers :: Map[String, II -> Result[II, String]]
ii-tag-handlers = {
    "cores" (v -> match v do
        | II-Rat r if r > 0.0 -> Ok (II-Rat r)
        | II-Int n if n > 0 -> Ok (II-Rat (rat-from-int n))
        | _ -> Err "#cores expects a positive Rat or Int"
    end)
    "mib" (v -> match v do
        | II-Int n if n >= 64 -> Ok (II-Int n)
        | _ -> Err "#mib expects an Int >= 64"
    end)
}

; `std.spec` validators for firewall rules and host policies.
port-spec = in-range-spec :kikko/port "TCP/UDP port (1..65535)" 1 65535
unit-spec = matching :kikko/unit "systemd unit identifier" /^ <[a..z]> <[a..z0..9-]> ** 2..23 $/
tier-spec = one-of-spec :kikko/tier "deployment tier" #{:tier/prod, :tier/staging, :tier/edge}

rule-spec = spec-all :kikko/firewall-rule [
    spec-by :fw/unit .unit unit-spec,
    spec-by :fw/ports .ports (coll-bounded :fw/port-list 1 (Some 16) port-spec),
]

host-spec = spec-all :kikko/host-policy [
    spec-by :host/name .name (matching :host/hostname "DNS host label" /^ <[a..z]> <[a..z0..9-]>+ $/),
    spec-by :host/tier .tier tier-spec,
    spec-by :host/cpu (h -> h.quota.cpu) (matching :host/cpu-budget "positive CPU budget" (c -> c > 0.0 and c <= 64.0)),
    spec-by :host/mem (h -> h.quota.mem-mib) (matching :host/mem-budget "memory budget (64..262144 MiB)" (in-range 64 262144)),
    spec-by :host/rules .rules (coll-bounded :host/rule-list 1 (Some 32) rule-spec),
]

; Also validate raw host `.ii` metadata keys using `spec-keys`.
host-ii-keys-spec = spec-keys :kikko/host-ii (Keys-Spec {
    req = [:kikko/name, :kikko/tier, :kikko/enabled, :kikko/cpu, :kikko/mem, :kikko/rules],
    opt = [:kikko/nix-extra],
    specs = {},
    closed = true,
})

decode-host :: II -> Result[Host-Policy, String]
decode-host = node -> match as-map node do
    | None -> Err "Host entry must be an II map"
    | Some raw-map -> do
        kw-map = reduce (acc (k, v) -> match k do
            | II-Keyword kw -> map-assoc kw v acc
            | _ -> acc
        end) {} (map-entries raw-map)
        match validate host-ii-keys-spec kw-map do
            | Err _report -> Err (explain-str host-ii-keys-spec kw-map)
            | Ok _ -> do
                name = get-kw :kikko/name node |> option-and-then as-string |> option-or ""
                tier = get-kw :kikko/tier node |> option-and-then as-keyword |> option-or :tier/invalid
                enabled = get-kw :kikko/enabled node |> option-and-then as-bool |> option-or false
                cpu = get-kw :kikko/cpu node |> option-and-then as-rat |> option-or 0.0
                mem = get-kw :kikko/mem node |> option-and-then as-int |> option-or 0
                nix-extra = get-kw :kikko/nix-extra node |> option-and-then as-string |> option-or ""
                raw-rules = get-kw :kikko/rules node |> option-and-then as-list |> option-or []
                rule-texts = keep as-string raw-rules
                parsed = reduce (acc line -> match acc do
                    | Err e -> Err e
                    | Ok items -> match parse-firewall-rule line do
                        | Ok r -> Ok [..items, r]
                        | Err pe -> Err pe.message
                    end
                end) (Ok []) rule-texts
                match parsed do
                    | Err msg -> Err ("Host `${name}` firewall grammar error: ${msg}")
                    | Ok rules -> do
                        host = Host-Policy {
                            name = name,
                            tier = tier,
                            enabled = enabled,
                            quota = Quota {
                                cpu = cpu,
                                mem-mib = mem,
                                rules = count rules,
                            },
                            rules = rules,
                            nix-extra = nix-extra,
                        }
                        match validate host-spec host do
                            | Ok valid-host -> Ok valid-host
                            | Err _ -> Err (explain-str host-spec host)
                        end
                    end
                end
            end
        end
    end
end

proto-name = p -> match p do
    | Proto-Tcp -> "tcp"
    | Proto-Udp -> "udp"
end

render-host-nix = h -> do
    tcp-ports = h.rules
        |> filter (r -> r.action == :fw/allow and r.proto == Proto-Tcp)
        |> flat-map .ports
        |> distinct
    udp-ports = h.rules
        |> filter (r -> r.action == :fw/allow and r.proto == Proto-Udp)
        |> flat-map .ports
        |> distinct
    tcp-str = map to-string tcp-ports |> str-join " "
    udp-str = map to-string udp-ports |> str-join " "
    extra-block = if str-is-empty h.nix-extra then "" else "\n    ${h.nix-extra}"
    "  \"${h.name}\" = { tier = \"${to-string h.tier}\"; cpu = ${rat-to-float h.quota.cpu}; memMiB = ${h.quota.mem-mib}; tcpPorts = [ ${tcp-str} ]; udpPorts = [ ${udp-str} ];${extra-block} };"
end

evaluate-fleet-manifest = manifest-ii extra-verify-flags -> do
    ; Verify input `.ii` formats cleanly before parsing.
    _ = match format manifest-ii do
        | Ok _ -> ()
        | Err e -> raise :kikko/ii-format-error e
    end
    doc = match parse-strict ii-tag-handlers manifest-ii do
        | Ok v -> v
        | Err e -> raise :kikko/ii-parse-error e
    end
    fleet-name = get-kw :kikko/fleet doc |> option-and-then as-string |> option-or "unnamed"
    raw-hosts = get-kw :kikko/hosts doc |> option-and-then as-list |> option-or []
    hosts = map (entry -> match decode-host entry do
        | Ok h -> assert-spec host-spec h
        | Err msg -> raise :kikko/invalid-host msg
    end) raw-hosts

    ; Emit an advisory warning for disabled hosts via `tap`-compatible `warn`.
    (_, collected-warns) = collect-warnings (-> do
        _ = map (h -> if not h.enabled then do
            warn :kikko/host-disabled h.name
            ()
        end else ()) hosts
        ()
    end)

    ; Single-pass streaming rollup using `std.stream` + custom `impl Arith for Quota`.
    active-flow = filtering .enabled
    (total-quota, (active-count, total-ports)) = collect (
        sink-both (mapping .quota to-sum) (sink-both to-count (mapping (h -> sum (map (r -> count r.ports) h.rules)) to-sum))
    ) active-flow hosts

    active-hosts = filter .enabled hosts
    nix-body = map render-host-nix active-hosts |> str-join "\n"
    nix-expr = "{\n  fleet = \"${fleet-name}\";\n${nix-body}\n}"

    ii-summary-node = II-Map {
        (II-Keyword :kikko/fleet) (II-Str fleet-name)
        (II-Keyword :kikko/active-hosts) (II-Int active-count)
        (II-Keyword :kikko/total-cpu) (II-Rat total-quota.cpu)
        (II-Keyword :kikko/total-mem-mib) (II-Int total-quota.mem-mib)
        (II-Keyword :kikko/total-rules) (II-Int total-quota.rules)
        (II-Keyword :kikko/total-ports) (II-Int total-ports)
    }

    ; Shell-free verification via `std.os.cmd` with `..spread` arguments.
    verify-exit = match cmd ["kikko-verify", "--fleet", fleet-name, "--hosts", active-count, ..extra-verify-flags] do
        | Ok out -> out.exit-code
        | Err _ -> -1
    end

    Fleet-Eval-Report {
        fleet = fleet-name,
        active-hosts = active-count,
        total-cpu = total-quota.cpu,
        total-mem-mib = total-quota.mem-mib,
        total-rules = total-quota.rules,
        total-ports = total-ports,
        quota-summary = to-string total-quota,
        nix-expr = nix-expr,
        ii-summary = stringify-pretty ii-summary-node,
        verify-exit = verify-exit,
        warnings-count = count collected-warns,
    }
end

sample-manifest = ''''
    ; Kikko NixOS production fleet policy in inert `.ii` format
    #:kikko{
        :fleet "tokyo-core"
        :updated #inst "2026-12-18T12:00:00Z"
        #_ :debug-override #_ true
        :hosts [
            #:kikko{
                :name "edge-gw-01"
                :tier :tier/edge
                :enabled true
                :cpu #cores 1.5
                :mem #mib 2048
                :rules [
                    "allow tcp [443, 8443] { unit = edge-proxy }"
                    "allow udp [51820] { unit = wireguard-wg0 }"
                ]
                :nix-extra '''
                    services.nginx.enable = true;
                '''
            }
            #:kikko{
                :name "api-node-01"
                :tier :tier/prod
                :enabled true
                :cpu #cores 2.25
                :mem #mib 4096
                :rules [
                    "allow tcp [8080, 9090] { unit = api-server }"
                ]
            }
            #:kikko{
                :name "canary-01"
                :tier :tier/staging
                :enabled false
                :cpu #cores 0.5
                :mem #mib 1024
                :rules [
                    "deny tcp [23] { unit = legacy-telnet }"
                ]
            }
        ]
    }
    ''''

mod do
    @pub { evaluate, parse-rule, manifest }
    evaluate = (manifest-ii :: String, flags :: List[String]) -> evaluate-fleet-manifest manifest-ii flags
    parse-rule = text -> parse-firewall-rule text
    manifest = sample-manifest
end

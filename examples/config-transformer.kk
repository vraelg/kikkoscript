# Example 1: Pure-KikkoScript CSV + JSON + Nix Configuration Transformer
#
# Demonstrates:
# - Pure-`.kk` lazy `std.json` parsing & serialization (zero external deps)
# - Pure-`.kk` CSV parsing without bloating the language prelude
# - Nickel-style `where` boundary contracts for valid ports and hostnames
# - Castagna `[&]` singleton tier dispatch (`'prod' | 'staging' | 'dev'`)
# - Emitting both canonical JSON and declarative Nix attrset output

use std.json.{parse, stringify-pretty, get-field, as-string, as-num}

type Port = Int where (p -> p >= 1 and p <= 65535)
type Host-Name = String where Qr{^ <[a..z0..9.-]>+ $}

tier-replicas: ([&] ('prod' -> 3) ('staging' -> 2) ('dev' -> 1)) = tier ->
    match tier {
        | 'prod'    -> 3
        | 'staging' -> 2
        | 'dev'     -> 1
    }

parse-csv-rows = raw -> {
    lines = str-split "\n" (str-trim raw)
        |> map str-trim
        |> filter (line -> str-len line > 0)
    match lines {
        | [] -> []
        | [_, ..rows] -> map (row -> str-split "," row |> map str-trim) rows
    }
}

build-service = row -> match row {
    | [name, raw-host, raw-port] -> {
        host: Host-Name = raw-host
        port: Port = match parse-int raw-port {
            | Ok p  -> p
            | Err _ -> raise (Invalid-Port raw-port)
        }
        { name: name, host: host, port: port }
    }
    | _ -> raise (Malformed-Csv-Row row)
}

service-to-json = replicas svc -> Json-Obj (
    map-empty ()
        |> map-assoc "name" (Json-Str svc.name)
        |> map-assoc "host" (Json-Str svc.host)
        |> map-assoc "port" (Json-Num (int-to-float svc.port))
        |> map-assoc "replicas" (Json-Num (int-to-float replicas))
)

service-to-nix = replicas svc ->
    "  \"#{svc.name}\" = { host = \"#{svc.host}\"; port = #{to-string svc.port}; replicas = #{to-string replicas}; };"

render-config = raw-csv base-json -> {
    base = match parse base-json {
        | Ok j  -> j
        | Err e -> raise (Bad-Base-Json e)
    }
    env-name = match get-field "env" base |> option-and-then as-string {
        | Some s -> s
        | None   -> "dev"
    }
    replicas: Int = match env-name {
        | 'prod'    -> tier-replicas 'prod'
        | 'staging' -> tier-replicas 'staging'
        | _         -> tier-replicas 'dev'
    }
    svcs = parse-csv-rows raw-csv |> map build-service
    json-doc = Json-Obj (
        map-empty ()
            |> map-assoc "env" (Json-Str env-name)
            |> map-assoc "services" (Json-Arr (map (service-to-json replicas) svcs))
    )
    nix-body = map (service-to-nix replicas) svcs |> str-join "\n"
    nix-doc = "{\n  env = \"#{env-name}\";\n#{nix-body}\n}"
    {
        json: stringify-pretty json-doc,
        nix: nix-doc,
        service-count: count svcs,
        replicas: replicas,
    }
}

sample-csv = Q:to/CSV/
    name,host,port
    api,api.internal,8080
    metrics,prom.internal,9090
    CSV

sample-base = Q{{"env":"prod","owner":"ops"}}

render-config sample-csv sample-base

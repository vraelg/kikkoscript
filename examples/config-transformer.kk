; Example 1: Pure-KikkoScript CSV + JSON + Nix Configuration Transformer
;
; Demonstrates:
; - Pure-`.kk` lazy `std.json` parsing & serialization (zero external deps)
; - Pure-`.kk` CSV parsing without bloating the language prelude
; - Declared nominal `record`s with Nickel-style `where` boundary contracts
; - Castagna `[&]` singleton tier dispatch (`'prod' | 'staging' | 'dev'`)
; - Emitting both canonical JSON and declarative Nix attrset output

use std.json.{ parse, stringify-pretty, get-field, as-string, as-num }

type Port = Int where (p -> p >= 1 and p <= 65535)
type Host-Name = String where /^ <[a..z0..9.-]>+ $/

record Service-Spec = {
    name :: String,
    host :: Host-Name,
    port :: Port,
}

record Transformed-Config = {
    json :: String,
    nix :: String,
    service-count :: Int,
    replicas :: Int,
}

tier-replicas :: [&] ('prod' -> 3) ('staging' -> 2) ('dev' -> 1)
tier-replicas = tier -> match tier do
    | 'prod'    -> 3
    | 'staging' -> 2
    | 'dev'     -> 1
end

parse-csv-rows = raw -> do
    lines = str-split "\n" (str-trim raw)
        |> map str-trim
        |> filter (line -> str-len line > 0)
    match lines do
        | [] -> []
        | [_, ..rows] -> map (row -> str-split "," row |> map str-trim) rows
    end
end

build-service = row -> match row do
    | [name, raw-host, raw-port] -> do
        host :: Host-Name = raw-host
        port :: Port = match parse-int raw-port do
            | Ok p  -> p
            | Err _ -> raise :config/invalid-port raw-port
        end
        Service-Spec { name = name, host = host, port = port }
    end
    | _ -> raise :config/malformed-csv-row row
end

service-to-json = replicas svc -> Json-Obj {
    "name" (Json-Str svc.name)
    "host" (Json-Str svc.host)
    "port" (Json-Num (int-to-float svc.port))
    "replicas" (Json-Num (int-to-float replicas))
}

service-to-nix = replicas svc ->
    "  \"${svc.name}\" = { host = \"${svc.host}\"; port = ${to-string svc.port}; replicas = ${to-string replicas}; };"

render-config = raw-csv base-json -> do
    base = match parse base-json do
        | Ok j  -> j
        | Err e -> raise :config/bad-base-json e
    end
    env-name = match get-field "env" base |> option-and-then as-string do
        | Some s -> s
        | None   -> "dev"
    end
    replicas :: Int = match env-name do
        | 'prod'    -> tier-replicas 'prod'
        | 'staging' -> tier-replicas 'staging'
        | _         -> tier-replicas 'dev'
    end
    svcs = parse-csv-rows raw-csv |> map build-service
    json-doc = Json-Obj {
        "env" (Json-Str env-name)
        "services" (Json-Arr (map (service-to-json replicas) svcs))
    }
    nix-body = map (service-to-nix replicas) svcs |> str-join "\n"
    nix-doc = "{\n  env = \"${env-name}\";\n${nix-body}\n}"
    Transformed-Config {
        json = stringify-pretty json-doc,
        nix = nix-doc,
        service-count = count svcs,
        replicas = replicas,
    }
end

sample-csv = '''
    name,host,port
    api,api.internal,8080
    metrics,prom.internal,9090
    '''

sample-base = '{"env":"prod","owner":"ops"}'

render-config sample-csv sample-base

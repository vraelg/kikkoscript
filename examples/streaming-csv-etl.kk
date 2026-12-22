; Consumer 4a (Wave 7, Stage-3 Exp #12): Streaming RFC 4180 CSV ETL & Exact-Rat Ledger
;
; Demonstrates:
; - Wave 6 Raku S05 grammar with `'"' ~ '"'` goal-matching for RFC 4180 quoted
;   CSV fields (giving `FAILGOAL` diagnostics on unclosed quotes) and `&`/`&&`
;   conjunction for SKU validation (with `std.spec.one-of-spec` for currency).
; - Exact `Rat` financial arithmetic + custom `impl Arith for Ledger-Totals`.
; - Zero-allocation single-pass `std.stream` transducers (`keeping`, `mapping`,
;   `dedupe`, `chunk`, `then-flow`, `sink-both`, `to-sum`, `to-count`).
; - `std.spec` validation, `:skip-row` / `:use-value` condition restarts,
;   `collect-warnings` outlier detection, and canonical `std.ii` output.

use std.grammar.{ parse-with-result-map }
use std.ii.{ stringify-pretty }
use std.spec.{ matching, spec-all, spec-by, one-of-spec, validate, explain-str }
use std.stream.{
    collect, keeping, mapping, dedupe, chunk, then-flow,
    sink-both, to-sum, to-count,
}

record Ledger-Totals = {
    gross :: Rat,
    tax :: Rat,
    net :: Rat,
    units :: Int,
}

impl Arith for Ledger-Totals do
    zero = Ledger-Totals { gross = 0.0, tax = 0.0, net = 0.0, units = 0 }
    one = Ledger-Totals { gross = 1.0, tax = 1.0, net = 1.0, units = 1 }
    add = a b -> Ledger-Totals {
        gross = a.gross + b.gross,
        tax = a.tax + b.tax,
        net = a.net + b.net,
        units = a.units + b.units,
    }
    sub = a b -> Ledger-Totals {
        gross = a.gross - b.gross,
        tax = a.tax - b.tax,
        net = a.net - b.net,
        units = a.units - b.units,
    }
    mul = a b -> Ledger-Totals {
        gross = a.gross * b.gross,
        tax = a.tax * b.tax,
        net = a.net * b.net,
        units = a.units * b.units,
    }
end

impl To-String for Ledger-Totals do
    to-string = t -> "Ledger(units=${t.units}, gross=${t.gross}, tax=${t.tax}, net=${t.net})"
end

record Csv-Order = {
    sku :: String,
    merchant :: String,
    currency :: String,
    qty :: Int,
    unit-price :: Rat,
    tax-rate :: Rat,
}

record Etl-Summary = {
    accepted-rows :: Int,
    skipped-rows :: Int,
    outlier-warnings :: Int,
    batch-count :: Int,
    totals :: Ledger-Totals,
    totals-str :: String,
    per-currency-gross :: Map[String, Rat],
    ii-report :: String,
}

; RFC 4180 CSV row grammar using Wave 6 `~` goal matching on quoted fields.
grammar Csv-Row-Grammar do
    token TOP { ^ <field>+ % ',' $ }
    token field { <quoted> | <bare> }
    token quoted { '"' ~ '"' <quoted-body> }
    token quoted-body { [ '""' | <-["]> ]* }
    token bare { <-[,\n\r"]>* }
end

; SKU validator grammar exercising Wave 6 `&` and `&&` conjunction:
; 2..4 uppercase letters + '-' + 4 digits, at least one non-zero digit in the
; numeric suffix (rejects `KK-0000`), and not using the reserved `TEST-` prefix.
grammar Sku-Grammar do
    token TOP { ^ <sku> $ }
    token sku { <[A..Z]> ** 2..4 '-' <digit> ** 4 & <[A..Z]>+ '-' '0'* <[1..9]> <[0..9]>* && <!before 'TEST-'> <[A..Z0..9-]>+ }
end

parse-csv-line :: String -> Result[List[String], Parse-Error]
parse-csv-line = line -> do
    unquote = raw -> do
        inner = str-slice 1 (str-len raw - 1) raw
        str-replace "\"\"" "\"" inner
    end
    actions = {
        "quoted" (ctx -> [unquote ctx.text])
        "bare" (ctx -> [str-trim ctx.text])
        "field" (ctx -> match ctx.children-made do
            | [(_, xs), .._] -> xs
            | [] -> [""]
        end)
        "TOP" (ctx -> match map-get "field" ctx.made do
            | Some parts -> concat parts
            | None -> []
        end)
    }
    parse-with-result-map Csv-Row-Grammar "TOP" actions (_ -> []) line
end

sku-valid = s -> is-ok (grammar-parse-result Sku-Grammar "TOP" s)

order-spec = spec-all :etl/order [
    spec-by :order/sku .sku (matching :order/sku-fmt "SKU format" sku-valid),
    spec-by :order/currency .currency (one-of-spec :order/currency-code "ISO currency" #{"USD", "EUR", "JPY"}),
    spec-by :order/qty .qty (matching :order/qty-pos "positive quantity" (q -> q > 0 and q <= 10000)),
    spec-by :order/unit-price .unit-price (matching :order/price-pos "positive unit price" (p -> p > 0.0)),
    spec-by :order/tax-rate .tax-rate (matching :order/tax-range "tax rate 0..1" (r -> r >= 0.0 and r <= 1.0)),
]

decode-order-row = (line-no, line) -> do
    on-restart do
        | :skip-row () -> None
        | :use-value replacement -> Some replacement
    end
    match parse-csv-line line do
        | Err pe -> raise :etl/bad-row (line-no, pe.message)
        | Ok cols -> match cols do
            | [sku, merchant, currency, qty-s, price-s, tax-s] -> match (parse-int qty-s, parse-rat price-s, parse-rat tax-s) do
                | (Ok qty, Ok price, Ok tax-rate) -> do
                    ord = Csv-Order {
                        sku = sku,
                        merchant = merchant,
                        currency = currency,
                        qty = qty,
                        unit-price = price,
                        tax-rate = tax-rate,
                    }
                    match validate order-spec ord do
                        | Ok valid -> Some valid
                        | Err _ -> raise :etl/bad-row (line-no, explain-str order-spec ord)
                    end
                end
                | _ -> raise :etl/bad-row (line-no, "invalid numeric column")
            end
            | _ -> raise :etl/bad-row (line-no, "expected 6 columns")
        end
    end
end

order-to-totals = ord -> do
    gross = (rat-from-int ord.qty) * ord.unit-price
    tax = gross * ord.tax-rate
    Ledger-Totals {
        gross = gross,
        tax = tax,
        net = gross + tax,
        units = ord.qty,
    }
end

run-csv-etl :: String -> Etl-Summary
run-csv-etl = raw-csv -> do
    all-lines = str-lines (str-trim raw-csv)
    data-lines = match all-lines do
        | [] -> []
        | [_header, ..rows] -> rows
    end
    numbered = enumerate-from 2 data-lines

    ; Track skipped rows via pure condition handler invoking `:skip-row` restart.
    ((parsed-rows, skipped), warnings) = collect-warnings (-> do
        run-state 0 (-> map ((line-no, line) -> do
            on-raise err do
                | (:etl/bad-row, _) -> do
                    modify-state (n -> n + 1)
                    err.restart :skip-row ()
                end
            end
            res = decode-order-row (line-no, line)
            match res do
                | Some ord -> do
                    line-gross = (rat-from-int ord.qty) * ord.unit-price
                    when (line-gross >= 500.0) do
                        warn :etl/high-value-order (line-no, ord.sku, line-gross)
                    end
                    Some ord
                end
                | None -> None
            end
        end) numbered)
    end)

    ; Single-pass `std.stream` pipeline: keep valid rows, dedupe consecutive exact duplicates,
    ; compute totals + accepted count + currency breakdown + 2-row chunk count in one pass.
    xform = keeping identity |> then-flow dedupe
    currency-sink = Sink {
        init = -> {},
        step = acc ord -> do
            g = (rat-from-int ord.qty) * ord.unit-price
            prev = map-get-or ord.currency 0.0 acc
            Continue (map-assoc ord.currency (prev + g) acc)
        end,
        complete = identity,
    }
    ((totals, accepted-n), (per-ccy, batches)) = collect (
        sink-both
        (sink-both (mapping order-to-totals to-sum) to-count)
        (sink-both currency-sink (chunk 2 to-count))
    ) xform parsed-rows

    ii-doc = II-Map {
        (II-Keyword :etl/accepted) (II-Int accepted-n)
        (II-Keyword :etl/skipped) (II-Int skipped)
        (II-Keyword :etl/units) (II-Int totals.units)
        (II-Keyword :etl/gross) (II-Rat totals.gross)
        (II-Keyword :etl/tax) (II-Rat totals.tax)
        (II-Keyword :etl/net) (II-Rat totals.net)
    }

    Etl-Summary {
        accepted-rows = accepted-n,
        skipped-rows = skipped,
        outlier-warnings = count warnings,
        batch-count = batches,
        totals = totals,
        totals-str = to-string totals,
        per-currency-gross = per-ccy,
        ii-report = stringify-pretty ii-doc,
    }
end

sample-csv = '''
    sku,merchant,currency,qty,unit_price,tax_rate
    KK-1001,"Acme, ""Tokyo"" Labs",USD,3,19.99,0.10
    KK-1001,"Acme, ""Tokyo"" Labs",USD,3,19.99,0.10
    BADSKU,Broken Co,USD,1,5.00,0.05
    SRV-2048,"Kikko Cloud, Inc.",EUR,10,65.50,0.20
    OPS-9001,"Unclosed quote,USD,2,10.00,0.10
    DB-4096,Kyoto Data,JPY,4,12.25,0.08
    '''

mod do
    @pub { run-etl, parse-line, sample }
    run-etl = raw -> run-csv-etl raw
    parse-line = line -> parse-csv-line line
    sample = sample-csv
end

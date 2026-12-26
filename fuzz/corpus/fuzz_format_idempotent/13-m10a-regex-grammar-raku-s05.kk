use std.fmt.{ transfer-case }

grammar Base-Rx do
    token ws { <[\ \t]>+ }
    token quoted($q) { $q <-[\n]>* $q }
end

grammar Raku-S05 do
    ..Base-Rx
    proto token tok { <*> }
    multi token tok:sym<word> { <alpha>+ }
    multi token tok:sym('->') { '->' }
    rule pair { (<alpha>+) '-' $0 }
    rule opt-pair { (<alpha>+)? ':' (<digit>+) '-' $1 }
    rule qstr { <quoted("'")> }
end

rx-ci = regex-compile ":i straße"
m-ci = match rx-ci do
    | Ok r -> is-some (regex-match r "STRASSE")
    | Err _ -> false
end
rx-at = regex-compile ":a <digit>+"
m-at = match rx-at do
    | Ok r -> (
        is-some (regex-match-at r 3 "ab:42"),
        is-some (regex-match-from r 2 "ab:42"),
    )
    | Err _ -> (false, false)
end
tc = regex-replace-with /:i foo/ (m -> transfer-case m.text "bar") "FOO Foo foo"
(
    is-ok (grammar-parse-result Raku-S05 "pair" "ab-ab"),
    is-ok (grammar-parse-result Raku-S05 "opt-pair" ":99-99"),
    is-ok (grammar-parse-result Raku-S05 "qstr" "'hi'"),
    m-ci,
    m-at,
    tc,
)

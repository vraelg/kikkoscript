grammar Expr do
    ;; Raku S05 conjunction (& / &&) and goal-matching (~)
    rule top { '(' ~ ')' [ <ident> & <[a..z]>+ ] }
    token ident { <[a..z0..9_]>+ }
end
(is-ok (grammar-parse-result Expr "top" "(hello)"), is-ok (grammar-parse-result Expr "top" "(123)"))

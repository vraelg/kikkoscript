type Bool =
    | True
    | False

use Bool.{..}

type Option =
    T =>
    | Some T
    | None

use Option.{..}

type Result =
    T E =>
    | Ok T
    | Err E

compiler = mod {
    # TODO: how to link Spans to Sources?
    Span = {
        source: Nat
        offset: Nat
        length: Nat
    }

    Spanned = T => {
        item: T
        span: Span
    }

    Token-Trees = [Spanned Token-Tree]

    Token-Tree =
        # Grouping
        | Block = [Spanned Token-Trees]
        | List = Token-Trees
        | Form = Token-Trees
        # Leafs
        | Iden = String
        | Label = String
        | Op = String
        | Lit = Lit

    Lit =
        | Nat
        | Float
        | Integer
        | String
        | Label = (Nat, Lit)
        | ()
        | Bool
}

use compiler.{..}

macro do-twice = token-tree -> {
    Spanned {
        item: Token-Tree.Block [
            token-tree,
            token-tree,
        ]
        span: token-tree.span,
    }
}

macro quote = token-tree -> {
    use Token-Tree.{..}

    match token-tree.item
        | Block expressions -> {}
        | List tree
        | Form tree
        | Iden iden
        | Label label
        | Op op -> Token-Tree.Group [
            Token-Tree.Iden "Token-Tree.Op",
            Token-Tree.Lit (Lit op),
        ]
        | Lit lit -> Token-Tree.Group [
            Token-Tree.Iden "Token-Tree.Lit",
            Token-Tree.Lit (Lit lit),
        ]
}

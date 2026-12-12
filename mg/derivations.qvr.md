# Checking a derivation

Two lexical entries can share a pronunciation while differing in their features,
as with silent heads that project different categories. A leaf identifies an
entry by its zero-based index in the finite lexicon. In `Join`, the selector is
the first argument regardless of its surface position. In `Attract`, the index
picks the matching chain to move.

```qvr
import mg.chains as M
import std.data as D
open M

export family Entry : Type
    constructor Item : String * Stack -> Entry

#! Leaves index the lexicon, and internal nodes record whatever the rule
#! requires beyond the information recoverable from its daughters. Tree.fold
#! allows independent interpretations of a single proof.
export family Tree : Type deriving (Eq, Fold)
    constructor Leaf : Int -> Tree
    constructor Join : Pronunciation * Tree * Tree -> Tree
    constructor Attract : Int * Pronunciation * Tree -> Tree
```

## One grammar for the entire tree

Each node applies [the chain operations](chains.qvr.md) to the results of
interpreting its daughters under a single grammar. A derivation thus uses the
same order conditions for each application of Merge. Use `derive` to inspect a
partial expression and `realize` to check convergence at the designated start
category. Other interpretations of the same tree can be defined with
`Tree.fold`. [Proof-checking tests](examples/conformance.qvr.md#proof-checking)

```qvr
export define derive(rules : Rules, lexicon : D.List[Entry], proof : Tree) : D.Option[Expression] !{} =
    case proof
        Leaf(index) =>
            let found <- D.nth[Entry](lexicon, index)
            case found
                D.Some(Item(text, features)) =>
                    lexical(text, features)
                _ =>
                    return D.None
        Join(spell, selector, selected) =>
            let head <- derive(rules, lexicon, selector)
            let arg <- derive(rules, lexicon, selected)
            merge(rules, spell, head, arg)
        Attract(which, spell, subtree) =>
            let phrase <- derive(rules, lexicon, subtree)
            move_at(rules, phrase, which, spell)

export define realize(rules : Rules, lexicon : D.List[Entry], start : String, proof : Tree) : D.Option[String] !{} =
    let result <- derive(rules, lexicon, proof)
    complete(start, result)
```

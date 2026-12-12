# Feature sequences

To use this notation, import `mg.notation as N` and open the features with
`open notation N.Features`. A head quoted as `[| ="d" +"wh" "c" |]` selects a
`d` and attracts a wh phrase before projecting `c`. A moving argument might bear
`[| "d" -"case" -"wh" |]`. The grammar uses string literals to distinguish
features. [A lexicon written in feature notation](examples/notation.qvr.md)

```qvr
import mg.chains as M
import std.data as D

export syntax Sequence
    sorts
        Term : object
        Name : data
    constructors
        Base : Name -> Term
        Select : Name, Term -> Term
        Left : Name, Term -> Term
        Right : Name, Term -> Term
        Strong : Name, Term -> Term
        Weak : Name, Term -> Term
        Via : Name, Term -> Term
        Negative : Term, Name -> Term
```

## Reading direction and polarity

An equals sign leaves the direction of selection to the grammar, while an arrow
specifies which side of the selector the selected phrase occupies. A plus sign
indicates overt attraction and `~+` covert attraction. Appending a question
mark, as in `+"wh"?`, introduces an intermediate landing site at which the
licensee remains available for further movement. A minus feature associates more
tightly with the category to its left than does any positive feature.

```qvr
export notation Features for Sequence
    category : n => Base(n)
    structural : "=" n " " R => Select(n, R)
    before : "←" n " " R => Left(n, R)
    after : "→" n " " R => Right(n, R)
    overt : "+" n " " R => Strong(n, R)
    covert : "~+" n " " R => Weak(n, R)
    cyclic : "+" n "? " R => Via(n, R)
    licensee : R " -" n => Negative(R, n)
    licensee > structural
    structural = before
    structural = after
    structural = overt
    structural = covert
    structural = cyclic
```

## Checking a quotation

A category can bear arbitrarily many licensees. Parentheses that place a minus
feature outside a selector or licensor make the check fail, since accepting that
order would require moving a feature. A well-formed quotation returns a `Stack`
that can be passed directly to the [chain
operations](chains.qvr.md#structure-building-features-and-subcategories).

```qvr
export define stack(term : Sequence.Term) : D.Option[M.Stack] !{} =
    read(term, M.End)

define read(term : Sequence.Term, tail : M.Tail) : D.Option[M.Stack] !{} =
    case (term, tail)
        (Base(n), _) =>
            return D.Some(M.Cat(n, tail))
        (Negative(rest, name), _) =>
            read(rest, M.Lce(name, tail))
        (Select(n, rest), M.End) =>
            select_side(M.ByStatus, n, rest)
        (Left(n, rest), M.End) =>
            select_side(M.OnLeft, n, rest)
        (Right(n, rest), M.End) =>
            select_side(M.OnRight, n, rest)
        (Strong(n, rest), M.End) =>
            license(M.Overt, n, rest)
        (Weak(n, rest), M.End) =>
            license(M.Covert, n, rest)
        (Via(n, rest), M.End) =>
            let checked <- stack(rest)
            case checked
                D.Some(features) =>
                    return D.Some(M.Cycle(n, features))
                _ =>
                    return D.None
        _ =>
            return D.None

define select_side(side : M.Side, name : String, rest : Sequence.Term) : D.Option[M.Stack] !{} =
    let checked <- stack(rest)
    case checked
        D.Some(features) =>
            return D.Some(M.Sel(side, M.Separate, name, features))
        _ =>
            return D.None

define license(strength : M.Strength, name : String, rest : Sequence.Term) : D.Option[M.Stack] !{} =
    let checked <- stack(rest)
    case checked
        D.Some(features) =>
            return D.Some(M.Lic(strength, name, features))
        _ =>
            return D.None

export define lexical(text : String, term : Sequence.Term) : D.Option[M.Expression] !{} =
    let checked <- stack(term)
    case checked
        D.Some(features) =>
            M.lexical(text, features)
        _ =>
            return D.None
```

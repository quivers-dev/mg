# Coordination and across-the-board movement

In across-the-board (ATB) movement, a single overt phrase corresponds to a gap
in each conjunct. Following [Torr and Stabler (2016), §4.1 and appendix
B](https://aclanthology.org/W16-3301/), coordination requires the two mover
stores to match in full, though a subset suffices for an ordinary specifier. The
[chart](chart.qvr.md) requires the gaps to share an interval. Here the chains
must agree in their remaining features and have compatible case valuations.

```qvr
import mg.chains as M
import std.data as D
open M

export family Coordination : Type
    constructor Phrasal : Coordination
    constructor Excorporating : Coordination
```

## Phrasal and head movement

Each conjunct must have checked its own licensees, and their stores must agree
up to permutation. A mover in the left conjunct whose pronunciation is fixed
would already have made its contribution to the string, so coordination cannot
discard it. Under excorporation, the right conjunct's head remains available for
subsequent head movement, while its counterpart in the left conjunct drops out,
as in figure 13. [Across-the-board extraction
tests](examples/conformance.qvr.md#across-the-board-extraction)

```qvr
#! A coordinator can select two phrases of one type and project another. The
#! conjuncts themselves cannot move, and their movers must correspond one to
#! one, matching the entire unconsumed suffix of each chain.
export define coordinate(rules : Rules, kind : Coordination, word : String, category : String, result : String, left : D.Option[Expression], right : D.Option[Expression]) : D.Option[Expression] !{} =
    case (left, right)
        (D.Some(Expr(l_simple, l, Cat(x, End), xs)), D.Some(Expr(r_simple, r, Cat(y, End), ys))) if x == category && y == category =>
            let ok <- shared(ys, xs, true)
            if ok then
                case kind
                    Phrasal =>
                        let a <- surface(l)
                        let b <- surface(r)
                        derived(rules, Parts(a, word, b), Cat(result, End), ys)
                    Excorporating if rules.heads && not (l_simple || r_simple) =>
                        let Parts(ll, _, lr) = l
                        let Parts(rl, head, rr) = r
                        derived(rules, Parts(ll + lr, head, word + rl + rr), Cat(result, End), ys)
                    _ =>
                        return D.None
            else
                return D.None
        _ =>
            return D.None
```

## Unsaturated lexical heads

In figure 14 of appendix C, the two heads contribute a single list of
requirements. Comparing their full stacks before coordination excludes a
transitive and an intransitive verb, for instance. The coordinated verb is
derived, so structural selection places its next argument on the left. To place
an object on the right, use `Flexible` with a rightward selector. [Coordination
of lexical verbs](examples/conformance.qvr.md#a-shared-subcategorization-frame)

```qvr
#! Saturating the types of both lexical heads while checking the coordinator’s
#! requirements gives the result a single shared valency.
export define lexical_heads(rules : Rules, word : String, left : D.Option[Expression], right : D.Option[Expression]) : D.Option[Expression] !{} =
    case (left, right)
        (D.Some(Expr(true, l, x, D.Nil)), D.Some(Expr(true, r, y, D.Nil))) =>
            let same <- Stack.eq(x, y)
            let categorial <- has_category(x)
            if same && categorial then
                let first <- surface(l)
                let second <- surface(r)
                derived(rules, Parts(first, word, second), x, D.Nil)
            else
                return D.None
        _ =>
            return D.None
where
    define has_category(features : Stack) : Bool !{} =
        case features
            Cat(_, _) =>
                return true
            Sel(_, _, _, tail) =>
                has_category(tail)
            Lic(_, _, tail) =>
                has_category(tail)
            Valued(_, _, tail) =>
                has_category(tail)
            Temporary(_, _, tail) =>
                has_category(tail)
            Cycle(_, tail) =>
                has_category(tail)
            _ =>
                return false
```

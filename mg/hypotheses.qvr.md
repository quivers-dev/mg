# Missing expressions

A single phrase can fill two gaps when the missing expressions agree both in
type and in the features they have checked. A *hypothesis* records the selected
category, the original licensees, and the suffix that remains unchecked. A
silent lexical entry contributes the same empty yield, though only a hypothesis
can unify with another gap. [Kobele (2008), §2 and figures
2–3](https://aclanthology.org/W08-2315/)

## Introducing a hypothesis

To make a hypothesis and an overt mover compete for the same slot whenever their
exposed licensees match, use `Capacity(1)`. The second argument of `assume` is
the selector, which checks the category by ordinary Merge, subject to the
direction of selection and the specifier condition. Since the selected phrase is
missing, it cannot contribute a head for incorporation.

```qvr
import mg.chains as M
import std.data as D
open M

export define assume(rules : Rules, selector : D.Option[Expression], category : String, initial : Tail) : D.Option[Expression] !{} =
    case (rules.locality, selector, initial)
        (Capacity(1), D.Some(Expr(_, _, Sel(_, Separate, _, _), _)), Lce(_, _)) =>
            let gap <- lexical("", Cat(category, Hypothesis(category, initial, initial)))
            merge(rules, Pending, selector, gap)
        _ =>
            return D.None
```

## Discharging a hypothesis

An intermediate Move shortens the unchecked suffix. At the final licensee, a
filler with an empty mover store must match both the category and the original
sequence of licensees, including any already checked by intermediate movement.
The [chain
tests](examples/conformance.qvr.md#identifying-two-missing-expressions) hold the
final licensee fixed while varying the earlier history of the gap. [Slash
features in the chart](chart.qvr.md#slash-features)

```qvr
export define discharge(rules : Rules, tree : D.Option[Expression], filler : D.Option[Expression]) : D.Option[Expression] !{} =
    case (rules.locality, tree, filler)
        (Capacity(1), D.Some(Expr(false, parts, Lic(Overt, f, rest), xs)), D.Some(Expr(_, material, Cat(category, original), D.Nil))) =>
            let final = Lce(f, End)
            let target = Hypothesis(category, original, final)
            let found <- extract(target, 0, true, xs)
            case found
                D.Some((Waiting(Pending, "", _), others)) =>
                    let text <- surface(material)
                    let overt = Waiting(Pending, text, final)
                    let ready <- derived(rules, parts, Lic(Overt, f, rest), D.Cons(overt, others))
                    move(rules, ready)
                _ =>
                    return D.None
        _ =>
            return D.None
```

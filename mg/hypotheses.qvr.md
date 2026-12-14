# Missing expressions

In (1), one wh phrase corresponds to a gap in each conjunct.

1. *Who did Jo praise and Bo criticize?*

If each gap were a separate mover, the two would compete for the single wh
licensor of the clause, in violation of the Shortest Move Constraint, and each
would have to be pronounced. [Kobele (2008, §2 and Figures 2–3)](https://aclanthology.org/W08-2315/)
proposes that a gap is instead an *assumption*: the derivation proceeds as
though an expression of the required type were present, and the assumption is
discharged later by an expression that is. Two assumptions of the same type
can then be identified, so that a single phrase fills both gaps.

This module provides the two operations on such assumptions for the
[chain operations](chains.qvr.md): `assume` introduces a hypothesis and
`discharge` replaces it with a filler. A *hypothesis* is a chain with an empty
string whose `Tail` is `Hypothesis(d, υ, δ)`, recording the category $d$ that
was selected, the licensees $\upsilon$ that the missing expression had when it
was assumed, and the suffix $\delta$ of $\upsilon$ that remains unchecked. A
silent lexical item contributes the same empty string, but only a hypothesis
can be identified with another gap.

## Introducing a hypothesis

Writing $[d, \upsilon]\,\delta$ for the tail of a hypothesis, `assume` checks a
selector against a category that nothing overt supplies:

$$
\frac{\langle s \cdot {=}d\,\gamma,\ \mu \rangle}
     {\langle s : \gamma,\ (\epsilon : [d, \upsilon]\,\upsilon),\ \mu \rangle}
\quad (\upsilon \neq \epsilon)
$$

The rule is ordinary [Merge](chains.qvr.md#merge) with a silent expression of
category $d$, and so it is subject to the direction of selection and to the
extraction policy of the selector. Since the selected phrase is missing, it
has no head to incorporate, and a selector marked for incorporation is
rejected.

The operation is defined only under `Capacity(1)`. Under that setting a
hypothesis and an overt mover compete for the same slot whenever their exposed
licensees match, and so the derivation is excluded instead of the two being
identified. This is the behavior that the analysis requires, since a gap can
be identified only with another gap.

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

An intermediate Move shortens $\delta$ and leaves the type $[d, \upsilon]$
intact. When the hypothesis exposes its last licensee, `discharge` supplies
the filler:

$$
\frac{\langle s : {+}f\,\gamma,\ \mu,\ (\epsilon : [d, \upsilon]\,{-}f),\ \mu' \rangle \qquad \langle t \cdot d\,\upsilon \rangle}
     {\langle t\,s : \gamma,\ \mu,\ \mu' \rangle}
$$

The filler must have an empty store, the category $d$, and exactly the
licensees $\upsilon$, including any that the hypothesis has already checked by
intermediate movement. It is the hypothesis, and not the filler, that has
moved through those positions. Internally, `discharge` replaces the hypothesis
with an overt chain bearing the last licensee and applies
[`move`](chains.qvr.md#move), so the filler lands where any mover would.

Identification of two hypotheses happens when stores are combined, under the
`Transparent` policy of
[`inherit_movers`](chains.qvr.md#extraction-across-a-boundary) and in
[coordination](coordination.qvr.md), and only for hypotheses that are equal in
type and in remaining licensees. The
[chain tests](examples/conformance.qvr.md#identifying-two-missing-expressions)
hold the final licensee fixed while varying the earlier history of each gap,
and the [tests of the analysis of control](examples/conformance.qvr.md#identifying-hypotheses-at-ordinary-merge)
show that a gap and an actual mover never unify.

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

For the same analysis stated over input positions, see
[slash features in the chart](chart.qvr.md#slash-features). Hypotheses are
introduced by `assume` and not by a lexical entry, and so they fall outside
the [`Tree`](derivations.qvr.md) type of explicit proofs.

## References

- Kobele, G. M. (2008). Across-the-board extraction in minimalist grammars. *Proceedings of the Ninth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+9)*, 113–120. [aclanthology.org/W08-2315](https://aclanthology.org/W08-2315/)

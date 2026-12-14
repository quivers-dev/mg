# Coordination and across-the-board movement

In across-the-board (ATB) movement, a single overt phrase corresponds to a gap
in each conjunct, as with *who* in (1).

1. *Who did Jo praise and Bo criticize?*

Each conjunct is a clause from which a wh phrase is moving, and so each has a
wh chain in its store. Combining the two stores unchanged would produce two
chains that compete for one licensor, in violation of the
[Shortest Move Constraint](chains.qvr.md#locality), and would pronounce the
wh phrase twice. Following
[Torr & Stabler (2016, §4.1 and Appendix B)](https://aclanthology.org/W16-3301/),
coordination instead identifies the chains of the two conjuncts with one
another and keeps one copy of each.

This module provides that operation for the [chain operations](chains.qvr.md),
in a phrasal form and in a form that also coordinates under head movement,
together with coordination of unsaturated lexical heads.

```qvr
import mg.chains as M
import std.data as D
open M

export family Coordination : Type
    constructor Phrasal : Coordination
    constructor Excorporating : Coordination
```

## Phrasal and head movement

Let the conjuncts be $\langle s \cdot f,\ \mu \rangle$ and
$\langle t \cdot f,\ \nu \rangle$, each of category $f$ with no licensees of
its own, and let $\mu \cong \nu$ hold when there is a bijection between the
chains of $\mu$ and those of $\nu$ that pairs each chain with one having the
same remaining licensees and a
[compatible record of case valuation](chains.qvr.md#case-valuation). Phrasal
coordination with the coordinator $\kappa$ is then

$$
\frac{\langle s \cdot f,\ \mu \rangle \qquad \langle t \cdot f,\ \nu \rangle}
     {\langle s\,\kappa\,t : g,\ \nu \rangle}
\quad (\mu \cong \nu)
$$

where $g$ is the category that the coordinator projects. The conjuncts
themselves cannot move, since neither has a licensee, and the stores must
match in full: a specifier can share a subset of its governor's chains under
the `Shared` policy of
[`inherit_movers`](chains.qvr.md#extraction-across-a-boundary), but a conjunct
cannot contain a mover that its partner lacks. A chain of the left conjunct
whose pronunciation is already fixed has made its contribution to the string
and cannot be identified with another.

The comparison here uses features and valuations, since the chain operations
have no positions to compare. The [chart](chart.qvr.md#adjuncts-and-conjuncts)
instead requires the two gaps to share an interval of the input.

Under `Excorporating`, which requires head movement to be enabled and both
conjuncts to be derived, the head of the right conjunct remains available for
later incorporation by a higher head, while its counterpart in the left
conjunct drops out, as in Torr & Stabler's Figure 13. If the conjuncts have
the yields $(l, h, r)$ and $(l', h', r')$, the result has the yield

$$
(l\,r,\ h',\ \kappa\,l'\,r') ,
$$

so that one head stands for both conjuncts just as one phrase does under ATB
phrasal movement. The
[extraction tests](examples/conformance.qvr.md#across-the-board-extraction)
remove a gap, change an exposed feature, and add a licensee to show that each
blocks identification.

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

Two verbs can also be coordinated before either has combined with an
argument, as in (2), where *praised* and *criticized* share both a subject and
an object.

2. *Jo praised and criticized Bo.*

In the analysis of Torr & Stabler's Appendix C (Figure 14), the two heads
contribute a single list of requirements. The operation `lexical_heads` thus
requires the two lexical expressions to have identical feature sequences and
returns an expression with that sequence and the yield of the coordinated
string. Comparing the full sequences excludes coordination of a transitive
with an intransitive verb, for instance, or of two verbs that select in
different directions.

The coordinated verb is a derived expression. Under structural selection its
next argument thus merges on the left, and to place an object on the
right the grammar needs `Flexible` order with a rightward selector, as in the
[shared-frame tests](examples/conformance.qvr.md#a-shared-subcategorization-frame).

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

Coordination in this module is not driven by a selector on the coordinator,
and so it is not a step of the [`Tree`](derivations.qvr.md) proofs that the
[recognizer](recognizer.qvr.md) returns. For gaps treated as assumptions that
a filler discharges, which give a second route to ATB extraction, see
[missing expressions](hypotheses.qvr.md).

## References

- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

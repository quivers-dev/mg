# Third Merge and secondary roots

Merge and Move build one tree with one root. Some constructions appear to
involve two clauses that share a constituent without either containing the
other, as in the Horn amalgam in (1), where *cats* is at once the object of
*adores* and the predicate nominal of *I think it was*.

1. *Joscha adores I think it was cats.*

[Schneider (2023, §3 and Figure 2)](https://doi.org/10.7275/vdc6-2286) proposes
a third structure-building operation for minimalist grammars to derive such
structures. A derivation may contain a *secondary root* alongside its main
root, and Third Merge establishes a dependency between a selector in the main
clause and a nominal inside the secondary clause, termed the *pivot*.

This module implements an interpreter for derivations with one hidden pivot
and one linked pair. The special selector that Schneider writes $\#f$ is
`Seek(f, rest)`, and a category $f$ marked as a pivot, written $f\}$ followed
by its licensees, is `Pivot(f, tail)`. A single `Domain` governs a
derivation by naming the nominal category that pivots have and the clausal
start category. The operations use the `standard()`
[rules](chains.qvr.md#choosing-the-rules) throughout.

A `Root` is an expression together with two optional records: an `Anchor`,
which holds a pivot that has been hidden inside a secondary root, and a
`Pair`, which links a pivot that is moving to the host it came from. A
derivation converges only when both are absent, so a complete main clause
cannot be pronounced while a pivot is still hidden or a pair still awaits
reconnection.

```qvr
import mg.chains as M
import std.data as D
open M

#! A grammar designates one nominal category and one clausal start category.
export family Domain : Type
    constructor Categories : String * String -> Domain

export family Anchor : Type
    constructor Hidden : String * String * Tail * D.List[Mover] -> Anchor

export family Pair : Type
    constructor Bound : String * String * Tail * String * Tail -> Pair

export family Root : Type
    constructor Rooted : Expression * D.Option[Anchor] * D.Option[Pair] -> Root

define root(tree : D.Option[Expression], anchor : D.Option[Anchor], pair : D.Option[Pair]) : D.Option[Root] !{} =
    case tree
        D.Some(item) =>
            return D.Some(Rooted(item, anchor, pair))
        _ =>
            return D.None

export define word(text : String, stack : Stack) : D.Option[Root] !{} =
    let item <- lexical(text, stack)
    root(item, D.None, D.None)

#! Even a complete matrix head cannot converge while a pivot remains in a
#! secondary root or a pair awaits reintroduction.
export define finish(domain : Domain, tree : D.Option[Root]) : D.Option[String] !{} =
    let Categories(_, start) = domain
    case tree
        D.Some(Rooted(expression, D.None, D.None)) =>
            complete(start, D.Some(expression))
        _ =>
            return D.None
```

## Hiding a pivot

The secondary root begins when a lexical selector takes the pivot as its
complement. This step, Merge4 in Schneider's rules, checks the selector and
sets the pivot aside:

$$
\frac{\langle s :: {=}n\,\gamma \rangle \qquad \langle t \cdot n\}\,\delta,\ \nu \rangle}
     {\langle s : \gamma \rangle \ \text{with hidden pivot } (n, t, \delta, \nu)}
$$

The pivot's string $t$, its licensees $\delta$, and its movers $\nu$ are kept
in the anchor and are inaccessible to Merge and Move in the secondary root,
which can otherwise continue to grow: in (1), *was* hides *cats* and then
takes *it* as its subject. A root that carries an anchor can be selected by a
lexical head as a complement with no licensees, which passes the anchor up,
but it cannot be a specifier or a mover. At most one anchor and one pair can
be present in an expression.

```qvr
#! Merge4 makes the pivot and its movers inaccessible. Ordinary Merge can
#! propagate at most one inert pivot, and only in a nonmoving complement.
export define combine(domain : Domain, selector : D.Option[Root], selected : D.Option[Root]) : D.Option[Root] !{} =
    let Categories(nominal, start) = domain
    let rules <- standard()
    case (selector, selected)
        (D.Some(Rooted(Expr(true, parts, Sel(ByStatus, Separate, f, rest), D.Nil), D.None, D.None)), D.Some(Rooted(Expr(_, phrase, Pivot(x, tail), movers), D.None, D.None))) if f == x && x == nominal =>
            let text <- surface(phrase)
            let result <- derived(rules, parts, rest, D.Nil)
            root(result, D.Some(Hidden(x, text, tail, movers)), D.None)
        (D.Some(Rooted(Expr(simple, parts, Seek(f, rest), xs), anchor, pair)), D.Some(Rooted(other, hidden, D.None))) if f == nominal =>
            let head = Expr(simple, parts, Sel(ByStatus, Separate, f, rest), xs)
            connect(rules, nominal, start, head, anchor, pair, other, hidden)
        (D.Some(Rooted(head, anchor, pair)), D.Some(Rooted(arg, hidden, bound))) =>
            let Expr(simple, _, _, _) = head
            let Expr(_, _, features, _) = arg
            let combined <- merge(rules, Pending, D.Some(head), D.Some(arg))
            case (anchor, hidden, features)
                (D.None, D.Some(_), Cat(_, End)) if simple =>
                    propagate(combined, hidden, pair, bound)
                (_, D.None, _) =>
                    propagate(combined, anchor, pair, bound)
                _ =>
                    return D.None
        _ =>
            return D.None

define propagate(tree : D.Option[Expression], anchor : D.Option[Anchor], left : D.Option[Pair], right : D.Option[Pair]) : D.Option[Root] !{} =
    case (left, right)
        (D.None, _) =>
            root(tree, anchor, right)
        (_, D.None) =>
            root(tree, anchor, left)
        _ =>
            return D.None
```

## Connecting two roots

Third Merge applies when a head whose first feature is $\#n$ combines with a
root. The function `connect` distinguishes three configurations.

First, if the root is a bare pivot that has not been hidden, the operation
behaves as ordinary selection of a nominal. Second, if the root is a completed
secondary clause (its category is the start category, and neither it nor its
hidden pivot has licensees), the clause and the pivot are pronounced together
as one constituent, with the pivot last, and that constituent is selected as a
nominal. This is the amalgam: the string *I think it was cats* occupies the
position of the object of *adores*.

Third, if the hidden pivot has licensees, it must move, and the two roots are
linked instead of being pronounced together. The selector is checked, the
movers inside the pivot are released into the store of the main root, and a
`Pair` records the host (the secondary clause or nominal, with its own
category and licensees) and the pivot. The pivot's submovers thus become
available to licensors of the main clause while the pivot itself remains
bound, as the
[subextraction tests](examples/secondary.qvr.md#subextraction-from-a-pivot)
show.

```qvr
# The selector retains its lexical status and ordering. A bare nominal behaves
# like an ordinary argument, while a complete secondary clause containing a
# stationary pivot is pronounced as one constituent.
define connect(rules : Rules, nominal : String, start : String, head : Expression, anchor : D.Option[Anchor], pair : D.Option[Pair], other : Expression, hidden : D.Option[Anchor]) : D.Option[Root] !{} =
    case (other, hidden)
        (Expr(simple, phrase, Pivot(x, tail), ys), D.None) if x == nominal =>
            let item = Expr(simple, phrase, Cat(x, tail), ys)
            let result <- merge(rules, Pending, D.Some(head), D.Some(item))
            root(result, anchor, pair)
        (Expr(false, phrase, Cat(c, beta), D.Nil), D.Some(Hidden(x, text, gamma, ys))) if x == nominal && (c == start || c == nominal) =>
            case (head, pair, gamma, beta)
                (_, _, End, End) if c == start =>
                    let prefix <- surface(phrase)
                    let item = Expr(false, Parts(prefix, text, ""), Cat(x, End), ys)
                    let result <- merge(rules, Pending, D.Some(head), D.Some(item))
                    root(result, anchor, pair)
                (Expr(_, parts, Sel(_, _, _, rest), xs), D.None, Lce(_, _), _) =>
                    let host <- surface(phrase)
                    let released <- D.append[Mover](ys, xs)
                    let result <- derived(rules, parts, rest, released)
                    root(result, anchor, D.Some(Bound(host, c, beta, text, gamma)))
                _ =>
                    return D.None
        _ =>
            return D.None
```

## Reintroducing the host

A linked pair is resolved when a head of the main root selects the host's
category. The function `reconnect` merges the host as a specifier, on the
left, and releases the pivot into the store as an ordinary mover:

$$
\frac{\langle s : {=}c\,\gamma,\ \mu \rangle \ \text{with pair } ((u, c\,\beta), (t, \delta))}
     {\langle u\,s : \gamma,\ (t : \delta),\ \mu \rangle}
\quad (\beta = \epsilon)
$$

If the host has licensees of its own ($\beta \neq \epsilon$), it too becomes a
mover instead of being pronounced. These two outcomes correspond to
Schneider's chain-merge1 and chain-merge2. The
[stationary pivot tests](examples/secondary.qvr.md#a-stationary-pivot) check
the rule of his Figure 2. His §3.2 abstracts away from the further
linearization step that yields the right-dislocated adjunct of his Figure 3b
(footnote 6), and so does this module.

```qvr
#! Reintroducing the host at its matrix selection site makes the pivot
#! accessible. If the host has additional licensees, it too becomes a mover.
export define reconnect(tree : D.Option[Root]) : D.Option[Root] !{} =
    let rules <- standard()
    case tree
        D.Some(Rooted(Expr(false, parts, Sel(ByStatus, Separate, f, rest), xs), anchor, D.Some(Bound(host, c, beta, text, gamma)))) if f == c =>
            let released = D.Cons(Waiting(Pending, text, gamma), xs)
            let result <- link(rules, OnLeft, Pending, parts, rest, host, beta, released)
            root(result, anchor, D.None)
        _ =>
            return D.None
```

## Moving a bound pivot

On Schneider's analysis, a parasitic gap, as in (2), involves a pivot (here
*which article*) that is shared by the main clause and an adjunct and that
moves through a position in the main clause before the adjunct, its host, is
reintroduced. Both examples are Schneider's.

2. *Which article did you file without reading?*

Move3 licenses such an intermediate step. When the head's licensor matches
the first licensee of a bound pivot and the pivot has a further licensee,
`raise_chain` checks the two features and leaves the pair in place. The pivot
can complete its movement only once its host has reconnected and it has become
an ordinary mover. A free chain that matches the same licensor as the bound
pivot gives rise to a
[shortest-move violation](chains.qvr.md#locality), and the operation is
undefined. In every other case `raise_chain` is ordinary
[`move`](chains.qvr.md#move).

The interpreter allows one hidden pivot and at most one outstanding pair per
expression, so two pairs cannot combine. This is a limit of the
implementation that follows a limit of the proposal: Schneider's §4 leaves
open which restrictions should hold of multiple linked pairs.

```qvr
#! Move3 checks a nonfinal licensee on a bound pivot. A matching free mover
#! violates shortest move, while inert pivots are inaccessible to the operation.
export define raise_chain(tree : D.Option[Root]) : D.Option[Root] !{} =
    let rules <- standard()
    case tree
        D.Some(Rooted(Expr(false, parts, Lic(Overt, f, rest), xs), anchor, D.Some(Bound(host, c, beta, text, Lce(x, tail))))) if x == f =>
            let count <- occurrences(Lce(f, End), xs)
            case tail
                Lce(_, _) if count == 0 =>
                    let result <- derived(rules, parts, rest, xs)
                    root(result, anchor, D.Some(Bound(host, c, beta, text, tail)))
                _ =>
                    return D.None
        D.Some(Rooted(head, anchor, pair)) =>
            let result <- move(rules, D.Some(head))
            root(result, anchor, pair)
        _ =>
            return D.None
```

The [secondary-root examples](examples/secondary.qvr.md) derive an amalgam
with the secondary clause on either side of its selector, extraction out of a
pivot, and a parasitic gap, each with controls that leave a requirement
unchecked. Third Merge is a separate interpreter over `Root` values, and its
derivations are not among the [proofs](derivations.qvr.md) that the
[recognizer](recognizer.qvr.md) searches.

## References

- Schneider, J. (2023). A third structure building operation for Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2023*, 6–14. [doi:10.7275/vdc6-2286](https://doi.org/10.7275/vdc6-2286)

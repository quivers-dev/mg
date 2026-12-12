# Third Merge and secondary roots

Third Merge establishes a dependency between a selector in the main clause and a
nominal in the secondary clause, termed a *pivot*. We write the special selector
`#f` as `Seek(f, rest)` and represent category `f` followed by `}f` and its
licensees as `Pivot(f, tail)`. A single choice of `Domain` governs the
derivation. [Schneider (2023), §3 and figure
2](https://aclanthology.org/2023.scil-1.1/)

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

In Merge4, a lexical selector in the secondary root takes the pivot as its
complement. Ordinary Merge and Move can still apply in this root, though the
pivot and its submovers are inaccessible to both operations. An inert pivot can
pass into a higher phrase only inside a nonmoving complement.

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

Third Merge of a bare pivot behaves like ordinary selection. A stationary pivot
and its completed clause are pronounced together, yielding an amalgam. When the
pivot moves, its host can be nominal or clausal, and the movers inside the pivot
become available in the main root even while the pivot itself remains bound.
[Tests of extraction from a
pivot](examples/secondary.qvr.md#subextraction-from-a-pivot)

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

The choice between chain-merge1 and chain-merge2 in `reconnect` determines
whether the host precedes the selecting phrase, as in figure 2, or becomes a
separate mover. The [stationary pivot
tests](examples/secondary.qvr.md#a-stationary-pivot) check the rule in figure 2.
§3.2 abstracts away from the further linearization step yielding the
right-dislocated adjunct in figure 3b (footnote 6).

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

Move3 licenses an intermediate step of movement, though the pivot can complete
movement only once its host reconnects. The analysis here allows one inert pivot
and at most one outstanding linked pair per expression. Thus two such pairs
cannot combine, and a free chain matching the same licensor as the bound pivot
gives rise to a shortest-move violation. Section 4 leaves open which
restrictions should hold of multiple linked pairs.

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

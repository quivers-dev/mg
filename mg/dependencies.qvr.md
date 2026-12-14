# Persistent features and the order of movement

In multiple wh-fronting languages such as Bulgarian, one position at the left
edge of the clause hosts every wh phrase, as in (1).

1. *Koj kogo vižda?* (who whom sees) 'Who sees whom?'

A standard minimalist grammar has no direct counterpart of this configuration.
A licensor checks one licensee and is then gone, and the
[Shortest Move Constraint](chains.qvr.md#locality) prohibits two phrases from
waiting for the same licensor in the first place.
[Graf & Kostyszyn (2021, §2 and Figures 2–4)](https://doi.org/10.7275/2dfv-v219)
study grammars in which features can be *persistent*: a persistent licensor
can check several movers, and a persistent licensee can be checked by several
successive licensors. They show that the persistent features that multiple
wh-movement requires do not increase the subregular complexity of the
constraints on movement, while those of successive-cyclic movement do.

This module interprets dependency trees under that proposal. We mark a
persistent licensor as `All(f, rest)` and a persistent licensee as
`Repeat(f, tail)`. The function `accepts` decides whether a tree is well
formed, and `linearize` pronounces it. The two are separated because the
proposal leaves open which of two phrases attracted by one licensor precedes
the other. The authors suggest (§3.2) that the order might reflect (i)
the order of the corresponding nodes in the dependency tree or (ii) the
morphological case of each phrase. `linearize` takes the choice between these
as an argument, so the predictions of the two hypotheses can be compared on
any tree that `accepts` admits.

```qvr
import mg.chains as M
import mg.derivations as T
import std.data as D
open M

export family Dependency : Type
    constructor Node : Int * D.List[Dependency] -> Dependency

export family OrderOfMovement : Type
    constructor TreeOrder : OrderOfMovement
    constructor ByRank : D.List[Int] -> OrderOfMovement
```

## Dependency trees and what moves

A `Dependency` is a tree whose nodes are lexical items, given by their index
in the lexicon, and whose daughters are the arguments that the item selects,
listed in left-to-right tree order. Unlike a [proof](derivations.qvr.md), a
dependency tree has no nodes for Move: where a phrase moves is determined by
the licensors on the heads above it.

When a phrase moves, it takes with it whatever remains after the movers
inside it have left. We pronounce a mover at its highest landing site. For a
phrase whose last licensee is persistent, the position at which it first lands
is thus provisional, since attraction by a higher licensor makes that position
silent. Each landing site receives its own identifier, and a later landing
silences exactly the identifier of the earlier one, so two phrases with the
same pronunciation move independently (see
[pronouncing a mover once](examples/persistence.qvr.md#pronouncing-a-mover-once)).

Under `ByRank`, each lexical entry has an integer rank, indexed as the lexicon
is. Assigning nominatives, accusatives, and datives the ranks 0, 1, and 2, for
instance, puts a nominative first among phrases that land together, since a
lower number takes precedence. Under `TreeOrder`, every entry has rank 0.

```qvr
family Plan : Type
    constructor Words : String -> Plan
    constructor Then : Plan * Plan -> Plan
    constructor Site : Int * Plan -> Plan

record Clock {next : Int, silent : D.List[Int]}
record Phrase {rank : Int, plan : Plan, previous : Int}

family Candidate : Type
    constructor Live : Tail * D.Option[String] * Phrase -> Candidate

record Draft {head : Plan, movers : D.List[Candidate], clock : Clock}
record Matches {count : Int, movers : D.List[Candidate], landing : D.List[Phrase], clock : Clock}

family Projection : Type
    constructor Projected : String * Tail * Int * Draft -> Projection

define rank_of(order : OrderOfMovement, index : Int) : D.Option[Int] !{} =
    case order
        TreeOrder =>
            return D.Some(0)
        ByRank(ranks) =>
            D.nth[Int](ranks, index)

define waiting(tail : Tail, active : D.Option[String], phrase : Phrase, xs : D.List[Candidate]) : D.List[Candidate] !{} =
    case (tail, active)
        (End, D.None) =>
            return xs
        _ =>
            return D.Cons(Live(tail, active, phrase), xs)
```

## Occurrences and extended occurrences

The well-formedness condition is stated in terms of which items a licensor
finds, in the terms of Graf & Kostyszyn (2021, §2). An item with remaining licensees ${-}f\,\delta$ has its next *ordinary
occurrence* at the closest licensor for $f$ above it. If the licensee just
checked was persistent, the item also remains *active* for $f$: a later
licensor for $f$ can attract it again, which is an *extended occurrence*. An
extension ends in one of two ways: the item reaches the next ordinary
occurrence of its own, or some item has an ordinary occurrence at the same
licensor, in which case the active item is attracted this one last time.

For a licensor for $f$ with store $\mu$, let $m$ be the number of items of
$\mu$ that have an ordinary or an extended occurrence at it. The licensor is
checked just in case

$$
m = 1 \ \text{ for } \mathrm{Lic}(f),
\qquad
m \geq 1 \ \text{ for } \mathrm{All}(f).
$$

An ordinary licensor thus still requires a unique match, and a persistent one
requires at least one. Since each item is counted once, a single licensor
cannot discharge two successive licensees of the same item, even if both are
${-}f$.

```qvr
define next_is(name : String, tail : Tail) : Bool !{} =
    case tail
        Lce(x, _) =>
            return name == x
        Repeat(x, _) =>
            return name == x
        _ =>
            return false

define step(name : String, fresh : Bool, features : Tail, active : D.Option[String]) : D.Option[Tail * D.Option[String]] !{} =
    case features
        Lce(f, tail) if f == name =>
            return D.Some((tail, (D.None : D.Option[String])))
        Repeat(f, tail) if f == name =>
            return D.Some((tail, D.Some(f)))
        _ =>
            case active
                D.Some(f) if f == name =>
                    if fresh then
                        return D.Some((features, (D.None : D.Option[String])))
                    else
                        return D.Some((features, active))
                _ =>
                    return D.None
```

## Ordering the movers at one site

The phrases that land together at one licensor are ordered by a
[stable sort](https://en.wikipedia.org/wiki/Sorting_algorithm#Stability) on
rank: for phrases $x$ and $y$ landing at the same site,

$$
x \prec y \iff \mathrm{rank}(x) < \mathrm{rank}(y), \ \text{or} \ \mathrm{rank}(x) = \mathrm{rank}(y) \text{ and } x \text{ precedes } y \text{ in the tree.}
$$

Under `TreeOrder` all ranks are equal, and the order is that of the tree. The
comparison applies only among phrases attracted at the same site. Each
licensor places the phrases it attracts to the left of the constituent out of
which they move, whatever their rank, so a phrase attracted by a higher
licensor precedes every phrase attracted by a lower one.

To implement the stable sort, we traverse the store from right to left and
insert each phrase before any phrase of equal rank.

```qvr
define insert(phrase : Phrase, group : D.List[Phrase]) : D.List[Phrase] !{} =
    case group
        D.Nil =>
            return D.Cons(phrase, D.Nil)
        D.Cons(item, rest) =>
            if phrase.rank <= item.rank then
                return D.Cons(phrase, group)
            else
                let later <- insert(phrase, rest)
                return D.Cons(item, later)

define prepend(group : D.List[Phrase], rest : Plan) : Plan !{} =
    case group
        D.Nil =>
            return rest
        D.Cons(item, more) =>
            let tail <- prepend(more, rest)
            return Then(item.plan, tail)

define silence(previous : Int, old : D.List[Int]) : D.List[Int] !{} =
    if previous < 0 then
        return old
    else
        return D.Cons(previous, old)

define land(tail : Tail, active : D.Option[String], phrase : Phrase, rest : Matches) : Matches !{} =
    case tail
        End =>
            let id = rest.clock.next
            let old = rest.clock.silent
            let ignored <- silence(phrase.previous, old)
            let clock = {next = id + 1, silent = ignored}
            let current = {rank = phrase.rank, plan = phrase.plan, previous = id}
            let movers <- waiting(tail, active, current, rest.movers)
            let group <- insert({rank = phrase.rank, plan = Site(id, phrase.plan), previous = id}, rest.landing)
            return {count = rest.count + 1, movers = movers, landing = group, clock = clock}
        _ =>
            let movers <- waiting(tail, active, phrase, rest.movers)
            return {count = rest.count + 1, movers = movers, landing = rest.landing, clock = rest.clock}
```

## Checking one licensor

The count $m$ computed by `advance` includes items that land at this licensor
without being pronounced here, because they have further licensees and will
be pronounced higher. The set of trees that `accepts` admits is thus
independent of the order in which phrases are pronounced, and `linearize` with
any `OrderOfMovement` is defined on exactly the same trees, provided every
entry has a rank.

```qvr
define advance(name : String, fresh : Bool, xs : D.List[Candidate], clock : Clock) : Matches !{} =
    case xs
        D.Nil =>
            return {count = 0, movers = D.Nil, landing = D.Nil, clock = clock}
        D.Cons(item, rest) =>
            let result <- advance(name, fresh, rest, clock)
            let Live(features, active, phrase) = item
            let moved <- step(name, fresh, features, active)
            case moved
                D.Some((tail, persistent)) =>
                    land(tail, persistent, phrase, result)
                D.None =>
                    return {count = result.count, movers = D.Cons(item, result.movers), landing = result.landing, clock = result.clock}

define check(name : String, many : Bool, draft : Draft) : D.Option[Draft] !{} =
    let fresh <- D.any[Candidate](primary, draft.movers)
    let result <- advance(name, fresh, draft.movers, draft.clock)
    if result.count == 1 || (many && result.count > 1) then
        let head <- prepend(result.landing, draft.head)
        return D.Some({head = head, movers = result.movers, clock = result.clock})
    else
        return D.None
where
    define primary(item : Candidate) : Bool !{} =
        let Live(tail, _, _) = item
        next_is(name, tail)
```

## The order of selection

The daughters of a node are listed in tree order, in which a specifier
precedes its head and a complement follows it, while the selectors of the head
are checked from the complement outward. Reversing the list of daughters once
thus gives the arguments in order of selection. Each new argument precedes
those already selected, so its movers are placed before theirs in the store,
and if the argument itself moves it is placed before its own movers. The store
is thereby kept in tree order even when one mover contains another.

The selectors interpreted here are `ByStatus` selectors under structural
order: a lexical head takes its first argument on the right and every later
argument on the left. The movement features are `Overt` licensors, `All`,
`Lce`, and `Repeat`.

```qvr
define project(order : OrderOfMovement, lexicon : D.List[T.Entry], node : Dependency, clock : Clock) : D.Option[Projection] !{} =
    let Node(index, children) = node
    let entry <- D.nth[T.Entry](lexicon, index)
    let rank <- rank_of(order, index)
    case (entry, rank)
        (D.Some(T.Item(word, stack)), D.Some(priority)) =>
            let args <- D.reverse[Dependency](children)
            let draft = {head = Words(word), movers = (D.Nil : D.List[Candidate]), clock = clock}
            eval_stack(order, lexicon, stack, args, priority, true, draft)
        _ =>
            return D.None

define attach_argument(simple : Bool, draft : Draft, rank : Int, tail : Tail, arg : Draft) : Draft !{} =
    let pooled <- D.append[Candidate](arg.movers, draft.movers)
    case tail
        End =>
            if simple then
                return {head = Then(draft.head, arg.head), movers = pooled, clock = arg.clock}
            else
                return {head = Then(arg.head, draft.head), movers = pooled, clock = arg.clock}
        _ =>
            let phrase = {rank = rank, plan = arg.head, previous = -1}
            let extended <- waiting(tail, D.None, phrase, pooled)
            return {head = draft.head, movers = extended, clock = arg.clock}

define eval_stack(order : OrderOfMovement, lexicon : D.List[T.Entry], stack : Stack, args : D.List[Dependency], rank : Int, simple : Bool, draft : Draft) : D.Option[Projection] !{} =
    case (stack, args)
        (Cat(name, tail), D.Nil) =>
            return D.Some(Projected(name, tail, rank, draft))
        (Sel(ByStatus, Separate, f, rest), D.Cons(child, more)) =>
            let arg <- project(order, lexicon, child, draft.clock)
            case arg
                D.Some(Projected(x, tail, priority, phrase)) if x == f =>
                    let merged <- attach_argument(simple, draft, priority, tail, phrase)
                    eval_stack(order, lexicon, rest, more, rank, false, merged)
                _ =>
                    return D.None
        (Lic(Overt, f, rest), _) =>
            proceed(f, false, rest)
        (All(f, rest), _) =>
            proceed(f, true, rest)
        _ =>
            return D.None
where
    define proceed(name : String, many : Bool, rest : Stack) : D.Option[Projection] !{} =
        let checked <- check(name, many, draft)
        case checked
            D.Some(result) =>
                eval_stack(order, lexicon, rest, args, rank, false, result)
            _ =>
                return D.None
```

## The root condition

A tree is accepted when its root projects the start category with no licensees
of its own, and every other item has checked all of its licensees. Each
licensee must have an ordinary occurrence, though a persistent licensee need
have only that one.

```qvr
define solve(order : OrderOfMovement, lexicon : D.List[T.Entry], start : String, node : Dependency) : D.Option[Draft] !{} =
    let result <- project(order, lexicon, node, {next = 0, silent = D.Nil})
    case result
        D.Some(Projected(name, End, _, draft)) if name == start =>
            let ok <- D.all[Candidate](done, draft.movers)
            if ok then
                return D.Some(draft)
            else
                return D.None
        _ =>
            return D.None
where
    define done(item : Candidate) : Bool !{} =
        case item
            Live(End, _, _) =>
                return true
            _ =>
                return false

export define accepts(lexicon : D.List[T.Entry], start : String, node : Dependency) : Bool !{} =
    let result <- solve(TreeOrder, lexicon, start, node)
    case result
        D.Some(_) =>
            return true
        _ =>
            return false
```

## Pronouncing the highest occurrence

The final traversal reads the planned string from left to right and skips any
landing site that a higher occurrence of the same phrase has superseded. Under
`ByRank`, every lexical index in the tree must have a rank, and so a missing
rank makes `linearize` return `D.None` for a tree that `accepts` admits. A
successful derivation of the empty string yields `D.Some("")`.

```qvr
define pronounce(plan : Plan, silent : D.List[Int]) : String !{} =
    case plan
        Words(text) =>
            return text
        Then(first, second) =>
            let left <- pronounce(first, silent)
            let right <- pronounce(second, silent)
            return left + right
        Site(id, phrase) =>
            let suppressed <- D.member[Int](D.eq_int, id, silent)
            if suppressed then
                return ""
            else
                pronounce(phrase, silent)

export define linearize(order : OrderOfMovement, lexicon : D.List[T.Entry], start : String, node : Dependency) : D.Option[String] !{} =
    let result <- solve(order, lexicon, start, node)
    case result
        D.Some(draft) =>
            let text <- pronounce(draft.head, draft.clock.silent)
            return D.Some(text)
        _ =>
            return D.None
```

The [persistence tests](examples/persistence.qvr.md) vary persistent licensors
and licensees independently and in combination, and compare the two ordering
hypotheses on a verb whose three arguments all move to one position. An
independent comparison in `checks/test_mg_formalisms.py` covers every
assignment of three ranks to those arguments. For persistent movement to an
intermediate position within the chain operations, see the
[nondeleting licensor](chains.qvr.md#case-valuation).

## References

- Graf, T., & Kostyszyn, K. (2021). Multiple wh-movement is not special: The subregular complexity of persistent features in Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2021*, 275–285. [doi:10.7275/2dfv-v219](https://doi.org/10.7275/2dfv-v219)

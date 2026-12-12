# Persistent features and the order of movement

A persistent licensor can match several movers, while a persistent licensee can
match several successive licensors. Following [Graf and Kostyszyn (2021), §2 and
figures 2–4](https://aclanthology.org/2021.scil-1.25/), we distinguish these
possibilities by marking the licensor `All(f, rest)` in the first case and the
licensee `Repeat(f, tail)` in the second. The
[tests](examples/persistence.qvr.md) vary the two features independently and in
combination.

If one licensor attracts two phrases, which phrase precedes the other? Section 4
leaves this question open, suggesting that their relative order might reflect
(i) the lexicographic order of the corresponding nodes in the dependency tree or
(ii) the morphological case of each phrase. Once `accepts` has established that
a tree is well formed, `linearize` allows us to compare the predictions of these
two hypotheses for that tree.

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

## What moves

When a phrase moves, it takes with it whatever remains after the movers internal
to it have left. Under `ByRank`, each lexical entry has an integer rank, indexed
in the same way as the leaves of the tree. Assigning nominatives, accusatives,
and datives ranks 0, 1, and 2, for instance, puts the nominative first, since a
lower number takes precedence. Phrases with the same rank retain their relative
order in the tree.

We pronounce a mover at its highest landing site. For a phrase whose last
licensee is persistent, the position recorded by `Site` is provisional, since
attraction by a higher licensor renders that position silent. Because sites
identify tokens, two occurrences of the same word can move independently.
[Pronouncing a mover once](examples/persistence.qvr.md#pronouncing-a-mover-once)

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

The next unchecked licensee of an item determines its next ordinary occurrence.
Between ordinary occurrences, its most recently checked persistent licensee can
participate in an extended occurrence. Either the next ordinary occurrence of
that item or an ordinary occurrence of another item on the same tier blocks
further extension. Since each candidate corresponds to one lexical item, a
single licensor cannot discharge successive features on the same item. [Closing
an extension](examples/persistence.qvr.md#closing-an-extension)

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

To preserve tree order among movers of equal rank, we traverse the store from
right to left, inserting each mover *before* any mover of equal rank. This
comparison applies only to phrases attracted at the same site. The next licensor
places the phrases it attracts to the left of the constituent from which they
move, independently of rank.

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

The number of matching items computed by `advance` must be one for an ordinary
licensor and at least one for a persistent licensor. This count includes items
that will be pronounced at a higher site. Thus changing the relative order of
pronunciation leaves the set of licensed trees unchanged.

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

The daughters of a node are listed in left-to-right tree order, though the first
selector checks the rightmost daughter. Reversing that list once lets us process
the arguments in order of selection. Each new argument precedes the ones already
selected in the tree, so we prepend its movers in their existing order and then,
if the argument itself moves, prepend it as well. This preserves lexicographic
order even when one mover contains another.

With `ByStatus` selectors, a lexical head takes its first argument on the right
and all subsequent arguments on the left. The movement features available in
this interpretation include `Overt` licensors and the persistent features
described above.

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

The root must project the designated category with all its own licensees
discharged. Each licensee on any other item must have an ordinary occurrence,
though even a persistent feature need only occur once.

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

In the final traversal, we read the plan from left to right, skipping any site
superseded by a higher occurrence. With `ByRank`, each lexical index in the tree
must have a rank, so a missing rank can cause `linearize` to return `D.None` for
a tree that `accepts` admits. A successful derivation of the empty string yields
`D.Some("")`.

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

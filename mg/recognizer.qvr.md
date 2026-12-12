# Recognizing a string and recovering a proof

Given a `Rules` record, a finite lexicon, a start category, and a token list,
`recognize` tries to derive the list. On success it returns one [derivation
tree](derivations.qvr.md) that can be replayed with the original lexicon.
`Rejected` indicates that the agenda was exhausted, while `Unsupported`
indicates that the request fell outside the domain of the search. [Recognition
examples](examples/recognition.qvr.md)

Use `mg.derivations.project` to inspect the choices recorded in a returned
proof, then locate its leaves if a token alignment is available. [Inspecting a
proof](derivations.qvr.md#inspecting-a-proof)

```qvr
import mg.chains as M
import mg.derivations as T
import std.data as D
open M

export family Recognition : Type
    constructor Parsed : T.Tree -> Recognition
    constructor Rejected : Recognition
    constructor Unsupported : Recognition

family Evidence : Type
    constructor Proves : Expression * T.Tree -> Evidence

record Query {rules : Rules, start : String, target : String, substrings : D.List[String]}
```

## The input alphabet

A nonempty lexical exponent corresponds to one input token. The empty string
marks a silent lexical entry and is excluded from the input alphabet. The code
assigned to a token is the index of its first occurrence in the input, so
repeated tokens receive the same code and lexical indices remain available for
reconstructing the proof. [Token
boundaries](examples/recognition.qvr.md#token-boundaries)

```qvr
# A lexical entry spells one terminal or epsilon. A prefix-free code based on
# each token’s first position distinguishes ["ab", "c"] from ["a", "bc"] without
# reserving a delimiter.
define encode(word : String, tokens : D.List[String], prefix : String) : String !{} =
    case tokens
        _ if word == "" =>
            return ""
        D.Nil =>
            return "?"
        D.Cons(token, rest) =>
            if token == word then
                return prefix + "1"
            else
                encode(word, rest, prefix + "0")

define encode_all(xs : D.List[String], tokens : D.List[String]) : D.List[String] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(x, rest) =>
            let code <- encode(x, tokens, "")
            let more <- encode_all(rest, tokens)
            return D.Cons(code, more)

define prefixes(gs : D.List[String], start : String, acc : D.List[String]) : D.List[String] !{} =
    case gs
        D.Nil =>
            return acc
        D.Cons(g, rest) =>
            let longer = start + g
            prefixes(rest, longer, D.Cons(longer, acc))

define substrings(gs : D.List[String]) : D.List[String] !{} =
    case gs
        D.Nil =>
            return D.Cons("", D.Nil)
        D.Cons(_, rest) =>
            let suffixes <- substrings(rest)
            prefixes(gs, "", suffixes)

define axioms(lexicon : D.List[T.Entry], tokens : D.List[String], index : Int) : D.List[Evidence] !{} =
    case lexicon
        D.Nil =>
            return D.Nil
        D.Cons(T.Item(word, stack), rest) =>
            let more <- axioms(rest, tokens, index + 1)
            let code <- encode(word, tokens, "")
            if code == "?" then
                return more
            else
                let item <- lexical(code, stack)
                enqueue(item, T.Leaf(index), more)

define enqueue(item : D.Option[Expression], proof : T.Tree, todo : D.List[Evidence]) : D.List[Evidence] !{} =
    case item
        D.Some(expression) =>
            return D.Cons(Proves(expression, proof), todo)
        _ =>
            return todo
```

## Narrow yields

The recognition procedure in [Harkema (2000),
§§3–5](https://aclanthology.org/2000.iwpt-1.13/) relies on the fact that the
narrow yield of each chain in a successful derivation must be a substring of the
input. While the [native chart](chart.qvr.md) records the corresponding
intervals, here we store the substrings themselves and check the entire yield at
the goal. When incorporation can separate a head from its dependents, we check
each part independently.

```qvr
# Check the narrow yield of each live mover against the input. Since
# incorporation can separate the three parts of the projecting head, check those
# parts individually when incorporation is available.
define viable(q : Query, item : Expression) : Bool !{} =
    let Expr(_, parts, _, movers) = item
    let chains <- D.all[Mover](inside, movers)
    if q.rules.heads then
        let Parts(left, head, right) = parts
        let l <- fits(left)
        let h <- fits(head)
        let r <- fits(right)
        return chains && l && h && r
    else
        let text <- surface(parts)
        let contiguous <- fits(text)
        return chains && contiguous
where
    define fits(text : String) : Bool !{} =
        D.member[String](D.eq_string, text, q.substrings)
    define inside(mover : Mover) : Bool !{} =
        let Waiting(_, text, _) = mover
        fits(text)
```

## Saturation

When the agenda yields a new expression, the search tries to merge it with the
chart items in both argument orders, along with movement by any eligible mover
at the available pronunciation sites. The search also tries `Cycle` when the
store is empty, since an intermediate licensor can delete itself in the absence
of a match.

To validate each inference, the search calls the same `merge` and `move_at`
functions used to check a proof. Retaining one proof per expression permits
proof recovery and can collapse several derivations into a single chart item.
[Silent cycles](examples/recognition.qvr.md#silent-cycles)

```qvr
define join(rules : Rules, a : Evidence, b : Evidence, todo : D.List[Evidence]) : D.List[Evidence] !{} =
    let Proves(x, first) = a
    let Proves(y, second) = b
    let merged <- merge(rules, Pending, D.Some(x), D.Some(y))
    let next <- enqueue(merged, T.Join(Pending, first, second), todo)
    if rules.covert then
        let fixed <- merge(rules, Fixed, D.Some(x), D.Some(y))
        enqueue(fixed, T.Join(Fixed, first, second), next)
    else
        return next

define pairs(rules : Rules, trigger : Evidence, chart : D.List[Evidence], todo : D.List[Evidence]) : D.List[Evidence] !{} =
    case chart
        D.Nil =>
            return todo
        D.Cons(other, rest) =>
            let left <- join(rules, trigger, other, todo)
            let right <- join(rules, other, trigger, left)
            pairs(rules, trigger, rest, right)

define steps(rules : Rules, trigger : Evidence, last : Int, todo : D.List[Evidence]) : D.List[Evidence] !{} =
    if last < 0 then
        return todo
    else
        let Proves(item, proof) = trigger
        let moved <- move_at(rules, D.Some(item), last, Pending)
        let next <- enqueue(moved, T.Attract(last, Pending, proof), todo)
        if rules.covert then
            let fixed <- move_at(rules, D.Some(item), last, Fixed)
            let both <- enqueue(fixed, T.Attract(last, Fixed, proof), next)
            steps(rules, trigger, last - 1, both)
        else
            steps(rules, trigger, last - 1, next)

define search(q : Query, todo : D.List[Evidence], chart : D.List[Evidence]) : Recognition !{} =
    case todo
        D.Nil =>
            return Rejected
        D.Cons(trigger, rest) =>
            let Proves(item, proof) = trigger
            let goal <- complete(q.start, D.Some(item))
            let success <- D.Option.eq[String](D.eq_string, goal, D.Some(q.target))
            if success then
                return Parsed(proof)
            else
                let live <- viable(q, item)
                let known <- seen(item, chart)
                if known || not live then
                    search(q, rest, chart)
                else
                    let Expr(_, _, _, movers) = item
                    let n <- D.length[Mover](movers)
                    let expanded = D.Cons(trigger, chart)
                    let merges <- pairs(q.rules, trigger, expanded, rest)
                    let last <- last_choice(item, n)
                    let agenda <- steps(q.rules, trigger, last, merges)
                    search(q, agenda, expanded)
where
    define last_choice(item : Expression, n : Int) : Int !{} =
        case item
            Expr(false, _, Cycle(_, _), D.Nil) =>
                return 0
            _ =>
                return n - 1
    define seen(candidate : Expression, entries : D.List[Evidence]) : Bool !{} =
        case entries
            D.Nil =>
                return false
            D.Cons(Proves(previous, _), more) =>
                let same <- Expression.eq(candidate, previous)
                if same then
                    return true
                else
                    seen(candidate, more)
```

## What guarantees a finite chart

A finite bound per licensee permits only finitely many stores over the
substrings of the input and the suffixes of lexical feature sequences. Under
`UniqueAtMove`, two chains competing for the same feature can become
distinguishable only after one of them moves. But in a nondeleting grammar,
neither can move first, and so the search can discard that state immediately.

With `Unrestricted`, the number of movers per licensee can grow arbitrarily
large. With `Shared`, the pronunciation of a discarded dependent might be absent
from the input. The search returns `Unsupported` for either of these settings or
for a nonpositive capacity.

The search ranges over Merge and Move. Other procedures handle [ordered
adjunction](adjunction.qvr.md), [coordination](coordination.qvr.md), [Third
Merge](third.qvr.md), and [persistent features](dependencies.qvr.md).

```qvr
# Under UniqueAtMove, two movers exposing the same feature block convergence in
# the absence of across-the-board deletion. Discarding such states bounds the
# chart even with recursive silent entries.
define bounded(limit : Locality) : Int !{} =
    case limit
        Capacity(k) =>
            return k
        UniqueAtMove =>
            return 1
        Unrestricted =>
            return 0

#! Search for a Merge/Move derivation until the chart saturates. Unsupported
#! distinguishes a grammar outside the search domain from a string rejected by
#! that grammar.
export define recognize(rules : Rules, lexicon : D.List[T.Entry], start : String, tokens : D.List[String]) : Recognition !{} =
    let capacity <- bounded(rules.locality)
    let empty <- D.member[String](D.eq_string, "", tokens)
    case rules.specifiers
        Shared =>
            return Unsupported
        _ =>
            if capacity <= 0 || empty then
                return Unsupported
            else
                let encoded <- encode_all(tokens, tokens)
                let target <- D.fold_left[String, String](D.append_string, "", encoded)
                let spans <- substrings(encoded)
                let profile = {order = rules.order, locality = Capacity(capacity), specifiers = rules.specifiers, heads = rules.heads, covert = rules.covert, rightward = rules.rightward}
                let q = {rules = profile, start = start, target = target, substrings = spans}
                let agenda <- axioms(lexicon, tokens, 0)
                search(q, agenda, D.Nil)
```

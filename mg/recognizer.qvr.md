# Recognizing a string and recovering a proof

The [derivation interpreter](derivations.qvr.md) checks a proof that has
already been found, and this module searches for one. Given a `Rules` record, a finite
lexicon, a start category, and a list of tokens, `recognize` searches for a
derivation of the list and, on success, returns one `Tree` that can be
replayed against the original lexicon. Unlike the
[chart signatures](chart.qvr.md), whose items have room for two movers, the
search places no fixed bound on the number of chains in an expression, and so
it covers grammars in which three or more phrases move at once.

The procedure is the agenda-driven deduction of
[Shieber, Schabes, & Pereira (1995)](https://doi.org/10.1016/0743-1066(95)00035-I)
as [Harkema (2000, §§3–5)](https://aclanthology.org/2000.iwpt-1.13/) applies
it to minimalist grammars, with one difference in representation: an item is an
`Expression` of [`mg.chains`](chains.qvr.md), which holds strings, and not a
tuple of input positions. Each inference is validated by calling the same
`merge` and `move_at` that check a proof, so the recognizer cannot accept a
string by a step that the interpreter would reject.

The result distinguishes three outcomes. `Parsed(t)` carries a proof,
`Rejected` reports that the agenda was exhausted without reaching a goal, and
`Unsupported` reports that the request falls outside the domain in which the
search is guaranteed to terminate.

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

Since items hold strings, the search has to tell the token lists
*ab*, *c* and *a*, *bc* apart, though their concatenations are the same string.
We do this by re-spelling each token with a
[prefix code](https://en.wikipedia.org/wiki/Prefix_code) before the search
begins. If the first occurrence of a token in the input is at position $p$,
its code is

$$
\mathrm{code}(w) = 0^{p}\,1 ,
$$

so that repeated tokens share a code, distinct tokens have codes of which
neither is a prefix of the other, and a concatenation of codes can be divided
into tokens in only one way. No delimiter has to be reserved.

A lexical entry with a nonempty pronunciation corresponds to exactly one input
token, and an entry whose pronunciation does not occur in the input is left out of
the axioms. The empty string marks a silent entry and is not a token, which is
why an input that contains it is reported as `Unsupported`. The axioms pair
each remaining entry with the proof `Leaf(i)`, so the lexical indices of the
original lexicon are available when the proof is reconstructed. The
[token-boundary tests](examples/recognition.qvr.md#token-boundaries) accept
one tokenization of a string and reject another.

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

Harkema's recognizer relies on the fact that, in a successful derivation, the
narrow yield of every chain (the string it spans once its moving subparts
have left) is a substring of the input. The
[chart](chart.qvr.md) enforces this by construction, since its items are
intervals. Here we enforce it as a filter: for an input $w$ with code
$\mathrm{code}(w)$, an item $\langle s \cdot \gamma,\ t_1 : \delta_1, \ldots, t_k : \delta_k \rangle$
is *viable* just in case

$$
s \in \mathrm{Sub}(w) \quad \text{and} \quad t_i \in \mathrm{Sub}(w) \text{ for every } i,
$$

where $\mathrm{Sub}(w)$ is the set of concatenations of codes of contiguous
tokens of $w$, which has at most $\binom{n+1}{2} + 1$ members for $n$ tokens.
An item that is not viable is discarded, since nothing derived from it can be
the input. The goal also requires the whole string to equal
$\mathrm{code}(w)$.

When incorporation is enabled, a head can leave its dependents behind, and the
three parts of a `Yield` need not be contiguous in the input. In that case each
part is checked separately.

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

The search maintains an agenda of items to process and a chart of items
already processed. It removes an item from the agenda; if the item is a goal,
it returns the item's proof; if the item is already in the chart or is not
viable, it discards it; and otherwise it adds the item to the chart and places
on the agenda every item that one inference can derive from it. Those
inferences are (i) Merge with each chart item, including the new item itself,
in both argument orders; and (ii) Move by each chain of the store at each
permitted index. When `covert` is enabled, each inference is tried with both
pronunciation choices. The search also tries a `Cycle` licensor on an empty
store, since such a licensor deletes itself when there is nothing to attract.

The chart stores one proof per expression. Two derivations of the same
expression thus collapse into a single item, which is what allows the search
to stop on a grammar with a recursive silent head (see
[silent cycles](examples/recognition.qvr.md#silent-cycles)), and it is also
why `recognize` returns one proof and not all of them. To count derivations,
use a [chart](chart.qvr.md) under a counting semiring.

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

The search terminates when there are finitely many viable items. Strings are
drawn from $\mathrm{Sub}(w)$ and feature sequences from the suffixes of
lexical sequences, so what has to be bounded is the size of the store. Under
`Capacity(k)` with $m$ licensee names, a store has at most $km$ chains, and
without incorporation the number of items is at most

$$
|\Gamma| \cdot |\mathrm{Sub}(w)|^{km + 1} = O\bigl(n^{2km + 2}\bigr),
$$

where $\Gamma$ is the finite set of feature configurations. For $k = 1$ this
is the bound on items that Harkema gives for his chart.

Under `UniqueAtMove`, two chains that compete for the same licensor can
coexist, but neither can ever move, and in a grammar without deletion nothing
else can remove one of them. A state that contains such a pair cannot
converge, and so the search treats `UniqueAtMove` as `Capacity(1)` and
discards the state at once. This changes no result and bounds the chart even
when the lexicon has recursive silent entries.

Two settings admit no such bound. Under `Unrestricted`, the number of movers
per licensee can grow without limit. Under `Shared`, a chain can be discarded,
and its pronunciation may then be absent from the input, so the substring
filter would be unsound. The search returns `Unsupported` for either setting
and for a capacity below one.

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

The search ranges over Merge and Move.
[Ordered adjunction](adjunction.qvr.md), [coordination](coordination.qvr.md),
[Third Merge](third.qvr.md), and [persistent features](dependencies.qvr.md)
have their own procedures and are not inferences of the recognizer. The
[recognition examples](examples/recognition.qvr.md) recover a proof with two
remnant chains, one with three simultaneous movers, and a proof for the copy
language. To inspect the choices in a returned proof or to locate its leaves
in the input, use [`project`](derivations.qvr.md#inspecting-a-proof) and
[`mg.memory`](memory.qvr.md).

## References

- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
- Shieber, S. M., Schabes, Y., & Pereira, F. C. N. (1995). Principles and implementation of deductive parsing. *The Journal of Logic Programming*, 24(1–2), 3–36. [doi:10.1016/0743-1066(95)00035-I](https://doi.org/10.1016/0743-1066(95)00035-I)

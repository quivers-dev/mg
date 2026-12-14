# Memory measures over derivation trees

A derivation tree records which lexical items a proof combines and in what
order, but it does not record where each item is pronounced, and so it cannot by
itself say how much a parser working through the string from left to right
would have to remember. Work on minimalist parsing that derives processing
predictions from [minimalist grammars](https://en.wikipedia.org/wiki/Minimalist_grammar)
answers this question with an annotation of the derivation tree: each node
receives the step at which a top-down parser conjectures it and the step at
which the parser has finished working on it, and measures of memory usage are
then read off the annotated tree
([Kobele, Gerth, & Hale, 2013](https://doi.org/10.1007/978-3-642-39998-5_3);
[Graf & Marcinek, 2014](https://doi.org/10.3115/v1/W14-2004);
[Graf, Monette, & Zhang, 2017](https://doi.org/10.15398/jlm.v5i1.157)).

This module computes that annotation for an explicit [`Tree`](derivations.qvr.md)
checked against a lexicon. It provides (i) `ranks` and `locate`, which recover
the position of every leaf in the derived string, including repeated and silent
leaves; (ii) `annotate`, which assigns each node its index and outdex; (iii)
`displacements`, which pairs each moving subtree with the Move node at which it
lands for the last time; and (iv) `memory`, which reports the tenure-based and
size-based measures of [Graf, Monette, & Zhang (2017)](https://doi.org/10.15398/jlm.v5i1.157).
Each function returns `D.None` for a proof that fails to converge at the start
category, so a measure is only ever reported for a derivation that the
[chain operations](chains.qvr.md) license.

These measures are read off a completed proof. The outdex of a node is the step
at which the parser finishes working on it, and that step is fixed only once the
whole derivation is, so `memory` reports what a parser following the given
derivation would have had to hold, not what an incremental parser holds at a
given prefix of the string, where several derivations remain open. A measure
over prefix states would need the parser's agenda, which records every analysis
still under consideration, and not a single proof.

```qvr
import grammar.derivation as V
import mg.chains as M
import mg.derivations as T
import std.data as D
open M
```

## Occurrences of lexical entries

A `Leaf` names an entry of the lexicon, and the same entry can be used several
times in one proof. To talk about where a particular use is pronounced, we need
the *occurrences* of a proof $t$: its leaves $l_0, \ldots, l_{n-1}$ in proof
order, in which the selector of each [`Join`](derivations.qvr.md) precedes the
selected expression. We refer to the lexicon that has one entry per occurrence
as the *occurrence lexicon* of $t$. In it, entry $i$ has the features of the
entry that $l_i$ names, and the proof is relabeled so that $l_i$ is `Leaf(i)`.

The occurrence lexicon lets us choose a pronunciation for each occurrence
separately. Writing $\mathrm{Lex}[\sigma]$ for the occurrence lexicon in which
occurrence $i$ is spelled $\sigma(i)$, the functions below build
$\mathrm{Lex}[\sigma]$ for the two-valued spellings that the rest of the module
uses and pass it to [`realize`](derivations.qvr.md#one-grammar-for-the-entire-tree).

```qvr
# Give each leaf its own index, counting from zero in proof order.
define relabel(proof : T.Tree, next : Int) : T.Tree * Int !{} =
    case proof
        T.Leaf(_) =>
            return (T.Leaf(next), next + 1)
        T.Join(spell, selector, selected) =>
            let head <- relabel(selector, next)
            let argument <- relabel(selected, head[1])
            return (T.Join(spell, head[0], argument[0]), argument[1])
        T.Attract(which, spell, subtree) =>
            let child <- relabel(subtree, next)
            return (T.Attract(which, spell, child[0]), child[1])

# The lexical index used by each occurrence, in proof order.
define uses(proof : T.Tree, tail : D.List[Int]) : D.List[Int] !{} =
    case proof
        T.Leaf(index) =>
            return D.Cons(index, tail)
        T.Join(_, selector, selected) =>
            let rest <- uses(selected, tail)
            uses(selector, rest)
        T.Attract(_, _, subtree) =>
            uses(subtree, tail)

# One entry per occurrence. The occurrence at `target` is spelled `on` and
# every other occurrence `off`.
define spelled(lexicon : D.List[T.Entry], used : D.List[Int], position : Int, target : Int, on : String, off : String) : D.Option[D.List[T.Entry]] !{} =
    case used
        D.Nil =>
            return D.Some(D.Nil)
        D.Cons(index, rest) =>
            let found <- D.nth[T.Entry](lexicon, index)
            let more <- spelled(lexicon, rest, position + 1, target, on, off)
            case (found, more)
                (D.Some(T.Item(_, features)), D.Some(entries)) =>
                    if position == target then
                        return D.Some(D.Cons(T.Item(on, features), entries))
                    else
                        return D.Some(D.Cons(T.Item(off, features), entries))
                _ =>
                    return D.None

record Setting {rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree, used : D.List[Int], size : Int}

define setting(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : Setting !{} =
    let numbered <- relabel(proof, 0)
    let used <- uses(proof, (D.Nil : D.List[Int]))
    return {rules = rules, lexicon = lexicon, start = start, proof = numbered[0], used = used, size = numbered[1]}

define spell(q : Setting, target : Int, on : String, off : String) : D.Option[String] !{} =
    let entries <- spelled(q.lexicon, q.used, 0, target, on, off)
    case entries
        D.Some(occurrence_lexicon) =>
            T.realize(q.rules, occurrence_lexicon, q.start, q.proof)
        _ =>
            return D.None
```

## Reading positions off indicator spellings

The idea behind `ranks` is that [`merge`](chains.qvr.md#merge) and
[`move_at`](chains.qvr.md#move) only concatenate pronunciations. They never
inspect the content of a pronunciation, with one exception discussed below, and
so the string that a proof derives is a function of the pronunciations of its
occurrences that commutes with any relabeling of those pronunciations. That is,
there is a sequence $\pi(0), \ldots, \pi(m-1)$ of distinct occurrences,
determined by the rules and the features alone, such that for every spelling
$\sigma$

$$
\mathrm{realize}(\mathrm{Lex}[\sigma], t) = \sigma(\pi(0)) \cdot \sigma(\pi(1)) \cdots \sigma(\pi(m-1)).
$$

We call $\pi$ the *surface order* of the proof and say that occurrence
$\pi(r)$ has *rank* $r$. To recover $\pi$ without a second implementation of
Merge and Move, we evaluate the proof under
[indicator](https://en.wikipedia.org/wiki/Indicator_function) spellings. Let
$\chi_i$ spell occurrence $i$ as `1` and every other occurrence as `0`, and let
$\chi_\varnothing$ spell every occurrence as `0`. Then

$$
\mathrm{realize}(\mathrm{Lex}[\chi_\varnothing], t) = 0^{m}
\qquad\text{and}\qquad
\mathrm{realize}(\mathrm{Lex}[\chi_i], t) = 0^{r}\,1\,0^{m-1-r} \iff \pi(r) = i.
$$

The first equation gives the number $m$ of pronounced occurrences and the
second gives the rank of occurrence $i$, at the cost of $n + 1$ evaluations of
a proof with $n$ leaves. Because every occurrence receives a nonempty
spelling, a silent head has a rank just as an overt word does.

We note two limits on this construction. First, $m$ can be smaller than
$n$: under the `Shared` extraction policy,
[`inherit_movers`](chains.qvr.md#extraction-across-a-boundary) discards a chain
of the dependent once it has matched a chain of the governor, and the
occurrences inside a discarded chain are never pronounced. Such an occurrence
has no rank, and `ranks` reports `D.None` for it. Second, the one place where
the chain operations do inspect a pronunciation is the requirement in
[`link`](chains.qvr.md#merge) that a [hypothesis](hypotheses.qvr.md) be empty.
A lexicon that states a `Hypothesis` tail directly on an entry is thus rejected
under an indicator spelling. This is the intended behavior insofar as a missing
expression has no occurrence in the string, though it does mean that proofs of
this kind fall outside the module.

```qvr
define zeros(n : Int) : String !{} =
    if n <= 0 then
        return ""
    else
        let rest <- zeros(n - 1)
        return "0" + rest

# The number of pronounced occurrences, read from the all-zero spelling.
define pronounced(text : String, n : Int) : D.Option[Int] !{} =
    if n < 0 then
        return D.None
    else
        let candidate <- zeros(n)
        if text == candidate then
            return D.Some(n)
        else
            pronounced(text, n - 1)

define rank_in(text : String, length : Int, r : Int) : D.Option[Int] !{} =
    if r >= length then
        return D.None
    else
        let before <- zeros(r)
        let after <- zeros(length - 1 - r)
        if text == before + "1" + after then
            return D.Some(r)
        else
            rank_in(text, length, r + 1)

define ranks_from(q : Setting, target : Int, length : Int) : D.Option[D.List[D.Option[Int]]] !{} =
    if target >= q.size then
        return D.Some(D.Nil)
    else
        let text <- spell(q, target, "1", "0")
        let rest <- ranks_from(q, target + 1, length)
        case (text, rest)
            (D.Some(surface_text), D.Some(more)) =>
                let rank <- rank_in(surface_text, length, 0)
                return D.Some(D.Cons(rank, more))
            _ =>
                return D.None

#! The surface rank of each leaf in proof order, counting silent leaves. A leaf
#! has no rank when the derivation discards its chain.
export define ranks(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[D.List[D.Option[Int]]] !{} =
    let q <- setting(rules, lexicon, start, proof)
    let uniform <- spell(q, -1, "1", "0")
    case uniform
        D.Some(text) =>
            let length <- pronounced(text, q.size)
            case length
                D.Some(n) =>
                    ranks_from(q, 0, n)
                _ =>
                    return D.None
        _ =>
            return D.None
```

## Locating tips in the input

A rank orders all occurrences, but the shared
[`grammar.derivation`](https://github.com/quivers-dev/grammar/blob/main/grammar/derivation.qvr.md)
tree distinguishes a token from a boundary between tokens. Following the
convention of the [recognizer](recognizer.qvr.md#the-input-alphabet), wherein a
nonempty pronunciation corresponds to one input token, let $s_i$ be the
pronunciation of occurrence $i$ in the original lexicon and let

$$
c(i) = \bigl|\{\, j : s_j \neq \epsilon \text{ and } \rho(j) < \rho(i) \,\}\bigr|
$$

count the overt occurrences that precede $i$, where $\rho(i)$ is the rank of
$i$. Then `locate` assigns

$$
\lambda(i) =
\begin{cases}
\mathrm{AtToken}(c(i)) & \text{if } s_i \neq \epsilon \text{ and } i \text{ has a rank,}\\
\mathrm{AtBoundary}(c(i)) & \text{if } s_i = \epsilon \text{ and } i \text{ has a rank,}\\
\mathrm{Unlocated} & \text{otherwise.}
\end{cases}
$$

The result is the tree that [`project`](derivations.qvr.md#inspecting-a-proof)
returns with every tip located, and so it can be passed directly to
`grammar.derivation.align`. A proof with a discarded chain keeps an
`Unlocated` tip, which `align` reports as a missing location instead of
silently dropping the leaf.

```qvr
define overt(lexicon : D.List[T.Entry], index : Int) : Bool !{} =
    let found <- D.nth[T.Entry](lexicon, index)
    case found
        D.Some(T.Item(text, _)) =>
            return text != ""
        _ =>
            return false

# Count the overt occurrences whose rank is below `bound`.
define tokens_before(lexicon : D.List[T.Entry], used : D.List[Int], order : D.List[D.Option[Int]], bound : Int) : Int !{} =
    case (used, order)
        (D.Cons(index, more_used), D.Cons(D.Some(r), more_order)) =>
            let rest <- tokens_before(lexicon, more_used, more_order, bound)
            let audible <- overt(lexicon, index)
            if audible && r < bound then
                return rest + 1
            else
                return rest
        (D.Cons(_, more_used), D.Cons(D.None, more_order)) =>
            tokens_before(lexicon, more_used, more_order, bound)
        _ =>
            return 0

define place(lexicon : D.List[T.Entry], used : D.List[Int], order : D.List[D.Option[Int]], index : Int, rank : D.Option[Int]) : V.Location !{} =
    case rank
        D.Some(r) =>
            let count <- tokens_before(lexicon, used, order, r)
            let audible <- overt(lexicon, index)
            if audible then
                return V.AtToken(count)
            else
                return V.AtBoundary(count)
        _ =>
            return V.Unlocated

define located(lexicon : D.List[T.Entry], used : D.List[Int], order : D.List[D.Option[Int]], proof : T.Tree, next : Int) : D.Option[V.Tree[T.ProofStep] * Int] !{} =
    case proof
        T.Leaf(index) =>
            let rank <- D.nth[D.Option[Int]](order, next)
            case rank
                D.Some(r) =>
                    let position <- place(lexicon, used, order, index, r)
                    return D.Some((V.Tip(T.LexicalEntry(index), position), next + 1))
                _ =>
                    return D.None
        T.Join(spell, selector, selected) =>
            let head <- located(lexicon, used, order, selector, next)
            case head
                D.Some((first, after_head)) =>
                    let argument <- located(lexicon, used, order, selected, after_head)
                    case argument
                        D.Some((second, after_argument)) =>
                            return D.Some((V.DerivationBranch(T.MergeStep(spell), D.Cons(first, D.Cons(second, D.Nil))), after_argument))
                        _ =>
                            return D.None
                _ =>
                    return D.None
        T.Attract(which, spell, subtree) =>
            let child <- located(lexicon, used, order, subtree, next)
            case child
                D.Some((only, after)) =>
                    return D.Some((V.DerivationBranch(T.MoveStep(which, spell), D.Cons(only, D.Nil)), after))
                _ =>
                    return D.None

#! Project a converging proof and locate each tip in the string that the proof
#! derives.
export define locate(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[V.Tree[T.ProofStep]] !{} =
    let order <- ranks(rules, lexicon, start, proof)
    case order
        D.Some(values) =>
            let used <- uses(proof, (D.Nil : D.List[Int]))
            let tree <- located(lexicon, used, values, proof, 0)
            case tree
                D.Some((result, _)) =>
                    return D.Some(result)
                _ =>
                    return D.None
        _ =>
            return D.None
```

## The order of a top-down parse

The top-down parser of [Stabler (2013)](https://doi.org/10.1111/tops.12031)
builds a derivation tree from the root downward, and it differs from
[recursive descent](https://en.wikipedia.org/wiki/Recursive_descent_parser) for
a context-free grammar in which daughter it expands first: the daughter that
contains the leftmost unscanned word of the string, which may be the right
daughter when that daughter contains a mover. [Graf, Monette, & Zhang (2017, §2.3)](https://doi.org/10.15398/jlm.v5i1.157)
abstract away from the parser's items and describe its behavior as an
annotation of the derivation tree, wherein the *index* of a node is the step at
which the parser first conjectures it and the *outdex* is the step at which the
parser has finished working on it.

We compute the annotation by simulating the parser's
[priority queue](https://en.wikipedia.org/wiki/Priority_queue) over the nodes of
the proof. Let the *key* of a node $n$ be the least rank among the leaves it
dominates,

$$
\kappa(n) = \min \{\, \rho(l) : l \text{ is a leaf and } n \text{ reflexively dominates } l \,\}.
$$

The queue initially holds the root, whose index is $\iota(\mathrm{root}) = 1$.
At step $c = 1, 2, \ldots$ the parser removes the node $n_c$ with the least key
from the queue $Q_c$, finishes it, and conjectures its daughters:

$$
n_c = \operatorname*{arg\,min}_{n \in Q_c} \kappa(n),
\qquad
o(n_c) = c + 1,
\qquad
\iota(d) = c + 1 \text{ for each daughter } d \text{ of } n_c,
\qquad
Q_{c+1} = (Q_c \setminus \{n_c\}) \cup \mathrm{daughters}(n_c).
$$

Two nodes in the queue dominate disjoint sets of leaves, so their keys differ
and the minimum is unique. A leaf is finished by scanning it, which also takes
one step. The index of every node other than the root is thus the outdex of its
mother, and a proof with $N$ nodes ends with outdices $2, \ldots, N + 1$, each
assigned once.

A potential worry is that this procedure is not the declarative definition that
[Graf, Monette, & Zhang (2017, Definition 1)](https://doi.org/10.15398/jlm.v5i1.157)
give, which is stated in terms of precedence among the counterparts of
derivation nodes in the derived tree. While we do not prove the two equivalent,
the simulation orders sister nodes by exactly the criterion they describe (the
sister that dominates the leftmost leaf is expanded first), and it reproduces
every index and outdex of the derivation in their Figure 7, which the
[worked example](examples/memory.qvr.md) checks node by node.

Since the key of a node is undefined when one of its leaves has no rank,
`annotate` returns `D.None` for a proof with a discarded chain.

```qvr
#! One node of the proof with the step at which the parser conjectures it and
#! the step at which it has finished working on it.
export record Visit {address : D.List[Int], step : T.ProofStep, index : Int, outdex : Int}

family Prediction : Type
    constructor Predicted : Int * Int * D.List[Int] * T.Tree -> Prediction

define total(order : D.List[D.Option[Int]]) : D.Option[D.List[Int]] !{} =
    case order
        D.Nil =>
            return D.Some(D.Nil)
        D.Cons(D.Some(r), rest) =>
            let more <- total(rest)
            case more
                D.Some(values) =>
                    return D.Some(D.Cons(r, values))
                _ =>
                    return D.None
        _ =>
            return D.None

define leftmost(proof : T.Tree, order : D.List[Int]) : D.Option[Int] !{} =
    case proof
        T.Leaf(occurrence) =>
            D.nth[Int](order, occurrence)
        T.Join(_, selector, selected) =>
            let head <- leftmost(selector, order)
            let argument <- leftmost(selected, order)
            case (head, argument)
                (D.Some(a), D.Some(b)) =>
                    if a <= b then
                        return D.Some(a)
                    else
                        return D.Some(b)
                _ =>
                    return D.None
        T.Attract(_, _, subtree) =>
            leftmost(subtree, order)

define predict(proof : T.Tree, order : D.List[Int], index : Int, address : D.List[Int], queue : D.List[Prediction]) : D.Option[D.List[Prediction]] !{} =
    let key <- leftmost(proof, order)
    case key
        D.Some(k) =>
            return D.Some(D.Cons(Predicted(k, index, address, proof), queue))
        _ =>
            return D.None

define least(first : Prediction, rest : D.List[Prediction]) : Prediction * D.List[Prediction] !{} =
    case rest
        D.Nil =>
            return (first, (D.Nil : D.List[Prediction]))
        D.Cons(other, more) =>
            let Predicted(a, _, _, _) = first
            let Predicted(b, _, _, _) = other
            if a <= b then
                let found <- least(first, more)
                return (found[0], D.Cons(other, found[1]))
            else
                let found <- least(other, more)
                return (found[0], D.Cons(first, found[1]))

define child(address : D.List[Int], which : Int) : D.List[Int] !{} =
    D.append[Int](address, D.Cons(which, D.Nil))

define descend(used : D.List[Int], order : D.List[Int], queue : D.List[Prediction], clock : Int) : D.Option[D.List[Visit]] !{} =
    case queue
        D.Nil =>
            return D.Some(D.Nil)
        D.Cons(first, others) =>
            let chosen <- least(first, others)
            let Predicted(_, index, address, proof) = chosen[0]
            let outdex = clock + 1
            case proof
                T.Leaf(occurrence) =>
                    let entry <- D.nth[Int](used, occurrence)
                    let later <- descend(used, order, chosen[1], outdex)
                    case (entry, later)
                        (D.Some(lexical_index), D.Some(visits)) =>
                            return D.Some(D.Cons({address = address, step = T.LexicalEntry(lexical_index), index = index, outdex = outdex}, visits))
                        _ =>
                            return D.None
                T.Join(spell, selector, selected) =>
                    let left <- child(address, 0)
                    let right <- child(address, 1)
                    let with_argument <- predict(selected, order, outdex, right, chosen[1])
                    case with_argument
                        D.Some(queue_one) =>
                            let with_head <- predict(selector, order, outdex, left, queue_one)
                            case with_head
                                D.Some(queue_two) =>
                                    let later <- descend(used, order, queue_two, outdex)
                                    case later
                                        D.Some(visits) =>
                                            return D.Some(D.Cons({address = address, step = T.MergeStep(spell), index = index, outdex = outdex}, visits))
                                        _ =>
                                            return D.None
                                _ =>
                                    return D.None
                        _ =>
                            return D.None
                T.Attract(which, spell, subtree) =>
                    let only <- child(address, 0)
                    let with_child <- predict(subtree, order, outdex, only, chosen[1])
                    case with_child
                        D.Some(queue_one) =>
                            let later <- descend(used, order, queue_one, outdex)
                            case later
                                D.Some(visits) =>
                                    return D.Some(D.Cons({address = address, step = T.MoveStep(which, spell), index = index, outdex = outdex}, visits))
                                _ =>
                                    return D.None
                        _ =>
                            return D.None

#! Annotate each node of a converging proof with its index and outdex, listing
#! the nodes in the order in which the parser finishes them.
export define annotate(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[D.List[Visit]] !{} =
    let partial <- ranks(rules, lexicon, start, proof)
    case partial
        D.Some(values) =>
            let complete <- total(values)
            case complete
                D.Some(order) =>
                    let numbered <- relabel(proof, 0)
                    let used <- uses(proof, (D.Nil : D.List[Int]))
                    let queue <- predict(numbered[0], order, 1, (D.Nil : D.List[Int]), (D.Nil : D.List[Prediction]))
                    case queue
                        D.Some(initial) =>
                            descend(used, order, initial, 1)
                        _ =>
                            return D.None
                _ =>
                    return D.None
        _ =>
            return D.None
```

## Movement dependencies

Size-based measures refer to movement dependencies, and so we need to know, for
each Move node, which subtree it displaces. The derivation tree does not say
this directly: an [`Attract`](derivations.qvr.md) node records only the index of
the chain it takes among the matching chains of the store. Let $M$ be the set
of nodes that are the root of a subtree undergoing movement, that is, the
selected daughters of the `Join` nodes at which
[`link`](chains.qvr.md#merge) stores a chain, and for $m \in M$ let $f(m)$ be
the highest Move node that checks a licensee of $m$.

To compute $f$, `follow` replays the proof with every occurrence silent and
uses the pronunciation of a stored chain as a name for it. When a `Join` at
address $a$ stores a chain, the chain is renamed to a code for $a$ that no
other `Join` shares. Since the chain operations carry the pronunciation of a
chain along unchanged until the chain is pronounced, comparing the names in
the store before and after a Move node identifies the chain that the node took.
If that chain is absent from the resulting store, the node is $f(m)$ for the
subtree $m$ that the name records. If the chain returns to the store with its
pronunciation fixed, as happens at an intermediate landing site that
pronounces it and at a covert intermediate step, `follow` restores its name.

This procedure applies unchanged under `Capacity(k)` with $k > 1$, where
several chains match one licensor and the proof chooses among them by index,
and under covert movement, where the final Move node of a chain is not the
position at which the chain is pronounced. A chain discarded under `Shared`
has no Move node of its own and contributes no dependency.

```qvr
#! A phrase rooted at the first address lands for the last time at the Move
#! node with the second address.
export family Displacement : Type deriving (Eq)
    constructor Landed : D.List[Int] * D.List[Int] -> Displacement

record Trace {item : Expression, origins : D.List[String * D.List[Int]], landed : D.List[Displacement]}

define tag(address : D.List[Int]) : String !{} =
    case address
        D.Nil =>
            return "m"
        D.Cons(which, rest) =>
            let more <- tag(rest)
            if which == 0 then
                return "0" + more
            else
                return "1" + more

define names(movers : D.List[Mover]) : D.List[String] !{} =
    case movers
        D.Nil =>
            return D.Nil
        D.Cons(Waiting(_, text, _), rest) =>
            let more <- names(rest)
            return D.Cons(text, more)

define absent(before : D.List[String], after : D.List[String]) : D.Option[String] !{} =
    case before
        D.Nil =>
            return D.None
        D.Cons(name, rest) =>
            let kept <- D.member[String](D.eq_string, name, after)
            if kept then
                absent(rest, after)
            else
                return D.Some(name)

define follow(rules : Rules, silent : D.List[T.Entry], proof : T.Tree, address : D.List[Int]) : D.Option[Trace] !{} =
    case proof
        T.Leaf(occurrence) =>
            let found <- D.nth[T.Entry](silent, occurrence)
            case found
                D.Some(T.Item(_, features)) =>
                    return D.Some({item = Expr(true, Parts("", "", ""), features, D.Nil), origins = (D.Nil : D.List[String * D.List[Int]]), landed = (D.Nil : D.List[Displacement])})
                _ =>
                    return D.None
        T.Join(spell, selector, selected) =>
            let left <- child(address, 0)
            let right <- child(address, 1)
            let head <- follow(rules, silent, selector, left)
            let argument <- follow(rules, silent, selected, right)
            case (head, argument)
                (D.Some(a), D.Some(b)) =>
                    let merged <- merge(rules, spell, D.Some(a.item), D.Some(b.item))
                    let origins <- D.append[String * D.List[Int]](a.origins, b.origins)
                    let landed <- D.append[Displacement](a.landed, b.landed)
                    case merged
                        D.Some(Expr(simple, _, stack, D.Cons(Waiting(status, "", tail), rest))) =>
                            let name <- tag(address)
                            let item = Expr(simple, Parts("", "", ""), stack, D.Cons(Waiting(status, name, tail), rest))
                            return D.Some({item = item, origins = D.Cons((name, right), origins), landed = landed})
                        D.Some(Expr(simple, _, stack, movers)) =>
                            return D.Some({item = Expr(simple, Parts("", "", ""), stack, movers), origins = origins, landed = landed})
                        _ =>
                            return D.None
                _ =>
                    return D.None
        T.Attract(which, spell, subtree) =>
            let only <- child(address, 0)
            let below <- follow(rules, silent, subtree, only)
            case below
                D.Some(t) =>
                    let moved <- move_at(rules, D.Some(t.item), which, spell)
                    let Expr(_, _, _, previous) = t.item
                    case moved
                        D.Some(Expr(simple, _, stack, movers)) =>
                            let before <- names(previous)
                            let after <- names(movers)
                            let gone <- absent(before, after)
                            case (gone, movers)
                                (D.Some(name), D.Cons(Waiting(status, "", tail), rest)) =>
                                    let item = Expr(simple, Parts("", "", ""), stack, D.Cons(Waiting(status, name, tail), rest))
                                    return D.Some({item = item, origins = t.origins, landed = t.landed})
                                (D.Some(name), _) =>
                                    let origin <- D.lookup[String, D.List[Int]](D.eq_string, name, t.origins)
                                    case origin
                                        D.Some(root) =>
                                            return D.Some({item = Expr(simple, Parts("", "", ""), stack, movers), origins = t.origins, landed = D.Cons(Landed(root, address), t.landed)})
                                        _ =>
                                            return D.None
                                _ =>
                                    return D.Some({item = Expr(simple, Parts("", "", ""), stack, movers), origins = t.origins, landed = t.landed})
                        _ =>
                            return D.None
                _ =>
                    return D.None

#! The movement dependencies of a converging proof, each pairing the root of a
#! moving subtree with the Move node at which it lands for the last time.
export define displacements(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[D.List[Displacement]] !{} =
    let q <- setting(rules, lexicon, start, proof)
    let checked <- spell(q, -1, "1", "0")
    let silent <- spelled(q.lexicon, q.used, 0, -1, "", "")
    case (checked, silent)
        (D.Some(_), D.Some(entries)) =>
            let trace <- follow(rules, entries, q.proof, (D.Nil : D.List[Int]))
            case trace
                D.Some(t) =>
                    return D.Some(t.landed)
                _ =>
                    return D.None
        _ =>
            return D.None
```

## Tenure and size

[Graf, Monette, & Zhang (2017, Definition 2)](https://doi.org/10.15398/jlm.v5i1.157)
define the *tenure* of a node $n$ as the number of steps for which the parser
holds it,

$$
\mathrm{ten}(n) = o(n) - \iota(n),
$$

and call a tenure *trivial* when $\mathrm{ten}(n) \leq 2$. Of two sisters, the
one that the parser expands second has a tenure of at least $2$ in any
derivation, so a tenure of $2$ reflects nothing beyond binary branching (see
[Graf & Marcinek, 2014](https://doi.org/10.3115/v1/W14-2004), for the choice of
threshold). Writing $T$ for the set of nodes
of the proof, the tenure-based measures are

$$
\mathrm{MaxT} = \max_{n \in T} \mathrm{ten}(n),
\qquad
\mathrm{SumT} = \sum_{\substack{n \in T \\ \mathrm{ten}(n) > 2}} \mathrm{ten}(n),
\qquad
\mathrm{Box} = \bigl|\{\, n \in T : \mathrm{ten}(n) > 2 \,\}\bigr|.
$$

$\mathrm{MaxT}$ and $\mathrm{SumT}$ are due to
[Kobele, Gerth, & Hale (2013)](https://doi.org/10.1007/978-3-642-39998-5_3), and
$\mathrm{Box}$, which measures the *payload* of the derivation, to
[Graf & Marcinek (2014)](https://doi.org/10.3115/v1/W14-2004).

The size-based measures mirror these for movement dependencies. They are
stated over the difference between the index of a mover and the index of its
highest Move node, which grows with the number of steps that separate the point
at which the parser commits to a landing site from the point at which it
reaches the phrase that lands there. We refer to this difference as the size of
the dependency, acknowledging that the same authors also use *size* for a
property of individual parse items that we do not compute.

$$
\mathrm{Movers} = |M|,
\qquad
\mathrm{MaxS} = \max_{m \in M} \bigl(\iota(m) - \iota(f(m))\bigr),
\qquad
\mathrm{SumS} = \sum_{m \in M} \bigl(\iota(m) - \iota(f(m))\bigr).
$$

$\mathrm{SumS}$ is the measure that
[Graf et al. (2015)](https://doi.org/10.3115/v1/W15-2301) introduce under the
name Gap, and $\mathrm{Movers}$ and $\mathrm{MaxS}$ are its counterparts to
$\mathrm{Box}$ and $\mathrm{MaxT}$
([Graf, Monette, & Zhang, 2017, §3.2](https://doi.org/10.15398/jlm.v5i1.157)).
A Move node dominates the phrase it attracts, so every size is positive, and we
take the maximum over an empty $M$ to be $0$. The fields of `Memory` are these
six quantities in the order $\mathrm{MaxT}$, $\mathrm{SumT}$, $\mathrm{Box}$,
$\mathrm{Movers}$, $\mathrm{MaxS}$, $\mathrm{SumS}$. The averages
$\mathrm{AvgT} = \mathrm{SumT} / \mathrm{Box}$ and
$\mathrm{AvgS} = \mathrm{SumS} / \mathrm{Movers}$ are quotients of exported
fields and are undefined for a derivation with no boxed node or no mover, which
is why `Memory` reports the numerators and denominators and leaves the division
to the caller.

```qvr
#! The number of steps for which the parser holds a node.
export define tenure(visit : Visit) : Int !{} =
    return visit.outdex - visit.index
export record Memory {max_tenure : Int, sum_tenure : Int, payload : Int, movers : Int, max_size : Int, sum_size : Int}

define index_of(address : D.List[Int], visits : D.List[Visit]) : D.Option[Int] !{} =
    case visits
        D.Nil =>
            return D.None
        D.Cons(visit, rest) =>
            let same <- D.List.eq[Int](D.eq_int, address, visit.address)
            if same then
                return D.Some(visit.index)
            else
                index_of(address, rest)

#! The difference between the index of a mover and the index of the Move node
#! at which it lands.
export define dependency_size(visits : D.List[Visit], dependency : Displacement) : D.Option[Int] !{} =
    let Landed(root, target) = dependency
    let low <- index_of(root, visits)
    let high <- index_of(target, visits)
    case (low, high)
        (D.Some(i), D.Some(f)) =>
            return D.Some(i - f)
        _ =>
            return D.None

define tenures(visits : D.List[Visit], best : Int, sum : Int, count : Int) : Int * Int * Int !{} =
    case visits
        D.Nil =>
            return (best, sum, count)
        D.Cons(visit, rest) =>
            let t <- tenure(visit)
            let top = select(t > best, t, best)
            if t > 2 then
                tenures(rest, top, sum + t, count + 1)
            else
                tenures(rest, top, sum, count)

define sizes(visits : D.List[Visit], dependencies : D.List[Displacement], best : Int, sum : Int, count : Int) : D.Option[Int * Int * Int] !{} =
    case dependencies
        D.Nil =>
            return D.Some((best, sum, count))
        D.Cons(dependency, rest) =>
            let s <- dependency_size(visits, dependency)
            case s
                D.Some(n) =>
                    sizes(visits, rest, select(n > best, n, best), sum + n, count + 1)
                _ =>
                    return D.None

#! The tenure-based and size-based measures of a converging proof.
export define memory(rules : Rules, lexicon : D.List[T.Entry], start : String, proof : T.Tree) : D.Option[Memory] !{} =
    let visits <- annotate(rules, lexicon, start, proof)
    let dependencies <- displacements(rules, lexicon, start, proof)
    case (visits, dependencies)
        (D.Some(nodes), D.Some(arcs)) =>
            let held <- tenures(nodes, 0, 0, 0)
            let moved <- sizes(nodes, arcs, 0, 0, 0)
            case moved
                D.Some(distances) =>
                    return D.Some({max_tenure = held[0], sum_tenure = held[1], payload = held[2], movers = distances[2], max_size = distances[0], sum_size = distances[1]})
                _ =>
                    return D.None
        _ =>
            return D.None
```

These measures idealize the parser as one that never pursues a wrong analysis,
so they bear on the cost of building the correct derivation and not on the cost
of finding it. They are also relative to an analysis: two lexicons that derive
the same string by different proofs can differ on every measure, which is what
allows the measures to compare syntactic proposals. The
[topicalization example](examples/memory.qvr.md) works through one derivation
in full and contrasts it with a derivation in which the object stays in place.
For the proof type and its projection, see
[checking a derivation](derivations.qvr.md); for a search that returns a proof
to measure, see [the recognizer](recognizer.qvr.md).

## References

- Graf, T., Fodor, B., Monette, J., Rachiele, G., Warren, A., & Zhang, C. (2015). A refined notion of memory usage for minimalist parsing. *Proceedings of the 14th Meeting on the Mathematics of Language (MoL 2015)*, 1–14. [doi:10.3115/v1/W15-2301](https://doi.org/10.3115/v1/W15-2301)
- Graf, T., & Marcinek, B. (2014). Evaluating evaluation metrics for minimalist parsing. *Proceedings of the Fifth Workshop on Cognitive Modeling and Computational Linguistics*, 28–36. [doi:10.3115/v1/W14-2004](https://doi.org/10.3115/v1/W14-2004)
- Graf, T., Monette, J., & Zhang, C. (2017). Relative clauses as a benchmark for Minimalist parsing. *Journal of Language Modelling*, 5(1), 57–106. [doi:10.15398/jlm.v5i1.157](https://doi.org/10.15398/jlm.v5i1.157)
- Kobele, G. M., Gerth, S., & Hale, J. (2013). Memory resource allocation in top-down minimalist parsing. *Formal Grammar*, 32–51. [doi:10.1007/978-3-642-39998-5_3](https://doi.org/10.1007/978-3-642-39998-5_3)
- Stabler, E. P. (2013). Two models of minimalist, incremental syntactic analysis. *Topics in Cognitive Science*, 5(3), 611–633. [doi:10.1111/tops.12031](https://doi.org/10.1111/tops.12031)

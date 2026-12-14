# Minimalist grammars

A [minimalist grammar](https://en.wikipedia.org/wiki/Minimalist_grammar) (MG)
puts all of its language-particular content in the lexicon
([Stabler, 1997](https://doi.org/10.1007/BFb0052152)). A lexical item pairs a
pronunciation with an ordered sequence of features, and two operations that are
the same for every grammar, Merge and Move, check those features one at a time.
What a phrase combines with, where it moves, and where it is pronounced all
follow from the order of the features on the items it contains.

The `mg` package states these operations three ways, each suited to a different
use: (i) as rules of a [deduction system](https://quivers.dev/guides/deduction/)
over positions in an input, which a chart parser can run under any
[semiring](https://quivers.dev/reference/qvr/semirings/); (ii) as functions on
expressions, which apply one rule at a time and expose every condition on it;
and (iii) as an interpreter and a recognizer for explicit derivation trees over
a finite lexicon. This module gives the smallest instance of the first, a chart
that tracks one mover, and the sections below say where the rest of the package
extends it.

## The formalism

Let $B$ be a finite set of base features such as $d$, $v$, and $\mathit{wh}$.
A lexical item bears a sequence of features drawn from four kinds: a category
$f$, a selector ${=}f$ that Merge checks against a category, a licensor ${+}f$
that Move checks against a licensee, and a licensee ${-}f$. In the item

$$
\textit{who} :: d\ {-}\mathit{wh},
$$

the category $d$ lets a verb select *who*, and the licensee ${-}\mathit{wh}$
requires the resulting phrase to move to the specifier of a head that bears
${+}\mathit{wh}$. A derivation *converges* when a single feature, the start
category, remains.

Two results about this formalism shape the package. First, a derived
expression need not be a tree. Since later steps see only the features of its
head and of the phrases that still have to move, an expression can be
represented as a tuple of *chains*, each a string paired with its unchecked
features ([Stabler & Keenan, 2003](https://doi.org/10.1016/S0304-3975(01)00351-6)).
[`mg.chains`](mg/chains.qvr.md) states Merge and Move over such tuples. Second,
when the Shortest Move Constraint bounds the number of chains, the string
languages of MGs are exactly those of the multiple context-free grammars of
[Seki, Matsumura, Fujii, & Kasami (1991)](https://doi.org/10.1016/0304-3975(91)90374-B)
([Michaelis, 2001a](https://doi.org/10.1007/3-540-45738-0_11),
[Michaelis, 2001b](https://doi.org/10.1007/3-540-48199-0_14);
[Harkema, 2001](https://doi.org/10.1007/3-540-48199-0_12)), and so MGs are
[mildly context-sensitive](https://en.wikipedia.org/wiki/Mildly_context-sensitive_grammar_formalism)
and can be recognized in polynomial time by a chart parser whose items record
one interval per chain
([Harkema, 2000](https://aclanthology.org/2000.iwpt-1.13/)). The charts in this
module and in [`mg.chart`](mg/chart.qvr.md) are of that kind.

## A map of the package

The package is organized around the three statements of Merge and Move.

- **Charts.** The `Merge` and `Move` signatures below track one mover.
  [`mg.chart`](mg/chart.qvr.md) tracks two and adds signatures for selection
  order, specifier islands, covert and rightward movement, adjunction,
  coordination, head movement, and slash features. The
  [worked grammars](mg/examples/charts.qvr.md) show how to extend a signature
  with a lexicon, a local rule, or a different semiring.
- **Chain operations.** [`mg.chains`](mg/chains.qvr.md) defines expressions and
  the functions `merge` and `move_at`, parameterized by a `Rules` record.
  [`mg.selection`](mg/selection.qvr.md) adds agreement and lexical selection,
  [`mg.adjunction`](mg/adjunction.qvr.md) ordered and unordered adjunction,
  [`mg.coordination`](mg/coordination.qvr.md) across-the-board movement,
  [`mg.hypotheses`](mg/hypotheses.qvr.md) missing expressions, and
  [`mg.third`](mg/third.qvr.md) a third structure-building operation.
  [`mg.notation`](mg/notation.qvr.md) lets a lexicon be written as
  `[| ="d" +"wh" "c" |]` instead of with constructors.
- **Derivations.** [`mg.derivations`](mg/derivations.qvr.md) checks an explicit
  proof against a lexicon and projects it to a shared tree,
  [`mg.recognizer`](mg/recognizer.qvr.md) searches for a proof of a token list,
  [`mg.memory`](mg/memory.qvr.md) locates the leaves of a proof in the string
  and measures the memory that a top-down parser would need to build it, and
  [`mg.dependencies`](mg/dependencies.qvr.md) interprets dependency trees with
  persistent features.

```qvr
import grammar as G
import grammar.yield as Y
```

## A typed inventory of movers

A grammar with one live mover still distinguishes kinds of mover: a phrase
waiting to check case is not interchangeable with one waiting to check wh. For
each licensee name in its argument, the
[meta-level definition](https://quivers.dev/reference/qvr/meta-and-deriving/)
`declare` generates a type with two constructors, one for an empty slot and one
for a slot that records the endpoints of a constituent. For the name `Wh`,
these are `EmptyWh` and `CarryWh(i, j)` of type `SlotWh`. The product of the
slot types, with the single constructor `Slots`, is the type `Movers` of the
entire store.

Licensee names must be distinct, since each is the suffix of its constructors.
The resulting types let a computation refer to a particular mover, as the
[introductory grammar](mg/examples/movement.qvr.md) does, without adding
arguments to the chart rules.

```qvr
#! Generate a typed slot for each licensee in the order in which it occurs in
#! the inventory.
export meta define declare(licensees : Seq[String]) : Seq[SynDecl] !{} =
    let types <- slot_types(licensees)
    let fields <- slot_fields(licensees)
    let slots = ConstructorSig("Slots", SeqNil, fields, TypeName("Movers"))
    let movers = DeclFamily("Movers", SeqNil, SeqNil, SeqCons(slots, SeqNil))
    let declarations <- seq_append[SynDecl](types, SeqCons(movers, SeqNil))
    return declarations

meta define slot_types(names : Seq[String]) : Seq[SynDecl] !{} =
    case names
        SeqNil =>
            return SeqNil
        SeqCons(name, tail) =>
            let ty = TypeName("Slot" + name)
            let empty = ConstructorSig("Empty" + name, SeqNil, SeqNil, ty)
            let endpoints = SeqCons(TypeName("Int"), SeqCons(TypeName("Int"), SeqNil))
            let occupied = ConstructorSig("Carry" + name, SeqNil, endpoints, ty)
            let slot = DeclFamily("Slot" + name, SeqNil, SeqNil, SeqCons(empty, SeqCons(occupied, SeqNil)))
            let more <- slot_types(tail)
            return SeqCons(slot, more)

meta define slot_fields(names : Seq[String]) : Seq[SynType] !{} =
    case names
        SeqNil =>
            return SeqNil
        SeqCons(name, tail) =>
            let rest <- slot_fields(tail)
            return SeqCons(TypeName("Slot" + name), rest)
```

## Selection and movement

The signatures extend the `Chart` signature of the
[`grammar`](https://github.com/quivers-dev/grammar/blob/main/grammar.qvr.md)
package and its
[two-interval items](https://github.com/quivers-dev/grammar/blob/main/grammar/yield.qvr.md),
and their items are judgments about intervals of the input. Writing
$[i, j : \gamma]$ for `span(I, J, γ)`, the claim that the words from position
$i$ to position $j$ form an expression with feature sequence $\gamma$ and no
mover, and $[i, j : \gamma;\ k, l : \delta]$ for `pair(I, J, K, L, chains(γ, δ))`,
the claim that the head occupies $[i, j]$ while a mover with licensees $\delta$
occupies $[k, l]$, the `Merge` signature has the rules

$$
\frac{[i, k : {=}f\,\gamma] \qquad [k, j : f]}{[i, j : \gamma]}\ \texttt{merge\_one}
\qquad
\frac{[i, k : f] \qquad [k, j : {\Leftarrow}f\,\gamma]}{[i, j : \gamma]}\ \texttt{merge\_two}
$$

$$
\frac{[i, j : {=}f\,\gamma] \qquad [k, l : f\ {-}g\,\delta]}{[i, j : \gamma;\ k, l : {-}g\,\delta]}\ \texttt{merge\_three}
\qquad
\frac{[i, j : c]}{\mathrm{span}(i, j, c)}\ \texttt{complete}
$$

where ${\Leftarrow}f$ is the leftward selector `LeftSel(F)`. A saturated
argument must be adjacent to its selector, on the right of `Sel` and on the
left of `LeftSel`. An argument that still has a licensee to check imposes no
adjacency: its interval is recorded in the second half of the item, to be
related to the head's interval only when it lands. The `complete` rule turns an
expression whose only remaining feature is a category into a `span` labeled
with that category, which is the form of the goal.

The `Move` signature adds the two rules of movement:

$$
\frac{[k, j : {+}f\,\gamma;\ i, k : {-}f]}{[i, j : \gamma]}\ \texttt{move\_one}
\qquad
\frac{[i, j : {+}f\,\gamma;\ k, l : {-}f\ {-}g\,\delta]}{[i, j : \gamma;\ k, l : {-}g\,\delta]}\ \texttt{move\_two}
$$

A mover that checks its last licensee must end where the head begins, and the
result spans both. A mover with a further licensee keeps its interval and
exposes the next feature. Since `complete` applies only to a `span`, an
outstanding mover prevents convergence. The
[introductory grammar](mg/examples/movement.qvr.md#order-and-the-last-licensee)
tests each of these conditions.

```qvr
#! Use the same lexical feature notation in the compact and multi-mover charts.
export deduction signature Features
    extends G.Chart
    atoms Cat, Sel, LeftSel, Lic, Lce, next, end

#! A saturated argument can merge on either side. An argument selected on the
#! right with further licensees occupies the second span.
export deduction signature Merge
    extends Features, Y.TwoSpans
    atoms chains
    rule merge_one : span(I, K, next(Sel(F), R)), span(K, J, next(Cat(F), end)) |- span(I, J, R)
    rule merge_two : span(I, K, next(Cat(F), end)), span(K, J, next(LeftSel(F), R)) |- span(I, J, R)
    rule merge_three : span(I, J, next(Sel(F), R)), span(K, L, next(Cat(F), next(Lce(G), T))) |- pair(I, J, K, L, chains(R, next(Lce(G), T)))
    rule complete : span(I, J, next(Cat(S), end)) |- span(I, J, S)

#! After Move checks the first matching licensee, the mover remains in its slot
#! just in case it has another licensee to check.
export deduction signature Move
    extends Merge
    rule move_one : pair(K, J, I, K, chains(next(Lic(F), R), next(Lce(F), end))) |- span(I, J, R)
    rule move_two : pair(I, J, K, L, chains(next(Lic(F), R), next(Lce(F), next(Lce(G), T)))) |- pair(I, J, K, L, chains(R, next(Lce(G), T)))
```

These two signatures suffice for a grammar in which no two phrases are ever
waiting to move at once, e.g. one with
successive-cyclic movement of a single phrase. Remnant movement, and a clause
in which both the subject and a wh phrase move, need the two-mover
[`mg.chart`](mg/chart.qvr.md) or, beyond two, the
[recognizer](mg/recognizer.qvr.md), whose rules generalize the ones given
here.

## References

- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
- Harkema, H. (2001). A characterization of minimalist languages. *Logical Aspects of Computational Linguistics*, 193–211. [doi:10.1007/3-540-48199-0_12](https://doi.org/10.1007/3-540-48199-0_12)
- Michaelis, J. (2001a). Derivational minimalism is mildly context-sensitive. *Logical Aspects of Computational Linguistics*, 179–198. [doi:10.1007/3-540-45738-0_11](https://doi.org/10.1007/3-540-45738-0_11)
- Michaelis, J. (2001b). Transforming linear context-free rewriting systems into minimalist grammars. *Logical Aspects of Computational Linguistics*, 228–244. [doi:10.1007/3-540-48199-0_14](https://doi.org/10.1007/3-540-48199-0_14)
- Seki, H., Matsumura, T., Fujii, M., & Kasami, T. (1991). On multiple context-free grammars. *Theoretical Computer Science*, 88(2), 191–229. [doi:10.1016/0304-3975(91)90374-B](https://doi.org/10.1016/0304-3975(91)90374-B)
- Stabler, E. (1997). Derivational minimalism. *Logical Aspects of Computational Linguistics*, 68–95. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Stabler, E. P., & Keenan, E. L. (2003). Structural similarity within and among languages. *Theoretical Computer Science*, 293(2), 345–363. [doi:10.1016/S0304-3975(01)00351-6](https://doi.org/10.1016/S0304-3975(01)00351-6)

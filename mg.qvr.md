# Minimalist grammars

The `mg` package provides chart signatures, operations on feature sequences,
and proof interpreters for minimalist grammars. The compact chart below
provides Merge and Move with one live mover, and
[`mg.chart`](mg/chart.qvr.md) can track two. The
[worked grammars](mg/examples/charts.qvr.md) show how to extend a signature
with a lexicon, a local rule, or a different semiring.

Use [feature notation](mg/notation.qvr.md) to write lexical entries,
[chain operations](mg/chains.qvr.md) to apply particular rules, and the
[derivation checker](mg/derivations.qvr.md) to check a proof against a lexicon.
The [proof projection](mg/derivations.qvr.md#inspecting-a-proof) retains the
choices made at Merge and Move and lets a caller locate each leaf in the input.
The [recognizer](mg/recognizer.qvr.md) searches a bounded Merge and Move
fragment. The modules for [coordination](mg/coordination.qvr.md),
[adjunction](mg/adjunction.qvr.md), and [agreement](mg/selection.qvr.md)
describe extensions to these operations.

## Minimalist grammars in a chart

A lexical item in a minimalist grammar bears an ordered sequence of features. In `next(F, R)`, `F` is the first unchecked feature and `R` is the
sequence that remains once `F` has been checked. The [introductory
grammar](mg/examples/movement.qvr.md) allows one mover at a time, and
[mg.chart](mg/chart.qvr.md) provides rules for two simultaneous movers.

```qvr
import grammar as G
import grammar.yield as Y
```

## A typed inventory

For a given licensee, `declare` generates one constructor for an empty slot and
one for a slot that records the constituent's endpoints. The product of these
alternatives gives the type of the entire store. Licensees must be distinct
because each gives the suffix of its constructors.

The resulting slots let computations refer to the movers without adding
arguments to the chart rules. [Writing a feature sequence](mg/notation.qvr.md)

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

A saturated argument can concatenate on either side of its selector. When a
rightward argument still has a licensee to check, the second interval of `pair`
holds its yield until a matching licensor attracts it. An intermediate step
preserves the endpoints, and the final step concatenates the mover on the left.
Since `complete` applies only to `span`, an outstanding mover prevents
convergence. [Selection and successive
movement](mg/examples/movement.qvr.md#order-and-the-last-licensee)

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

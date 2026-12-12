# Locating repeated and silent leaves

A proof leaf gives the index of an entry in the lexicon. Here the entry for
*it* occurs twice, so projecting the proof yields two tips with the same
label and distinct paths. The silent head has its own tip. The input order is
*who it it*, with the second *it* in the proof preceding the first on the
surface.

```qvr
import grammar.derivation as V
import mg.chains as M
import mg.derivations as T
import std.data as D
open M

define lexicon() : D.List[T.Entry] !{} =
    let wh_selector = Sel(ByStatus, Separate, "q", Lic(Overt, "wh", Cat("c", End)))
    let head = T.Item("", Sel(ByStatus, Separate, "d", Sel(ByStatus, Separate, "d", wh_selector)))
    let pronoun = T.Item("it", Cat("d", End))
    let wh = T.Item("who", Cat("q", Lce("wh", End)))
    return D.Cons(head, D.Cons(pronoun, D.Cons(wh, D.Nil)))

define proof() : T.Tree !{} =
    let complement = T.Join(Pending, T.Leaf(0), T.Leaf(1))
    let specifier = T.Join(Pending, complement, T.Leaf(1))
    return T.Attract(0, Pending, T.Join(Pending, specifier, T.Leaf(2)))

define spell(tree : T.Tree) : D.Option[String] !{} =
    let rules <- standard()
    let entries <- lexicon()
    T.realize(rules, entries, "c", tree)
```

## Aligning lexical occurrences

The location function uses the path to distinguish the two uses of the same
entry. The first token is the attracted wh phrase. The silent head occupies
boundary 2, between the two tokens for *it*. A projected proof starts with its
locations unspecified, allowing the caller to choose how to associate each
leaf with an input position. [Proof labels](../derivations.qvr.md#inspecting-a-proof)

```qvr
define locate(occurrence : V.Occurrence[T.ProofStep]) : V.Location !{} =
    case occurrence
        V.Occurs(T.LexicalEntry(0), _, _) =>
            return V.AtBoundary(2)
        V.Occurs(T.LexicalEntry(1), _, D.Cons(0, D.Cons(0, D.Cons(0, D.Cons(1, D.Nil))))) =>
            return V.AtToken(2)
        V.Occurs(T.LexicalEntry(1), _, D.Cons(0, D.Cons(0, D.Cons(1, D.Nil)))) =>
            return V.AtToken(1)
        V.Occurs(T.LexicalEntry(2), _, _) =>
            return V.AtToken(0)
        _ =>
            return V.Unlocated

define same_occurrence(x : V.Occurrence[T.ProofStep], y : V.Occurrence[T.ProofStep]) : Bool !{} =
    V.Occurrence.eq[T.ProofStep](T.ProofStep.eq, x, y)

define same_alignment(x : V.Alignment[T.ProofStep], y : V.Alignment[T.ProofStep]) : Bool !{} =
    V.Alignment.eq[T.ProofStep](T.ProofStep.eq, x, y)

define locations() : Bool !{} =
    let original <- proof()
    let unlocated <- T.project(original)
    let located <- V.map_locations[T.ProofStep](unlocated, locate)
    let silent_path = D.Cons(0, D.Cons(0, D.Cons(0, D.Cons(0, D.Nil))))
    let first_it_path = D.Cons(0, D.Cons(0, D.Cons(0, D.Cons(1, D.Nil))))
    let second_it_path = D.Cons(0, D.Cons(0, D.Cons(1, D.Nil)))
    let wh_path = D.Cons(0, D.Cons(1, D.Nil))
    let silence = V.Occurs(T.LexicalEntry(0), V.AtBoundary(2), silent_path)
    let first_it = V.Occurs(T.LexicalEntry(1), V.AtToken(2), first_it_path)
    let second_it = V.Occurs(T.LexicalEntry(1), V.AtToken(1), second_it_path)
    let wh = V.Occurs(T.LexicalEntry(2), V.AtToken(0), wh_path)
    let proof_order <- V.leaves[T.ProofStep](located)
    let input_order <- V.align[T.ProofStep](located, 3)
    let absent <- V.align[T.ProofStep](unlocated, 3)
    let expected_proof = D.Cons(silence, D.Cons(first_it, D.Cons(second_it, D.Cons(wh, D.Nil))))
    let expected_input = V.Aligned(D.Cons(wh, D.Cons(second_it, D.Cons(first_it, D.Nil))), D.Cons(silence, D.Nil))
    let correct_proof <- D.List.eq[V.Occurrence[T.ProofStep]](same_occurrence, proof_order, expected_proof)
    let correct_input <- same_alignment(input_order, expected_input)
    let missing <- same_alignment(absent, V.Invalid(V.MissingLocation(silent_path)))
    return correct_proof && correct_input && missing

test "repeated lexical entries have distinct paths and a silent head has its own position" =
    expect spell(proof()) == D.Some("whoitit")
    expect locations()
```

## Inspecting an unchecked tree

Projection also retains the labels and argument choices of trees that still
need checking. The second test passes an out-of-range lexical index to
`realize` and inspects the projected Merge and Move labels independently.

```qvr
define unchecked() : T.Tree !{} =
    return T.Attract(2, Fixed, T.Join(Fixed, T.Leaf(0), T.Leaf(8)))

define choices() : Bool !{} =
    let original <- unchecked()
    let tree <- T.project(original)
    case tree
        V.DerivationBranch(T.MoveStep(2, Fixed), D.Cons(V.DerivationBranch(T.MergeStep(Fixed), _), D.Nil)) =>
            let head = V.Occurs(T.LexicalEntry(0), V.Unlocated, D.Cons(0, D.Cons(0, D.Nil)))
            let argument = V.Occurs(T.LexicalEntry(8), V.Unlocated, D.Cons(0, D.Cons(1, D.Nil)))
            let leaves <- V.leaves[T.ProofStep](tree)
            D.List.eq[V.Occurrence[T.ProofStep]](same_occurrence, leaves, D.Cons(head, D.Cons(argument, D.Nil)))
        _ =>
            return false

test "projection retains operation choices without requiring successful realization" =
    expect choices()
    expect spell(unchecked()) == D.None
```

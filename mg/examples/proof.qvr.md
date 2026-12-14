# Locating repeated and silent leaves

A leaf of a [proof](../derivations.qvr.md) gives the index of a lexical entry,
and this is not enough to say where the leaf is pronounced. The same entry can
be used twice, in which case two leaves have one label, and a silent head is
not pronounced at all. This example works through a proof with both
properties and aligns its leaves with the input, first by hand and then with
[`mg.memory.locate`](../memory.qvr.md#locating-tips-in-the-input).

## A proof with a repeated entry

The lexicon has three entries: a silent head that selects two pronouns and a
wh phrase and then attracts the wh phrase; the pronoun *it*; and the wh word
*who*. The proof uses the entry for *it* twice. The derived string is *who it it*, and the
order of the two pronouns in the string is the reverse of their order in the
proof: the first *it* is the complement of the silent head and follows it,
while the second is a specifier and precedes it.

```qvr
import grammar.derivation as V
import mg.chains as M
import mg.derivations as T
import mg.memory as S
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

Projecting the proof yields two tips labeled `LexicalEntry(1)` with distinct
addresses, and a tip for the silent head. The function `locate` uses the
address to tell the two uses of *it* apart. The attracted wh phrase is token
0, the second *it* of the proof is token 1, and the first is token 2. The
silent head is located at boundary 2, between the two pronouns.

The test compares two orders of the same occurrences. `leaves` returns them in
proof order, with the silent head first, and `align` returns the pronounced
occurrences in input order and the silent ones separately. A projected proof
starts with every location unspecified, and aligning it before any location
has been supplied reports the address of the first unlocated leaf.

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

[`project`](../derivations.qvr.md#inspecting-a-proof) copies the shape of a
tree and does not check it, so it also retains the labels and choices of a
tree that the grammar rejects. The tree below names a lexical index that does
not exist and requests a pronunciation that the rules do not allow. `realize`
returns `D.None` for it, while its projection still shows a Move step with
index 2 above a Merge step, each with the pronunciation choice `Fixed`.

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

## Computing the alignment

The locations supplied by hand above are determined by the proof and the
lexicon, and `mg.memory.locate` computes them. For the proof of *who it it*,
the computed tree has the same leaves, with the same locations, as the tree
located by hand, and so the two align identically with an input of three
tokens. Since a location is a claim about the derived string, `locate` is
defined only for a proof that converges, and it returns `D.None` for the
unchecked tree of the previous section.

```qvr
define computed() : Bool !{} =
    let rules <- standard()
    let entries <- lexicon()
    let original <- proof()
    let unlocated <- T.project(original)
    let by_hand <- V.map_locations[T.ProofStep](unlocated, locate)
    let automatic <- S.locate(rules, entries, "c", original)
    case automatic
        D.Some(tree) =>
            let expected <- V.align[T.ProofStep](by_hand, 3)
            let actual <- V.align[T.ProofStep](tree, 3)
            let same_input <- same_alignment(actual, expected)
            let expected_leaves <- V.leaves[T.ProofStep](by_hand)
            let actual_leaves <- V.leaves[T.ProofStep](tree)
            let same_leaves <- D.List.eq[V.Occurrence[T.ProofStep]](same_occurrence, actual_leaves, expected_leaves)
            return same_input && same_leaves
        _ =>
            return false

define rejected() : Bool !{} =
    let rules <- standard()
    let entries <- lexicon()
    let tree <- unchecked()
    let automatic <- S.locate(rules, entries, "c", tree)
    case automatic
        D.None =>
            return true
        _ =>
            return false

test "the computed locations agree with the alignment given by hand" =
    expect computed()
    expect rejected()
```

For the uses of a located tree, namely the order in which a top-down
parser visits the nodes of a proof and the memory it needs to do so, see the
[topicalization example](memory.qvr.md).

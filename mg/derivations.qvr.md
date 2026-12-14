# Checking a derivation

The [chain operations](chains.qvr.md) apply one step of Merge or Move to
expressions that the caller has already built. A complete analysis of a
sentence is a tree of such steps, and to compare analyses, replay the output
of a parser, or compute a measure over a derivation, we need that tree as a
value in its own right. This module defines the type `Tree` of explicit proofs
over a finite lexicon, an interpreter `derive` that checks a proof against a
`Rules` record, and a projection `project` to the derivation tree that the
grammar packages share.

```qvr
import grammar.derivation as V
import mg.chains as M
import std.data as D
open M

export family Entry : Type
    constructor Item : String * Stack -> Entry

#! Leaves index the lexicon, and internal nodes record whatever the rule
#! requires beyond the information recoverable from its daughters. Tree.fold
#! allows independent interpretations of a single proof.
export family Tree : Type deriving (Eq, Fold)
    constructor Leaf : Int -> Tree
    constructor Join : Pronunciation * Tree * Tree -> Tree
    constructor Attract : Int * Pronunciation * Tree -> Tree
```

## Proofs

A proof is a term of the grammar

$$
t ::= \mathrm{Leaf}(i) \mid \mathrm{Join}(\pi, t_1, t_2) \mid \mathrm{Attract}(n, \pi, t),
$$

where $i$ is the zero-based index of an entry in the lexicon, $\pi$ is a
pronunciation choice (`Pending` or `Fixed`), and $n$ is the index of the chain
to move among those that match the licensor. A proof thus records exactly what
the rules do not determine. Two lexical entries can share a pronunciation
while differing in their features, as silent heads of different categories
do, and so a leaf names an entry and not a word. In `Join`, the selector is the
first subtree whatever its position in the string. In `Attract`, the index is
needed only when [locality](chains.qvr.md#choosing-the-rules) permits several
matching chains, and is $0$ otherwise.

## One grammar for the entire tree

The interpretation of a proof is defined by recursion on its structure. For a
lexicon $\mathrm{Lex}$ whose entry $i$ is $(s_i, \gamma_i)$,

$$
\begin{aligned}
[\![\mathrm{Leaf}(i)]\!] &= \langle s_i :: \gamma_i \rangle,\\
[\![\mathrm{Join}(\pi, t_1, t_2)]\!] &= \mathrm{merge}_{\pi}([\![t_1]\!], [\![t_2]\!]),\\
[\![\mathrm{Attract}(n, \pi, t)]\!] &= \mathrm{move}_{n, \pi}([\![t]\!]),
\end{aligned}
$$

with every step evaluated under the same `Rules` record and each operation
undefined when its licensing conditions fail. A derivation thus uses the
same order, locality, and extraction conditions at every node. The function
`derive` returns the expression $[\![t]\!]$, which may still have features to
check, and `realize` returns its string just in case it
[converges](chains.qvr.md#convergence) at the designated start category.

Since [`merge`](chains.qvr.md#merge) and [`move_at`](chains.qvr.md#move) are
functions, `derive` is a deterministic bottom-up evaluation, and under
`Capacity(k)` the feature component of the expression it assigns to a subtree
ranges over a finite set: the head's features derive from a suffix of a lexical
feature sequence, and the store holds at most $k$ chains per licensee, each
likewise drawn from a finite set. Ignoring strings, `derive` thus behaves as
a bottom-up tree automaton with finitely many states, which suggests that the
proofs that `realize` accepts for a given lexicon form a
[regular tree language](https://en.wikipedia.org/wiki/Regular_tree_grammar),
though the strings they derive need not form a context-free language. We do
not prove this for every setting of the rules.

`Tree` derives a fold, so other interpretations of the same proof can be
defined without writing the recursion again. The
[proof-checking tests](examples/conformance.qvr.md#proof-checking) replay a wh
question and vary the start category, the features left unchecked, and the
lexical indices.

```qvr
export define derive(rules : Rules, lexicon : D.List[Entry], proof : Tree) : D.Option[Expression] !{} =
    case proof
        Leaf(index) =>
            let found <- D.nth[Entry](lexicon, index)
            case found
                D.Some(Item(text, features)) =>
                    lexical(text, features)
                _ =>
                    return D.None
        Join(spell, selector, selected) =>
            let head <- derive(rules, lexicon, selector)
            let arg <- derive(rules, lexicon, selected)
            merge(rules, spell, head, arg)
        Attract(which, spell, subtree) =>
            let phrase <- derive(rules, lexicon, subtree)
            move_at(rules, phrase, which, spell)

export define realize(rules : Rules, lexicon : D.List[Entry], start : String, proof : Tree) : D.Option[String] !{} =
    let result <- derive(rules, lexicon, proof)
    complete(start, result)
```

## Inspecting a proof

`project` copies the shape of a proof into a
[`grammar.derivation.Tree`](https://github.com/quivers-dev/grammar/blob/main/grammar/derivation.qvr.md)
labeled by `ProofStep`. A `MergeStep` retains the pronunciation choice and has
the selector and the selected expression as its children, in that order. A
`MoveStep` retains both the index passed to `move_at` and the pronunciation
choice, and has the original subtree as its only child. A tip labeled
`LexicalEntry(i)` names a lexical entry.

Two uses of one entry have the same label, and they are distinguished by their
*address*, the list of zero-based child indices on the path from the root,
which `grammar.derivation.leaves` returns with each tip. Every tip of a
projected proof initially has the location `Unlocated`. The projection does not
check the proof, and so it also applies to a tree that `derive` rejects.

There are two ways to locate the tips. A caller that has an alignment from
another source can supply it with `grammar.derivation.map_locations`, as the
[example on repeated and silent leaves](examples/proof.qvr.md) does by hand.
For a proof that converges, [`mg.memory.locate`](memory.qvr.md#locating-tips-in-the-input)
computes the location of every tip from the proof itself, placing each
pronounced occurrence at a token and each silent occurrence at a boundary.

```qvr
export family ProofStep : Type deriving (Eq)
    constructor LexicalEntry : Int -> ProofStep
    constructor MergeStep : Pronunciation -> ProofStep
    constructor MoveStep : Int * Pronunciation -> ProofStep

export define project(proof : Tree) : V.Tree[ProofStep] !{} =
    case proof
        Leaf(index) =>
            return V.Tip(LexicalEntry(index), V.Unlocated)
        Join(spell, selector, selected) =>
            let head <- project(selector)
            let argument <- project(selected)
            return V.DerivationBranch(MergeStep(spell), D.Cons(head, D.Cons(argument, D.Nil)))
        Attract(which, spell, subtree) =>
            let child <- project(subtree)
            return V.DerivationBranch(MoveStep(which, spell), D.Cons(child, D.Nil))
```

A proof to check can be written directly or returned by
[`recognize`](recognizer.qvr.md). For measures of the memory that a top-down
parser needs to build a proof, see [`mg.memory`](memory.qvr.md).

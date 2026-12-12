# Extending the chart signatures

The first deduction counts the derivations of a sentence with remnant movement.
The second retains the inventory of features, adds a rule introducing pronouns,
and uses Boolean weights to test whether the grammar licenses an input. The
third varies the order of selection and whether extraction from specifiers is
possible. [Chart signatures](../chart.qvr.md)

```qvr
import mg.chart as C
import std.semiring

object Word : FinSet 24
object Count : Real 1
```

## Remnant movement

In [Harkema (2000), examples 1–2](https://aclanthology.org/2000.iwpt-1.13/), `1`
selects `2`, and both retain movement features when `3` selects the resulting
phrase. Moving `2` yields `23`, leaving `1` available for movement. Once `4`
selects `23`, moving `1` yields `1423`. The controls interchange the middle two
tokens or remove one token, and the [proof search](recognition.qvr.md) checks
the analysis independently.

```qvr
# In Harkema’s derivation, moving the remnant strands the material extracted at
# the first step, separating the two original categories.
deduction Remnant[W = std.semiring.Counting] : Word -> Word [start=S, depth=22, tolerance=0.0]
    extends C.Standard
    atoms A, B, D, P, Q, one, two, three, four
    lexicon
        "1" : next(Sel(B), next(Cat(A), next(Lce(P), end))) = one
        "2" : next(Cat(B), next(Lce(Q), end)) = two
        "3" : next(Sel(A), next(Lic(Q), next(Cat(D), end))) = three
        "4" : next(Sel(D), next(Lic(P), next(Cat(S), end))) = four

program remnant : Word -> Count
    let chart = parse(Remnant, sentence)
    score count = chart.goal_weight()
    return count

test "remnant movement requires two distinct live chains" [numbers=float64, fuel=12000000] =
    expect remnant(sentence=["1", "4", "2", "3"]) == 1 within 1e-9
    expect remnant(sentence=["1", "2", "4", "3"]) == 0 within 1e-9
    expect remnant(sentence=["1", "4", "3"]) == 0 within 1e-9
```

## Extending a signature

A lexical entry of type `Pronoun` can participate in a derivation only by way of
the local `pronoun` rule. The position of each argument is constrained by
`DirectionalMG`, with the remaining signatures making further operations
available. A Boolean goal suffices to determine whether a derivation succeeds.
To count readings, we would also have to distinguish any spurious ambiguity
introduced by the additional rules.

```qvr
deduction Consumer[W = std.semiring.Boolean] : Word -> Word [start=S, depth=25]
    extends C.DirectionalMG, C.Covert, C.Rightward, C.AdjunctIsland, C.Hypotheses, C.Incorporation
    atoms D, V, Case, Wh, Pronoun, lexeme
    rule pronoun : span(I, J, Pronoun) |- span(I, J, next(Cat(D), end))
    lexicon
        "d" : Pronoun = lexeme
        "left" : next(LeftSel(D), next(Cat(S), end)) = lexeme
        "object" : next(Cat(D), next(Lce(Case), end)) = lexeme
        "weak" : next(Sel(D), next(Weak(Case), next(Cat(S), end))) = lexeme
        "strong" : next(Sel(D), next(Lic(Case), next(Cat(S), end))) = lexeme
        "wh" : next(Cat(D), next(Lce(Case), next(Lce(Wh), end))) = lexeme
        "raise" : next(Sel(D), next(Lic(Case), next(Weak(Wh), next(Cat(S), end)))) = lexeme
        "post" : next(Cat(D), next(Lce(Post(S)), end)) = lexeme
        "adv" : next(AdjRight(S), end) = lexeme
        "clause" : next(Cat(S), end) = lexeme
        "and" : Conj(S) = lexeme
        "prefix" : next(Prefix(V), next(Cat(S), end)) = lexeme
        "suffix" : next(Suffix(V), next(Cat(S), end)) = lexeme
        "v" : next(Sel(D), next(Cat(V), end)) = lexeme
        "which" : next(Cat(D), next(Lce(Wh), end)) = lexeme
        "both" : next(Sel(D), next(LeftSel(D), next(Lic(Case), next(Lic(Wh), next(Cat(S), end))))) = lexeme
        "andv" : Conj(V) = lexeme
        "gap" : next(Gap(D, next(Lce(Case), next(Lce(Wh), end))), next(Lic(Case), next(Cat(V), end))) = lexeme
        "bare" : next(Gap(D, next(Lce(Wh), end)), next(Cat(V), end)) = lexeme
        "c" : next(Sel(V), next(Lic(Wh), next(Cat(S), end))) = lexeme
        "dup" : next(Sel(D), next(LeftSel(D), next(Lic(Case), next(Lic(Case), next(Cat(S), end))))) = lexeme
```

## Reading the Boolean goals

Since this grammar admits at most one full-span goal, it suffices to inspect the
first weighted item returned by `Consumer.goals`. If the resulting list is
empty, the grammar rejects the string.

```qvr
define accepted(rows : Consumer.WeightedItems) : Bool !{} =
    case rows
        Consumer.weighted_cons(_, weight, _) =>
            return weight
        _ =>
            return false

define two(a : String, b : String) : Bool !{} =
    let goals <- Consumer.goals([a, b], Consumer.weighted_nil)
    accepted(goals)

define three(a : String, b : String, c : String) : Bool !{} =
    let goals <- Consumer.goals([a, b, c], Consumer.weighted_nil)
    accepted(goals)
```

## Pronunciation sites

In these entries, the weak licensor requires the object to be pronounced in
situ, while the strong licensor requires overt movement. When the object
undergoes two successive checks, it can also be pronounced at the intermediate
landing site. The `post` entry tests whether the category that licenses
extraposition remains available for selection. [Pronunciation and extraposition
rules](../chart.qvr.md#where-a-mover-is-pronounced)

```qvr
test "a downstream Boolean chart extends selection with a local pronoun rule" [fuel=12000000] =
    expect two(a="d", b="left")
    expect not two(a="left", b="d")

test "the licensor determines where a chain can be pronounced" [fuel=12000000] =
    expect two(a="weak", b="object")
    expect not two(a="object", b="weak")
    expect two(a="object", b="strong")
    expect not two(a="strong", b="object")
    expect two(a="wh", b="raise")

test "a rightward mover targets the retained category" [fuel=12000000] =
    expect two(a="left", b="post")
    expect not two(a="post", b="left")
```

## Maintaining the category and the mover store

The modifier can attach only on its designated side, and two saturated clauses
can coordinate. When `v` prefixes the higher head, its complement `d` remains
behind. The final pair of three-word strings isolates the contribution of the
exposed features by varying how many are distinct while holding the number of
movers fixed.

```qvr
test "adjunction and saturated coordination preserve their host category" [fuel=12000000] =
    expect two(a="clause", b="adv")
    expect not two(a="adv", b="clause")
    expect three(a="clause", b="and", c="clause")

test "only the selected head incorporates" [fuel=12000000] =
    expect three(a="v", b="prefix", c="d")
    expect three(a="suffix", b="v", c="d")
    expect not three(a="v", b="d", c="prefix")

test "two matching case features cannot occupy distinct mover slots" [fuel=12000000] =
    expect three(a="which", b="object", c="both")
    expect not three(a="object", b="object", c="dup")
```

## A single wh phrase for two gaps

Each occurrence of `v` selects the same overt occurrence of `which`. Since
coordination retains a single interval for the two matching chains, the clausal
head need attract `which` only once. Simply pooling the two stores would yield a
violation of the Shortest Move Constraint (SMC).

```qvr
define shared(filler : String, left : String, right : String) : Bool !{} =
    let goals <- Consumer.goals([filler, "c", left, "andv", right], Consumer.weighted_nil)
    accepted(goals)

test "one overt wh phrase discharges a gap in each conjunct" [fuel=30000000] =
    expect shared(filler="which", left="v", right="v")
```

## Requiring the same history at both gaps

By the time coordination applies, both `gap` and `bare` expose `Wh`. The `gap`
entry has checked case locally, while `bare` lacks a case requirement. We first
vary whether the filler has the type required at the gap, then pair conjuncts
whose gaps differ in type. [Corresponding chain
derivations](conformance.qvr.md#identifying-two-missing-expressions)

```qvr
test "a filler must match the full type of both hypotheses" [fuel=60000000] =
    expect shared(filler="wh", left="gap", right="gap")
    expect not shared(filler="which", left="gap", right="gap")
    expect not shared(filler="wh", left="gap", right="bare")
```

## Where hypotheses may unify

In the head-initial grammar, identical hypotheses can unify at ordinary Merge.
The verb `early` checks case before taking the embedded clause, while `late`
takes that clause first. Thus the two hypotheses have distinct histories when
`late` merges with the embedded clause, and checking case subsequently would
expose two wh licensees. Permitting identification at intermediate Move would
license a derivation that this grammar excludes. [Control
test](conformance.qvr.md#identifying-hypotheses-at-ordinary-merge)

```qvr
deduction Control[W = std.semiring.Boolean] : Word -> Word [start=S, depth=18]
    extends C.HeadInitial, C.Transparent, C.Hypotheses
    atoms D, V, Case, Wh, lexeme
    lexicon
        "w" : next(Cat(D), next(Lce(Case), next(Lce(Wh), end))) = lexeme
        "v" : next(Gap(D, next(Lce(Case), next(Lce(Wh), end))), next(Lic(Case), next(Cat(V), end))) = lexeme
        "early" : next(Gap(D, next(Lce(Case), next(Lce(Wh), end))), next(Lic(Case), next(Sel(V), next(Lic(Wh), next(Cat(S), end))))) = lexeme
        "late" : next(Gap(D, next(Lce(Case), next(Lce(Wh), end))), next(Sel(V), next(Lic(Case), next(Lic(Wh), next(Cat(S), end))))) = lexeme

define control(verb : String) : Bool !{} =
    let goals <- Control.goals(["w", verb, "v"], Control.weighted_nil)
    case goals
        Control.weighted_cons(_, weight, _) =>
            return weight
        _ =>
            return false

test "hypotheses unify at Merge but not when intermediate Move creates a collision" [fuel=18000000] =
    expect control(verb="early")
    expect not control(verb="late")
```

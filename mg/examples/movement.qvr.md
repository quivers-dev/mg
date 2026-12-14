# Selection and successive movement

The simplest grammar with movement has a verb, an argument, and a licensor
that fronts the argument. This example builds that grammar on the
[one-mover chart](../../mg.qvr.md#selection-and-movement) and uses it to check
two things: that the direction of a selector determines word order, and that a
phrase with two licensees must be attracted twice, once for each. We count
derivations instead of testing membership, so each assertion also confirms
that the grammar is unambiguous on the string in question.

## Declaring the movers

Extending `M.Move` adds the two rules of movement to the selection and
completion rules inherited from `M.Merge`. The call to
[`M.declare`](../../mg.qvr.md#a-typed-inventory-of-movers) generates a typed
slot for each of the two licensees, `Wh` and `Case`. A chart item of this
grammar records the interval of at most one mover, but the slots still
distinguish which kind of licensee that mover is waiting to check: the value
`Slots(CarryWh(0, 1), EmptyCase)` describes a store whose wh slot holds the
constituent from position 0 to position 1 and whose case slot is empty.

```qvr
import mg as M
import std.semiring

$M.declare(SeqCons("Wh", SeqCons("Case", SeqNil)))

define displaced() : Movers !{} =
    return Slots(CarryWh(0, 1), EmptyCase)
```

## The lexicon

The lexicon contrasts entries along two dimensions. The verbs *see* and *saw*
differ only in the side on which they take their argument,

$$
\textit{see} :: {=}d\ s
\qquad
\textit{saw} :: {\Leftarrow}d\ s ,
$$

and the nominals differ in how many licensees they bear: *Kim* has none, *who*
has ${-}\mathit{wh}$, and *whom* has ${-}\mathit{case}\ {-}\mathit{wh}$. The
verbs *ask* and *ask_twice* have the matching licensors, ${+}\mathit{wh}$ and
${+}\mathit{case}\ {+}\mathit{wh}$. Checking case on *whom* is an instance of
`move_two`: the phrase stays in the store and exposes ${-}\mathit{wh}$.

The deduction is evaluated under the counting
[semiring](https://quivers.dev/reference/qvr/semirings/), in which the weight
of the goal is the number of derivations. Since the compiler conservatively
treats the movement rule as potentially recursive, even though each
application consumes a feature, we set the tolerance to zero to obtain exact
counts.

```qvr
object Word : FinSet 16
object Count : Real 1

deduction Grammar[W = std.semiring.Counting] : Word -> Word [start=S, depth=10, tolerance=0.0]
    extends M.Move
    atoms D, Wh, Case, see, saw, ask, ask_twice, kim, who, whom
    lexicon
        "see" : next(Sel(D), next(Cat(S), end)) = see
        "saw" : next(LeftSel(D), next(Cat(S), end)) = saw
        "ask" : next(Sel(D), next(Lic(Wh), next(Cat(S), end))) = ask
        "ask_twice" : next(Sel(D), next(Lic(Case), next(Lic(Wh), next(Cat(S), end)))) = ask_twice
        "Kim" : next(Cat(D), end) = kim
        "who" : next(Cat(D), next(Lce(Wh), end)) = who
        "whom" : next(Cat(D), next(Lce(Case), next(Lce(Wh), end))) = whom

program derivations : Word -> Count
    let chart = parse(Grammar, sentence)
    score count = chart.goal_weight()
    return count
```

## Order and the last licensee

The first test fixes the argument and varies the verb. *see Kim* and *Kim saw*
each have one derivation, and *Kim see* has none, since `merge_one` requires
the argument of a rightward selector to follow it.

The second test varies the licensees. A wh word fronts across a verb with one
licensor, and *whom* fronts across *ask_twice* after checking case. The two
controls fail for different reasons. In *whom ask*, the licensor
${+}\mathit{wh}$ finds a mover whose exposed licensee is ${-}\mathit{case}$,
and so nothing can check it. In *ask who*, every feature could be checked, but
`move_one` requires the mover to end where the head begins, and *who* is on
the wrong side.

```qvr
test "selection respects direction" [numbers=float64] =
    expect derivations(sentence=["see", "Kim"]) == 1 within 1e-9
    expect derivations(sentence=["Kim", "saw"]) == 1 within 1e-9
    expect derivations(sentence=["Kim", "see"]) == 0 within 1e-9

test "the licensee stack must match every licensor" [numbers=float64] =
    expect derivations(sentence=["who", "ask"]) == 1 within 1e-9
    expect derivations(sentence=["whom", "ask_twice"]) == 1 within 1e-9
    expect derivations(sentence=["whom", "ask"]) == 0 within 1e-9
    expect derivations(sentence=["ask", "who"]) == 0 within 1e-9
```

For a grammar in which two phrases move at once, see the
[chart examples](charts.qvr.md), which extend the
[two-mover signatures](../chart.qvr.md).

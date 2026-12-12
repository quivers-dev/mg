# Selection and successive movement

Extending `M.Move` adds movement to the selection and completion rules inherited
from `M.Merge`. This grammar distinguishes two kinds of licensee using separate
slots, though each chart item records the interval of at most one mover.
[One-mover deduction signatures](../../mg.qvr.md#selection-and-movement)

```qvr
import mg as M
import std.semiring

$M.declare(SeqCons("Wh", SeqCons("Case", SeqNil)))

define displaced() : Movers !{} =
    return Slots(CarryWh(0, 1), EmptyCase)
```

## The lexicon

The entries for `see` and `saw` differ in which side of the verb the argument
occupies. The contrast between `ask` and `ask_twice` concerns how many licensees
the argument must check. While `ask` checks wh directly, `ask_twice` first
checks case, exposing wh on the same chain.

Since the compiler conservatively treats the movement rule as potentially
recursive even though it consumes a feature, we set the tolerance to zero to
obtain exact counts.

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

The order of the verb and its argument determines which directional entry can
combine with that argument. When a wh word must also check case, omitting either
step of Move leaves a requirement unchecked and prevents a complete goal. [A
chart for simultaneous movers](../chart.qvr.md)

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

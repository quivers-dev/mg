# Reading a small lexicon

We compare the stack returned by quoting a feature sequence with the same stack
built from constructors. Moving a minus feature outside a selector changes the
scope of the features, so checking rejects the resulting parenthesization.
[Feature notation and
polarity](../notation.qvr.md#reading-direction-and-polarity)

```qvr
import mg.notation as N
import mg.chains as M
import std.data as D
open notation N.Features

define same(term : N.Sequence.Term, expected : M.Stack) : Bool !{} =
    let actual <- N.stack(term)
    D.Option.eq[M.Stack](M.Stack.eq, actual, D.Some(expected))

test "the notation preserves feature order and polarity" =
    expect same(term=[| ="d" +"wh" "c" |], expected=M.Sel(M.ByStatus, M.Separate, "d", M.Lic(M.Overt, "wh", M.Cat("c", M.End))))
    expect same(term=[| "d" -"k" -"wh" |], expected=M.Cat("d", M.Lce("k", M.Lce("wh", M.End))))
    expect not same(term=[| "d" -"wh" |], expected=M.Lic(M.Overt, "wh", M.Cat("d", M.End)))
    expect same(term=[| ="d" +"wh"? +"wh" "c" |], expected=M.Sel(M.ByStatus, M.Separate, "d", M.Cycle("wh", M.Lic(M.Overt, "wh", M.Cat("c", M.End)))))
    expect not same(term=[| +"wh"? "c" |], expected=M.Lic(M.Overt, "wh", M.Cat("c", M.End)))
    expect N.stack(term=[| (="d" "v") -"f" |]) == D.None
```

## Running a rule

Reversing the arrow changes the order of a head and its saturated argument.
Changing the feature's polarity prevents convergence. In the wh derivation, Move
succeeds when the quoted licensee is available for attraction. [Chain
operations](../chains.qvr.md#move)

```qvr
define clause(head : N.Sequence.Term, arg : N.Sequence.Term) : D.Option[String] !{} =
    let rules <- M.directional()
    let v <- N.lexical("v", head)
    let d <- N.lexical("d", arg)
    let phrase <- M.merge(rules, M.Pending, v, d)
    M.complete("s", phrase)

define moved() : D.Option[String] !{} =
    let rules <- M.standard()
    let h <- N.lexical("v", [| ="d" +"wh" "c" |])
    let d <- N.lexical("w", [| "d" -"wh" |])
    let phrase <- M.merge(rules, M.Pending, h, d)
    let raised <- M.move(rules, phrase)
    M.complete("c", raised)

test "a quotation feeds Merge and Move without a second feature calculus" =
    expect clause(head=[| ←"d" "s" |], arg=[| "d" |]) == D.Some("dv")
    expect clause(head=[| →"d" "s" |], arg=[| "d" |]) == D.Some("vd")
    expect clause(head=[| +"d" "s" |], arg=[| "d" |]) == D.None
    expect moved() == D.Some("wv")
```

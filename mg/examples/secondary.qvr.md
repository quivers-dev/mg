# Amalgams and parasitic gaps

The configuration of the secondary root determines how the pivot satisfies the
selector in the main clause. A bare pivot satisfies it directly. A stationary
pivot inside a completed clause yields an amalgam, while a moving pivot can
complete movement only after reconnection. [Schneider (2023), figures
2–3](https://aclanthology.org/2023.scil-1.1/) [Third
Merge](../third.qvr.md#connecting-two-roots)

```qvr
import mg.chains as M
import mg.third as R
import std.data as D
open M
open R

define sought(first : String, stack : Stack, arg : Stack) : D.Option[String] !{} =
    let domain = Categories("n", "c")
    let head <- word("v", Seek(first, stack))
    let object_item <- word("o", arg)
    let clause <- combine(domain, head, object_item)
    case stack
        Lic(_, _, _) =>
            let done <- raise_chain(clause)
            finish(domain, done)
        _ =>
            finish(domain, clause)

test "a third selector requires a marked pivot of the designated type" =
    expect sought(first="n", stack=Cat("c", End), arg=Pivot("n", End)) == D.Some("vo")
    expect sought(first="n", stack=Lic(Overt, "f", Cat("c", End)), arg=Pivot("n", Lce("f", End))) == D.Some("ov")
    expect sought(first="n", stack=Cat("c", End), arg=Cat("n", End)) == D.None
    expect sought(first="d", stack=Cat("c", End), arg=Pivot("d", End)) == D.None
```

## A stationary pivot

Once `was` has made its complement inaccessible and taken a subject, the
secondary clause can continue to grow, though it cannot converge while it still
contains the pivot. The completed clause attaches to the right of a lexical
selector or the left of a derived selector. The controls leave a requirement on
either the host or the pivot unchecked.

```qvr
define shell(domain : Domain, pivot : D.Option[Root], features : Stack) : D.Option[Root] !{} =
    let was <- word("was ", Sel(ByStatus, Separate, "n", Sel(ByStatus, Separate, "d", Cat("t", End))))
    let vp <- combine(domain, was, pivot)
    let it <- word("it ", Cat("d", End))
    let tp <- combine(domain, vp, it)
    let think <- word("think ", Sel(ByStatus, Separate, "t", Sel(ByStatus, Separate, "d", features)))
    let embedded <- combine(domain, think, tp)
    let subject <- word("I ", Cat("d", End))
    combine(domain, embedded, subject)

define amalgam(secondary : Stack, tail : Tail, order : Side) : D.Option[String] !{} =
    let domain = Categories("n", "c")
    let cats <- word("cats", Pivot("n", tail))
    let root <- shell(domain, cats, secondary)
    case order
        OnRight =>
            let verb <- word("adores ", Seek("n", Cat("c", End)))
            let clause <- combine(domain, verb, root)
            finish(domain, clause)
        OnLeft =>
            let verb <- word(" chase ", Sel(ByStatus, Separate, "d", Seek("n", Cat("c", End))))
            let obj <- word("mice", Cat("d", End))
            let phrase <- combine(domain, verb, obj)
            let clause <- combine(domain, phrase, root)
            finish(domain, clause)
        ByStatus =>
            finish(domain, root)

test "a complete secondary clause docks on either side of a selector" =
    expect amalgam(secondary=Cat("c", End), tail=End, order=OnRight) == D.Some("adores I think it was cats")
    expect amalgam(secondary=Cat("c", End), tail=End, order=OnLeft) == D.Some("I think it was cats chase mice")
    expect amalgam(secondary=Cat("c", End), tail=End, order=ByStatus) == D.None
    expect amalgam(secondary=Cat("t", End), tail=End, order=OnRight) == D.None
    expect amalgam(secondary=Cat("c", Lce("f", End)), tail=End, order=OnRight) == D.None
    expect amalgam(secondary=Cat("c", End), tail=Lce("wh", End), order=OnRight) == D.None
```

## Subextraction from a pivot

The prepositional phrase inside the pivot bears a wh feature that a matching
licensor in the secondary root cannot reach. When the main selector connects to
the pivot, this same phrase becomes available for attraction in the main root.

```qvr
define extraction(inside : Bool) : D.Option[String] !{} =
    let domain = Categories("n", "c")
    let painting <- word("a painting", Sel(ByStatus, Separate, "p", Pivot("n", End)))
    let of_whom <- word("of whom ", Cat("p", Lce("wh", End)))
    let pivot <- combine(domain, painting, of_whom)
    if inside then
        let root <- shell(domain, pivot, Lic(Overt, "wh", Cat("c", End)))
        let raised <- raise_chain(root)
        let head <- word("has ", Seek("n", Cat("c", End)))
        let clause <- combine(domain, head, raised)
        finish(domain, clause)
    else
        let root <- shell(domain, pivot, Cat("c", End))
        let head <- word("has ", Seek("n", Lic(Overt, "wh", Cat("c", End))))
        let clause <- combine(domain, head, root)
        let raised <- raise_chain(clause)
        finish(domain, raised)

test "only a matrix licensor can attract a subpart of a hidden pivot" =
    expect extraction(inside=false) == D.Some("of whom has I think it was a painting")
    expect extraction(inside=true) == D.None
```

## Parasitic gaps

While the pivot `W` remains linked to its host `H`, the licensor on `V` can
check case on `W` provided that `W` has a further feature to check. Reconnection
makes the pivot available for final attraction. Varying the category of `H`, the
selector for that category, or the intervening licensee blocks the derivation at
one of these steps. [Move3](../third.qvr.md#moving-a-bound-pivot)

```qvr
define gap(secondary : Stack, tail : Tail, wanted : String) : D.Option[String] !{} =
    let domain = Categories("n", "c")
    let pivot <- word("W", Pivot("n", tail))
    let host <- word("H", Sel(ByStatus, Separate, "n", secondary))
    let bracketed <- combine(domain, host, pivot)
    let verb <- word("V", Seek("n", Lic(Overt, "k", Sel(ByStatus, Separate, wanted, Lic(Overt, "wh", Cat("c", End))))))
    let phrase <- combine(domain, verb, bracketed)
    let intermediate <- raise_chain(phrase)
    let reintroduced <- reconnect(intermediate)
    let raised <- raise_chain(reintroduced)
    finish(domain, raised)

test "a bound pivot can move to a nonfinal site before its host reconnects" =
    expect gap(secondary=Cat("c", End), tail=Lce("k", Lce("wh", End)), wanted="c") == D.Some("WHV")
    expect gap(secondary=Cat("n", End), tail=Lce("k", Lce("wh", End)), wanted="n") == D.Some("WHV")
    expect gap(secondary=Cat("d", End), tail=Lce("k", Lce("wh", End)), wanted="d") == D.None
    expect gap(secondary=Cat("c", End), tail=Lce("k", End), wanted="c") == D.None
    expect gap(secondary=Cat("c", End), tail=Lce("wh", End), wanted="c") == D.None
    expect gap(secondary=Cat("c", End), tail=Lce("k", Lce("wh", End)), wanted="n") == D.None
```

## A host with its own licensee

When a moving nominal host reconnects, two chains become available for movement.
The higher head can then check the host’s case and attract the pivot. But if
both chains expose wh, neither can satisfy the case licensor.

```qvr
define two_gaps(licensee : String) : D.Option[String] !{} =
    let domain = Categories("n", "c")
    let pivot <- word("W", Pivot("n", Lce("wh", End)))
    let host <- word("H", Sel(ByStatus, Separate, "n", Cat("n", Lce(licensee, End))))
    let bracketed <- combine(domain, host, pivot)
    let verb <- word("V", Seek("n", Cat("v", End)))
    let predicate <- combine(domain, verb, bracketed)
    let tense <- word("T", Sel(ByStatus, Separate, "v", Sel(ByStatus, Separate, "n", Lic(Overt, "k", Lic(Overt, "wh", Cat("c", End))))))
    let tp <- combine(domain, tense, predicate)
    let connected <- reconnect(tp)
    let subject <- raise_chain(connected)
    let done <- raise_chain(subject)
    finish(domain, done)

test "a moving host and its pivot enter the matrix mover store independently" =
    expect two_gaps(licensee="k") == D.Some("WHTV")
    expect two_gaps(licensee="wh") == D.None
```

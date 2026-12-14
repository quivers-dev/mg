# Amalgams and parasitic gaps

[Third Merge](../third.qvr.md) relates a selector in the main clause to a
pivot that belongs to a secondary root, and what happens when the two connect
depends on the state of that root. A bare pivot is selected directly. A pivot
that stays in place inside a completed clause yields an amalgam. A pivot that
moves is linked to its host, and it can finish moving only after the host has
been reintroduced. This example derives each configuration, following
[Schneider (2023, Figures 2–3)](https://doi.org/10.7275/vdc6-2286), together
with controls that leave one requirement unchecked.

## Selecting a bare pivot

The selector `Seek("n", …)` combines with a pivot of the nominal category that
the `Domain` designates. When the pivot has not been hidden, the result is
ordinary selection: a pivot without licensees is pronounced as a complement,
and one with a licensee moves to the specifier of the selecting head. A nominal
that is not marked as a pivot does not satisfy the selector, and neither does a
pivot of a category other than the designated one.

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

The secondary clause *I think it was* is built by `shell`. The verb *was*
hides its complement, the pivot *cats*, and takes the subject *it*, and
*think* then selects the result and takes its own subject. The clause can keep
growing in this way, but it cannot converge by itself while it contains the
pivot, as the third assertion shows.

Once the clause is complete, [`connect`](../third.qvr.md#connecting-two-roots)
pronounces it with its pivot as one constituent in the position of the
nominal. It follows a lexical selector, as in *adores I think it was cats*,
and precedes a derived one, as in *I think it was cats chase mice*. The
remaining controls give the secondary clause the wrong category, leave a
licensee on it, and leave a licensee on the pivot. A pivot with a licensee has
to move, and here no licensor attracts it.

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

The pivot *a painting of whom* contains a wh phrase. While the pivot is
hidden, the phrase is inaccessible, and a wh licensor inside the secondary
clause cannot attract it. When the selector in the main clause connects to the
pivot, the movers inside the pivot are released into the store of the main
root, and a licensor there attracts the phrase: *of whom has I think it was a
painting*.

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

Here the pivot *W* has two licensees, ${-}k\ {-}\mathit{wh}$, and so
connection creates a linked pair with the host *H*. While the pair is
outstanding, the licensor on *V* checks $k$ on the pivot by
[Move3](../third.qvr.md#moving-a-bound-pivot), which is possible because the
pivot has a further licensee. The next feature of *V* selects the host's
category, which reintroduces *H* and releases the pivot, and the final
licensor attracts it: *W H V*. The host can be clausal or nominal, as long as it has the
category that the reconnecting selector names.

The controls block the derivation at each step in turn. A host of a category
outside the domain cannot be linked. A pivot whose only licensee is $k$ would
have to finish moving while still bound, and a pivot without $k$ leaves the
case licensor unchecked. A selector for a category other than the host's
leaves the pair outstanding.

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

If the host is a nominal with a licensee of its own, reconnection adds two
chains to the store, the host and the pivot. A higher head can then check the
host's case and attract the pivot in turn, yielding *W H T V*. If the host's
licensee is ${-}\mathit{wh}$ instead, it competes with the pivot's, and no
chain is available to the case licensor.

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

The operations used here are defined in [`mg.third`](../third.qvr.md). For
gaps that are shared without a secondary root, by identifying the movers of
two conjuncts, see
[across-the-board extraction](conformance.qvr.md#across-the-board-extraction).

## References

- Schneider, J. (2023). A third structure building operation for Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2023*, 6–14. [doi:10.7275/vdc6-2286](https://doi.org/10.7275/vdc6-2286)

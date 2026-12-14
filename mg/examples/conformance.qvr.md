# Minimal pairs for Merge and Move

Each setting of a [`Rules`](../chains.qvr.md#choosing-the-rules) record, and
each operation that the other modules add to Merge and Move, makes a claim
about which derivations converge. This example tests those claims as minimal
pairs: a derivation that converges is set beside one that differs from it in a
single property of the grammar or the lexicon and does not. The strings are
schematic, with *s*, *v*, and *o* standing for a subject, a verb, and an
object, and the lexical entries determine everything else.

The baseline is a verb that selects two nominals under the `standard()` rules.
As a lexical head it takes its first argument, the complement, on the right,
and as a derived head it takes the second, the specifier, on the left.

```qvr
import mg.chains as M
import mg.derivations as T
import mg.adjunction as A
import mg.coordination as C
import mg.hypotheses as H
import std.data as D
open M

define verb() : D.Option[Expression] !{} =
    lexical("v", Sel(ByStatus, Separate, "d", Sel(ByStatus, Separate, "d", Cat("s", End))))

define svo() : D.Option[String] !{} =
    let rules <- standard()
    let v <- verb()
    let obj <- lexical("o", Cat("d", End))
    let subj <- lexical("s", Cat("d", End))
    let vp <- merge(rules, Pending, v, obj)
    let clause <- merge(rules, Pending, vp, subj)
    complete("s", clause)

test "lexical complements follow and specifiers precede" =
    expect svo() == D.Some("svo")
```

## Overt and covert checking

[Stabler (1997, §§2.1–2.3)](https://doi.org/10.1007/BFb0052152) derives
subject-verb-object, subject-object-verb, and verb-subject-object orders from
one underlying structure by varying the strength of features. We hold the
overt vocabulary fixed and vary (i) whether the licensor that checks the
object's case is strong, in which case the object is pronounced in the
position to which it moves, and (ii) whether the verb incorporates into the
heads above it. A weak licensor with the object in place gives *S V O*, a
strong one gives *S O V*, and incorporation into the silent heads above the
subject gives *V S O*.

In the last two derivations, the pronunciation chosen for the object's chain
at Merge is incompatible with the licensor that has to check it: a chain
already pronounced in place cannot be attracted overtly, and a chain awaiting
pronunciation cannot be checked covertly.

```qvr
define options(order : Order, locality : Locality, extraction : Extraction) : Rules !{} =
    return {order = order, locality = locality, specifiers = extraction, heads = true, covert = true, rightward = true}

define d(text : String, tail : Tail) : D.Option[Expression] !{} =
    lexical(text, Cat("d", tail))

define accepted(tree : D.Option[Expression]) : Bool !{} =
    case tree
        D.None =>
            return false
        D.Some(_) =>
            return true

# Hold the pronounced roots fixed across Stabler’s three word orders.
define order_example(strength : Strength, spell : Pronunciation, action : Incorporation) : D.Option[String] !{} =
    let rules <- options(Structural, UniqueAtMove, Transparent)
    let v <- lexical("V", Sel(ByStatus, Separate, "d", Lic(strength, "k", Sel(ByStatus, Separate, "d", Cat("v", End)))))
    let obj <- d("O", Lce("k", End))
    let subj <- d("S", Lce("k", End))
    let vp <- merge(rules, spell, v, obj)
    let checked <- move(rules, vp)
    let phrase <- merge(rules, Pending, checked, subj)
    let tense <- lexical("", Sel(ByStatus, action, "v", Lic(Overt, "k", Cat("t", End))))
    let tp <- merge(rules, Pending, tense, phrase)
    let raised <- move(rules, tp)
    let c <- lexical("", Sel(ByStatus, action, "t", Cat("c", End)))
    let clause <- merge(rules, Pending, c, raised)
    complete("c", clause)

test "overt case and incorporation change order independently" =
    expect order_example(strength=Covert, spell=Fixed, action=Separate) == D.Some("SVO")
    expect order_example(strength=Overt, spell=Pending, action=Separate) == D.Some("SOV")
    expect order_example(strength=Covert, spell=Fixed, action=Suffix) == D.Some("VSO")
    expect order_example(strength=Overt, spell=Fixed, action=Separate) == D.None
    expect order_example(strength=Covert, spell=Pending, action=Separate) == D.None
```

## Choosing a complement

Under `Structural` order, whether the head is lexical or derived determines
the side of its argument, and a selector that names a side is rejected. Under
`Directional` order the selector must name the side, and one that does not is
rejected. The last three assertions concern incorporation. It requires
`heads = true`, and when a head incorporates its complement's head as a prefix
or a suffix, the order of the two is that of the affix and no longer that of
the selector's side.

```qvr
family Setup : Type
    constructor Basic : Setup
    constructor Direct : Setup
    constructor Options : Order * Locality * Extraction -> Setup

define config(profile : Setup) : Rules !{} =
    case profile
        Basic =>
            standard()
        Direct =>
            directional()
        Options(order, limit, extraction) =>
            options(order, limit, extraction)

define complement(profile : Setup, side : Side, action : Incorporation) : D.Option[String] !{} =
    let rules <- config(profile)
    let h <- lexical("H", Sel(side, action, "d", Cat("s", End)))
    let item <- d("D", End)
    let done <- merge(rules, Pending, h, item)
    complete("s", done)

test "structural and directional selectors have distinct domains" =
    expect complement(profile=Basic, side=OnLeft, action=Separate) == D.None
    expect complement(profile=Direct, side=ByStatus, action=Separate) == D.None
    expect complement(profile=Direct, side=OnLeft, action=Separate) == D.Some("DH")
    expect complement(profile=Direct, side=OnRight, action=Separate) == D.Some("HD")
    expect complement(profile=Direct, side=OnRight, action=Prefix) == D.None
    expect complement(profile=Options(Directional, Capacity(1), Island), side=OnRight, action=Prefix) == D.Some("DH")
    expect complement(profile=Options(Directional, Capacity(1), Island), side=OnLeft, action=Suffix) == D.Some("HD")
```

## Two simultaneous movers

The object bears ${-}\mathit{wh}$ and the subject ${-}k$. Since the licensees
differ, both chains wait in the store, and two higher heads attract them in
separate steps, giving *O S V*.

The other two assertions test a restriction on direction that is independent
of movement, and so their arguments have no licensees. Under `Directional`
order a derived head cannot take an argument on its right, and under
`Flexible` order it can.

```qvr
define double(rules : Rules, first : Tail, other : Tail, second_side : Side) : D.Option[Expression] !{} =
    let verb <- lexical("V", Sel(OnRight, Separate, "d", Sel(second_side, Separate, "d", Cat("v", End))))
    let object_item <- d("O", first)
    let subject_item <- d("S", other)
    let vp <- merge(rules, Pending, verb, object_item)
    merge(rules, Pending, vp, subject_item)

# Both chains remain available until the higher head attracts the subject.
define two_movers() : D.Option[String] !{} =
    let rules <- directional()
    let phrase <- double(rules, Lce("wh", End), Lce("k", End), OnLeft)
    let tense <- lexical("", Sel(OnRight, Separate, "v", Lic(Overt, "k", Cat("t", End))))
    let tp <- merge(rules, Pending, tense, phrase)
    let checked <- move(rules, tp)
    let c <- lexical("", Sel(OnRight, Separate, "t", Lic(Overt, "wh", Cat("c", End))))
    let cp <- merge(rules, Pending, c, checked)
    let done <- move(rules, cp)
    complete("c", done)

define possible(profile : Setup, first : Tail, other : Tail, second_side : Side) : Bool !{} =
    let rules <- config(profile)
    let result <- double(rules, first, other, second_side)
    accepted(result)

test "two distinct movers survive Merge in different orders" =
    expect two_movers() == D.Some("OSV")
    expect not possible(profile=Direct, first=End, other=End, second_side=OnRight)
    expect possible(profile=Options(Flexible, Capacity(1), Island), first=End, other=End, second_side=OnRight)
```

## When uniqueness matters

Suppose that two chains both expose $k$. The two forms of the
[Shortest Move Constraint](../chains.qvr.md#locality) treat them differently.
Under `Capacity(1)`, the Merge step that would bring them into one store is
undefined. Under `UniqueAtMove`, they can coexist after Merge, but a licensor
for $k$ cannot attract either.

With `Capacity(2)`, either can move, and a derivation has to say which:
`move_at` takes the index of the chain in the store, and the two choices
yield *O S V* and *S O V*. An index beyond the store is rejected. The use of
an index follows the observation of
[Fowlie (2013, §2, footnote 2)](https://aclanthology.org/W13-3002/) that
without the constraint Move is a relation and not a function.

```qvr
define competing(limit : Locality, which : Int) : D.Option[String] !{} =
    let rules <- options(Directional, limit, Island)
    let phrase <- double(rules, Lce("k", End), Lce("k", End), OnLeft)
    let h <- lexical("", Sel(OnRight, Separate, "v", Lic(Overt, "k", Lic(Overt, "k", Cat("s", End)))))
    let selected <- merge(rules, Pending, h, phrase)
    let first <- move_at(rules, selected, which, Pending)
    let second <- move(rules, first)
    complete("s", second)

test "unique attraction differs from bounded indexed choice" =
    expect not possible(profile=Direct, first=Lce("k", End), other=Lce("k", End), second_side=OnLeft)
    expect possible(profile=Options(Directional, UniqueAtMove, Island), first=Lce("k", End), other=Lce("k", End), second_side=OnLeft)
    expect competing(limit=UniqueAtMove, which=0) == D.None
    expect competing(limit=Capacity(2), which=0) == D.Some("OSV")
    expect competing(limit=Capacity(2), which=1) == D.Some("SOV")
    expect competing(limit=Capacity(2), which=2) == D.None
```

## A collision created by movement

One mover bears ${-}k\ {-}\mathit{wh}$ and the other ${-}\mathit{wh}$. After
Merge, their exposed licensees differ. It is the checking of $k$ that exposes
a second ${-}\mathit{wh}$, and so a grammar that examined the store only at
Merge would not detect the violation. Under `Capacity(1)`, the Move step is
undefined. Under `UniqueAtMove`, it is defined, and the violation would arise
only when a licensor for wh tried to attract one of the two.

```qvr
define collision(limit : Locality) : Bool !{} =
    let rules <- options(Directional, limit, Island)
    let phrase <- double(rules, Lce("k", Lce("wh", End)), Lce("wh", End), OnLeft)
    let h <- lexical("", Sel(OnRight, Separate, "v", Lic(Overt, "k", Cat("s", End))))
    let selected <- merge(rules, Pending, h, phrase)
    let checked <- move(rules, selected)
    accepted(checked)

test "intermediate Move can create a new collision" =
    expect not collision(limit=Capacity(1))
    expect collision(limit=UniqueAtMove)
```

## Subextraction and extraposition

The first test builds a specifier that contains a wh phrase and attracts that
phrase from the head that selects the specifier. The derivation converges
when specifiers are `Transparent`. It is undefined under `Island`, where a
specifier with a nonempty store cannot merge, and under `Shared`, where each
chain of the specifier needs a counterpart in the store of its governor (see
[extraction across a boundary](../chains.qvr.md#extraction-across-a-boundary)).

The second test concerns rightward movement. A phrase with the licensee
`Extrapose("s")` is placed at the right edge of a constituent of category
$s$, and that category is still present afterward, so the result is accepted
as a sentence. With `rightward = false`, nothing checks the licensee.

```qvr
define nested(policy : Extraction) : D.Option[String] !{} =
    let rules <- options(Directional, Capacity(1), policy)
    let outer <- lexical("V", Sel(OnRight, Separate, "d", Sel(OnLeft, Separate, "n", Lic(Overt, "wh", Cat("s", End)))))
    let inner <- lexical("N", Sel(OnRight, Separate, "d", Cat("n", End)))
    let arg <- d("A", End)
    let gap <- d("W", Lce("wh", End))
    let vp <- merge(rules, Pending, outer, arg)
    let np <- merge(rules, Pending, inner, gap)
    let phrase <- merge(rules, Pending, vp, np)
    let raised <- move(rules, phrase)
    complete("s", raised)

test "an island can move but only a transparent specifier permits subextraction" =
    expect nested(policy=Transparent) == D.Some("WNVA")
    expect nested(policy=Island) == D.None
    expect nested(policy=Shared) == D.None

define rightward(profile : Setup) : D.Option[String] !{} =
    let rules <- config(profile)
    let v <- lexical("V", Sel(OnLeft, Separate, "d", Cat("s", End)))
    let phrase <- d("D", Extrapose("s"))
    let vp <- merge(rules, Pending, v, phrase)
    let raised <- move(rules, vp)
    complete("s", raised)

test "rightward movement retains its target category" =
    expect rightward(profile=Options(Directional, Capacity(1), Island)) == D.Some("VD")
    expect rightward(profile=Direct) == D.None
```

## A partial order on modifiers

The order used here has $\mathit{small} > \mathit{green} > n$ and leaves the
category of prepositional phrases incomparable with all three, following
[Fowlie (2013, Definitions 5.2–5.4)](https://aclanthology.org/W13-3002/).
A *small* modifier can thus attach outside a *green* one, and the reverse
order is undefined, as with *small green ball* and the degraded
*green small ball*. A prepositional phrase attaches on the right after an
adjective and leaves the [level](../adjunction.qvr.md#the-partial-order)
unchanged; forcing it to the left is also possible. A category that is not
eligible to modify nouns cannot attach at all.

In each converging case the determiner selects the modified noun as an $n$,
since the order constrains adjunction and is invisible to Merge.

```qvr
define type_allowed(w : String, y : String) : Bool !{} =
    return (w == "small" || w == "green" || w == "pp") && y == "n"

define above(w : String, z : String) : Bool !{} =
    return w == z || (w == "small" && (z == "n" || z == "green")) || (w == "green" && z == "n")

define ranked(first : String, second : String, side : Side) : D.Option[String] !{} =
    let rules <- standard()
    let n <- lexical("n", Cat("n", End))
    let a <- lexical("a", Cat(first, End))
    let b <- lexical("b", Cat(second, End))
    let base <- A.begin(n)
    let inner <- A.ordered(rules, Transparent, side, type_allowed, above, a, base)
    let outer <- A.ordered(rules, Transparent, side, type_allowed, above, b, inner)
    let item <- A.project(outer)
    let det <- lexical("d", Sel(ByStatus, Separate, "n", Cat("d", End)))
    let phrase <- merge(rules, Pending, det, item)
    complete("d", phrase)

test "ordered adjunction tracks the last comparable level while Merge sees the host" =
    expect ranked(first="green", second="small", side=ByStatus) == D.Some("dban")
    expect ranked(first="small", second="green", side=ByStatus) == D.None
    expect ranked(first="green", second="pp", side=ByStatus) == D.Some("danb")
    expect ranked(first="green", second="pp", side=OnLeft) == D.Some("dban")
    expect ranked(first="green", second="other", side=ByStatus) == D.None
```

## Iterating an asymmetric operation

[`adjoin`](../adjunction.qvr.md#asymmetric-adjunction) is applied twice to one
host. The first adjunct is pronounced to the right of the host. The second
bears a licensee, and so it is stored and pronounced where a higher licensor
attracts it. The derivation uses the `Island` policy throughout, which
establishes that the restriction on extraction from an adjunct does not limit
movement of the adjunct.

```qvr
define moving_adjunct() : D.Option[String] !{} =
    let rules <- directional()
    let v <- lexical("v", Cat("v", End))
    let right <- lexical("r", Adj(OnRight, "v", End))
    let raised <- lexical("a", Adj(OnRight, "v", Lce("f", End)))
    let modified <- A.adjoin(rules, Island, Pending, right, v)
    let phrase <- A.adjoin(rules, Island, Pending, raised, modified)
    let h <- lexical("h", Sel(OnRight, Separate, "v", Lic(Overt, "f", Cat("s", End))))
    let selected <- merge(rules, Pending, h, phrase)
    let done <- move(rules, selected)
    complete("s", done)

test "asymmetric adjunction can iterate and the adjunct itself can move" =
    expect moving_adjunct() == D.Some("ahvr")
```

## Across-the-board extraction

Each conjunct is a clause whose subject has checked case and whose object
still bears ${-}\mathit{wh}$. [`coordinate`](../coordination.qvr.md#phrasal-and-head-movement)
identifies the two object chains, and the single remaining copy moves, as in
[Torr & Stabler (2016, Figures 9 and 13)](https://aclanthology.org/W16-3301/).
Under `Excorporating`, one tense head likewise stands for both conjuncts and
incorporates into the complementizer, while under `Phrasal` each conjunct
keeps its own.

The three controls change the left conjunct only. They remove its gap, give
its chain a further licensee, and give it a different licensee, and each
change leaves the two stores without a bijection.

```qvr
define gap_clause(rules : Rules, subject : String, verb : String, tail : Tail) : D.Option[Expression] !{} =
    let v <- lexical(verb, Sel(OnRight, Separate, "d", Sel(OnLeft, Separate, "d", Cat("v", End))))
    let obj <- d("W", tail)
    let subj <- d(subject, Lce("k", End))
    let vp <- merge(rules, Pending, v, obj)
    let sentence <- merge(rules, Pending, vp, subj)
    let t <- lexical("T", Sel(OnRight, Separate, "v", Lic(Overt, "k", Cat("t", End))))
    let tp <- merge(rules, Pending, t, sentence)
    move(rules, tp)

define atb(kind : C.Coordination, tail : Tail) : D.Option[String] !{} =
    let rules <- options(Directional, Capacity(1), Island)
    let left <- gap_clause(rules, "a", "v", tail)
    let right <- gap_clause(rules, "b", "u", Lce("wh", End))
    let coord <- C.coordinate(rules, kind, "&", "t", "t", left, right)
    let c <- lexical("C", Sel(OnRight, Prefix, "t", Lic(Overt, "wh", Cat("c", End))))
    let clause <- merge(rules, Pending, c, coord)
    let raised <- move(rules, clause)
    complete("c", raised)

test "excorporation leaves one mobile head and ATB leaves one mobile phrase" =
    expect atb(kind=C.Excorporating, tail=Lce("wh", End)) == D.Some("WTCav&bu")
    expect atb(kind=C.Phrasal, tail=Lce("wh", End)) == D.Some("W&CaTvbTu")
    expect atb(kind=C.Excorporating, tail=End) == D.None
    expect atb(kind=C.Excorporating, tail=Lce("wh", Lce("f", End))) == D.None
    expect atb(kind=C.Excorporating, tail=Lce("f", End)) == D.None
```

## Movement of a remnant

The noun *N* selects *M* and bears ${-}\mathit{wh}$. Without incorporation,
the whole phrase moves: *N M V*. When *N* incorporates into the verb, the
phrase that later moves contains only *M*, a remnant. Reversing the direction
of incorporation changes the relative order of the two heads and leaves the
remnant where it was, which gives *M N V* and *M V N*. A covert licensor
cannot check a remnant that is awaiting pronunciation.

```qvr
define remnant(incorporate : Incorporation, mode : Strength) : D.Option[String] !{} =
    let rules <- options(Structural, Capacity(1), Transparent)
    let noun <- lexical("N", Sel(ByStatus, Separate, "m", Cat("n", Lce("wh", End))))
    let rem <- lexical("M", Cat("m", End))
    let phrase <- merge(rules, Pending, noun, rem)
    let verb <- lexical("V", Sel(ByStatus, incorporate, "n", Lic(mode, "wh", Cat("s", End))))
    let vp <- merge(rules, Pending, verb, phrase)
    let clause <- move(rules, vp)
    complete("s", clause)

test "head movement separates the remnant before phrasal movement" =
    expect remnant(incorporate=Separate, mode=Overt) == D.Some("NMV")
    expect remnant(incorporate=Prefix, mode=Overt) == D.Some("MNV")
    expect remnant(incorporate=Suffix, mode=Overt) == D.Some("MVN")
    expect remnant(incorporate=Prefix, mode=Covert) == D.None
```

## Requirements on an adjunct

A silent focus head attaches to a modified noun and then attracts a phrase
with the licensee ${-}f$. In its entry, [`Deferred`](../adjunction.qvr.md#requirements-following-the-category)
marks the licensor as a requirement that follows attachment. The attracted
phrase can be the adjective or the noun, which yields the two orders. The
focus head must still be high enough in the partial order to attach, and with
an ordinary licensor in initial position it cannot attach at all, since the
licensor would have to be checked first.

The second test follows
[Fowlie (2013, Definition 5.3 and Figure 10)](https://aclanthology.org/W13-3002/).
A modifier takes a specifier after attaching, and then both the host and the
modifier move, with the level preserved at each step by `select_specifier`
and `attract`.

```qvr
define focus(level : String, host_tail : Tail, adj_tail : Tail, delayed : Bool) : D.Option[String] !{} =
    let rules <- standard()
    let n <- lexical("n", Cat("n", host_tail))
    let mod <- lexical("a", Cat("small", adj_tail))
    let base <- A.begin(n)
    let inner <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, mod, base)
    let stack = Lic(Overt, "f", Cat(level, End))
    let foc <- modifier(delayed, stack)
    let outer <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, foc, inner)
    let moved <- A.attract(rules, outer)
    let finished <- A.project(moved)
    complete("n", finished)
where
    define modifier(defer : Bool, requirements : Stack) : D.Option[Expression] !{} =
        if defer then
            lexical("", Deferred(requirements))
        else
            lexical("", requirements)

test "an adjunct can attract a mover only with an explicit postcategory licensor" =
    expect focus(level="small", host_tail=End, adj_tail=Lce("f", End), delayed=true) == D.Some("an")
    expect focus(level="small", host_tail=Lce("f", End), adj_tail=End, delayed=true) == D.Some("na")
    expect focus(level="green", host_tail=End, adj_tail=Lce("f", End), delayed=true) == D.None
    expect focus(level="small", host_tail=End, adj_tail=Lce("f", End), delayed=false) == D.None

define suspended() : D.Option[String] !{} =
    let rules <- standard()
    let n <- lexical("n", Cat("n", Lce("i", End)))
    let a <- lexical("a", Deferred(Sel(ByStatus, Separate, "d", Lic(Overt, "i", Lic(Overt, "j", Cat("green", Lce("j", End)))))))
    let spec <- d("s", End)
    let base <- A.begin(n)
    let first <- A.ordered(rules, Transparent, ByStatus, type_allowed, above, a, base)
    let second <- A.select_specifier(rules, first, spec)
    let third <- A.attract(rules, second)
    let fourth <- A.attract(rules, third)
    let final <- A.project(fourth)
    complete("n", final)

test "both modifier and host can move after the modifier takes a specifier" =
    expect suspended() == D.Some("ans")
```

## A shared subcategorization frame

Two lexical verbs that select the same argument in the same direction can be
coordinated by [`lexical_heads`](../coordination.qvr.md#unsaturated-lexical-heads)
before either has combined with it, and the coordinated head then takes one
object for both. If the second verb selects in the other direction, or is
intransitive, the feature sequences differ, and coordination is undefined.

```qvr
define lexical_coordination(other : Stack) : D.Option[String] !{} =
    let rules <- options(Flexible, Capacity(1), Island)
    let v <- lexical("v", Sel(OnRight, Separate, "d", Cat("v", End)))
    let w <- lexical("w", other)
    let joint <- C.lexical_heads(rules, "&", v, w)
    let obj <- d("x", End)
    let vp <- merge(rules, Pending, joint, obj)
    complete("v", vp)

test "type saturation preserves the whole valency of a coordinated head" =
    expect lexical_coordination(other=Sel(OnRight, Separate, "d", Cat("v", End))) == D.Some("v&wx")
    expect lexical_coordination(other=Sel(OnLeft, Separate, "d", Cat("v", End))) == D.None
    expect lexical_coordination(other=Cat("v", End)) == D.None
```

## Proof checking

The remaining sections test the [derivation interpreter](../derivations.qvr.md),
whose proofs correspond to the derivation trees of
[Fowlie & Koller (2017, Figures 2–4)](https://aclanthology.org/W17-6202/). The
proof of *who laughed* has three leaves, of which the complementizer is
silent. The controls show the two halves of acceptance separately. A proof
can be well formed at every step and fail to converge, because the root has
the wrong category or a mover or a selector is left unchecked. And a proof can
fail at a step, because a leaf names an index outside the lexicon or because
Merge is undefined for its daughters.

```qvr
define closed(proof : T.Tree, start : String) : D.Option[String] !{} =
    let rules <- head_initial()
    let who = T.Item("who", Cat("d", Lce("wh", End)))
    let laugh = T.Item("laughed", Sel(ByStatus, Separate, "d", Cat("v", End)))
    let comp = T.Item("", Sel(ByStatus, Separate, "v", Lic(Overt, "wh", Cat("c", End))))
    let lexicon = D.Cons(who, D.Cons(laugh, D.Cons(comp, D.Nil)))
    T.realize(rules, lexicon, start, proof)

test "a proof over a finite lexicon must converge and use licensed leaves" =
    expect closed(proof=T.Attract(0, Pending, T.Join(Pending, T.Leaf(2), T.Join(Pending, T.Leaf(1), T.Leaf(0)))), start="c") == D.Some("wholaughed")
    expect closed(proof=T.Attract(0, Pending, T.Join(Pending, T.Leaf(2), T.Join(Pending, T.Leaf(1), T.Leaf(0)))), start="v") == D.None
    expect closed(proof=T.Join(Pending, T.Leaf(1), T.Leaf(0)), start="v") == D.None
    expect closed(proof=T.Leaf(0), start="d") == D.None
    expect closed(proof=T.Leaf(1), start="v") == D.None
    expect closed(proof=T.Leaf(3), start="c") == D.None
    expect closed(proof=T.Leaf(-1), start="c") == D.None
    expect closed(proof=T.Join(Pending, T.Leaf(1), T.Leaf(2)), start="v") == D.None
```

## A subset outside coordination

Under the `Shared` policy, a specifier's chains are identified with matching
chains of its governor, and the governor may have chains that the specifier
lacks. In the first derivation, both contain a wh chain, and one copy is
pronounced: *w n v*. In the second, only the governor does, and the
specifier's *w* is pronounced in place. Coordination would reject the second
derivation, since it requires the stores to match in full. The two other
policies reject the first: `Transparent` pools the stores and obtains two wh
chains, and `Island` does not admit a specifier that has a mover.

```qvr
define nonconjunct(policy : Extraction, tail : Tail) : D.Option[String] !{} =
    let rules <- options(Directional, Capacity(1), policy)
    let v <- lexical("v", Sel(OnRight, Separate, "d", Sel(OnLeft, Separate, "n", Lic(Overt, "wh", Cat("s", End)))))
    let n <- lexical("n", Sel(OnRight, Separate, "d", Cat("n", End)))
    let projected <- d("w", Lce("wh", End))
    let parallel <- d("w", tail)
    let predicate <- merge(rules, Pending, v, projected)
    let specifier <- merge(rules, Pending, n, parallel)
    let result <- merge(rules, Pending, predicate, specifier)
    let attracted <- move(rules, result)
    complete("s", attracted)

test "a shared dependency in a nonconjunct needs only a subset of the governor's movers" =
    expect nonconjunct(policy=Shared, tail=Lce("wh", End)) == D.Some("wnv")
    expect nonconjunct(policy=Shared, tail=End) == D.Some("wnwv")
    expect nonconjunct(policy=Shared, tail=Lce("wh", Lce("k", End))) == D.None
    expect nonconjunct(policy=Transparent, tail=Lce("wh", End)) == D.None
    expect nonconjunct(policy=Island, tail=Lce("wh", End)) == D.None
```

## A second head-initial argument

With the vocabulary and the order of Merge held constant, `head_initial()`
places every argument to the right of the head, and the baseline *s v o*
becomes *v o s*.

```qvr
define headfirst() : D.Option[String] !{} =
    let rules <- head_initial()
    let v <- verb()
    let obj <- d("o", End)
    let subj <- d("s", End)
    let vp <- merge(rules, Pending, v, obj)
    let result <- merge(rules, Pending, vp, subj)
    complete("s", result)

test "head-initial selection orders a second argument differently from structural selection" =
    expect headfirst() == D.Some("vos")
    expect svo() == D.Some("svo")
```

## Identifying two missing expressions

Both objects are [hypotheses](../hypotheses.qvr.md): each verb assumes a
nominal with the licensees ${-}k\ {-}\mathit{wh}$ and checks case locally.
When the two verb phrases are coordinated, both assumptions expose
${-}\mathit{wh}$, and they are identified because the features they started
with agree as well, as in
[Kobele (2008, Figure 2)](https://aclanthology.org/W08-2315/). A filler with
the same licensees then
[discharges](../hypotheses.qvr.md#discharging-a-hypothesis) the assumption.

The controls change the history of one participant. If the second verb
assumes a nominal without case, the two assumptions differ in type, and if
the filler lacks case, it does not match the assumption.

```qvr
define missing(rules : Rules, head : String, with_case : Bool, result : Stack) : D.Option[Expression] !{} =
    let wh = Lce("wh", End)
    if with_case then
        let v <- lexical(head, Sel(ByStatus, Separate, "d", Lic(Overt, "k", result)))
        let gap <- H.assume(rules, v, "d", Lce("k", wh))
        move(rules, gap)
    else
        let v <- lexical(head, Sel(ByStatus, Separate, "d", result))
        H.assume(rules, v, "d", wh)

define conjoined(right_case : Bool, filler : Tail) : D.Option[String] !{} =
    let rules <- head_initial()
    let left <- missing(rules, "v", true, Cat("v", End))
    let right <- missing(rules, "u", right_case, Cat("v", End))
    let pair <- C.coordinate(rules, C.Phrasal, "&", "v", "v", left, right)
    let comp <- lexical("c", Sel(ByStatus, Separate, "v", Lic(Overt, "wh", Cat("s", End))))
    let combined <- merge(rules, Pending, comp, pair)
    let who <- d("w", filler)
    let checked <- H.discharge(rules, combined, who)
    complete("s", checked)

test "the two gaps and the filler must share a complete history" =
    expect conjoined(right_case=true, filler=Lce("k", Lce("wh", End))) == D.Some("wcv&u")
    expect conjoined(right_case=false, filler=Lce("k", Lce("wh", End))) == D.None
    expect conjoined(right_case=true, filler=Lce("wh", End)) == D.None
```

## Identifying hypotheses at ordinary Merge

In Kobele's analysis of control (2008, §3.1), ordinary Merge identifies two
identical hypotheses, and one filler then discharges the result. The first
derivation does this with one overt nominal for the arguments of both *h* and
*v*. Replacing the lower hypothesis with an actual mover gives two chains
with the same exposed licensee, which is the collision of his Figure 3, and
this holds whether or not the mover is pronounced. A hypothesis that is never
discharged leaves the final licensor without a mover.

```qvr
define controller(hypothetical : Bool, overt : String, fill : Bool) : D.Option[String] !{} =
    let rules <- head_initial()
    let req = Lce("k", End)
    let h <- lexical("h", Sel(ByStatus, Separate, "d", Sel(ByStatus, Separate, "v", Lic(Overt, "k", Cat("s", End)))))
    let matrix <- H.assume(rules, h, "d", req)
    let v <- lexical("v", Sel(ByStatus, Separate, "d", Cat("v", End)))
    let other <- argument(rules, v, req)
    let joint <- merge(rules, Pending, matrix, other)
    if fill then
        let who <- d("w", req)
        let raised <- H.discharge(rules, joint, who)
        complete("s", raised)
    else
        let raised <- move(rules, joint)
        complete("s", raised)
where
    define argument(rules : Rules, v : D.Option[Expression], req : Tail) : D.Option[Expression] !{} =
        if hypothetical then
            H.assume(rules, v, "d", req)
        else
            let actual <- d(overt, req)
            merge(rules, Pending, v, actual)

test "a mover and a gap never unify by virtue of a shared exposed feature" =
    expect controller(hypothetical=true, overt="", fill=true) == D.Some("whv")
    expect controller(hypothetical=false, overt="w", fill=true) == D.None
    expect controller(hypothetical=false, overt="", fill=true) == D.None
    expect controller(hypothetical=true, overt="", fill=false) == D.None
```

The [chart examples](charts.qvr.md) repeat several of these contrasts over
input positions, and the [agreement examples](agreement.qvr.md) add
selectional marks and case values to the comparison of chains.

## References

- Fowlie, M. (2013). Order and optionality: Minimalist Grammars with adjunction. *Proceedings of the 13th Meeting on the Mathematics of Language (MoL 13)*, 12–20. [aclanthology.org/W13-3002](https://aclanthology.org/W13-3002/)
- Fowlie, M., & Koller, A. (2017). Parsing minimalist languages with interpreted regular tree grammars. *Proceedings of the 13th International Workshop on Tree Adjoining Grammars and Related Formalisms*, 11–20. [aclanthology.org/W17-6202](https://aclanthology.org/W17-6202/)
- Kobele, G. M. (2008). Across-the-board extraction in minimalist grammars. *Proceedings of the Ninth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+9)*, 113–120. [aclanthology.org/W08-2315](https://aclanthology.org/W08-2315/)
- Stabler, E. (1997). Derivational minimalism. *Logical Aspects of Computational Linguistics*, 68–95. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

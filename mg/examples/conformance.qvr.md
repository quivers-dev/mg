# Minimal pairs for Merge and Move

To distinguish the rules that determine where a phrase merges from the rules
that determine where it is pronounced, we vary one property of the grammar at a
time. The strings use `s`, `v`, and `o` for subject, verb, and object, with the
lexical entries determining their grammatical properties. [Definitions of Merge
and Move](../chains.qvr.md)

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

The simplified derivations in [Stabler (1997),
§§2.1–2.3](https://doi.org/10.1007/BFb0052152) distinguish subject–verb–object,
subject–object–verb, and verb–subject–object orders. Holding the overt
vocabulary fixed, we vary (i) whether the object is pronounced in its original
position and (ii) whether the verb incorporates. In the last two derivations,
the pronunciation status of the chain is incompatible with the licensor that
would have to check it.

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

Under structural selection, the status of the selector determines which side its
argument occupies. A directional selector must specify that side independently.
The last two derivations involve incorporation, allowing the selected head to
appear in a position distinct from the one a complement would ordinarily occupy.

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

Since the object and the subject bear different licensees, the higher heads can
attract them in separate steps. To check whether the restriction on rightward
specifiers depends on the presence of a mover, the negative direction test uses
two arguments with empty licensee stacks.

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

Suppose two chains expose case. Under `UniqueAtMove`, they can coexist after
Merge, but neither can move. Under `Capacity(1)`, their coexistence already
makes Merge fail. [Locality](../chains.qvr.md#locality)

When the bound is two, either matching chain can move, and the index in the
derivation determines which one does. [Fowlie (2013), §2, footnote
2](https://aclanthology.org/W13-3002/)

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

One mover bears case followed by wh, while the other already exposes wh. Since
it is the checking of case that brings the two wh features into competition, a
grammar that checked the store only after Merge would miss this violation.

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

A chain in the specifier that lacks a counterpart in the governor can be
extracted only if the specifier is transparent. In a separate derivation, the
start category remains available after checking the `Extrapose` licensee.
Disabling that rule leaves the corresponding mover in the store.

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

The partial order places size above color and leaves the prepositional phrase
incomparable with both. Thus the adjectives cannot occur in the reverse order,
though a prepositional phrase can attach on the right while preserving the
previous level. A determiner selecting the modified noun can still select for
`n`, since the order of modifiers constrains adjunction independently of the
host category. [Fowlie (2013), definitions
5.2–5.4](https://aclanthology.org/W13-3002/) [Adjunction and the partial
order](../adjunction.qvr.md#the-partial-order)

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

The first adjunct is pronounced to the right of its host, while the second bears
a licensee and is pronounced only upon attraction. This derivation distinguishes
the restriction on extraction *from* an adjunct from the conditions on movement
*of* that adjunct.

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

Once both conjuncts have checked their own subjects, their object chains can be
identified and a single copy of the object can move. Excorporation also makes
one tense head available for subsequent incorporation. Removing a gap, changing
an exposed feature, or adding a further licensee blocks identification. [Torr
and Stabler (2016), figures 9 and 13](https://aclanthology.org/W16-3301/)
[Coordination rules](../coordination.qvr.md#phrasal-and-head-movement)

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

When `N` incorporates into `V`, the phrase that subsequently moves contains only
`M`. Thus reversing the direction of incorporation changes the relative order of
the two heads while leaving the remnant in the same position.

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

A focus head can introduce a licensor after attachment, though a modifier
bearing an ordinary initial licensor would have to check it before attaching. A
further possibility, illustrated in [Fowlie (2013), definition 5.3 and figure
10](https://aclanthology.org/W13-3002/), is that both phrases move once the
modifier has taken a specifier.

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

Two lexical verbs selecting the same argument can coordinate before either
combines with that argument. If the verbs differ in the number of arguments they
take or in the direction of selection, type saturation fails.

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

The wh derivation has three leaves, two of which contribute overt material.
Their concatenated pronunciations yield `wholaughed`. We test convergence by
varying the start category and leaving a mover or selector unchecked. A separate
test refers to an index outside the lexicon. [Fowlie and Koller (2017), figures
2–4](https://aclanthology.org/W17-6202/) [Derivation
interpreter](../derivations.qvr.md)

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

The governor's chain is present in both derivations. The specifier contains a
matching chain in the first and lacks that chain in the second. Requiring
identical stores would exclude the second derivation, while concatenating the
stores would introduce two wh chains in the first.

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

Keeping the vocabulary and the order of Merge from the first derivation fixed,
we can reverse the order of the subject and the verb phrase by making each
selector head-initial.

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

Both objects are hypotheses. To isolate their feature histories, we let a head
check case locally before combining with a second phrase. Both gaps expose `wh`
at this point, and in the first derivation their earlier case requirements also
agree. Changing that requirement in either the second phrase or the filler
prevents convergence. [Kobele (2008), figure
2](https://aclanthology.org/W08-2315/) [Discharging a
hypothesis](../hypotheses.qvr.md#discharging-a-hypothesis)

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

In the analysis of control in §3.1, ordinary Merge allows two identical
hypotheses to unify, so a single filler can discharge the resulting dependency.
Replacing one gap with an actual mover yields the collision illustrated in
figure 3, even when the mover is phonologically empty. Leaving the hypothesis
unfilled blocks the final Move.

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

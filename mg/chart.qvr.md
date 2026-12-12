# A chart with two mover positions

Following [Harkema (2000), §§2–3](https://aclanthology.org/2000.iwpt-1.13/), we
associate each chain with the interval it occupies after all of its moving
subparts have left. This interval delimits the chain’s *narrow yield*. In
`state`, the first two arguments delimit the narrow yield of the head and the
next four those of up to two movers. An empty slot has endpoints `0, 0`, but
whether the slot is occupied is determined by the store. Thus we can distinguish
an empty slot from one occupied by a silent chain.

The Quivers 0.87 chart compiler recognizes endpoints that occur directly in a
judgment. Endpoints inside a list are treated as ordinary features, so this
chart allocates an interval to each of the two movers. The
[recognizer](recognizer.qvr.md) and [derivation interpreter](derivations.qvr.md)
both allow more movers. [Extending a chart
signature](examples/charts.qvr.md#extending-a-signature)

```qvr
import mg as M
```

## Disjoint union

In `hold(P, F, T, Xs)`, `P` records whether the mover has been pronounced, `F`
is its exposed licensee, `T` is the rest of its stack, and `Xs` contains the
other movers. The operation `pool` combines two stores just in case their
exposed features are disjoint.

The three rules distinguish (i) an empty second store, (ii) an empty first store
with a nonempty second store, and (iii) two singletons. Requiring the second
store to be nonempty in (ii) matters for counting, since two empty stores would
otherwise combine in two ways.

```qvr
#! Disjoint union admits at most two movers and checks for matching exposed
#! licensees even after intermediate Move.
export deduction signature Stores deriving (Eq)
    extends M.Features
    atoms state, simple, derived, nil, hold, pending, pool
    rule seed : span(I, J, next(F, R)) |- state(I, J, 0, 0, 0, 0, simple, next(F, R), nil)
    rule accept : state(I, J, 0, 0, 0, 0, Kind, next(Cat(S), end), nil) |- span(I, J, S)
    rule keep : pool(I, J, K, L, A, B, 0, 0, 0, 0, R, Xs, nil) |- state(I, J, K, L, A, B, derived, R, Xs)
    rule take : pool(I, J, 0, 0, 0, 0, K, L, A, B, R, nil, hold(P, F, T, Ys)) |- state(I, J, K, L, A, B, derived, R, hold(P, F, T, Ys))
    rule disjoint : pool(I, J, K, L, 0, 0, A, B, 0, 0, R, hold(P, F, T, nil), hold(Q, G, U, nil)) |- state(I, J, K, L, A, B, derived, R, hold(P, F, T, hold(Q, G, U, nil))) when F != G
```

## The domain of Merge

A complement or specifier that stays in its Merge position must be adjacent to
its selector. A moving argument can be pronounced elsewhere, and `store_remnant`
retains both intervals if a subpart of that argument also moves. The guard
requires that the two chains expose distinct licensees. [Parsing remnant
movement](examples/charts.qvr.md#remnant-movement)

```qvr
#! The status of the selector determines which arguments it can take. For a
#! moving argument, retain its narrow yield along with any submovers.
export deduction signature Selection
    extends Stores
    atoms selects, argument, moving, left, right
    rule complement : state(I, J, K, L, A, B, Kind, next(Cat(F), T), Ys) |- argument(I, J, K, L, A, B, simple, F, T, Ys)
    rule merge_right : selects(I, H, K, L, A, B, Kind, right, F, R, Xs), argument(H, J, U, V, W, Z, Kind, F, end, Ys) |- pool(I, J, K, L, A, B, U, V, W, Z, R, Xs, Ys)
    rule merge_left : selects(H, J, K, L, A, B, Kind, left, F, R, Xs), argument(I, H, U, V, W, Z, Kind, F, end, Ys) |- pool(I, J, K, L, A, B, U, V, W, Z, R, Xs, Ys)
    rule store_argument : argument(I, J, 0, 0, 0, 0, Kind, F, next(Lce(G), T), nil) |- moving(I, J, 0, 0, Kind, F, hold(pending, G, T, nil))
    rule store_remnant : argument(I, J, K, L, 0, 0, Kind, F, next(Lce(G), T), hold(P, H, U, nil)) |- moving(I, J, K, L, Kind, F, hold(pending, G, T, hold(P, H, U, nil))) when G != H
    rule merge_moving : selects(I, J, K, L, A, B, Kind, Side, F, R, Xs), moving(U, V, W, Z, Kind, F, Ys) |- pool(I, J, K, L, A, B, U, V, W, Z, R, Xs, Ys)
```

## Order and islands

Under `Structural`, a complement merges on the right and a specifier on the
left. Under `Directional`, a lexical head can also select an argument to its
left by means of `LeftSel`. Under `HeadInitial`, both arguments merge on the
right.

Independently of this choice, `Transparent` allows extraction from a specifier,
while `SpecifierIsland` requires its internal store to be empty, though the
specifier itself can still move. Choose one signature for order and one for
extraction, since combining competing policies could lead to counting a
derivation twice.

```qvr
export deduction signature LexicalRight
    extends Selection
    rule first_right : state(I, J, 0, 0, 0, 0, simple, next(Sel(F), R), nil) |- selects(I, J, 0, 0, 0, 0, simple, right, F, R, nil)

#! A lexical selector takes its first argument on the right and each subsequent
#! argument on the left.
export deduction signature Structural
    extends LexicalRight
    rule later_left : state(I, J, K, L, A, B, derived, next(Sel(F), R), Xs) |- selects(I, J, K, L, A, B, derived, left, F, R, Xs)

export deduction signature Directional
    extends LexicalRight
    rule directed_left : state(I, J, K, L, A, B, Kind, next(LeftSel(F), R), Xs) |- selects(I, J, K, L, A, B, Kind, left, F, R, Xs)

export deduction signature HeadInitial
    extends Selection
    rule always_right : state(I, J, K, L, A, B, Kind, next(Sel(F), R), Xs) |- selects(I, J, K, L, A, B, Kind, right, F, R, Xs)

export deduction signature Transparent
    extends Selection
    rule specifier : state(I, J, K, L, A, B, Kind, next(Cat(F), T), Ys) |- argument(I, J, K, L, A, B, derived, F, T, Ys)

export deduction signature SpecifierIsland
    extends Selection
    rule island : state(I, J, 0, 0, 0, 0, Kind, next(Cat(F), T), nil) |- argument(I, J, 0, 0, 0, 0, derived, F, T, nil)
```

## The domain of Move

The Shortest Move Constraint (SMC) requires distinct exposed licensees in each
store. If an intermediate Move reveals a licensee that another mover already
bears, applying `pool` to the resulting store excludes the derivation. The same
check applies after Merge. `Standard` and `DirectionalMG` both include this
constraint. [Locality in the chain operations](chains.qvr.md#locality)

```qvr
#! Find a matching chain in either slot. At an intermediate landing site,
#! reinsert the chain under its new feature using the same disjoint union as
#! Merge.
export deduction signature Movement
    extends Stores
    atoms seek, found, overt
    rule attract : state(I, J, K, L, A, B, derived, next(Lic(F), R), Xs) |- seek(I, J, K, L, A, B, overt, F, R, Xs)
    rule first : seek(I, J, K, L, A, B, Mode, F, R, hold(P, F, T, Xs)) |- found(I, J, K, L, A, B, Mode, R, P, T, Xs)
    rule second : seek(I, J, K, L, A, B, Mode, F, R, hold(P, G, U, hold(Q, F, T, nil))) |- found(I, J, A, B, K, L, Mode, R, Q, T, hold(P, G, U, nil))
    rule move_final : found(K, J, I, K, A, B, overt, R, pending, end, Xs) |- state(I, J, A, B, 0, 0, derived, R, Xs)
    rule move_again : found(I, J, K, L, A, B, overt, R, pending, next(Lce(G), T), Xs) |- pool(I, J, K, L, 0, 0, A, B, 0, 0, R, hold(pending, G, T, nil), Xs)

export deduction signature Standard
    extends Structural, Transparent, Movement

export deduction signature DirectionalMG
    extends Directional, SpecifierIsland, Movement
```

## Where a mover is pronounced

An overt licensor attracts a chain that has yet to be pronounced, while a `Weak`
licensor requires pronunciation at an earlier site, either at Merge or at an
intermediate step of Move. A rightward `Post` licensee targets a category that
remains available for selection. These three possibilities follow [Torr and
Stabler (2016), §§2.3.2–2.3.4](https://aclanthology.org/W16-3301/).

```qvr
#! An argument pronounced in situ or at an intermediate landing site remains
#! available for syntactic checking with its pronunciation fixed.
export deduction signature Covert
    extends Selection, Movement
    atoms Weak, fixed, covert
    rule pronounce : moving(I, J, K, L, Kind, F, hold(pending, G, T, Ys)) |- argument(I, J, I, J, K, L, Kind, F, end, hold(fixed, G, T, Ys))
    rule pronounce_high : found(K, J, I, K, A, B, overt, R, pending, next(Lce(G), T), Xs) |- pool(I, J, I, K, 0, 0, A, B, 0, 0, R, hold(fixed, G, T, nil), Xs)
    rule weak_attract : state(I, J, K, L, A, B, derived, next(Weak(F), R), Xs) |- seek(I, J, K, L, A, B, covert, F, R, Xs)
    rule covert_final : found(I, J, K, L, A, B, covert, R, fixed, end, Xs) |- state(I, J, A, B, 0, 0, derived, R, Xs)
    rule covert_again : found(I, J, K, L, A, B, covert, R, fixed, next(Lce(G), T), Xs) |- pool(I, J, K, L, 0, 0, A, B, 0, 0, R, hold(fixed, G, T, nil), Xs)

#! After a rightward licensee Lce(Post(F)) targets F, that category can still be
#! selected or serve as a start symbol.
export deduction signature Rightward
    extends Movement
    atoms Post, extrapose
    rule target : state(I, J, K, L, A, B, derived, next(Cat(F), T), Xs) |- seek(I, J, K, L, A, B, extrapose, Post(F), next(Cat(F), T), Xs)
    rule rightward : found(I, K, K, J, A, B, extrapose, R, pending, end, Xs) |- state(I, J, A, B, 0, 0, derived, R, Xs)
```

## Adjuncts and conjuncts

An adjunct checks its own feature, preserving the category of the host.
Coordination requires that saturated conjuncts agree in category and that
pending movers agree in both feature sequence and interval, with either
permutation allowed when two movers are present. Agreement in interval means the
gaps share an occurrence in the input. The [chain
operations](coordination.qvr.md) also permit identification on the basis of
features alone. [A single wh phrase for two
gaps](examples/charts.qvr.md#a-single-wh-phrase-for-two-gaps)

```qvr
#! A modifier can move as a whole, though its internal movers cannot escape. The
#! host retains its category and remaining licensees.
export deduction signature AdjunctIsland
    extends Stores
    atoms AdjLeft, AdjRight, modifier
    rule left_adjunct : state(I, H, 0, 0, 0, 0, Kind, next(AdjLeft(F), end), nil), state(H, J, K, L, A, B, Host, next(Cat(F), T), Xs) |- state(I, J, K, L, A, B, derived, next(Cat(F), T), Xs)
    rule right_adjunct : state(H, J, 0, 0, 0, 0, Kind, next(AdjRight(F), end), nil), state(I, H, K, L, A, B, Host, next(Cat(F), T), Xs) |- state(I, J, K, L, A, B, derived, next(Cat(F), T), Xs)
    rule mobile_left : state(I, J, 0, 0, 0, 0, Kind, next(AdjLeft(F), next(Lce(G), R)), nil) |- modifier(I, J, F, G, R)
    rule mobile_right : state(I, J, 0, 0, 0, 0, Kind, next(AdjRight(F), next(Lce(G), R)), nil) |- modifier(I, J, F, G, R)
    rule moving_adjunct : modifier(U, V, F, G, R), state(I, J, K, L, A, B, Host, next(Cat(F), T), Xs) |- pool(I, J, K, L, A, B, U, V, 0, 0, next(Cat(F), T), Xs, hold(pending, G, R, nil))

#! Coordinate saturated phrases with zero, one, or two shared overt movers. The
#! matched intervals must pick out the same occurrences.
export deduction signature Coordination
    extends Stores
    atoms Conj
    rule plain_coord : state(I, H, 0, 0, 0, 0, X, next(Cat(F), end), nil), span(H, N, Conj(F)), state(N, J, 0, 0, 0, 0, Y, next(Cat(F), end), nil) |- state(I, J, 0, 0, 0, 0, derived, next(Cat(F), end), nil)
    rule one_shared : state(I, H, K, L, 0, 0, X, next(Cat(F), end), hold(pending, G, T, nil)), span(H, N, Conj(F)), state(N, J, K, L, 0, 0, Y, next(Cat(F), end), hold(pending, G, T, nil)) |- state(I, J, K, L, 0, 0, derived, next(Cat(F), end), hold(pending, G, T, nil))
    rule two_shared : state(I, H, K, L, A, B, X, next(Cat(F), end), hold(pending, G, T, hold(pending, D, R, nil))), span(H, N, Conj(F)), state(N, J, K, L, A, B, Y, next(Cat(F), end), hold(pending, G, T, hold(pending, D, R, nil))) |- state(I, J, K, L, A, B, derived, next(Cat(F), end), hold(pending, G, T, hold(pending, D, R, nil)))
    rule two_reversed : state(I, H, A, B, K, L, X, next(Cat(F), end), hold(pending, D, R, hold(pending, G, T, nil))), span(H, N, Conj(F)), state(N, J, K, L, A, B, Y, next(Cat(F), end), hold(pending, G, T, hold(pending, D, R, nil))) |- state(I, J, K, L, A, B, derived, next(Cat(F), end), hold(pending, G, T, hold(pending, D, R, nil)))
```

## The domain of head movement

The incorporating selector can take either (i) a lexical head or (ii) a head
that selects one saturated complement on its right. In (ii), `split` keeps the
intervals of the selected head and its complement distinct, allowing the head to
prefix the higher head while stranding the complement to its right. For
incorporation out of a more deeply embedded phrase, use
[`merge`](chains.qvr.md).

```qvr
#! A bare lexical X or an X with a single saturated complement can incorporate.
#! In the latter case the complement stays in place.
export deduction signature Incorporation
    extends Stores
    atoms Prefix, Suffix, split
    rule prefix_word : state(H, J, 0, 0, 0, 0, simple, next(Prefix(F), R), nil), state(I, H, 0, 0, 0, 0, simple, next(Cat(F), end), nil) |- state(I, J, 0, 0, 0, 0, derived, R, nil)
    rule suffix_word : state(I, H, 0, 0, 0, 0, simple, next(Suffix(F), R), nil), state(H, J, 0, 0, 0, 0, simple, next(Cat(F), end), nil) |- state(I, J, 0, 0, 0, 0, derived, R, nil)
    rule split_head : state(I, J, 0, 0, 0, 0, simple, next(Sel(F), next(Cat(G), end)), nil), state(K, L, A, B, U, V, Kind, next(Cat(F), end), Xs) |- split(I, J, K, L, A, B, U, V, G, Xs)
    rule prefix_phrase : state(H, K, 0, 0, 0, 0, simple, next(Prefix(G), R), nil), split(I, H, K, J, A, B, U, V, G, Xs) |- state(I, J, A, B, U, V, derived, R, Xs)
    rule suffix_phrase : state(I, H, 0, 0, 0, 0, simple, next(Suffix(G), R), nil), split(H, K, K, J, A, B, U, V, G, Xs) |- state(I, J, A, B, U, V, derived, R, Xs)
```

## Slash features

In [Kobele (2008), §2](https://aclanthology.org/W08-2315/), two missing
expressions can unify if they have the same type and have checked the same
features. The selector `Gap(D, U)` takes a hypothetical argument of category `D`
with licensees `U`. Since that argument is missing, its interval remains empty.
An intermediate Move changes the exposed feature while retaining the full type
in `missing`, so that the eventual filler must match the category and all of the
original licensees.

In ordinary Merge and in saturated coordination, the rules can identify one
hypothesis in each store with its counterpart in the other. If the exposed
licensees match but the histories differ, neither identification nor disjoint
union is possible. The [chain operations](hypotheses.qvr.md) allow
identification in larger stores.

```qvr
export deduction signature Hypotheses
    extends Movement, Coordination
    atoms Gap, missing
    rule assume : state(I, J, 0, 0, 0, 0, simple, next(Gap(D, next(Lce(F), T)), R), nil) |- state(I, J, 0, 0, 0, 0, derived, R, hold(missing(D, next(Lce(F), T)), F, T, nil))
    rule identify : pool(I, J, 0, 0, 0, 0, 0, 0, 0, 0, R, hold(missing(D, U), F, T, nil), hold(missing(D, U), F, T, nil)) |- state(I, J, 0, 0, 0, 0, derived, R, hold(missing(D, U), F, T, nil))
    rule shared_gap : state(I, H, 0, 0, 0, 0, X, next(Cat(F), end), hold(missing(D, U), G, T, nil)), span(H, N, Conj(F)), state(N, J, 0, 0, 0, 0, Y, next(Cat(F), end), hold(missing(D, U), G, T, nil)) |- state(I, J, 0, 0, 0, 0, derived, next(Cat(F), end), hold(missing(D, U), G, T, nil))
    rule advance_gap : found(I, J, 0, 0, 0, 0, overt, R, missing(D, U), next(Lce(G), T), nil) |- state(I, J, 0, 0, 0, 0, derived, R, hold(missing(D, U), G, T, nil))
    rule advance_disjoint : found(I, J, 0, 0, A, B, overt, R, missing(D, U), next(Lce(G), T), hold(P, H, V, nil)) |- state(I, J, 0, 0, A, B, derived, R, hold(missing(D, U), G, T, hold(P, H, V, nil))) when G != H
    rule discharge : found(K, J, 0, 0, A, B, overt, R, missing(D, U), end, Xs), state(I, K, 0, 0, 0, 0, Kind, next(Cat(D), U), nil) |- state(I, J, A, B, 0, 0, derived, R, Xs)
```

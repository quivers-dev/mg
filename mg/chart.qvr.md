# A chart with two mover positions

Remnant movement requires two phrases to be waiting to move at once: a phrase
moves out of a larger phrase, and the larger phrase then moves in turn. The
[one-mover chart](../mg.qvr.md) cannot represent the intermediate step. This
module provides deduction signatures whose items carry two mover positions,
together with signatures for selection order, specifier islands, covert and
rightward movement, adjunction, coordination, head movement, and hypotheses,
all of which [`mg.chains`](chains.qvr.md) and its extensions define over
strings, so that a grammar can select
the rules it needs by extending the corresponding signatures.

The representation follows the recognizer of
[Harkema (2000, §§2–3)](https://aclanthology.org/2000.iwpt-1.13/), which
associates each chain with the interval it occupies after all of its moving
subparts have left. This interval delimits the chain's *narrow yield*. Harkema
shows that, for a grammar with $k$ licensees and an input of length $n$, there
are $O(n^{2k+2})$ such items and recognition takes $O(n^{4k+4})$ time, since
the Shortest Move Constraint allows at most $k$ chains to move at once. A
`state` here has a head interval and two mover intervals, and so a fixed
grammar has $O(n^{6})$ states, which is Harkema's bound on items for two
simultaneous movers.

```qvr
import mg as M
```

## Items and stores

We write a `state` as

$$
[\,i, j \mid p \mid q\,]^{\tau}\ \gamma;\ \mu ,
$$

where $[i, j]$ delimits the narrow yield of the head, $p = (k, l)$ and
$q = (a, b)$ delimit those of the first and second mover, $\tau$ is `simple`
for a lexical expression and `derived` otherwise, $\gamma$ is the head's
remaining feature sequence, and $\mu$ is the store. A store is a list of at
most two entries $\pi{:}{-}f\,\delta$, written `hold(P, F, T, Xs)` in the
rules, in which $\pi$ records whether the mover has been pronounced, ${-}f$ is
its exposed licensee, and $\delta$ is the rest of its licensees. An empty slot
has the endpoints $\varnothing = (0, 0)$, but whether a slot is occupied is
determined by the store, so an empty slot is distinct from one occupied by a
silent chain.

The reason for giving each mover its own pair of endpoints is that the chart
compiler recognizes endpoints only when they occur directly in a judgment;
endpoints inside a list are treated as ordinary features. The
[recognizer](recognizer.qvr.md) and the
[derivation interpreter](derivations.qvr.md) both allow more than two movers.

Every rule that builds a derived state does so through `pool`, which combines
the stores of two expressions and enforces the Shortest Move Constraint (SMC)
on the result. Writing $\mu \sqcup \nu$ for the combination,

$$
\mu \sqcup \nu =
\begin{cases}
\mu & \text{if } \nu = \epsilon \quad (\texttt{keep}),\\
\nu & \text{if } \mu = \epsilon \neq \nu \quad (\texttt{take}),\\
\mu\,\nu & \text{if } \mu = \pi{:}{-}f\,\delta,\ \nu = \pi'{:}{-}g\,\delta', \text{ and } f \neq g \quad (\texttt{disjoint}),
\end{cases}
$$

and $\mu \sqcup \nu$ is undefined otherwise, which excludes both a third mover
and two movers that expose the same licensee. Requiring $\nu$ to be nonempty in
the second case matters for counting: two empty stores would otherwise combine
in two ways, and a counting semiring would report two derivations where there
is one.

The two remaining rules connect states to the `span` items of the
[shared chart](https://github.com/quivers-dev/grammar/blob/main/grammar.qvr.md):

$$
\frac{\mathrm{span}(i, j, \gamma)}{[\,i, j \mid \varnothing \mid \varnothing\,]^{\mathrm{simple}}\ \gamma;\ \epsilon}\ \texttt{seed}
\qquad
\frac{[\,i, j \mid \varnothing \mid \varnothing\,]^{\tau}\ c;\ \epsilon}{\mathrm{span}(i, j, c)}\ \texttt{accept}
$$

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
its selector. Writing $\mathrm{sel}^{d}$ for a selector that has been assigned
the side $d$ by one of the order signatures below, and $\vec{p}$ for a pair of
mover intervals,

$$
\frac{[\,i, h \mid \vec{p}\,]^{\tau}\ \mathrm{sel}^{\mathrm{right}}(f)\,\gamma;\ \mu \qquad [\,h, j \mid \vec{q}\,]\ f;\ \nu}
     {[\,i, j \mid \vec{p} \sqcup \vec{q}\,]^{\mathrm{derived}}\ \gamma;\ \mu \sqcup \nu}\ \texttt{merge\_right}
$$

and symmetrically for `merge_left`, where the argument occupies $[i, h]$ and
the selector $[h, j]$. The intervals of the two stores are combined along with
their entries. The `argument` judgment that these rules consume records
the status of the selector that may take it, which is how the island
signatures below restrict specifiers without restricting complements.

A moving argument can be pronounced elsewhere, and so `merge_moving` imposes no
adjacency. The argument's own interval becomes the first interval of the store
it contributes:

$$
\frac{[\,i, j \mid \vec{p}\,]^{\tau}\ \mathrm{sel}^{d}(f)\,\gamma;\ \mu \qquad [\,u, v \mid p' \mid \varnothing\,]\ f\ {-}g\,\delta;\ \nu}
     {[\,i, j \mid \vec{p} \sqcup ((u, v), p')\,]^{\mathrm{derived}}\ \gamma;\ \mu \sqcup (\mathrm{pending}{:}{-}g\,\delta)\,\nu}\ \texttt{merge\_moving}
$$

Here $\nu$ has at most one entry. If it has one, `store_remnant` requires its
exposed licensee to differ from $g$ and retains both intervals, which is the
configuration of
[remnant movement](examples/charts.qvr.md#remnant-movement): the phrase at
$(u, v)$ will move, and so will a phrase at $p'$ that has already left it.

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

The order signatures assign a side to each selector. Under `Structural`, a
lexical head takes its first argument on the right and a derived head takes
each later argument on the left, so a complement follows its head and a
specifier precedes it. Under `Directional`, a lexical head takes a `Sel`
argument on its right, and a head of either status takes a `LeftSel` argument
on its left. Under `HeadInitial`, every argument merges on the right. These
correspond to the `order` settings of the
[chain operations](chains.qvr.md#choosing-the-rules).

Independently of this choice, `Transparent` lets a derived selector take a
specifier with any store, while `SpecifierIsland` requires the specifier's
store to be empty, though the specifier itself can still move. A grammar should
extend one signature for order and one for extraction. Extending two competing
policies would make the same derivation available under two rules, and a
counting semiring would then count it twice.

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

A licensor on a derived head looks for its licensee in either slot of the
store. The SMC guarantees that at most one entry matches, since `pool` never
builds a store in which two entries expose the same licensee. With the found
mover's interval written first, the two rules of Move are

$$
\frac{[\,k, j \mid (i, k) \mid q\,]^{\mathrm{derived}}\ {+}f\,\gamma;\ (\mathrm{pending}{:}{-}f),\ \mu}
     {[\,i, j \mid q \mid \varnothing\,]^{\mathrm{derived}}\ \gamma;\ \mu}\ \texttt{move\_final}
$$

$$
\frac{[\,i, j \mid p \mid q\,]^{\mathrm{derived}}\ {+}f\,\gamma;\ (\mathrm{pending}{:}{-}f\,{-}g\,\delta),\ \mu}
     {[\,i, j \mid p \mid q\,]^{\mathrm{derived}}\ \gamma;\ (\mathrm{pending}{:}{-}g\,\delta) \sqcup \mu}\ \texttt{move\_again}
$$

A mover that checks its last licensee must end where the head begins, and the
resulting head interval covers both. A mover with a further licensee keeps its
interval and is reinserted under its new exposed feature by the same `pool`
that Merge uses. This is where an intermediate Move can create a violation: if
the newly exposed ${-}g$ is already exposed by the other mover, the disjoint
union is undefined and the derivation is excluded. `Standard` and
`DirectionalMG` both include this constraint, which the
[chain operations](chains.qvr.md#locality) enforce in the same place.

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

The rules above pronounce a mover at the position where it checks its last
licensee. The three options that
[Torr & Stabler (2016, §§2.3.2–2.3.4)](https://aclanthology.org/W16-3301/)
add are provided by two further signatures.

In `Covert`, a moving argument can instead be pronounced in its Merge position
or at an intermediate landing site, after which its entry in the store is
`fixed`. A fixed mover behaves as a saturated argument for adjacency, and its
slot records the interval at which it was pronounced. A `Weak` licensor
attracts only a fixed entry and leaves the head interval unchanged,

$$
\frac{[\,i, j \mid p \mid q\,]^{\mathrm{derived}}\ {+}f_{\mathrm{weak}}\,\gamma;\ (\mathrm{fixed}{:}{-}f),\ \mu}
     {[\,i, j \mid q \mid \varnothing\,]^{\mathrm{derived}}\ \gamma;\ \mu}\ \texttt{covert\_final}
$$

while the overt licensor of `move_final` requires a pending entry. A phrase
pronounced early thus cannot satisfy an overt licensor, and a phrase that has
not been pronounced cannot satisfy a covert (`Weak`) one.

In `Rightward`, a category $f$ on a derived head is a target for a mover whose
exposed licensee is `Post(f)`. The mover lands to the right of the head, and
the category is not consumed:

$$
\frac{[\,i, k \mid (k, j) \mid q\,]^{\mathrm{derived}}\ f\,\delta;\ (\mathrm{pending}{:}{-}\mathrm{Post}(f)),\ \mu}
     {[\,i, j \mid q \mid \varnothing\,]^{\mathrm{derived}}\ f\,\delta;\ \mu}\ \texttt{rightward}
$$

The [pronunciation tests](examples/charts.qvr.md#pronunciation-sites) check
each option.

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

An adjunct checks its own feature and preserves the category of its host. For
an adjunct bearing `AdjLeft(f)` and nothing else,

$$
\frac{[\,i, h \mid \varnothing \mid \varnothing\,]\ \mathrm{adj}^{\mathrm{left}}(f);\ \epsilon \qquad [\,h, j \mid \vec{p}\,]\ f\,\delta;\ \mu}
     {[\,i, j \mid \vec{p}\,]^{\mathrm{derived}}\ f\,\delta;\ \mu}\ \texttt{left\_adjunct}
$$

and symmetrically on the right. The adjunct's store must be empty, so nothing
can be extracted from it, though an adjunct that bears a licensee of its own
enters the host's store as a whole by `moving_adjunct`.

Coordination requires that the two conjuncts have the same category and no
licensees, and that their stores agree. With no movers, and omitting the empty
slots, the rule is

$$
\frac{[\,i, h\,]\ f;\ \epsilon \qquad \mathrm{span}(h, n, \mathrm{Conj}(f)) \qquad [\,n, j\,]\ f;\ \epsilon}
     {[\,i, j\,]^{\mathrm{derived}}\ f;\ \epsilon}\ \texttt{plain\_coord}
$$

With one or two pending movers, the conjuncts must agree in both the feature
sequences and the intervals of those movers, in either order when there are
two, and the result keeps a single copy of each. Agreement in interval means
that the two gaps correspond to one occurrence of the filler in the input,
which is the across-the-board configuration tested in
[a single wh phrase for two gaps](examples/charts.qvr.md#a-single-wh-phrase-for-two-gaps).
The [chain operations for coordination](coordination.qvr.md), which have no
intervals to compare, identify chains on the basis of their features alone.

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

A selector marked `Prefix` or `Suffix` incorporates the head of its argument.
The signature covers two cases. In the first, the argument is a lexical head,
and the two heads form one interval. In the second, the argument is a head
that has taken one saturated complement on its right. The `split` judgment
keeps the intervals of that head and its complement distinct, so that the head
can prefix or suffix the higher head while the complement stays in place:

$$
\frac{[\,h, k\,]^{\mathrm{simple}}\ \mathrm{Prefix}(g)\,\gamma;\ \epsilon \qquad \mathrm{split}([i, h], [k, j], \vec{p}, g, \mu)}
     {[\,i, j \mid \vec{p}\,]^{\mathrm{derived}}\ \gamma;\ \mu}\ \texttt{prefix\_phrase}
$$

where $\mathrm{split}([i, h], [k, j], \vec{p}, g, \mu)$ holds when a lexical
head of category $g$ occupies $[i, h]$ and its complement, with mover
intervals $\vec{p}$ and store $\mu$, occupies $[k, j]$. The incorporated head
thus precedes the higher head at $[h, k]$, and the stranded complement follows
it. For incorporation out of a more deeply embedded phrase, use
[`merge`](chains.qvr.md#merge), which keeps the head of every expression
separate from its dependents.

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

In the analysis of across-the-board extraction in
[Kobele (2008, §2)](https://aclanthology.org/W08-2315/), a gap is an assumption
that some expression is missing, and two such assumptions can be identified if
they have the same type and have checked the same features. The selector
`Gap(D, U)` takes a hypothetical argument of category `D` with licensees `U`.
Since the argument is missing, its interval is empty, and its entry in the
store is marked $\mathrm{missing}(d, \upsilon)$ in place of `pending`:

$$
\frac{[\,i, j \mid \varnothing \mid \varnothing\,]^{\mathrm{simple}}\ \mathrm{Gap}(d, {-}f\,\delta)\,\gamma;\ \epsilon}
     {[\,i, j \mid \varnothing \mid \varnothing\,]^{\mathrm{derived}}\ \gamma;\ (\mathrm{missing}(d, {-}f\,\delta){:}{-}f\,\delta)}\ \texttt{assume}
$$

An intermediate Move changes the exposed feature of the entry while retaining
the full type in its mark. When the last licensee is checked, `discharge`
requires an overt filler, adjacent on the left, whose category and licensees
are exactly those of the mark:

$$
\frac{[\,k, j \mid \varnothing \mid q\,]^{\mathrm{derived}}\ {+}f\,\gamma;\ (\mathrm{missing}(d, \upsilon){:}{-}f),\ \mu \qquad [\,i, k \mid \varnothing \mid \varnothing\,]\ d\,\upsilon;\ \epsilon}
     {[\,i, j \mid q \mid \varnothing\,]^{\mathrm{derived}}\ \gamma;\ \mu}\ \texttt{discharge}
$$

The filler must thus match the gap's category and all of its original
licensees, including any that intermediate movement has already checked.

Two hypotheses are identified by `identify` at ordinary Merge and by
`shared_gap` in coordination, in both cases only when their marks, exposed
features, and remaining licensees coincide. If the exposed licensees match but
the marks differ, neither identification nor disjoint union applies, and the
derivation is excluded. The [chain operations](hypotheses.qvr.md) allow
identification in larger stores, and the
[chart tests](examples/charts.qvr.md#requiring-the-same-history-at-both-gaps)
vary the history of each gap.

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

For lexicons that extend these signatures, including the remnant-movement
grammar that the recognizer also parses, see the
[chart examples](examples/charts.qvr.md). The signatures here are bounded at
two movers by construction; the [recognizer](recognizer.qvr.md) searches the
same space of derivations with stores of any bounded size, at the cost of
operating on strings instead of intervals.

## References

- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
- Kobele, G. M. (2008). Across-the-board extraction in minimalist grammars. *Proceedings of the Ninth International Workshop on Tree Adjoining Grammar and Related Frameworks (TAG+9)*, 113–120. [aclanthology.org/W08-2315](https://aclanthology.org/W08-2315/)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

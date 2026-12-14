# Chains, selection, and movement

The original definition of a
[minimalist grammar](https://en.wikipedia.org/wiki/Minimalist_grammar) builds
trees: Merge joins two trees, and Move raises a subtree to the root
([Stabler, 1997](https://doi.org/10.1007/BFb0052152)). Most of each tree is
inert once it has been built, since later steps can see only the features of
its head and of the subtrees that still have to move.
[Stabler & Keenan (2003)](https://doi.org/10.1016/S0304-3975(01)00351-6) thus
replace the tree with a tuple of *chains*, each pairing a string with the
features it has yet to check, and restate Merge and Move as inference rules
over such tuples.

This module implements that chain-based formulation as functions on values of
type `Expression`. The function `merge` takes the selector first and the
selected expression second, `move_at` takes the expression to be updated, and
each returns `D.None` when its licensing conditions fail. A `Rules` record
sets the conditions that differ across proposals in the literature: (i) which
side of a selector an argument occupies; (ii) how many chains may compete for
one licensor; (iii) whether a specifier or adjunct is transparent to
extraction; and (iv) whether head movement, covert movement, and rightward
movement are available. To fix a lexicon and the rules for an entire proof, use
the [derivation interpreter](derivations.qvr.md).

## Features and lexical items

A minimalist grammar is a tuple $G = (\Sigma, B, \mathrm{Lex}, c)$ of a
vocabulary $\Sigma$, a finite set $B$ of base features, a finite lexicon
$\mathrm{Lex}$, and a start category $c \in B$. Each $f \in B$ gives rise to
four *syntactic features*: the category $f$, the selector ${=}f$, the licensor
${+}f$, and the licensee ${-}f$. A lexical item pairs a string with a feature
sequence of the form

$$
\gamma \in \{{=}f, {+}f : f \in B\}^{*} \cdot B \cdot \{{-}f : f \in B\}^{*},
$$

that is, the selectors and licensors that the item checks as a head, then its
category, then the licensees that its maximal projection checks by moving.

The two families below split this sequence at the category. A `Stack` is the
positive part and ends in `Cat(f, tail)`, and a `Tail` is the sequence of
licensees that follows the category. Thus the lexical item
$\textit{who} :: d\ {-}\mathit{wh}$ has the stack
`Cat("d", Lce("wh", End))`, and the head ${=}d\ {+}\mathit{wh}\ c$ has the
stack `Sel(ByStatus, Separate, "d", Lic(Overt, "wh", Cat("c", End)))`. The
[feature notation](notation.qvr.md) writes such stacks in a form close to the first of each pair.

The remaining constructors extend this core. On a selector, `Side` fixes the
direction of selection and `Incorporation` requests head movement; on a
licensor, `Strength` distinguishes overt from covert checking. `Valued`,
`Temporary`, and `Cycle` are licensors that record a value on the chain they
check or leave its licensee in place (see
[case valuation](#case-valuation)). `All` and `Repeat` are the persistent
licensor and licensee of [dependency interpretation](dependencies.qvr.md);
`Adj` and `Deferred` belong to [adjunction](adjunction.qvr.md); `Seek` and
`Pivot` to [Third Merge](third.qvr.md); `Hypothesis` to
[missing expressions](hypotheses.qvr.md); and `Annotated` and `Specified` carry
the [subcategories](selection.qvr.md) of a feature.

```qvr
import std.data as D
import mg.selection as P

export family Side : Type deriving (Eq)
    constructor ByStatus : Side
    constructor OnLeft : Side
    constructor OnRight : Side

export family Incorporation : Type deriving (Eq)
    constructor Separate : Incorporation
    constructor Prefix : Incorporation
    constructor Suffix : Incorporation

export family Strength : Type deriving (Eq)
    constructor Overt : Strength
    constructor Covert : Strength

export family Tail : Type deriving (Eq)
    constructor End : Tail
    constructor Lce : String * Tail -> Tail
    constructor Extrapose : String -> Tail
    constructor Repeat : String * Tail -> Tail
    constructor Specified : P.Marks * Tail -> Tail
    constructor Hypothesis : String * Tail * Tail -> Tail
    constructor Dotted : String * String * Tail -> Tail
    constructor Checked : String * D.Option[String] * Tail -> Tail

export family Stack : Type deriving (Eq)
    constructor Sel : Side * Incorporation * String * Stack -> Stack
    constructor Lic : Strength * String * Stack -> Stack
    constructor Valued : String * String * Stack -> Stack
    constructor Temporary : String * String * Stack -> Stack
    constructor Cycle : String * Stack -> Stack
    constructor All : String * Stack -> Stack
    constructor Cat : String * Tail -> Stack
    constructor Adj : Side * String * Tail -> Stack
    constructor Deferred : Stack -> Stack
    constructor Seek : String * Stack -> Stack
    constructor Pivot : String * Tail -> Stack
    constructor Annotated : P.Marks * Stack -> Stack
```

## Expressions

An *expression* is a head chain together with the chains that are waiting to
move. Following Stabler & Keenan, we write

$$
\langle s \cdot \gamma,\ \alpha_1, \ldots, \alpha_k \rangle,
\qquad \alpha_i = t_i : \delta_i,
$$

where $s$ is the string of the head chain, $\gamma$ is its remaining feature
sequence, each $\alpha_i$ is a mover with string $t_i$ and remaining licensees
$\delta_i \neq \epsilon$, and the dot is $::$ for a lexical expression and $:$
for a derived one. The constructor `Expr` has one field for each of these four
components: the Boolean is true for a lexical expression, and the list of
`Mover` values is the *store* $\alpha_1, \ldots, \alpha_k$.

Two refinements of the string components are needed for the extensions below.
First, a head can incorporate into a higher head and leave its dependents in
place, and so a `Yield` keeps the material to the left of the head, the head
itself, and the material to its right apart, as a triple $(l, h, r)$ whose
*surface* is $l\,h\,r$. Second, a mover records whether it has been pronounced.
A `Pending` mover carries its string and will be pronounced where it lands; a
`Fixed` mover has been pronounced at an earlier position, and what remains in
the store is only its features.

```qvr
#! Keep track of the lexical head until selection of the entire phrase.
export family Yield : Type deriving (Eq)
    constructor Parts : String * String * String -> Yield

#! A Pending chain can be pronounced at its landing site. A Fixed chain has
#! already been pronounced, possibly as the empty string.
export family Pronunciation : Type deriving (Eq)
    constructor Pending : Pronunciation
    constructor Fixed : Pronunciation

export family Mover : Type deriving (Eq)
    constructor Waiting : Pronunciation * String * Tail -> Mover

#! The first field indicates whether the expression is lexical or derived.
export family Expression : Type deriving (Eq)
    constructor Expr : Bool * Yield * Stack * D.List[Mover] -> Expression
```

## Choosing the rules

The rules determine both where an argument merges and which movers a licensor
can attract. A `Rules` record varies these choices independently, and three
presets fix them as particular proposals do:

- `standard()` is the grammar of Stabler & Keenan as
  [Schneider (2023, Figure 1)](https://doi.org/10.7275/vdc6-2286) states it:
  the status of the selector determines argument order, and attraction requires
  a unique match;
- `head_initial()` places every argument to the right of its selector,
  following [Fowlie & Koller (2017, §2.1)](https://aclanthology.org/W17-6202/);
- `directional()` combines selectors that state their direction with specifier
  islands, following
  [Torr & Stabler (2016, Figures 2–3)](https://aclanthology.org/W16-3301/).

The `order` field determines the side on which a selector with direction $d$
places its argument, as a partial function of $d$ and of whether the selector
is lexical. The table gives this function, which `direction` implements. Merge
fails for a combination marked as undefined.

| `order` | `ByStatus`, lexical | `ByStatus`, derived | `OnLeft` | `OnRight`, lexical | `OnRight`, derived |
|---|---|---|---|---|---|
| `Structural` | right | left | (undefined) | (undefined) | (undefined) |
| `HeadInitial` | right | right | (undefined) | (undefined) | (undefined) |
| `Directional` | (undefined) | (undefined) | left | right | (undefined) |
| `Flexible` | right | left | left | right | right |

The `locality` field bounds the store. Under `UniqueAtMove`, a licensor must
find exactly one matching chain. `Capacity(k)` also rejects any derived
expression in which more than $k$ chains expose the same licensee, and so with
$k = 1$ it excludes competing movers as soon as they arise instead of when a
licensor looks for them. The bound applies separately to each exposed feature,
so the total number of movers can exceed $k$. `Unrestricted` removes the bound
without imposing a preference among matching movers.

The `specifiers` field is the extraction policy for a derived selector's
argument (see [extraction across a boundary](#extraction-across-a-boundary)),
and the three Boolean fields enable head movement, covert movement, and
rightward movement.

```qvr
export family Order : Type
    constructor Structural : Order
    constructor HeadInitial : Order
    constructor Directional : Order
    constructor Flexible : Order

#! UniqueAtMove requires a unique target at Move. Capacity(1) additionally
#! excludes competing movers from the results of Merge and intermediate Move.
export family Locality : Type
    constructor UniqueAtMove : Locality
    constructor Capacity : Int -> Locality
    constructor Unrestricted : Locality

export family Extraction : Type
    constructor Transparent : Extraction
    constructor Island : Extraction
    constructor Shared : Extraction

export record Rules {order : Order, locality : Locality, specifiers : Extraction, heads : Bool, covert : Bool, rightward : Bool}

#! The first argument of a lexical head merges on its right under structural
#! selection.
export define standard() : Rules !{} =
    return {order = Structural, locality = UniqueAtMove, specifiers = Transparent, heads = false, covert = false, rightward = false}

export define head_initial() : Rules !{} =
    return {order = HeadInitial, locality = Capacity(1), specifiers = Transparent, heads = false, covert = false, rightward = false}

export define directional() : Rules !{} =
    return {order = Directional, locality = Capacity(1), specifiers = Island, heads = false, covert = false, rightward = false}

export define lexical(text : String, features : Stack) : D.Option[Expression] !{} =
    return D.Some(Expr(true, Parts("", text, ""), features, D.Nil))

export define surface(parts : Yield) : String !{} =
    let Parts(left, head, right) = parts
    return left + head + right
```

## Structure-building features and subcategories

A feature can have subcategories that restrict checking without determining
which mover slot a phrase occupies. Case is the standard instance: nominative
and accusative are subcategories of one licensee, so a subject and an object
with different case values still compete for the same licensor.
[Selectional requirements](selection.qvr.md) take the form `Annotated` on a
selector, licensor, or category and `Specified` on a licensee.

The functions below separate an annotation from the feature it marks.
`unmark` and `expose` return the marks on the first feature of a stack or tail
together with the unmarked remainder, where `expose` also skips the record of
earlier checking that [case valuation](#case-valuation) leaves on a tail. When
the checking feature bears a variable, `carry` passes the checked information
to each remaining position that is coindexed with that variable (see
[percolation](selection.qvr.md#percolation)).

```qvr
# Each annotation applies to one feature. Two chains compete under the Shortest
# Move Constraint (SMC) if their base features match, even when their
# subcategories differ.
define unmark(stack : Stack) : P.Marks * Stack !{} =
    case stack
        Annotated(marks, rest) =>
            return (marks, rest)
        _ =>
            return (P.Bare, stack)

define expose(tail : Tail) : P.Marks * Tail !{} =
    case tail
        Hypothesis(_, _, rest) =>
            expose(rest)
        Dotted(_, _, rest) =>
            expose(rest)
        Checked(_, _, rest) =>
            expose(rest)
        Specified(marks, rest) =>
            return (marks, rest)
        _ =>
            return (P.Bare, tail)

# A selectional variable can occur only at an annotated position.
define carry_tail(positive : P.Marks, negative : P.Marks, tail : Tail) : Tail !{} =
    case tail
        Specified(marks, more) =>
            let updated <- P.percolate(positive, negative, marks)
            let residual <- carry_tail(positive, negative, more)
            return Specified(updated, residual)
        Lce(f, more) =>
            let residual <- carry_tail(positive, negative, more)
            return Lce(f, residual)
        _ =>
            return tail

define carry(positive : P.Marks, negative : P.Marks, stack : Stack) : Stack !{} =
    case (positive, negative, stack)
        (P.Bare, _, _) =>
            return stack
        (_, P.Bare, _) =>
            return stack
        (_, _, Annotated(marks, more)) =>
            let updated <- P.percolate(positive, negative, marks)
            let residual <- carry(positive, negative, more)
            return Annotated(updated, residual)
        (_, _, Sel(side, action, f, more)) =>
            let residual <- carry(positive, negative, more)
            return Sel(side, action, f, residual)
        (_, _, Lic(strength, f, more)) =>
            let residual <- carry(positive, negative, more)
            return Lic(strength, f, residual)
        (_, _, Valued(f, value, more)) =>
            let residual <- carry(positive, negative, more)
            return Valued(f, value, residual)
        (_, _, Temporary(f, value, more)) =>
            let residual <- carry(positive, negative, more)
            return Temporary(f, value, residual)
        (_, _, Cycle(f, more)) =>
            let residual <- carry(positive, negative, more)
            return Cycle(f, residual)
        (_, _, Cat(f, tail)) =>
            let residual <- carry_tail(positive, negative, tail)
            return Cat(f, residual)
        (_, _, Adj(side, f, tail)) =>
            let residual <- carry_tail(positive, negative, tail)
            return Adj(side, f, residual)
        _ =>
            return stack
```

## Convergence

A derivation *converges* at a start category $c$ when its head chain has
checked everything but $c$ and its store is empty:

$$
\frac{\langle s \cdot c \rangle}{s \in L(G)}
$$

An outstanding mover, an unsatisfied selector or licensor, or a remaining
licensee on the head blocks convergence. A lexical item can itself converge,
which is how a grammar derives a one-word sentence or, with a silent item of
the start category, the empty string. For a grammar with several start
categories, test convergence at each category in turn. The
[proof-checking tests](examples/conformance.qvr.md#proof-checking) vary each of
these conditions.

```qvr
#! A lexical item can itself project the start category, provided that it has
#! discharged all other requirements and the store is empty.
export define complete(start : String, tree : D.Option[Expression]) : D.Option[String] !{} =
    case tree
        D.Some(Expr(_, parts, stack, D.Nil)) =>
            let plain <- unmark(stack)
            case plain[1]
                Cat(name, End) if start == name =>
                    let text <- surface(parts)
                    return D.Some(text)
                _ =>
                    return D.None
        _ =>
            return D.None

export define attach(side : Side, parts : Yield, text : String) : Yield !{} =
    let Parts(left, head, right) = parts
    case side
        OnLeft =>
            return Parts(text + left, head, right)
        _ =>
            return Parts(left, head, right + text)
```

## Locality

The *Shortest Move Constraint* (SMC) of
[Stabler (1997)](https://doi.org/10.1007/BFb0052152) prohibits two chains of
one expression from competing for the same licensor. Writing
$\mathrm{exp}(\alpha)$ for the first licensee of a chain $\alpha$, the
constraint on a store is

$$
\bigl|\{\, i : \mathrm{exp}(\alpha_i) = {-}f \,\}\bigr| \leq 1
\quad \text{for every } f \in B,
$$

and `Capacity(k)` generalizes the bound from $1$ to $k$. The comparison uses
the exposed licensee alone. Two movers with matching exposed licensees compete
regardless of how the rest of their feature sequences differ, and regardless of
their subcategories.

It matters where the constraint is checked. An intermediate Move can expose a
licensee that another chain already bears, and so a grammar that checked the
store only after Merge would miss the resulting violation. The function
`derived` thus applies the bound to every derived expression, whichever
operation produced it, as the
[collision test](examples/conformance.qvr.md#a-collision-created-by-movement)
shows. `UniqueAtMove` instead tolerates competing chains until a licensor
looks for one of them, at which point neither can move.

```qvr
# Identification also takes the history of checking into account. An unvalued
# feature that has been checked retains its name and its position.
define compatible_history(a : Tail, b : Tail) : Bool !{} =
    case (a, b)
        (Dotted(f, value, more), _) =>
            compatible_history(Checked(f, D.Some(value), more), b)
        (_, Dotted(f, value, more)) =>
            compatible_history(a, Checked(f, D.Some(value), more))
        (Checked(f, first, left), Checked(g, second, right)) if f == g =>
            case (first, second)
                (D.Some(x), D.Some(y)) if x != y =>
                    return false
                _ =>
                    compatible_history(left, right)
        _ =>
            Tail.eq(a, b)

# Compare exposed negative features, distinguishing a rightward licensee from an
# ordinary licensee of the same name.
export define matches(a : Tail, b : Tail) : Bool !{} =
    let left <- expose(a)
    let right <- expose(b)
    case (left[1], right[1])
        (Lce(x, _), Lce(y, _)) =>
            return x == y
        (Extrapose(x), Extrapose(y)) =>
            return x == y
        _ =>
            return false

export define occurrences(target : Tail, movers : D.List[Mover]) : Int !{} =
    case movers
        D.Nil =>
            return 0
        D.Cons(Waiting(_, _, features), rest) =>
            let more <- occurrences(target, rest)
            let same <- matches(target, features)
            return more + select(same, 1, 0)

define valid(limit : Locality, movers : D.List[Mover]) : Bool !{} =
    case (limit, movers)
        (Capacity(n), _) if n < 1 =>
            return false
        (_, D.Nil) =>
            return true
        (_, D.Cons(Waiting(_, _, features), rest)) =>
            let active <- matches(features, features)
            if not active then
                return false
            else
                case limit
                    Capacity(n) =>
                        let count <- occurrences(features, rest)
                        if count >= n then
                            return false
                        else
                            valid(limit, rest)
                    _ =>
                        valid(limit, rest)

#! Enforce the same bound on movers at each derived node, including nodes
#! introduced by operations such as Adjoin.
export define derived(rules : Rules, parts : Yield, features : Stack, movers : D.List[Mover]) : D.Option[Expression] !{} =
    let ok <- valid(rules.locality, movers)
    if ok then
        return D.Some(Expr(false, parts, features, movers))
    else
        return D.None
```

## Extraction across a boundary

When a selector $\langle s \cdot {=}f\,\gamma, \mu \rangle$ merges with an
argument $\langle t \cdot f\,\delta, \nu \rangle$, the result has to combine
the two stores $\mu$ and $\nu$. A lexical selector has an empty store, and its
complement's movers pass through unchanged. For a derived selector, the
`specifiers` field chooses among three policies:

$$
\mu \oplus \nu =
\begin{cases}
\mu\,\nu & \text{under } \mathrm{Transparent},\\
\mu & \text{under } \mathrm{Island}, \text{ defined only if } \nu = \epsilon,\\
\mu & \text{under } \mathrm{Shared}, \text{ defined only if } \nu \text{ embeds in } \mu.
\end{cases}
$$

Under `Transparent`, the stores are concatenated, identifying only identical
[hypotheses](hypotheses.qvr.md); ordinary movers remain distinct even when they
have the same pronunciation. Under `Island`, the argument can itself move, but
nothing can move out of it.

Under `Shared`, $\nu$ *embeds in* $\mu$ when there is an injective map from the
chains of $\nu$ to the chains of $\mu$ that pairs each chain with one that has
the same remaining licensees and a compatible record of valuation. The matched
chains of $\nu$ are then discarded, so that one phrase in $\mu$ serves both
dependencies. A chain whose pronunciation is already fixed cannot be discarded.
[Coordination](coordination.qvr.md) uses the same test with the further
requirement that the map be a bijection.

The map has to be found by search. Suppose, for instance, that $\nu$ contains a
chain with an unvalued case feature and an accusative chain, and $\mu$ an
accusative and a nominative chain. Pairing the unvalued chain with the
accusative one would leave no partner for the other, though a full matching
exists. The function `shared` thus backtracks over the partners of each chain,
which the
[subset test](examples/conformance.qvr.md#a-subset-outside-coordination) and
the [agreement tests](examples/agreement.qvr.md#unvalued-and-absent-features)
exercise.

```qvr
#! Each mover dropped from the dependent must match a distinct chain of the
#! governor in its entire remaining stack. A covert mover cannot be dropped.
export define shared(governor : D.List[Mover], dependent : D.List[Mover], exact : Bool) : Bool !{} =
    case dependent
        D.Nil =>
            case governor
                D.Nil =>
                    return true
                _ =>
                    return not exact
        D.Cons(Waiting(Fixed, _, _), _) =>
            return false
        D.Cons(Waiting(Pending, _, target), rest) =>
            pair_with(target, 0, rest)
where
    define pair_with(target : Tail, index : Int, rest : D.List[Mover]) : Bool !{} =
        let remaining <- extract(target, index, true, governor)
        case remaining
            D.None =>
                return false
            D.Some(pair) =>
                let found <- shared(pair[1], rest, exact)
                if found then
                    return true
                else
                    pair_with(target, index + 1, rest)

#! The grammar can impose different extraction conditions on specifiers and
#! adjuncts.
export define inherit_movers(policy : Extraction, governor : D.List[Mover], dependent : D.List[Mover]) : D.Option[D.List[Mover]] !{} =
    case (policy, dependent)
        (_, D.Nil) =>
            return D.Some(governor)
        (Island, _) =>
            return D.None
        (Shared, _) =>
            let ok <- shared(governor, dependent, false)
            if ok then
                return D.Some(governor)
            else
                return D.None
        (Transparent, _) =>
            let joined <- unite(governor, dependent)
            return D.Some(joined)
where
    define unite(xs : D.List[Mover], ys : D.List[Mover]) : D.List[Mover] !{} =
        case xs
            D.Nil =>
                return ys
            D.Cons(item, rest) =>
                let more <- unite(rest, ys)
                case item
                    Waiting(Pending, "", Hypothesis(_, _, _)) =>
                        let duplicate <- D.member[Mover](Mover.eq, item, ys)
                        if duplicate then
                            return more
                        else
                            return D.Cons(item, more)
                    _ =>
                        return D.Cons(item, more)
```

## Merge

Merge checks a selector ${=}f$ against a category $f$. With the `standard()`
rules, the three cases of Stabler & Keenan's definition are the following,
where $\mu$ and $\nu$ are stores and $\delta \neq \epsilon$:

$$
\frac{\langle s :: {=}f\,\gamma \rangle \qquad \langle t \cdot f,\ \nu \rangle}
     {\langle s\,t : \gamma,\ \nu \rangle}\ \text{merge}_1
\qquad
\frac{\langle s : {=}f\,\gamma,\ \mu \rangle \qquad \langle t \cdot f,\ \nu \rangle}
     {\langle t\,s : \gamma,\ \mu \oplus \nu \rangle}\ \text{merge}_2
$$

$$
\frac{\langle s \cdot {=}f\,\gamma,\ \mu \rangle \qquad \langle t \cdot f\,\delta,\ \nu \rangle}
     {\langle s : \gamma,\ (t : \delta),\ \mu \oplus \nu \rangle}\ \text{merge}_3
$$

A lexical selector takes a complement on its right, a derived selector takes a
specifier on its left, and an argument that still has licensees to check is
stored instead of being pronounced. In `merge`, the function `direction`
generalizes the choice of side in the first two rules to the table given
above, and `link` implements the choice between pronouncing and storing: an
argument with no licensees is attached to the yield of the head, and any other
argument is added to the front of the store.

Two further options are attached to these rules. First, when `covert` is
enabled, an argument with licensees can be merged with the pronunciation
choice `Fixed`. It is then pronounced in its Merge position, on the side that
`direction` gives (the right, in the display), and its chain enters the store
with an empty string:

$$
\frac{\langle s \cdot {=}f\,\gamma,\ \mu \rangle \qquad \langle t \cdot f\,\delta,\ \nu \rangle}
     {\langle s\,t : \gamma,\ (\epsilon : \delta)^{\mathrm{fixed}},\ \mu \oplus \nu \rangle}
$$

Second, when `heads` is enabled, a lexical selector marked `Prefix` or
`Suffix` incorporates the head of its argument. If the selector's yield is
$(\epsilon, h, \epsilon)$ and the argument's is $(l', h', r')$, `split`
returns the head $(\epsilon, h'h, \epsilon)$ for `Prefix` and
$(\epsilon, h\,h', \epsilon)$ for `Suffix`, and the remainder $l'r'$ of the
argument is what is attached or stored. Both head movement and the distinction
between overt and covert checking are part of the original definition
([Stabler, 1997, §§1–2 and appendix](https://doi.org/10.1007/BFb0052152)), and
the [word-order tests](examples/conformance.qvr.md#overt-and-covert-checking)
vary incorporation independently of licensor strength.

```qvr
define direction(order : Order, simple : Bool, side : Side) : D.Option[Side] !{} =
    case (order, side)
        (HeadInitial, ByStatus) =>
            return D.Some(OnRight)
        (HeadInitial, _) =>
            return D.None
        (Directional, ByStatus) =>
            return D.None
        (Directional, OnRight) if not simple =>
            return D.None
        (_, ByStatus) =>
            if simple then
                return D.Some(OnRight)
            else
                return D.Some(OnLeft)
        (Structural, _) =>
            return D.None
        _ =>
            return D.Some(side)

# Incorporation affects only the selected head. Keep the boundaries of the
# selecting head intact, since the dependents left behind may themselves move.
define split(action : Incorporation, parts : Yield, selected : Yield) : Yield * String !{} =
    let Parts(_, head, _) = parts
    let Parts(left, other, right) = selected
    case action
        Separate =>
            let text <- surface(selected)
            return (parts, text)
        Prefix =>
            return (Parts("", other + head, ""), left + right)
        Suffix =>
            return (Parts("", head + other, ""), left + right)

#! Store an argument with outstanding licensees and pronounce a saturated
#! argument in place.
export define link(rules : Rules, side : Side, spell : Pronunciation, parts : Yield, stack : Stack, text : String, tail : Tail, movers : D.List[Mover]) : D.Option[Expression] !{} =
    case (tail, spell)
        (End, Pending) =>
            let joined <- attach(side, parts, text)
            derived(rules, joined, stack, movers)
        (End, Fixed) =>
            return D.None
        (Hypothesis(_, _, _), Pending) if text == "" =>
            derived(rules, parts, stack, D.Cons(Waiting(Pending, "", tail), movers))
        (Hypothesis(_, _, _), _) =>
            return D.None
        (_, Fixed) if rules.covert =>
            let joined <- attach(side, parts, text)
            derived(rules, joined, stack, D.Cons(Waiting(Fixed, "", tail), movers))
        (_, Pending) =>
            derived(rules, parts, stack, D.Cons(Waiting(Pending, text, tail), movers))
        _ =>
            return D.None

#! The selector is always the first argument of Merge, even when its selectee
#! precedes it in the resulting string.
export define merge(rules : Rules, spell : Pronunciation, selector : D.Option[Expression], selected : D.Option[Expression]) : D.Option[Expression] !{} =
    case (selector, selected)
        (D.Some(Expr(simple, parts, s, xs)), D.Some(Expr(_, other, t, ys))) =>
            let positive <- unmark(s)
            let negative <- unmark(t)
            let compatible <- P.allows(positive[0], negative[0])
            case (positive[1], negative[1])
                (Sel(side, action, wanted, stack), Cat(actual, tail)) if wanted == actual && compatible =>
                    let slot <- direction(rules.order, simple, side)
                    let plain <- Incorporation.eq(action, Separate)
                    if not plain && not (simple && rules.heads) then
                        return D.None
                    else
                        let merged <- inherit_movers(select_policy(simple, rules.specifiers), xs, ys)
                        case (slot, merged)
                            (D.Some(at_side), D.Some(movers)) =>
                                let fields <- split(action, parts, other)
                                let residual <- carry(positive[0], negative[0], stack)
                                link(rules, at_side, spell, fields[0], residual, fields[1], tail, movers)
                            _ =>
                                return D.None
                _ =>
                    return D.None
        _ =>
            return D.None
where
    define select_policy(simple : Bool, policy : Extraction) : Extraction !{} =
        if simple then
            return Transparent
        else
            return policy
```

## Move

Move checks a licensor ${+}f$ on the head against a licensee ${-}f$ on a chain
of the store. Under the SMC there is exactly one such chain, and the two cases
of Stabler & Keenan's definition differ in whether it has a further licensee:

$$
\frac{\langle s : {+}f\,\gamma,\ \mu,\ (t : {-}f),\ \mu' \rangle}
     {\langle t\,s : \gamma,\ \mu,\ \mu' \rangle}\ \text{move}_1
\qquad
\frac{\langle s : {+}f\,\gamma,\ \mu,\ (t : {-}f\,\delta),\ \mu' \rangle}
     {\langle s : \gamma,\ (t : \delta),\ \mu,\ \mu' \rangle}\ \text{move}_2
\quad (\delta \neq \epsilon)
$$

A chain that checks its last licensee lands to the left of the head. A chain
with a further licensee returns to the store, and since `link` adds it to the
front, it becomes the most recently stored chain.

The function `move_at` generalizes these rules in three respects. First, under
`Capacity(k)` with $k > 1$ or under `Unrestricted`, several chains may match,
and the index passed to `move_at` picks one, counting matching chains from zero
at the front of the store. Each choice gives rise to a separate derivation.
Second, the pronunciation argument allows a chain that lands at an
intermediate overt position to be pronounced there: with `Fixed`, $\text{move}_2$
attaches $t$ to the left of the head and returns $(\epsilon : \delta)$ to the
store as a fixed chain. Third, a `Covert` licensor attracts only a fixed chain,
and so checks a feature without changing the string:

$$
\frac{\langle s : {+}f_{\mathrm{covert}}\,\gamma,\ \mu,\ (\epsilon : {-}f\,\delta)^{\mathrm{fixed}},\ \mu' \rangle}
     {\langle s : \gamma,\ [(\epsilon : \delta)^{\mathrm{fixed}}],\ \mu,\ \mu' \rangle}
$$

where the bracketed chain is present just in case $\delta \neq \epsilon$. An
`Overt` licensor conversely requires a pending chain, so a phrase pronounced
too early cannot satisfy it.

When `rightward` is enabled, a category $f$ on a derived head also acts as a
target for a chain whose exposed licensee is `Extrapose(f)`. The chain lands
to the right of the head and the category is not consumed, so the phrase
remains available for selection.

```qvr
# Count matches from zero, skipping intervening movers with other exposed
# licensees.
export define extract(target : Tail, which : Int, full : Bool, movers : D.List[Mover]) : D.Option[Mover * D.List[Mover]] !{} =
    case movers
        D.Nil =>
            return D.None
        D.Cons(mover, rest) =>
            let Waiting(_, _, features) = mover
            let exposed <- matches(target, features)
            let entire <- compatible_history(target, features)
            let same = exposed && (not full || entire)
            if same && which == 0 then
                return D.Some((mover, rest))
            else
                let found <- extract(target, which - select(same, 1, 0), full, rest)
                case found
                    D.None =>
                        return D.None
                    D.Some(pair) =>
                        return D.Some((pair[0], D.Cons(mover, pair[1])))

# Ordinary Move checks a licensor, while R_MOVE targets a selectee that remains
# available for subsequent selection.
define trigger(rules : Rules, stack : Stack) : D.Option[Tail * Strength * Side * Stack * P.Marks] !{} =
    let feature <- unmark(stack)
    case feature[1]
        Lic(strength, name, rest) =>
            return D.Some((Lce(name, End), strength, OnLeft, rest, feature[0]))
        Valued(name, _, rest) =>
            return D.Some((Lce(name, End), Overt, OnLeft, rest, feature[0]))
        Temporary(name, _, rest) =>
            return D.Some((Lce(name, End), Overt, OnLeft, rest, feature[0]))
        Cat(name, _) if rules.rightward =>
            return D.Some((Extrapose(name), Overt, OnRight, stack, P.Bare))
        _ =>
            return D.None

define consume(tail : Tail) : Tail !{} =
    case tail
        Lce(_, rest) =>
            return rest
        _ =>
            return End

```

## Case valuation

Two movers that expose the same wh licensee may have checked case in different
positions, and across-the-board movement should not identify a nominative gap
with an accusative one. Following
[Torr & Stabler (2016, Figure 10)](https://aclanthology.org/W16-3301/), the
licensor `Valued("case", "nom", rest)` checks a `case` licensee as an ordinary
licensor does and in addition leaves the pair $(\mathit{case}, \mathit{nom})$
on the chain, to the left of its remaining licensees. That record restricts
the matching that `Shared` extraction and
[coordination](coordination.qvr.md) perform, though it is invisible to the SMC.
Since an ordinary `Lic` erases the feature it checks, `Valued` is needed at
each position whose history matters.

In the alternative that the same authors consider in their footnote 33, the
value persists only until the next Move of the phrase.
`Temporary("case", "nom", rest)` records the value in the same way, and the
next step of movement replaces it with `D.None` while retaining the fact that
case has been checked. A chain with a checked but unvalued feature is
compatible with either value of that feature. Being selected by a higher head is not a step of movement, and so it leaves
the value available for comparison, as the
[temporary valuation tests](examples/agreement.qvr.md#temporary-case-valuation)
show.

The licensor written ${+}\mathit{wh}?$, here `Cycle("wh", rest)`, is
*nondeleting* in that it attracts a pending mover to an intermediate position
and leaves the mover's wh licensee unchecked. If the store has no match, the
licensor is itself removed; if several
chains match, the usual locality condition applies. The deleting variant of
this optional licensor falls outside the implementation.

```qvr
define retain(previous : Tail, stack : Stack, remaining : Tail) : Tail !{} =
    case (previous, stack, remaining)
        (_, _, End) =>
            return End
        (Hypothesis(_, _, _), _, _) =>
            return remaining
        (Dotted(f, value, more), _, _) =>
            let updated <- retain(more, stack, remaining)
            return Dotted(f, value, updated)
        (Checked(f, _, more), _, _) =>
            let updated <- retain(more, stack, remaining)
            return Checked(f, D.None, updated)
        (_, Cycle(_, _), _) =>
            return previous
        (_, Annotated(_, more), _) =>
            retain(previous, more, remaining)
        (_, Temporary(f, value, _), _) =>
            return Checked(f, D.Some(value), remaining)
        (_, Valued(f, value, _), _) =>
            return Dotted(f, value, remaining)
        _ =>
            return remaining

#! A choice among matching chains arises only under Unrestricted or Capacity(k)
#! with k > 1. Fixed pronounces the mover at an intermediate landing site.
export define move_at(rules : Rules, tree : D.Option[Expression], which : Int, spell : Pronunciation) : D.Option[Expression] !{} =
    case tree
        D.Some(Expr(false, parts, Cycle(name, rest), movers)) =>
            let target = Lce(name, End)
            let count <- occurrences(target, movers)
            let allowed <- permitted(rules.locality, count)
            let found <- extract(target, which, false, movers)
            case (found, spell)
                (D.None, Pending) =>
                    if count == 0 && which == 0 then
                        derived(rules, parts, rest, movers)
                    else
                        return D.None
                (D.Some((Waiting(Pending, text, features), others)), Pending) if allowed =>
                    let lifted <- retain(features, Cycle(name, rest), features)
                    let mover = Waiting(Pending, text, lifted)
                    derived(rules, parts, rest, D.Cons(mover, others))
                _ =>
                    return D.None
        D.Some(Expr(false, parts, stack, movers)) if which >= 0 =>
            let active <- trigger(rules, stack)
            case active
                D.None =>
                    return D.None
                D.Some(info) =>
                    let count <- occurrences(info[0], movers)
                    let allowed <- permitted(rules.locality, count)
                    let found <- extract(info[0], which, false, movers)
                    case found
                        D.Some((Waiting(pronounced, text, features), others)) if allowed =>
                            let negative <- expose(features)
                            let ok <- P.allows(info[4], negative[0])
                            let residual <- carry(info[4], negative[0], info[3])
                            let unchecked <- consume(negative[1])
                            let tail <- retain(features, stack, unchecked)
                            case (features, info[1], pronounced, spell, ok)
                                (Hypothesis(category, original, _), Overt, Pending, Pending, true) =>
                                    case tail
                                        End =>
                                            return D.None
                                        _ =>
                                            let gap = Waiting(Pending, "", Hypothesis(category, original, tail))
                                            derived(rules, parts, residual, D.Cons(gap, others))
                                (Hypothesis(_, _, _), _, _, _, _) =>
                                    return D.None
                                (_, Overt, Pending, _, true) =>
                                    link(rules, info[2], spell, parts, residual, text, tail, others)
                                (_, Covert, Fixed, Pending, true) if rules.covert =>
                                    case tail
                                        End =>
                                            derived(rules, parts, residual, others)
                                        _ =>
                                            derived(rules, parts, residual, D.Cons(Waiting(Fixed, "", tail), others))
                                _ =>
                                    return D.None
                        _ =>
                            return D.None
        _ =>
            return D.None
where
    define permitted(limit : Locality, count : Int) : Bool !{} =
        case limit
            UniqueAtMove =>
                return count == 1
            Capacity(n) =>
                return count > 0 && count <= n
            Unrestricted =>
                return count > 0

export define move(rules : Rules, tree : D.Option[Expression]) : D.Option[Expression] !{} =
    move_at(rules, tree, 0, Pending)
```

```qvr example
expect surface(parts=Parts("s", "v", "o")) == "svo"
expect matches(a=Lce("k", End), b=Lce("k", Lce("wh", End)))
expect not matches(a=Lce("k", End), b=Extrapose("k"))
```

The modules built on these operations each add one construction:
[adjunction](adjunction.qvr.md) and [coordination](coordination.qvr.md) add
operations that are not driven by a selector, [hypotheses](hypotheses.qvr.md)
add assumptions that a filler later discharges, and
[Third Merge](third.qvr.md) adds a second root. For the same rules stated over
input positions instead of strings, see [the chart](chart.qvr.md), and for
minimal pairs that isolate each condition discussed here, see the
[conformance tests](examples/conformance.qvr.md).

## References

- Fowlie, M., & Koller, A. (2017). Parsing minimalist languages with interpreted regular tree grammars. *Proceedings of the 13th International Workshop on Tree Adjoining Grammars and Related Formalisms*, 11–20. [aclanthology.org/W17-6202](https://aclanthology.org/W17-6202/)
- Schneider, J. (2023). A third structure building operation for Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2023*, 6–14. [doi:10.7275/vdc6-2286](https://doi.org/10.7275/vdc6-2286)
- Stabler, E. (1997). Derivational minimalism. *Logical Aspects of Computational Linguistics*, 68–95. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Stabler, E. P., & Keenan, E. L. (2003). Structural similarity within and among languages. *Theoretical Computer Science*, 293(2), 345–363. [doi:10.1016/S0304-3975(01)00351-6](https://doi.org/10.1016/S0304-3975(01)00351-6)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

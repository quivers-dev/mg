# Chains, selection and movement

A chain pairs a yield with the sequence of features that remain to be checked.
In `Expr`, one chain is distinguished as the head, and the others are available
for movement. Pass the selector first to `merge` and the expression to be
updated to `move`. Either operation returns `D.None` when its licensing
conditions fail. To fix the lexicon and the rules for an entire proof, use the
[derivation interpreter](derivations.qvr.md).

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

## Pronouncing a constituent

A head can incorporate into a higher head, leaving its dependents in place. To
determine what stays behind, we keep the material to either side of the head
separate from the head itself.

A second distinction concerns the pronunciation of a mover. A `Pending` mover
can still be pronounced at a higher site, while a `Fixed` mover has already been
pronounced, even if its pronunciation was the empty string.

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
can attract. Under `standard()`, the structural status of the selector
determines argument order, and attraction requires a unique match. [Schneider
(2023), figure 1](https://aclanthology.org/2023.scil-1.1/)

The grammar `head_initial()` places arguments to the right of the selector,
following [Fowlie and Koller (2017), §2.1](https://aclanthology.org/W17-6202/).
The `directional()` grammar combines explicit direction of selection with
specifier islands. [Torr and Stabler (2016), figures
2–3](https://aclanthology.org/W16-3301/)

A `Rules` record lets us vary these choices independently. Under `Flexible`, a
selector can specify a direction or leave it to `ByStatus`. The bound in
`Capacity(k)` applies separately to each exposed feature, so the total number of
movers can exceed `k`. For a particular proof, `Unrestricted` removes the bound
without imposing a preference among matching movers.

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
which mover slot a phrase occupies. [Selectional requirements](selection.qvr.md)
take the form `Annotated` on a selector, licensor, or category and `Specified`
on a licensee. When the checking head bears a variable, the traversal visits
each remaining position coindexed with that variable.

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

A derivation converges once the head projects the designated start category and
all other requirements have been met. An outstanding mover, an unsatisfied
selectional requirement, or a remaining licensee on the start head blocks
convergence. For a grammar with several start categories, test convergence at
each category in turn. [Proof-checking
tests](examples/conformance.qvr.md#proof-checking)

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

Two movers with matching exposed licensees compete regardless of how the rest of
their stacks differ. An intermediate Move can expose a licensee already borne by
another chain, so `derived` checks the bound after movement as well as after
Merge. [A collision created by
movement](examples/conformance.qvr.md#a-collision-created-by-movement)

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

Under `Transparent`, we combine the two stores, identifying only identical
[slash features](hypotheses.qvr.md). Ordinary movers remain distinct even when
they have the same pronunciation. Under `Island`, the dependent can move
provided that its own store is empty.

Under `Shared`, each chain dropped from the dependent must match a distinct
chain in the governor. The comparison includes both the unchecked suffix and any
valuations retained by `Valued` or `Temporary` licensors. A checked but unvalued
feature can match either value of the same feature. [A subset outside
coordination](examples/conformance.qvr.md#a-subset-outside-coordination)

Suppose, for instance, that one store contains an unvalued and an accusative
chain, and the other an accusative and a nominative chain. Pairing the unvalued
chain with the accusative one would leave the nominative chain unmatched. Thus
`shared` considers an alternative pairing in which the two accusative chains
match each other.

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

When a lexical selector incorporates the head of its argument, `Prefix` places
the selected head before the selector and `Suffix` places it after the selector.
Under `Separate`, the selected head remains in place. The [word-order
tests](examples/conformance.qvr.md#overt-and-covert-checking) vary this choice
independently of licensor strength. [Stabler (1997), §§1–2 and
appendix](https://doi.org/10.1007/BFb0052152)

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

The indices used by `move_at` range over the chains matching the exposed
feature, starting at zero. Since `link` places a newly stored mover before the
inherited movers, index zero picks the newest match immediately after that step.
Under `UniqueAtMove`, a second match blocks both choices, while under
`Capacity(2)`, each choice gives rise to a separate derivation.

With `Pending`, the mover is pronounced at its final overt landing site,
remaining available for further movement as long as it has unchecked licensees.
Choosing `Fixed` at an intermediate overt site allows pronunciation there and
covert checking thereafter. Rightward movement targets a category that remains
available for selection.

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

Two movers exposing the same wh licensee may have checked case in different
positions. Following [Torr and Stabler (2016), figure
10](https://aclanthology.org/W16-3301/), `Valued("case", "nom", rest)` retains
the pair `("case", "nom")` to the left of the dot on the mover. This pair
restricts subsequent across-the-board matching, though it is invisible to the
Shortest Move Constraint. Since an ordinary `Lic` erases the feature it checks,
use `Valued` at each position whose history matters.

In the alternative proposed in footnote 33, the case value persists until the
next Move of the phrase. That step replaces the value recorded by
`Temporary("case", "nom", rest)` with `D.None` while retaining the fact that
case has been checked. Selection alone leaves the value available for
comparison. [Temporary case valuation
tests](examples/agreement.qvr.md#temporary-case-valuation)

The nondeleting licensor `+wh?`, written `Cycle("wh", rest)`, attracts an overt
mover whose pronunciation is still pending, leaving its wh licensee available
for further movement. If the store lacks a match, the licensor deletes itself.
If several chains match, the usual locality condition applies. The deleting
variant of the optional licensor falls outside this implementation.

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

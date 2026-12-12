# Adjunction with and without ordering restrictions

Under one reading of *transparent*, selection can still target the host category
after adjunction. Under another, a licensor outside the adjunct can attract a
mover inside it. The operation `adjoin` preserves the host category and sets the
extraction condition separately through `policy`. [Torr and Stabler (2016),
§§2.3.1 and 4.1](https://aclanthology.org/W16-3301/)

```qvr
import mg.chains as M
import std.data as D
open M

#! The modifier checks its adjunction feature, leaving the category and
#! licensees of the host intact. Even a modifier that is an island can move.
export define adjoin(rules : Rules, policy : Extraction, spell : Pronunciation, modifier : D.Option[Expression], host : D.Option[Expression]) : D.Option[Expression] !{} =
    case (modifier, host)
        (D.Some(Expr(_, phrase, Adj(side, wanted, tail), xs)), D.Some(Expr(_, parts, Cat(actual, licensees), ys))) if wanted == actual =>
            let unspecified <- Side.eq(side, ByStatus)
            let merged <- inherit_movers(policy, ys, xs)
            case merged
                D.Some(movers) if not unspecified =>
                    let text <- surface(phrase)
                    link(rules, side, spell, parts, Cat(actual, licensees), text, tail, movers)
                _ =>
                    return D.None
        _ =>
            return D.None
```

## The order of modifiers

In the analysis of [Fowlie (2013), definitions
5.1–5.4](https://aclanthology.org/W13-3002/), a phrase has both a category
visible to selection and a second category recording the most recent comparable
level of adjunction. The two coincide when `begin` applies to an unmodified
host. Use `project` to recover the category relevant to ordinary Merge or to the
attachment of the resulting phrase as a modifier.

```qvr
#! The initial level is the category of the host. Subsequent comparable
#! modifiers determine which modifier may attach next, though Merge continues to
#! see the host category.
export family Ordered : Type
    constructor At : Expression * String -> Ordered

export define begin(tree : D.Option[Expression]) : D.Option[Ordered] !{} =
    case tree
        D.Some(Expr(simple, parts, Cat(name, tail), movers)) =>
            return D.Some(At(Expr(simple, parts, Cat(name, tail), movers), name))
        _ =>
            return D.None

export define project(item : D.Option[Ordered]) : D.Option[Expression] !{} =
    case item
        D.Some(At(tree, _)) =>
            return D.Some(tree)
        _ =>
            return D.None
```

## Requirements following the category

Consider a focus head that can attract a phrase only *after* attaching as a
modifier. An initial licensor on the modifier would have to be checked before
attachment. In `Deferred(Lic(Overt, "f", Cat("focus", End)))`, `Deferred` allows
the licensor to be checked on the resulting projection, while the final category
identifies the modifier.

```qvr
# Represent [W,X] alpha gamma as Deferred(alpha Cat(W,gamma)), where alpha
# contains only selectors and licensors. On attachment the host category
# replaces W.
define project_stack(stack : Stack, host : String) : D.Option[String * Tail * Stack] !{} =
    case stack
        Cat(w, gamma) =>
            return D.Some((w, gamma, Cat(host, End)))
        Sel(side, action, wanted, rest) =>
            let projected <- project_stack(rest, host)
            case projected
                D.Some(fields) =>
                    return D.Some((fields[0], fields[1], Sel(side, action, wanted, fields[2])))
                _ =>
                    return D.None
        Lic(strength, name, rest) =>
            let projected <- project_stack(rest, host)
            case projected
                D.Some(fields) =>
                    return D.Some((fields[0], fields[1], Lic(strength, name, fields[2])))
                _ =>
                    return D.None
        _ =>
            return D.None

define requirements(stack : Stack, host : String) : D.Option[String * Tail * Stack] !{} =
    case stack
        Cat(_, _) =>
            project_stack(stack, host)
        Deferred(rest) =>
            project_stack(rest, host)
        _ =>
            return D.None
```

## The partial order

The grammar gives a reflexive partial order on modifier categories and specifies
which of them can attach to which hosts. An eligible modifier replaces the
current level if it is at least as high, leaves it in place if the two levels
are incomparable, and fails to attach if it is strictly lower. When the host or
the modifier bears a licensee, it enters the mover store for subsequent
attraction.

```qvr
#! eligible(W,Y) allows W to modify Y, and above(W,Z) tests W >= Z. With
#! ByStatus, an eligible comparable modifier attaches on the left. An
#! incomparable modifier attaches on the right, preserving Z.
export define ordered(rules : Rules, policy : Extraction, side : Side, eligible : String * String -> Bool !{}, above : String * String -> Bool !{}, modifier : D.Option[Expression], host : D.Option[Ordered]) : D.Option[Ordered] !{} =
    case (modifier, host)
        (D.Some(Expr(_, phrase, stack, xs)), D.Some(At(Expr(_, parts, Cat(y, beta), ys), z))) =>
            let adj <- requirements(stack, y)
            let both <- inherit_movers(policy, ys, xs)
            case (adj, both)
                (D.Some((w, gamma, projected)), D.Some(movers)) =>
                    let admitted <- eligible(w, y)
                    let higher <- above(w, z)
                    let lower <- above(z, w)
                    if admitted && (higher || not lower) then
                        let slot <- placement(side, higher)
                        let text <- surface(phrase)
                        let base <- reserve(parts, beta, movers)
                        let combined <- link(rules, slot, Pending, base[0], projected, text, gamma, base[1])
                        if higher then
                            remember(combined, w)
                        else
                            remember(combined, z)
                    else
                        return D.None
                _ =>
                    return D.None
        _ =>
            return D.None
where
    define placement(request : Side, ordered_level : Bool) : Side !{} =
        case request
            ByStatus =>
                if ordered_level then
                    return OnLeft
                else
                    return OnRight
            _ =>
                return request
    define reserve(parts : Yield, tail : Tail, movers : D.List[Mover]) : Yield * D.List[Mover] !{} =
        case tail
            End =>
                return (parts, movers)
            _ =>
                let text <- surface(parts)
                return (Parts("", "", ""), D.Cons(Waiting(Pending, text, tail), movers))
```

## Preserving the last level

Suppose a modifier has attached but still needs to select a specifier or attract
a mover. Reinitializing the projection after either operation would lose the
restriction that the modifier imposes on subsequent adjunction. The operations
`select_specifier` and `attract` retain that restriction, as the five cases of
definition 5.3 illustrate. [Modifier
ordering](examples/conformance.qvr.md#a-partial-order-on-modifiers) [A licensor
on an adjunct](examples/conformance.qvr.md#requirements-on-an-adjunct)

```qvr
define remember(tree : D.Option[Expression], level : String) : D.Option[Ordered] !{} =
    case tree
        D.Some(item) =>
            return D.Some(At(item, level))
        _ =>
            return D.None

#! Keep the last comparable level through any intervening Merge or Move required
#! by a modifier’s postcategory features.
export define select_specifier(rules : Rules, host : D.Option[Ordered], specifier : D.Option[Expression]) : D.Option[Ordered] !{} =
    case host
        D.Some(At(head, level)) =>
            let result <- merge(rules, Pending, D.Some(head), specifier)
            remember(result, level)
        _ =>
            return D.None

export define attract(rules : Rules, host : D.Option[Ordered]) : D.Option[Ordered] !{} =
    case host
        D.Some(At(head, level)) =>
            let result <- move(rules, D.Some(head))
            remember(result, level)
        _ =>
            return D.None
```

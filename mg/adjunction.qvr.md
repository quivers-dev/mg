# Adjunction with and without ordering restrictions

An adjunct differs from an argument in two respects. It is optional, so
nothing on its host selects it, and it leaves the category of its host
unchanged, so a noun modified by an adjective is still selected as a noun.
Merge provides neither property: every application of Merge checks a selector
on the head and changes what the head will do next.

This module adds adjunction to the [chain operations](chains.qvr.md) in two
forms. The operation `adjoin` is asymmetric adjunction in the sense of
[Torr & Stabler (2016, §§2.3.1 and 4.1)](https://aclanthology.org/W16-3301/):
the modifier checks its own adjunction feature and the host is unaffected. The
operation `ordered` implements the proposal of
[Fowlie (2013)](https://aclanthology.org/W13-3002/), wherein a partial order
on modifier categories determines which modifiers can attach to a host that
has already been modified, as with the relative order of size and color
adjectives in *small green ball*.

## Asymmetric adjunction

We write ${\approx}f$ for an adjunction feature, `Adj(side, f, tail)`, borne
by a modifier of hosts of category $f$. For a modifier with no licensees, the
rule is

$$
\frac{\langle t \cdot {\approx}f,\ \nu \rangle \qquad \langle s \cdot f\,\delta,\ \mu \rangle}
     {\langle t\,s : f\,\delta,\ \mu \oplus \nu \rangle}
$$

with $t$ on the side that the feature names, here the left. The host keeps its
category and its licensees. A modifier that has licensees of its own is stored
as a mover instead of being pronounced, exactly as a moving argument is by
[`link`](chains.qvr.md#merge).

The word *transparent* is used of adjuncts in two senses, and the operation
separates them. In one sense, selection can still target the host category
after adjunction, which holds of every application of `adjoin`. In the other,
a licensor outside the adjunct can attract a mover inside it, which depends on
how the stores are combined. The `policy` argument sets the second property
independently, using the
[extraction policies](chains.qvr.md#extraction-across-a-boundary) of Merge:
under `Island`, an adjunct with a nonempty store cannot attach, though it can
itself move.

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

In Fowlie's analysis (2013, Definitions 5.1–5.4), a phrase has two categories:
the category that selection sees, and a second category recording the most
recent *comparable* modifier that has attached to it. We write
$\langle \ldots \rangle_{z}$ for an expression whose second category, its
*level*, is $z$, and represent it as `At(expression, z)`. The two categories
coincide for an unmodified host, which is what `begin` constructs, and
`project` forgets the level to recover the expression that ordinary Merge
uses.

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

Consider a focus head that attaches as a modifier and then attracts a phrase
to its specifier. An ordinary licensor at the front of its feature sequence
would have to be checked before the head attached, which is the wrong order.
In `Deferred(Lic(Overt, "f", Cat("focus", End)))`, the wrapper `Deferred`
marks the selectors and licensors that precede the category as requirements
to be checked on the projection that results from adjunction, while the final
category still identifies the modifier for the purposes of ordering.

On attachment, the modifier's category is replaced by the host's, so that the
resulting phrase has the deferred requirements followed by the host category.
The [focus tests](examples/conformance.qvr.md#requirements-on-an-adjunct)
contrast a deferred licensor with an ordinary one.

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

The grammar supplies two relations: $\mathrm{eligible}(w, y)$, which holds
when a modifier of category $w$ can modify a host of category $y$, and a
reflexive [partial order](https://en.wikipedia.org/wiki/Partially_ordered_set)
$\geq$ on modifier categories, passed as the function `above`. For a modifier
of category $w$ and a host of category $y$ at level $z$, adjunction is
defined just in case

$$
\mathrm{eligible}(w, y) \quad \text{and} \quad \neg\,(z > w),
$$

that is, the modifier is at least as high as the current level or is
incomparable with it. The level of the result is

$$
z' =
\begin{cases}
w & \text{if } w \geq z,\\
z & \text{if } w \text{ and } z \text{ are incomparable.}
\end{cases}
$$

Thus with $\mathit{size} > \mathit{color}$, a size adjective can attach
outside a color adjective, but once a size adjective has attached, a color
adjective is strictly lower than the level and cannot. A category that is
incomparable with both, such as that of a prepositional phrase, can attach at
any point and leaves the level as it was.

When the caller leaves the side to the grammar with `ByStatus`, a comparable
modifier attaches on the left and an incomparable one on the right. If the
host or the modifier bears a licensee, it enters the store for later
attraction instead of being pronounced in place.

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

Suppose a modifier has attached and still needs to select a specifier or
attract a mover. Applying ordinary Merge or Move to the projected expression
and then calling `begin` again would reset the level to the host category and
lose the restriction that the modifier imposes on later adjunction. The
operations `select_specifier` and `attract` apply Merge and Move while keeping
the level, as the cases of Fowlie's Definition 5.3 require.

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

The [modifier-ordering tests](examples/conformance.qvr.md#a-partial-order-on-modifiers)
check the order of two adjectives and a prepositional phrase, and
[a later test](examples/conformance.qvr.md#iterating-an-asymmetric-operation)
distinguishes extraction out of an adjunct from movement of the adjunct
itself. For
adjunction over input positions, with adjuncts as islands, see
[adjuncts in the chart](chart.qvr.md#adjuncts-and-conjuncts).

## References

- Fowlie, M. (2013). Order and optionality: Minimalist Grammars with adjunction. *Proceedings of the 13th Meeting on the Mathematics of Language (MoL 13)*, 12–20. [aclanthology.org/W13-3002](https://aclanthology.org/W13-3002/)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

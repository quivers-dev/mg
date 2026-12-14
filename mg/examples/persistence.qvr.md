# Persistent features

A [persistent feature](../dependencies.qvr.md) changes how many times a
licensor or a licensee can be checked, and its effects depend on the order of
the selectors on a head and of the daughters in the dependency tree. This
example varies those factors one at a time on small trees. Since each lexical
item bears its own licensees, the same tree can be tested with ordinary and
persistent features on the mover, on the attracting head, or on both. The
configurations follow those of
[Graf & Kostyszyn (2021, Figure 4)](https://doi.org/10.7275/2dfv-v219).

## A persistent licensee

In the simplest tree, *left* selects *who* and bears one or more licensors.
With the persistent licensee `Repeat("f", End)`, *who* can be checked by one
licensor for $f$ or by two in succession. An ordinary licensee cannot be
checked by two. Persistence does not make a licensee optional: the mover must
find at least one licensor of the right name.

```qvr
import mg.chains as M
import mg.dependencies as G
import mg.derivations as T
import std.data as D
open M
open G

define one(tail : Tail, rest : Stack) : Bool !{} =
    let subject = T.Item("who", Cat("d", tail))
    let predicate = T.Item("left", Sel(ByStatus, Separate, "d", rest))
    let lexicon = D.Cons(subject, D.Cons(predicate, D.Nil))
    accepts(lexicon, "c", Node(1, D.Cons(Node(0, D.Nil), D.Nil)))

test "a persistent licensee can check successive licensors of the same type" =
    expect one(tail=Repeat("f", End), rest=Lic(Overt, "f", Cat("c", End)))
    expect one(tail=Repeat("f", End), rest=Lic(Overt, "f", Lic(Overt, "f", Cat("c", End))))
    expect not one(tail=Lce("f", End), rest=Lic(Overt, "f", Lic(Overt, "f", Cat("c", End))))
    expect not one(tail=Repeat("f", End), rest=Cat("c", End))
    expect not one(tail=Repeat("f", End), rest=Lic(Overt, "g", Cat("c", End)))
```

## Closing an extension

A mover with a persistent ${-}f$ followed by ${-}g$ can be attracted by two
licensors for $f$ and then by one for $g$. Once $g$ has been checked, the
mover is no longer active for $f$, and a higher licensor for $f$ finds nothing
to attract. If no licensor checks $g$, the tree is rejected at the root (see
[occurrences and extended occurrences](../dependencies.qvr.md#occurrences-and-extended-occurrences)).

```qvr
test "a subsequent occurrence on another tier closes an earlier extension" =
    expect one(tail=Repeat("f", Lce("g", End)), rest=Lic(Overt, "f", Lic(Overt, "f", Lic(Overt, "g", Cat("c", End)))))
    expect not one(tail=Repeat("f", Lce("g", End)), rest=Lic(Overt, "f", Lic(Overt, "g", Lic(Overt, "f", Cat("c", End)))))
    expect not one(tail=Repeat("f", Lce("g", End)), rest=Lic(Overt, "f", Cat("c", End)))
```

## One check per lexical item

A persistent licensor `All("f", …)` requires at least one match and has no
upper limit on the number of distinct movers that it attracts. But each mover
takes part only once at a given licensor. A mover with two successive
licensees ${-}f\ {-}f$ thus needs two licensors, persistent or otherwise.

```qvr
test "a persistent licensor still requires a match and cannot consume two licensees on one item" =
    expect one(tail=Lce("f", End), rest=All("f", Cat("c", End)))
    expect not one(tail=End, rest=All("f", Cat("c", End)))
    expect not one(tail=Lce("f", Lce("f", End)), rest=All("f", Cat("c", End)))
    expect one(tail=Lce("f", Lce("f", End)), rest=All("f", All("f", Cat("c", End))))
```

## Multiple wh movement

With *who* and *whom* both bearing ${-}\mathit{wh}$, one persistent licensor on
*loves* checks both, and an ordinary licensor, which requires exactly one
match, rejects the tree. The third assertion interchanges the daughters. The
selectors of the verb then meet arguments of the wrong categories, and the
tree fails at selection whatever its licensors are. In the last assertion, the
object's licensee is persistent as well, and it is attracted a second time by
a higher ordinary licensor.

```qvr
define two(first : Tail, second : Tail, stack : Stack, order : Bool) : Bool !{} =
    let obj = T.Item("whom", Cat("o", first))
    let subj = T.Item("who", Cat("s", second))
    let verb = T.Item("loves", Sel(ByStatus, Separate, "o", stack))
    let lexicon = D.Cons(obj, D.Cons(subj, D.Cons(verb, D.Nil)))
    let left = Node(1, D.Nil)
    let right = Node(0, D.Nil)
    if order then
        accepts(lexicon, "c", Node(2, D.Cons(left, D.Cons(right, D.Nil))))
    else
        accepts(lexicon, "c", Node(2, D.Cons(right, D.Cons(left, D.Nil))))

test "a persistent licensor can match different movers at one site" =
    expect two(first=Lce("wh", End), second=Lce("wh", End), stack=Sel(ByStatus, Separate, "s", All("wh", Cat("c", End))), order=true)
    expect not two(first=Lce("wh", End), second=Lce("wh", End), stack=Sel(ByStatus, Separate, "s", Lic(Overt, "wh", Cat("c", End))), order=true)
    expect not two(first=Lce("wh", End), second=Lce("wh", End), stack=Sel(ByStatus, Separate, "s", All("wh", Cat("c", End))), order=false)
    expect two(first=Repeat("wh", End), second=Lce("wh", End), stack=Sel(ByStatus, Separate, "s", All("wh", Lic(Overt, "wh", Cat("c", End)))), order=true)
```

## Dominance among features

A licensor attracts only movers that are already in the store when it is
reached, that is, movers inside arguments selected earlier on the same head or
lower in the tree. A persistent licensor that precedes the selector for the
subject thus cannot check the subject's licensee and can check the object's.

The last assertion tests how an extension ends. The object, with a persistent
licensee, is attracted once below the subject. The subject then adds an
ordinary occurrence at the persistent licensor, which attracts the object for
the last time, and the higher ordinary licensor finds no mover.

```qvr
test "a plus feature cannot see a later argument on its own head" =
    expect not two(first=End, second=Lce("wh", End), stack=All("wh", Sel(ByStatus, Separate, "s", Cat("c", End))), order=true)
    expect two(first=Lce("wh", End), second=End, stack=All("wh", Sel(ByStatus, Separate, "s", Cat("c", End))), order=true)
    expect not two(first=Repeat("wh", End), second=Lce("wh", End), stack=Lic(Overt, "wh", Sel(ByStatus, Separate, "s", All("wh", Lic(Overt, "wh", Cat("c", End))))), order=true)
```

## Choosing an order for jointly attracted phrases

Consider a verb that selects an accusative object *A*, a dative object *D*,
and a nominative subject *N*, in that order, and attracts all three to one
position. The two hypotheses that
[Graf & Kostyszyn (2021, §3.2)](https://doi.org/10.7275/2dfv-v219) raise make
different predictions here. Tree order yields *N D A*, while ranking
nominative before accusative before dative yields *N A D*.

The remaining assertions cover the boundary cases of the definition. Equal ranks for the
two objects fall back on tree order. A list of ranks that does not cover the
lexicon makes the result undefined, and a tree that `accepts` rejects, here
because an ordinary licensor finds three movers, is rejected under either
order. An independent comparison in
[`checks/test_mg_formalisms.py`](../../checks/test_mg_formalisms.py) covers all
27 assignments of three ranks to the three arguments.

```qvr
define three(order : OrderOfMovement, licensing : Stack) : D.Option[String] !{} =
    let wh = Lce("wh", End)
    let acc = T.Item("A", Cat("acc", wh))
    let dat = T.Item("D", Cat("dat", wh))
    let nom = T.Item("N", Cat("nom", wh))
    let verb = T.Item("v", Sel(ByStatus, Separate, "acc", Sel(ByStatus, Separate, "dat", Sel(ByStatus, Separate, "nom", licensing))))
    let lexicon = D.Cons(acc, D.Cons(dat, D.Cons(nom, D.Cons(verb, D.Nil))))
    let args = D.Cons(Node(2, D.Nil), D.Cons(Node(1, D.Nil), D.Cons(Node(0, D.Nil), D.Nil)))
    linearize(order, lexicon, "c", Node(3, args))

export define ranked(acc : Int, dat : Int, nom : Int) : D.Option[String] !{} =
    let ranks = D.Cons(acc, D.Cons(dat, D.Cons(nom, D.Cons(3, D.Nil))))
    three(ByRank(ranks), All("wh", Cat("c", End)))

test "dependency order and case rank differ on the two objects" =
    expect three(order=TreeOrder, licensing=All("wh", Cat("c", End))) == D.Some("NDAv")
    expect ranked(acc=1, dat=2, nom=0) == D.Some("NADv")
    expect ranked(acc=1, dat=1, nom=0) == D.Some("NDAv")
    expect three(order=ByRank(D.Cons(1, D.Nil)), licensing=All("wh", Cat("c", End))) == D.None
    expect three(order=TreeOrder, licensing=Lic(Overt, "wh", Cat("c", End))) == D.None
    expect three(order=ByRank(D.Cons(1, D.Cons(2, D.Cons(0, D.Cons(3, D.Nil))))), licensing=Lic(Overt, "wh", Cat("c", End))) == D.None
```

## Pronouncing a mover once

Both the subject *A* and the object *B* are attracted by the persistent
licensor on *v*, but only *B* has a persistent licensee. When the higher head
*h* attracts *B* again, *B* is pronounced above *h*, and *A* stays at the
lower position: *B h A v*. A second higher licensor changes nothing, since the
subject's arrival at the lower licensor has already ended the extension.

Giving both arguments the pronunciation *w* checks that the lower occurrence
of the object is silenced by its identity and not by its string, since the
result contains *w* twice. The final two controls leave a higher licensor
without a mover and a licensee without a licensor.

```qvr
define highest(subject : String, obj : String, feature : Tail, higher : Stack) : D.Option[String] !{} =
    let o = T.Item(obj, Cat("o", feature))
    let s = T.Item(subject, Cat("s", Lce("wh", End)))
    let v = T.Item("v", Sel(ByStatus, Separate, "o", Sel(ByStatus, Separate, "s", All("wh", Cat("v", End)))))
    let h = T.Item("h", Sel(ByStatus, Separate, "v", higher))
    let lexicon = D.Cons(o, D.Cons(s, D.Cons(v, D.Cons(h, D.Nil))))
    let vp = Node(2, D.Cons(Node(1, D.Nil), D.Cons(Node(0, D.Nil), D.Nil)))
    linearize(TreeOrder, lexicon, "c", Node(3, D.Cons(vp, D.Nil)))

test "an extended occurrence supersedes exactly its own earlier site" =
    expect highest(subject="A", obj="B", feature=Repeat("wh", End), higher=Cat("c", End)) == D.Some("hABv")
    expect highest(subject="A", obj="B", feature=Repeat("wh", End), higher=Lic(Overt, "wh", Cat("c", End))) == D.Some("BhAv")
    expect highest(subject="A", obj="B", feature=Repeat("wh", End), higher=Lic(Overt, "wh", Lic(Overt, "wh", Cat("c", End)))) == D.Some("BhAv")
    expect highest(subject="w", obj="w", feature=Repeat("wh", End), higher=Lic(Overt, "wh", Cat("c", End))) == D.Some("whwv")
    expect highest(subject="A", obj="B", feature=Lce("wh", End), higher=Lic(Overt, "wh", Cat("c", End))) == D.None
    expect highest(subject="A", obj="B", feature=Repeat("wh", Lce("f", End)), higher=Lic(Overt, "wh", Cat("c", End))) == D.None
```

## A mover inside another mover

When *n* and its dependent *x* both move to the same position, tree order
places *n* first, because the address of *n* is a proper prefix of that of
*x*. Ranking *x* lower reverses them. In either case the pronounced remnant is
*n* alone, without the occurrence of *x* that has moved out of it (see
[what moves](../dependencies.qvr.md#dependency-trees-and-what-moves)).

```qvr
define remnant(order : OrderOfMovement) : D.Option[String] !{} =
    let wh = Lce("wh", End)
    let x = T.Item("x", Cat("x", wh))
    let n = T.Item("n", Sel(ByStatus, Separate, "x", Cat("n", wh)))
    let v = T.Item("v", Sel(ByStatus, Separate, "n", All("wh", Cat("c", End))))
    let lexicon = D.Cons(x, D.Cons(n, D.Cons(v, D.Nil)))
    let phrase = Node(1, D.Cons(Node(0, D.Nil), D.Nil))
    linearize(order, lexicon, "c", Node(2, D.Cons(phrase, D.Nil)))

test "a remnant precedes its own submover only under the corresponding order" =
    expect remnant(order=TreeOrder) == D.Some("nxv")
    expect remnant(order=ByRank(D.Cons(0, D.Cons(1, D.Cons(2, D.Nil))))) == D.Some("xnv")
```

For repeated attraction within the chain operations, where an intermediate
landing site is marked on the licensor instead of the licensee, see
[movement through an intermediate position](recognition.qvr.md#movement-through-an-intermediate-position).

## References

- Graf, T., & Kostyszyn, K. (2021). Multiple wh-movement is not special: The subregular complexity of persistent features in Minimalist Grammars. *Proceedings of the Society for Computation in Linguistics 2021*, 275–285. [doi:10.7275/2dfv-v219](https://doi.org/10.7275/2dfv-v219)

# Persistent features

Which phrases a licensor can attract depends on the order of the daughters in
the dependency tree and the order of the selectors on the head. Because a
lexical item bears its own licensees, the tests can vary these orders
independently while representing movement on the same tree. [Graf and
Kostyszyn's (2021) figure 4](https://aclanthology.org/2021.scil-1.25/)
[Persistent features and dependency trees](../dependencies.qvr.md)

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

A mover with persistent `f` followed by `g` can check `f` twice before checking
`g`. Checking `g` ends the extension, so a higher `f` licensor cannot attract
the item again. Leaving `g` unchecked blocks convergence at the root.
[Occurrences and extended
occurrences](../dependencies.qvr.md#occurrences-and-extended-occurrences)

```qvr
test "a subsequent occurrence on another tier closes an earlier extension" =
    expect one(tail=Repeat("f", Lce("g", End)), rest=Lic(Overt, "f", Lic(Overt, "f", Lic(Overt, "g", Cat("c", End)))))
    expect not one(tail=Repeat("f", Lce("g", End)), rest=Lic(Overt, "f", Lic(Overt, "g", Lic(Overt, "f", Cat("c", End)))))
    expect not one(tail=Repeat("f", Lce("g", End)), rest=Lic(Overt, "f", Cat("c", End)))
```

## One check per lexical item

A persistent licensor must match at least one mover and can attract several
distinct movers. At a given site, however, a mover can participate only once,
even if the same negative feature occurs twice in succession on that mover.

```qvr
test "a persistent licensor still requires a match and cannot consume two licensees on one item" =
    expect one(tail=Lce("f", End), rest=All("f", Cat("c", End)))
    expect not one(tail=End, rest=All("f", Cat("c", End)))
    expect not one(tail=Lce("f", Lce("f", End)), rest=All("f", Cat("c", End)))
    expect one(tail=Lce("f", Lce("f", End)), rest=All("f", All("f", Cat("c", End))))
```

## Multiple wh movement

A single persistent licensor can check wh on both the subject and the object,
while its nonpersistent counterpart cannot. Exchanging the daughters changes
which argument corresponds to each selector, leading to a failure of selection
even with the persistent licensor.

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

A licensor can attract only movers in arguments selected before the licensor’s
position in the stack. The last derivation introduces a second mover on a
previously active tier, testing the prediction that this new ordinary occurrence
should block any further extension higher in the tree.

```qvr
test "a plus feature cannot see a later argument on its own head" =
    expect not two(first=End, second=Lce("wh", End), stack=All("wh", Sel(ByStatus, Separate, "s", Cat("c", End))), order=true)
    expect two(first=Lce("wh", End), second=End, stack=All("wh", Sel(ByStatus, Separate, "s", Cat("c", End))), order=true)
    expect not two(first=Repeat("wh", End), second=Lce("wh", End), stack=Lic(Overt, "wh", Sel(ByStatus, Separate, "s", All("wh", Lic(Overt, "wh", Cat("c", End))))), order=true)
```

## Choosing an order for jointly attracted phrases

Consider a verb that selects an accusative object `A`, a dative object `D`, and
a nominative subject `N`, in that order. If all three arguments move to the same
position, the two hypotheses in [Graf and Kostyszyn (2021),
§4](https://aclanthology.org/2021.scil-1.25/) make different predictions. Tree
order yields `N D A`, while ranking nominative before accusative before dative
yields `N A D`.

Assigning the objects equal rank tests the convention adopted here that ties
preserve tree order. The [independent
comparison](../../checks/test_mg_formalisms.py) considers all 27
assignments of three ranks to the three arguments.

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

Though both `A` and `B` check the lower licensor, only `B` bears a persistent
licensee. Thus when a higher licensor attracts `B` again, `B` is pronounced
above `h` and `A` remains at the lower site. Giving both items the same
pronunciation tests whether the grammar can suppress the lower occurrence of `B`
without also suppressing `A`.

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

When `n` and its dependent `x` move to the same site, the address of `n` is a
proper prefix of the address of `x`, so tree order places `n` first. Ranking `x`
lower reverses their order. In either case, the pronounced remnant must exclude
the occurrence of `x` that has moved out of it. [What
moves](../dependencies.qvr.md#what-moves)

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

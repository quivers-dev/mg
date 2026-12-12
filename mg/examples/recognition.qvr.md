# Searching the same grammar

This grammar recognizes the same string using either a chart of intervals or a
search over strings. The search returns a tree that can be replayed with the
original lexicon. A failed search can reflect rejection of the string or an
input outside the domain of the procedure. [Harkema (2000), examples
1–2](https://aclanthology.org/2000.iwpt-1.13/) [Counting
chart](charts.qvr.md#remnant-movement) [Proof search](../recognizer.qvr.md)

```qvr
import mg.chains as M
import mg.derivations as T
import mg.recognizer as R
import std.data as D
open M
open T

define replay(rules : Rules, lexicon : D.List[Entry], start : String, tokens : D.List[String]) : D.Option[String] !{} =
    let answer <- R.recognize(rules, lexicon, start, tokens)
    case answer
        R.Parsed(proof) =>
            realize(rules, lexicon, start, proof)
        R.Rejected =>
            return D.None
        R.Unsupported =>
            return D.Some("unsupported")

export define remnant(tokens : D.List[String]) : D.Option[String] !{} =
    let rules <- standard()
    let one = Item("1", Sel(ByStatus, Separate, "b", Cat("a", Lce("p", End))))
    let two = Item("2", Cat("b", Lce("q", End)))
    let three = Item("3", Sel(ByStatus, Separate, "a", Lic(Overt, "q", Cat("d", End))))
    let four = Item("4", Sel(ByStatus, Separate, "d", Lic(Overt, "p", Cat("c", End))))
    let lexicon = D.Cons(one, D.Cons(two, D.Cons(three, D.Cons(four, D.Nil))))
    replay(rules, lexicon, "c", tokens)

test "recover and replay a proof with two remnant chains" =
    expect remnant(tokens=D.Cons("1", D.Cons("4", D.Cons("2", D.Cons("3", D.Nil))))) == D.Some("1423")
    expect remnant(tokens=D.Cons("1", D.Cons("2", D.Cons("4", D.Cons("3", D.Nil))))) == D.None
```

## Silent cycles

A silent lexical entry of the start category suffices to derive the empty
string. Though a silent identity head can apply arbitrarily many times, it
cannot change that category. Retaining one proof per expression thus allows the
search to terminate even when the goal is unreachable.

```qvr
define nullable(start : String, token : String) : String !{} =
    let rules <- standard()
    let root = Item(token, Cat("c", End))
    let identity = Item("", Sel(ByStatus, Separate, "c", Cat("c", End)))
    let items = D.Cons(identity, D.Cons(root, D.Nil))
    let parsed <- R.recognize(rules, items, start, D.Nil)
    case parsed
        R.Parsed(_) =>
            return "parsed"
        R.Rejected =>
            return "rejected"
        R.Unsupported =>
            return "unsupported"

test "a lexical goal is possible and an unproductive silent cycle saturates" =
    expect nullable(start="c", token="") == "parsed"
    expect nullable(start="d", token="") == "rejected"
    expect nullable(start="c", token="word") == "rejected"
```

## Token boundaries

Concatenating two distinct tokenizations gives the same sequence of characters,
though the grammar accepts only one. To distinguish them, the search must
preserve the boundaries between tokens. [Encoding the input
alphabet](../recognizer.qvr.md#the-input-alphabet)

```qvr
define ambiguous_spelling(first : String, second : String) : Bool !{} =
    let rules <- standard()
    let h = Item("ab", Sel(ByStatus, Separate, "d", Cat("c", End)))
    let d = Item("c", Cat("d", End))
    let items = D.Cons(h, D.Cons(d, D.Nil))
    let tokens = D.Cons(first, D.Cons(second, D.Nil))
    let parsed <- R.recognize(rules, items, "c", tokens)
    case parsed
        R.Parsed(_) =>
            return true
        _ =>
            return false

test "tokens with identical concatenations are not interchangeable" =
    expect ambiguous_spelling(first="ab", second="c")
    expect not ambiguous_spelling(first="a", second="bc")
```

## A bound on repeated licensees

Two simultaneous case movers block convergence under `UniqueAtMove`, while
either mover can be chosen first under `Capacity(2)`. Replaying each returned
proof checks the recognizer's predictions against the original rules. A grammar
with an unbounded number of movers per feature falls outside the domain of the
search. [Finiteness of the
chart](../recognizer.qvr.md#what-guarantees-a-finite-chart)

```qvr
define duplicate(limit : Locality, first : String, second : String) : D.Option[String] !{} =
    let rules = {order = Structural, locality = limit, specifiers = Transparent, heads = false, covert = false, rightward = false}
    let stack = Lic(Overt, "k", Lic(Overt, "k", Cat("c", End)))
    let v = Item("v", Sel(ByStatus, Separate, "o", Sel(ByStatus, Separate, "s", stack)))
    let obj = Item("o", Cat("o", Lce("k", End)))
    let subj = Item("s", Cat("s", Lce("k", End)))
    let lexicon = D.Cons(v, D.Cons(obj, D.Cons(subj, D.Nil)))
    let tokens = D.Cons(first, D.Cons(second, D.Cons("v", D.Nil)))
    replay(rules, lexicon, "c", tokens)

test "search considers both choices of a repeated feature only under a larger bound" [fuel=4000000] =
    expect duplicate(limit=UniqueAtMove, first="s", second="o") == D.None
    expect duplicate(limit=Capacity(2), first="s", second="o") == D.Some("sov")
    expect duplicate(limit=Capacity(2), first="o", second="s") == D.Some("osv")
    expect duplicate(limit=Unrestricted, first="s", second="o") == D.Some("unsupported")
```

## More than two movers

The head selects three distinct arguments before licensing any of them. Thus
after the three applications of Merge, three slots must be occupied
simultaneously, requiring more intervals than the native two-mover chart
provides. Successive movements to the left yield the reverse of the order in
which the licensors check the arguments.

```qvr
define three_movers(first : String, second : String) : D.Option[String] !{} =
    let rules <- standard()
    let checks = Lic(Overt, "p", Lic(Overt, "q", Lic(Overt, "r", Cat("s", End))))
    let head = Item("v", Sel(ByStatus, Separate, "x", Sel(ByStatus, Separate, "y", Sel(ByStatus, Separate, "z", checks))))
    let x = Item("a", Cat("x", Lce("p", End)))
    let y = Item("b", Cat("y", Lce("q", End)))
    let z = Item("c", Cat("z", Lce("r", End)))
    let lexicon = D.Cons(head, D.Cons(x, D.Cons(y, D.Cons(z, D.Nil))))
    let tokens = D.Cons(first, D.Cons(second, D.Cons("a", D.Cons("v", D.Nil))))
    replay(rules, lexicon, "s", tokens)

test "three distinct chains can be live in the same expression" [fuel=6000000] =
    expect three_movers(first="c", second="b") == D.Some("cbav")
    expect three_movers(first="b", second="c") == D.None
```

## A grammar for copying

For each binary word *w*, the grammar in [Stabler (1997), §2.4, Lex
4](https://doi.org/10.1007/BFb0052152) generates *ww*. Each verb selects a
nominal of its own class, 1 or 2, and a recursive verb incorporates the head of
its clausal complement before selecting that nominal. The sequence of verbs thus
precedes a matching sequence of nominals.

The leaves are indexed by their positions in the lexicon. Entry 0 is the empty
clause, 1 and 2 are silent complementizers, 3–6 are verbs, and 7 and 8 are
nominals. The [independent check](../../checks/test_mg_formalisms.py) varies the
verbal and nominal choices independently through length two.

```qvr
export define realize_copy(proof : Tree) : D.Option[String] !{} =
    let rules = {order = Structural, locality = UniqueAtMove, specifiers = Transparent, heads = true, covert = false, rightward = false}
    let c = Cat("c", End)
    let empty = Item("", c)
    let c1 = Item("", Sel(ByStatus, Suffix, "v1", c))
    let c2 = Item("", Sel(ByStatus, Suffix, "v2", c))
    let v1 = Sel(ByStatus, Separate, "d1", Cat("v1", End))
    let v2 = Sel(ByStatus, Separate, "d2", Cat("v2", End))
    let r1 = Item("1", Sel(ByStatus, Suffix, "c", v1))
    let r2 = Item("2", Sel(ByStatus, Suffix, "c", v2))
    let d1 = Item("1", Cat("d1", End))
    let d2 = Item("2", Cat("d2", End))
    let nominals = D.Cons(d1, D.Cons(d2, D.Nil))
    let verbs = D.Cons(Item("1", v1), D.Cons(Item("2", v2), D.Cons(r1, D.Cons(r2, nominals))))
    let lexicon = D.Cons(empty, D.Cons(c1, D.Cons(c2, verbs)))
    realize(rules, lexicon, "c", proof)

test "the nominal must match the verbal class" =
    expect realize_copy(proof=Leaf(0)) == D.Some("")
    expect realize_copy(proof=Join(Pending, Leaf(1), Join(Pending, Leaf(3), Leaf(7)))) == D.Some("11")
    expect realize_copy(proof=Join(Pending, Leaf(1), Join(Pending, Leaf(3), Leaf(8)))) == D.None
```

## Movement through an intermediate position

The nondeleting licensor `+wh?` in [Torr and Stabler (2016), footnote
33](https://aclanthology.org/W16-3301/) can attract a wh phrase without checking
its licensee and can delete itself if a wh phrase is absent. The first pair of
derivations distinguishes this possibility from the requirement imposed by an
ordinary licensor. The second pair establishes that reaching the intermediate
position leaves the wh dependency unresolved, so the derivation still requires a
final licensor.

```qvr
define through_cycle(tail : Tail, requirements : Stack, first : String, last : String) : D.Option[String] !{} =
    let rules <- standard()
    let v = Item("v", Sel(ByStatus, Separate, "d", requirements))
    let d = Item("d", Cat("d", tail))
    let items = D.Cons(v, D.Cons(d, D.Nil))
    let tokens = D.Cons(first, D.Cons(last, D.Nil))
    replay(rules, items, "c", tokens)

test "a cyclic licensor can lack a target, but cannot finish a chain" =
    expect through_cycle(tail=End, requirements=Cycle("wh", Cat("c", End)), first="v", last="d") == D.Some("vd")
    expect through_cycle(tail=End, requirements=Lic(Overt, "wh", Cat("c", End)), first="v", last="d") == D.None
    expect through_cycle(tail=Lce("wh", End), requirements=Cycle("wh", Cat("c", End)), first="d", last="v") == D.None
    expect through_cycle(tail=Lce("wh", End), requirements=Cycle("wh", Lic(Overt, "wh", Cat("c", End))), first="d", last="v") == D.Some("dv")
    expect through_cycle(tail=Lce("case", Lce("wh", End)), requirements=Temporary("case", "nom", Cycle("wh", Lic(Overt, "wh", Cat("c", End)))), first="d", last="v") == D.Some("dv")
```

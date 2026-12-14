# Searching the same grammar

The [recognizer](../recognizer.qvr.md) and the [chart](../chart.qvr.md) are two
procedures for one formalism, and they should agree wherever both apply. This
example runs the recognizer on the remnant-movement grammar that the
[chart example](charts.qvr.md#remnant-movement) counts, and then on grammars
that probe the conditions under which the search terminates, the encoding of
tokens, and stores with more than two movers.

In every test, a proof that the recognizer returns is replayed with
[`realize`](../derivations.qvr.md#one-grammar-for-the-entire-tree) against the
original lexicon and rules. A success thus establishes both that the search
found a proof and that the interpreter accepts it. The helper `replay`
reports a rejected string as `D.None` and a request outside the domain of the
search as the string `unsupported`.

## Remnant movement again

The lexicon is the one of
[Harkema (2000, Examples 1–2)](https://aclanthology.org/2000.iwpt-1.13/). The
recognizer derives *1 4 2 3*, with two chains waiting at once, and rejects the
order *1 2 4 3*.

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

A silent lexical entry of the start category derives the empty string, so
recognition of an empty token list can succeed. The lexicon here also has a
silent head ${=}c\ c$ that selects a clause and projects a clause. That head
can apply any number of times, and every application yields an expression
with the same features and the same string as before. Since the chart keeps
one proof per expression, the search adds nothing new after the first
application and stops, whether or not a goal is reachable: asking for a start
category that the lexicon cannot project, or for the empty string when the
only clause is overt, is rejected and does not loop.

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

The head is spelled *ab* and its argument *c*. The token lists
*ab*, *c* and *a*, *bc* concatenate to the same characters, and only the first
consists of words of the lexicon. The search accepts the first and rejects the
second because it compares
[prefix codes](../recognizer.qvr.md#the-input-alphabet) of whole tokens and
never the characters within them.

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

Two arguments that both bear ${-}\mathit{case}$ are in the store at once. Under
`UniqueAtMove`, neither can be attracted, and the string is rejected. Under
`Capacity(2)`, either can move first, and the search finds whichever choice
derives the requested order. Under a setting with no bound on the number of
movers per licensee, the search does not attempt the string and reports it as
unsupported, in accordance with the
[termination argument](../recognizer.qvr.md#what-guarantees-a-finite-chart).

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

The head selects three arguments with three different licensees before it
checks any of them:

$$
v :: {=}x\ {=}y\ {=}z\ {+}p\ {+}q\ {+}r\ s
$$

After the third application of Merge, three chains are in the store at once,
which is one more than a `state` of the two-mover chart can hold. Each Move
places a phrase to the left of everything pronounced so far, and so the
surface order of the arguments is the reverse of the order in which their
licensors are checked: *c b a v*.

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

The copy language $\{ww : w \in \{1, 2\}^{*}\}$ is not context-free, and
[Stabler (1997, §2.4, Lex 4)](https://doi.org/10.1007/BFb0052152) gives a
minimalist grammar for it that uses head movement. Each verb selects a nominal
of its own class, 1 or 2, and a recursive verb incorporates the head of its
clausal complement before it selects that nominal. The verbs thus accumulate
in one complex head while the nominals accumulate to its right, and the
sequence of verbs precedes a matching sequence of nominals.

The proofs in the test are written out as trees. Their leaves index the
lexicon: entry 0 is the empty clause, 1 and 2 are silent complementizers, 3
to 6 are verbs, and 7 and 8 are nominals. Pairing a class-1 verb with a class-2
nominal fails at selection. An independent check in
`checks/test_mg_formalisms.py` builds every pairing of verbal and nominal
choices up to length two and confirms that exactly the matching pairs
converge.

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

The nondeleting licensor ${+}\mathit{wh}?$ of
[Torr & Stabler (2016, footnote 33)](https://aclanthology.org/W16-3301/)
attracts a wh phrase without checking its licensee and deletes itself when
there is no wh phrase to attract. The first pair of derivations distinguishes
it from an ordinary licensor, which requires a match. The second pair
establishes that reaching the intermediate position does not resolve the wh
dependency: the phrase still bears its licensee, and without a final licensor
the derivation does not converge. The last derivation combines the
intermediate position with a
[temporary case value](../chains.qvr.md#case-valuation).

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

To inspect a returned proof, project it with
[`project`](../derivations.qvr.md#inspecting-a-proof); to locate its leaves in
the input and measure the memory that building it requires, see the
[topicalization example](memory.qvr.md).

## References

- Harkema, H. (2000). A recognizer for minimalist grammars. *Proceedings of the Sixth International Workshop on Parsing Technologies*, 111–122. [aclanthology.org/2000.iwpt-1.13](https://aclanthology.org/2000.iwpt-1.13/)
- Stabler, E. (1997). Derivational minimalism. *Logical Aspects of Computational Linguistics*, 68–95. [doi:10.1007/BFb0052152](https://doi.org/10.1007/BFb0052152)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

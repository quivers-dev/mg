# Case, agreement, and lexical selection

In *he helps him*, three requirements hold at once. The verb requires its
object to be accusative, tense requires the subject to be nominative, and the
verb requires the subject to be third person singular, though the verb and the
subject never combine directly. This example derives the sentence with the
[selectional marks](../selection.qvr.md) of
[Torr (2018)](https://doi.org/10.18653/v1/P18-1055) and then varies one
property at a time, holding the pronunciation constant, to show which step of
the derivation each requirement constrains.

The derivation proceeds as follows. The verb selects its object and checks the
object's case. A silent transitive head incorporates the verb and selects the
subject. Tense then selects the result and attracts the subject. The verb's
agreement requirement is written on its category as a mark, and a variable
shared between the selector and the category of each higher head carries the
mark upward by [percolation](../selection.qvr.md#percolation) until it reaches
the licensor on tense, where it is tested against the subject.

```qvr
import mg.chains as M
import mg.selection as P
import mg.coordination as C
import std.data as D
open M
open P

define pronoun(word : String, marks : Marks) : D.Option[Expression] !{} =
    lexical(word, Cat("d", Specified(marks, Lce("case", End))))

define clause(subject : Marks, object_marks : Marks, agreement : Requirement) : D.Option[String] !{} =
    let rules = {order = Directional, locality = Capacity(1), specifiers = Island, heads = true, covert = false, rightward = false}
    let x = Mark(Variable("x"), Bare)
    let acc = Mark(Require(Present("acc")), Bare)
    let nom = Mark(Require(Present("nom")), x)
    let properties = Mark(Property("present"), Mark(Property("trans"), Mark(Require(agreement), Bare)))
    let v = Annotated(properties, Cat("v", End))
    let verb <- lexical("helps", Sel(OnRight, Separate, "d", Annotated(acc, Lic(Overt, "case", v))))
    let obj <- pronoun("him", object_marks)
    let vp <- merge(rules, Pending, verb, obj)
    let checked <- move(rules, vp)
    let lv = Sel(OnLeft, Separate, "d", Annotated(x, Cat("lv", End)))
    let trans <- lexical("", Annotated(Mark(Require(Present("trans")), x), Sel(OnRight, Prefix, "v", lv)))
    let predicate <- merge(rules, Pending, trans, checked)
    let subj <- pronoun("he", subject)
    let phrase <- merge(rules, Pending, predicate, subj)
    let t = Annotated(nom, Lic(Overt, "case", Annotated(Mark(Property("fin"), x), Cat("t", End))))
    let tense <- lexical("", Annotated(Mark(Require(Present("present")), x), Sel(OnRight, Separate, "lv", t)))
    let tp <- merge(rules, Pending, tense, phrase)
    let raised <- move(rules, tp)
    let c <- lexical("", Annotated(Mark(Require(Present("fin")), Bare), Sel(OnRight, Separate, "t", Cat("c", End))))
    let cp <- merge(rules, Pending, c, raised)
    complete("c", cp)
```

## Local and inherited restrictions

The first assertion gives the subject the properties `nom` and `3sg` and the
object `acc`, and the derivation yields the sentence. Each of the three
controls removes or changes one property. Without `3sg`, the subject still
passes the case requirement of tense but fails the agreement requirement that
tense has inherited from the verb. A nominative object fails at the verb's
case licensor, and an accusative subject fails at that of tense.

```qvr
test "case and verb agreement can constrain different steps of a single derivation" =
    expect clause(subject=Mark(Property("nom"), Mark(Property("3sg"), Bare)), object_marks=Mark(Property("acc"), Bare), agreement=Present("3sg")) == D.Some("hehelpshim")
    expect clause(subject=Mark(Property("nom"), Bare), object_marks=Mark(Property("acc"), Bare), agreement=Present("3sg")) == D.None
    expect clause(subject=Mark(Property("nom"), Mark(Property("3sg"), Bare)), object_marks=Mark(Property("nom"), Bare), agreement=Present("3sg")) == D.None
    expect clause(subject=Mark(Property("acc"), Mark(Property("3sg"), Bare)), object_marks=Mark(Property("acc"), Bare), agreement=Present("3sg")) == D.None
```

## Several properties on one form

A syncretic form is one whose marks include more than one value of a feature,
and it satisfies a requirement for either: the object in the first assertion
bears both `nom` and `acc`. A requirement can also be a disjunction, as with a
verb form compatible with first or third person singular subjects, or a
negation, which holds just in case the property is absent. None of these
changes the feature that is checked. There is one licensee, `case`, and the
marks restrict which licensor can check it (see
[testing a selectional requirement](../selection.qvr.md#testing-a-selectional-requirement)).

```qvr
test "syncretic forms and disjunctive or negative requirements do not split case slots" =
    expect clause(subject=Mark(Property("nom"), Mark(Property("1sg"), Bare)), object_marks=Mark(Property("nom"), Mark(Property("acc"), Bare)), agreement=Either(Present("1sg"), Present("3sg"))) == D.Some("hehelpshim")
    expect clause(subject=Mark(Property("nom"), Bare), object_marks=Mark(Property("acc"), Bare), agreement=Absent("3sg")) == D.Some("hehelpshim")
    expect clause(subject=Mark(Property("nom"), Mark(Property("3sg"), Bare)), object_marks=Mark(Property("acc"), Bare), agreement=Absent("3sg")) == D.None
```

## Inherited finiteness

A silent complementizer that is unspecified for finiteness has to take the
value of its complement. Its selector and its category bear the same variable
$x$, and so the mark `inf` on the embedded clause is copied to the
complementizer phrase, where *want* can require it. If the embedded clause is
finite, the requirement fails. If the complementizer's category bears a
different variable from its selector, nothing is copied, and the requirement
fails as well.

```qvr
define embedded(tense : String, target : String) : D.Option[String] !{} =
    let rules <- directional()
    let t <- lexical("leave", Annotated(Mark(Property(tense), Bare), Cat("t", End)))
    let x = Mark(Variable("x"), Bare)
    let c <- lexical("", Annotated(x, Sel(OnRight, Separate, "t", Annotated(Mark(Variable(target), Bare), Cat("c", End)))))
    let clause <- merge(rules, Pending, c, t)
    let v <- lexical("want", Annotated(Mark(Require(Present("inf")), Bare), Sel(OnRight, Separate, "c", Cat("v", End))))
    let selected <- merge(rules, Pending, v, clause)
    complete("v", selected)

test "a null complementizer passes finiteness only to coindexed positions" =
    expect embedded(tense="inf", target="x") == D.Some("wantleave")
    expect embedded(tense="fin", target="x") == D.None
    expect embedded(tense="inf", target="y") == D.None
```

## Agreement and locality

Marks refine a feature without changing its name. A nominative subject and an
accusative object both bear the licensee `case`, and under the
[Shortest Move Constraint](../chains.qvr.md#locality) they compete for the
same position in the store: a verb that selects both before checking either
cannot be built. This is why the clause above checks the object's case before
the subject is merged.

The second test states two properties of percolation directly. Copying is
idempotent on concrete marks, so a property that occurs twice on the selected
phrase occurs once in the result, and a variable of the selected phrase is
never copied, since variables are local to a lexical entry.

```qvr
define collision() : Bool !{} =
    let rules <- directional()
    let obj <- pronoun("him", Mark(Property("acc"), Bare))
    let subj <- pronoun("he", Mark(Property("nom"), Bare))
    let verb <- lexical("v", Sel(OnRight, Separate, "d", Sel(OnLeft, Separate, "d", Cat("v", End))))
    let vp <- merge(rules, Pending, verb, obj)
    let phrase <- merge(rules, Pending, vp, subj)
    case phrase
        D.None =>
            return true
        _ =>
            return false

test "distinct case values still compete under shortest move" =
    expect collision()

test "percolation copies concrete information once and never imports a variable" =
    expect percolate(positive=Mark(Variable("x"), Bare), negative=Mark(Property("sg"), Mark(Variable("y"), Mark(Property("sg"), Bare))), target=Mark(Variable("x"), Bare)) == Mark(Property("sg"), Mark(Variable("x"), Bare))
```

## Retaining the value checked

Suppose two movers have the same pronunciation and the same licensees left to
check. On the analysis of
[Torr & Stabler (2016, §4.1 and Figure 10)](https://aclanthology.org/W16-3301/),
they can still differ in the case value that an earlier licensor assigned
them, and across-the-board movement cannot identify an accusative chain with a
nominative one. A `Valued` licensor records the value on the chain as
`Dotted("case", value, …)`.

In the test, each conjunct checks case and then a second feature `q` before
the conjuncts are coordinated, so the value has to persist across more than
one step. Two accusative gaps are identified, and an accusative and a
nominative gap are not. The last assertion marks the contrast with
[`matches`](../chains.qvr.md#case-valuation), which compares only the features
that remain: the two chains match as movers though they cannot be identified.

```qvr
define case_check(rules : Rules, requirements : Stack, tail : Tail) : D.Option[Expression] !{} =
    let head <- lexical("v", Sel(OnRight, Separate, "d", requirements))
    let obj <- lexical("w", Cat("d", Lce("case", tail)))
    let vp <- merge(rules, Pending, head, obj)
    move(rules, vp)

define valued_clause(rules : Rules, value : String) : D.Option[Expression] !{} =
    let requirements = Valued("case", value, Valued("q", "scope", Cat("v", End)))
    let positioned <- case_check(rules, requirements, Lce("q", Lce("wh", End)))
    move(rules, positioned)

define valued_pair(value : String) : D.Option[String] !{} =
    let rules <- directional()
    let left <- valued_clause(rules, "acc")
    let right <- valued_clause(rules, value)
    raise_pair(rules, left, right)

define raise_pair(rules : Rules, left : D.Option[Expression], right : D.Option[Expression]) : D.Option[String] !{} =
    let pair <- C.coordinate(rules, C.Phrasal, "&", "v", "v", left, right)
    let comp <- lexical("c", Sel(OnRight, Separate, "v", Lic(Overt, "wh", Cat("s", End))))
    let phrase <- merge(rules, Pending, comp, pair)
    let result <- move(rules, phrase)
    complete("s", result)

test "across-the-board identification distinguishes previously checked case values" =
    expect valued_pair(value="acc") == D.Some("wcv&v")
    expect valued_pair(value="nom") == D.None
    expect matches(a=Dotted("case", "acc", Lce("wh", End)), b=Dotted("case", "nom", Lce("wh", End)))
```

## Temporary case valuation

Case mismatches under across-the-board movement are tolerated when one gap is
embedded. Following
[Torr & Stabler (2016, footnote 33)](https://aclanthology.org/W16-3301/), a
`Temporary` licensor assigns a value that is erased when the chain moves again.
The chain's history still records that case was checked, but the value is no
longer available for comparison.

The test contrasts three configurations for a nominative gap coordinated with
an accusative one. Two local gaps cannot be identified. Embedding one gap
under a head *e* that merely selects the clause does not help, since the chain
has not moved. If *e* instead attracts the wh phrase to an intermediate
position with a [nondeleting licensor](../chains.qvr.md#case-valuation), the
value is erased, and identification succeeds whichever conjunct contains the
embedding. The intermediate step leaves the wh licensee unchecked, so the
final licensor still has to find the phrase and pronounce it once. With a
permanent `Valued` licensor in place of the temporary one, the mismatch
persists through the intermediate position.

```qvr
family Landing : Type
    constructor Local : Landing
    constructor Embed : Landing
    constructor Attract : Landing

define valuation(temporary : Bool, value : String, tail : Stack) : Stack !{} =
    if temporary then
        return Temporary("case", value, tail)
    else
        return Valued("case", value, tail)

define embedded_gap(rules : Rules, value : String, landing : Landing, temporary : Bool) : D.Option[Expression] !{} =
    let end = Cat("v", End)
    let feature <- valuation(temporary, value, end)
    let gap <- case_check(rules, feature, Lce("wh", End))
    case landing
        Local =>
            return gap
        Embed =>
            let head <- lexical("e", Sel(OnRight, Separate, "v", end))
            merge(rules, Pending, head, gap)
        Attract =>
            let head <- lexical("e", Sel(OnRight, Separate, "v", Cycle("wh", end)))
            let phrase <- merge(rules, Pending, head, gap)
            move(rules, phrase)

define local_pair(value : String, first : Landing, second : Landing, temporary : Bool) : D.Option[String] !{} =
    let rules <- directional()
    let left <- embedded_gap(rules, "acc", first, temporary)
    let right <- embedded_gap(rules, value, second, temporary)
    raise_pair(rules, left, right)

test "a higher landing site can remove the case value without checking wh" =
    expect local_pair(value="acc", first=Local, second=Local, temporary=true) == D.Some("wcv&v")
    expect local_pair(value="nom", first=Local, second=Local, temporary=true) == D.None
    expect local_pair(value="nom", first=Local, second=Embed, temporary=true) == D.None
    expect local_pair(value="nom", first=Local, second=Attract, temporary=true) == D.Some("wcv&ev")
    expect local_pair(value="nom", first=Attract, second=Local, temporary=true) == D.Some("wcev&v")
    expect local_pair(value="nom", first=Attract, second=Attract, temporary=true) == D.Some("wcev&ev")
    expect local_pair(value="nom", first=Local, second=Attract, temporary=false) == D.None
```

## Unvalued and absent features

Moving to check a different licensee erases a temporary value in the same way.
The resulting chain, whose history is `Checked("case", None, …)`, is compatible
with an accusative chain. But it is not compatible with a chain that never
checked case, or with one that checked a different feature at that point:
erasure removes the value and keeps the fact that a feature of that name was
checked there (see
[extraction across a boundary](../chains.qvr.md#extraction-across-a-boundary)).

The function `bijection` concerns stores with two movers per licensee. An
unvalued chain is compatible with both an accusative and a nominative chain,
while its accusative neighbor is compatible only with the former. Pairing the
unvalued chain with the first compatible chain it finds would leave the
neighbor without a partner, and so the comparison has to consider every
assignment: the two stores are identified just in case some
[perfect matching](https://en.wikipedia.org/wiki/Matching_(graph_theory)) of
their chains exists.

```qvr
define history_pair(other : Tail) : Bool !{} =
    let rules <- directional()
    let feature = Temporary("case", "nom", Lic(Overt, "q", Cat("v", End)))
    let gap <- case_check(rules, feature, Lce("q", Lce("wh", End)))
    let raised <- move(rules, gap)
    case raised
        D.Some(Expr(_, _, _, xs)) =>
            shared(xs, D.Cons(Waiting(Pending, "w", other), D.Nil), true)
        _ =>
            return false

define bijection(remaining : String) : Bool !{} =
    let wh = Lce("wh", End)
    let unvalued = Waiting(Pending, "x", Checked("case", D.None, wh))
    let acc = Waiting(Pending, "y", Checked("case", D.Some("acc"), wh))
    let nom = Waiting(Pending, "x", Checked("case", D.Some("nom"), wh))
    let fixed = Waiting(Pending, "y", Checked("case", D.Some(remaining), wh))
    shared(D.Cons(unvalued, D.Cons(fixed, D.Nil)), D.Cons(acc, D.Cons(nom, D.Nil)), true)

test "devaluation preserves the position and identity of the checked feature" =
    expect history_pair(other=Checked("case", D.Some("acc"), Lce("wh", End)))
    expect not history_pair(other=Lce("wh", End))
    expect not history_pair(other=Checked("gender", D.None, Lce("wh", End)))
    expect bijection(remaining="acc")
    expect not bijection(remaining="gen")
```

## Locality at an intermediate position

The nondeleting licensor is subject to the locality setting as any licensor
is. With two wh chains in the store under `UniqueAtMove`, it can neither
attract one of them nor delete itself for lack of a target, and Move is
undefined. Under `Capacity(2)`, `move_at` can attract either chain by its
index, and both wh licensees are still unchecked afterward, as the count of 2
shows. An index outside the store is rejected.

```qvr
define ambiguous_cycle(limit : Locality, index : Int) : Int !{} =
    let rules = {order = Structural, locality = limit, specifiers = Transparent, heads = false, covert = false, rightward = false}
    let head <- lexical("v", Sel(ByStatus, Separate, "d", Sel(ByStatus, Separate, "d", Cycle("wh", Cat("c", End)))))
    let who <- lexical("w", Cat("d", Lce("wh", End)))
    let lower <- merge(rules, Pending, head, who)
    let upper <- merge(rules, Pending, lower, who)
    let raised <- move_at(rules, upper, index, Pending)
    case raised
        D.Some(Expr(_, _, _, xs)) =>
            occurrences(Lce("wh", End), xs)
        _ =>
            return -1

test "an intermediate licensor still obeys the choice of locality" =
    expect ambiguous_cycle(limit=UniqueAtMove, index=0) == -1
    expect ambiguous_cycle(limit=Capacity(2), index=0) == 2
    expect ambiguous_cycle(limit=Capacity(2), index=1) == 2
    expect ambiguous_cycle(limit=Capacity(2), index=2) == -1
```

The same checks over a wider range of settings appear in the
[conformance tests](conformance.qvr.md), and the chart counterpart of
identification, which compares positions instead of case values, is in the
[chart examples](charts.qvr.md#a-single-wh-phrase-for-two-gaps).

## References

- Torr, J. (2018). Constraining MGbank: Agreement, l-selection and supertagging in Minimalist Grammars. *Proceedings of the 56th Annual Meeting of the Association for Computational Linguistics (Volume 1: Long Papers)*, 590–600. [doi:10.18653/v1/P18-1055](https://doi.org/10.18653/v1/P18-1055)
- Torr, J., & Stabler, E. P. (2016). Coordination in Minimalist Grammars: Excorporation and across the board (head) movement. *Proceedings of the 12th International Workshop on Tree Adjoining Grammars and Related Formalisms (TAG+12)*, 1–17. [aclanthology.org/W16-3301](https://aclanthology.org/W16-3301/)

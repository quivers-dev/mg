# Case, agreement and lexical selection

The verb checks the case of its object, then a silent transitive head
incorporates the verb and selects the subject. Tense checks the subject's case
and the agreement requirement inherited from the verb. To distinguish these
latter checks, we hold the pronunciations constant and vary the lexical
properties. [Torr (2018), figures 2 and 4](https://aclanthology.org/P18-1055/)
[Selection and percolation rules](../selection.qvr.md)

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

## Local versus inherited restrictions

The first subject bears both nominative case and the third-person singular
property. Removing the latter leaves case unchanged, though it prevents the
higher licensor from satisfying the inherited agreement requirement. Giving the
object nominative or the subject accusative case leads to failure at the
corresponding case check.

```qvr
test "case and verb agreement can constrain different steps of a single derivation" =
    expect clause(subject=Mark(Property("nom"), Mark(Property("3sg"), Bare)), object_marks=Mark(Property("acc"), Bare), agreement=Present("3sg")) == D.Some("hehelpshim")
    expect clause(subject=Mark(Property("nom"), Bare), object_marks=Mark(Property("acc"), Bare), agreement=Present("3sg")) == D.None
    expect clause(subject=Mark(Property("nom"), Mark(Property("3sg"), Bare)), object_marks=Mark(Property("nom"), Bare), agreement=Present("3sg")) == D.None
    expect clause(subject=Mark(Property("acc"), Mark(Property("3sg"), Bare)), object_marks=Mark(Property("acc"), Bare), agreement=Present("3sg")) == D.None
```

## Multiple properties

A form bearing both case properties can satisfy either case requirement.
Likewise, a disjunction of first- and third-person singular admits either form.
A negative requirement succeeds precisely when the relevant property is absent.
[Testing a selectional
requirement](../selection.qvr.md#testing-a-selectional-requirement)

```qvr
test "syncretic forms and disjunctive or negative requirements do not split case slots" =
    expect clause(subject=Mark(Property("nom"), Mark(Property("1sg"), Bare)), object_marks=Mark(Property("nom"), Mark(Property("acc"), Bare)), agreement=Either(Present("1sg"), Present("3sg"))) == D.Some("hehelpshim")
    expect clause(subject=Mark(Property("nom"), Bare), object_marks=Mark(Property("acc"), Bare), agreement=Absent("3sg")) == D.Some("hehelpshim")
    expect clause(subject=Mark(Property("nom"), Mark(Property("3sg"), Bare)), object_marks=Mark(Property("acc"), Bare), agreement=Absent("3sg")) == D.None
```

## Inherited finiteness

The null complementizer is unspecified for finiteness. To inherit the property
required by the higher verb, it must select an infinitival complement, and the
variable on its selector must match the one on its category.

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

Even when the subject and object differ in case value, they compete for a single
slot because they bear the same base feature. The last assertion checks that
repeated percolation neither duplicates a property nor introduces a variable
from a different lexical entry.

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

Suppose two movers agree in pronunciation and in the entire suffix of features
still to be checked. Under the analysis in [Torr and Stabler (2016), §4.1 and
figure 10](https://aclanthology.org/W16-3301/), the difference in case value
retained on the two chains can still block identification. Checking a second
feature at an intermediate site lets us ask whether that earlier valuation
persists across more than one step.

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

Following [Torr and Stabler (2016), footnote
33](https://aclanthology.org/W16-3301/), we contrast two local gaps with a pair
in which one gap is embedded. If the embedded phrase moves to an intermediate
landing site, its history still records that case has been checked, though the
value becomes unavailable for comparison. Simply selecting the embedded clause
should thus be insufficient to eliminate a case mismatch.

Both embedded heads contribute `e`, but only the second attracts the wh phrase.
Since this intermediate step leaves the wh licensee unchecked, the final
licensor on `c` must still find and pronounce the phrase exactly once.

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

If the phrase moves to a higher site to check a different licensee, that step
also clears its case value. The resulting chain is compatible with an accusative
chain, though its counterpart must also have checked case. [Comparing chains
across a boundary](../chains.qvr.md#extraction-across-a-boundary)

Now allow two movers per exposed feature. If we identified the unvalued mover
with the first accusative chain we encountered, we would incorrectly reject the
nominative chain for lack of a match.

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

Under `UniqueAtMove`, two matching wh chains compete for a single attraction, so
the licensor can neither attract one nor delete itself. With a bound of two,
either chain can be selected by its index, and both wh licensees remain
unchecked even after a successful application. [Intermediate movement and
valuation](../chains.qvr.md#case-valuation)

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

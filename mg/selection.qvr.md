# Lexical selection and agreement

A verb that selects a nominal object does not accept every nominal, and a
tense head that attracts a subject requires that subject to be nominative and,
in English, to agree with the verb. Encoding each such distinction as a
separate base feature would split one mover slot into several: if nominative
and accusative were different licensees, a subject and an object would no
longer compete for the same licensor, and the Shortest Move Constraint would
stop constraining them.

Following [Torr (2018, §§3.1–3.3)](https://doi.org/10.18653/v1/P18-1055), we
instead treat case, agreement, and lexical selection as *subcategories* of a
structure-building feature. A subcategory constrains whether two features can
check each other while leaving the base feature, and thus
[locality](chains.qvr.md#locality), unchanged. This module defines the marks
that a feature can bear and the two operations on them that
[`merge`](chains.qvr.md#merge) and [`move_at`](chains.qvr.md#move) call:
`allows`, which tests a requirement, and `percolate`, which passes checked
information up the feature sequence of a head.

## Marks

A feature bears a finite list of marks of three kinds. A *property* such as
`Property("nom")` states something that the item has. A *requirement* such as
`Require(Present("nom"))` states something that the feature demands of the
feature it checks. A *variable* such as `Variable("x")` links two positions in
the feature sequence of one lexical item. A feature can bear several
properties at once, which is how a syncretic form such as English *you*, with
both nominative and accusative uses, is represented.

```qvr
export family Requirement : Type deriving (Eq)
    constructor Present : String -> Requirement
    constructor Absent : String -> Requirement
    constructor Either : Requirement * Requirement -> Requirement

export family Information : Type deriving (Eq)
    constructor Property : String -> Information
    constructor Require : Requirement -> Information
    constructor Variable : String -> Information

export family Marks : Type deriving (Eq)
    constructor Bare : Marks
    constructor Mark : Information * Marks -> Marks
```

## Testing a selectional requirement

Let $P$ be the set of properties on the negative feature, that is, on the
category or licensee being checked. Satisfaction of a requirement is defined
by

$$
P \models \mathrm{Present}(p) \iff p \in P,
\qquad
P \models \mathrm{Absent}(p) \iff p \notin P,
\qquad
P \models \mathrm{Either}(\rho_1, \rho_2) \iff P \models \rho_1 \text{ or } P \models \rho_2,
$$

and a positive feature with requirements $\rho_1, \ldots, \rho_n$ can check
the negative feature just in case

$$
\mathrm{allows} \iff P \models \rho_i \text{ for every } i.
$$

The requirements on the checking feature are thus interpreted conjunctively,
and `Either` supplies inclusive disjunction. The test is asymmetric:
properties on the positive feature and requirements on the negative feature do
not enter into it. A selector with no requirements checks any category of the
right name, and so an unannotated grammar behaves exactly as it would without
this module.

```qvr
define contains(item : Information, marks : Marks) : Bool !{} =
    case marks
        Bare =>
            return false
        Mark(x, tail) =>
            let same <- Information.eq(x, item)
            if same then
                return true
            else
                contains(item, tail)

define holds(requirement : Requirement, marks : Marks) : Bool !{} =
    case requirement
        Present(name) =>
            contains(Property(name), marks)
        Absent(name) =>
            let found <- contains(Property(name), marks)
            return not found
        Either(x, y) =>
            let left <- holds(x, marks)
            let right <- holds(y, marks)
            return left || right

#! Check requirements on the positive feature against the set of properties on
#! its counterpart. Present fails if the relevant property is missing.
export define allows(positive : Marks, negative : Marks) : Bool !{} =
    case positive
        Bare =>
            return true
        Mark(Require(criterion), rest) =>
            let ok <- holds(criterion, negative)
            if ok then
                allows(rest, negative)
            else
                return false
        Mark(_, rest) =>
            allows(rest, negative)
```

## Percolation

Agreement between a subject and a verb is not checked where either is merged.
The verb's requirement has to reach the tense head whose licensor attracts the
subject, and the complementizer's finiteness has to come from the clause it
selects. A variable expresses such a link: when a positive feature bearing the
variable $x$ checks a negative feature with marks $N$, every later position of
the same head that also bears $x$ inherits the properties and requirements in
$N$:

$$
\mathrm{percolate}(M^{+}, N, M) =
\begin{cases}
M \cup (N \setminus \mathrm{Var}) & \text{if } M^{+} \text{ and } M \text{ share a variable,}\\
M & \text{otherwise,}
\end{cases}
$$

where $M^{+}$ is the list of marks on the checking feature, $M$ is the list on
the later position, and $\mathrm{Var}$ is the set of variables. Two details of
the union matter. Variables are not copied, since a variable is scoped to the
lexical entry that states it and has no meaning on another item. And the union
suppresses duplicates, so percolating the same information through several
steps leaves one copy of each property and requirement.

The traversal of a feature sequence that applies `percolate` at each annotated
position is `carry` in
[`mg.chains`](chains.qvr.md#structure-building-features-and-subcategories).

```qvr
define coindexed(positive : Marks, target : Marks) : Bool !{} =
    case positive
        Bare =>
            return false
        Mark(Variable(name), rest) =>
            let shared <- contains(Variable(name), target)
            if shared then
                return true
            else
                coindexed(rest, target)
        Mark(_, rest) =>
            coindexed(rest, target)

# Variables remain local to their lexical entry. Taking the union at each step
# prevents repeated percolation from duplicating a property or requirement.
define union(source : Marks, target : Marks) : Marks !{} =
    case source
        Bare =>
            return target
        Mark(Variable(_), rest) =>
            union(rest, target)
        Mark(x, rest) =>
            let copied <- union(rest, target)
            let exists <- contains(x, copied)
            if exists then
                return copied
            else
                return Mark(x, copied)

#! Pass the checked information to each remaining coindexed position on this
#! head.
export define percolate(positive : Marks, negative : Marks, target : Marks) : Marks !{} =
    let related <- coindexed(positive, target)
    if related then
        union(negative, target)
    else
        return target
```

```qvr example
expect allows(positive=Mark(Require(Present("nom")), Bare), negative=Mark(Property("acc"), Mark(Property("nom"), Bare)))
expect not allows(positive=Mark(Require(Absent("acc")), Bare), negative=Mark(Property("acc"), Bare))
```

The [agreement examples](examples/agreement.qvr.md) build a clause in which the
object's case, the subject's case, and subject agreement are checked at three
different steps, and show that a subject and an object with different case
values still compete under
[shortest move](examples/agreement.qvr.md#agreement-and-locality). For the way
in which a checked case value restricts across-the-board movement, see
[case valuation](chains.qvr.md#case-valuation).

## References

- Torr, J. (2018). Constraining MGbank: Agreement, l-selection and supertagging in Minimalist Grammars. *Proceedings of the 56th Annual Meeting of the Association for Computational Linguistics (Volume 1: Long Papers)*, 590–600. [doi:10.18653/v1/P18-1055](https://doi.org/10.18653/v1/P18-1055)

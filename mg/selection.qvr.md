# Lexical selection and agreement

Case is a structure-building feature with subcategories such as nominative and
accusative. An exponent may bear both properties. The subcategories constrain
checking while leaving the base feature unchanged, so a subject and an object
with different case values can still compete for the same mover slot. [Torr
(2018), §§3.1–3.3](https://aclanthology.org/P18-1055/) [Agreement and
locality](examples/agreement.qvr.md#agreement-and-locality)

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

A positive feature can require the presence of a property with `Present`,
exclude it with `Absent`, or impose an inclusive disjunction with `Either`. All
requirements on the checking feature must hold. Properties on a licensor and
requirements on a licensee do not enter into this comparison.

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

A variable on the checking feature determines which later features inherit the
information checked at this step. Since a variable is scoped to a lexical entry,
the union operation copies only properties and requirements, suppressing
duplicates. [Inheriting
finiteness](examples/agreement.qvr.md#inherited-finiteness) [Where annotations
appear in the feature
stack](chains.qvr.md#structure-building-features-and-subcategories)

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

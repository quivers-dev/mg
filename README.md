# Minimalist grammars

`mg` implements [minimalist grammars](https://en.wikipedia.org/wiki/Minimalist_grammar)
([Stabler 1997](https://doi.org/10.1007/BFb0052152)) in QVR. In a minimalist
grammar, a lexical entry pairs a pronunciation with a sequence of features,
and two operations, Merge and Move, check those features in order: Merge
combines a head with a phrase of the category it selects, and Move displaces a
phrase to a position that licenses it. The package states these operations
once, over chains of strings, and builds its parsers, proof checkers, and
measures of processing difficulty on that one definition.

The package has four parts.

1. **Operations.** [`mg.chains`](mg/chains.qvr.md) defines features,
   expressions, Merge, and Move, with the choices among published variants of
   the formalism collected in one record of rules.
   [`mg.notation`](mg/notation.qvr.md) is a compact way to write feature
   sequences, and [`mg.selection`](mg/selection.qvr.md) adds agreement and
   fine-grained selection.
2. **Parsing.** The root module [`mg`](mg.qvr.md) and
   [`mg.chart`](mg/chart.qvr.md) provide
   [deduction signatures](https://quivers.dev/reference/qvr/composable-deductions/)
   over input positions, for grammars with one or two simultaneous movers,
   under any [semiring](https://quivers.dev/reference/qvr/semirings/).
   [`mg.recognizer`](mg/recognizer.qvr.md) searches without a fixed bound on
   the number of movers and returns a proof.
3. **Derivations.** [`mg.derivations`](mg/derivations.qvr.md) checks an
   explicit proof against a lexicon and projects it to a tree that can be
   inspected and aligned with an input. [`mg.memory`](mg/memory.qvr.md)
   locates the leaves of a proof in the string it derives, computes the order
   in which a top-down parser visits its nodes, and reports the tenure and
   size measures of memory usage
   ([Graf, Monette, & Zhang 2017](https://doi.org/10.15398/jlm.v5i1.157)).
4. **Extensions.** [`mg.adjunction`](mg/adjunction.qvr.md),
   [`mg.coordination`](mg/coordination.qvr.md),
   [`mg.hypotheses`](mg/hypotheses.qvr.md),
   [`mg.dependencies`](mg/dependencies.qvr.md), and
   [`mg.third`](mg/third.qvr.md) implement ordered adjunction,
   across-the-board movement, gaps as assumptions, persistent features, and
   Third Merge.

[`REFERENCES.md`](REFERENCES.md) lists the literature that the modules cite.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add mg
```

Quivers resolves `mg` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

## Writing a grammar

A grammar is a deduction that extends one of the signatures, adds lexical
entries, and names a semiring for its weights. An entry pairs a word with a
feature sequence, written with constructors or in the
[feature notation](mg/notation.qvr.md): `[| ="d" +"wh" "c" |]`, for instance,
describes a head that selects a `d`, attracts a wh phrase, and projects a `c`.

The [movement example](mg/examples/movement.qvr.md) develops a grammar of this
kind and counts its derivations, and the
[chart examples](mg/examples/charts.qvr.md) extend the two-mover signatures
with remnant movement, covert movement, and coordination. To work with
individual steps instead of a chart, call `merge` and `move` from
[`mg.chains`](mg/chains.qvr.md) directly, as the
[minimal pairs](mg/examples/conformance.qvr.md) do, or write a proof and check
it with [`realize`](mg/derivations.qvr.md#one-grammar-for-the-entire-tree).

The remaining examples each take up one topic:
[recognition](mg/examples/recognition.qvr.md) with more than two movers,
[agreement and case](mg/examples/agreement.qvr.md),
[persistent features](mg/examples/persistence.qvr.md),
[amalgams and parasitic gaps](mg/examples/secondary.qvr.md), the
[feature notation](mg/examples/notation.qvr.md),
[locating the leaves of a proof](mg/examples/proof.qvr.md), and the
[memory usage of a topicalized sentence](mg/examples/memory.qvr.md).

## Run the examples and tests

From this repository's root, run the following commands. Quivers reads the
`.qvr.md` files directly. The examples include the lexical entries they use.

```sh
qvr lock
qvr fetch
qvr build --offline
qvr test mg/examples/charts.qvr.md
qvr test .
python -m pip install pytest
python -m pytest -q checks
```

## License

[MIT](LICENSE)

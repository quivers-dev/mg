# Minimalist grammars

`mg` provides deduction signatures, a recognizer, and proof interpreters for
minimalist grammars in QVR. A lexical entry specifies a sequence of features,
and the grammar determines how Merge and Move check them and where the
resulting expression is pronounced.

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

Start with [the chart examples](mg/examples/charts.qvr.md). They extend
[`mg.chart`](mg/chart.qvr.md) with lexical entries, count derivations involving
remnant movement, and add a rule for pronouns in a Boolean grammar.
[`mg.notation`](mg/notation.qvr.md) provides an alternative to writing feature
constructors by hand. For instance, `[| ="d" +"wh" "c" |]` describes a head
that selects a `d`, attracts a wh phrase, and projects a `c`.

Use [`mg.chains`](mg/chains.qvr.md) for individual Merge and Move operations
and [`mg.derivations`](mg/derivations.qvr.md) to check an explicit proof
against a lexicon. The compact chart handles one live mover, and the extended
chart handles two. The [recognizer](mg/recognizer.qvr.md) handles more movers
within its bounded Merge/Move fragment and returns one proof of an accepted
input.

The modules for [adjunction](mg/adjunction.qvr.md),
[coordination](mg/coordination.qvr.md), [agreement](mg/selection.qvr.md), and
[hypotheses](mg/hypotheses.qvr.md) describe the conditions on those operations.
[Dependency interpretation](mg/dependencies.qvr.md) gives two ways to order
phrases attracted by persistent features, and [Third Merge](mg/third.qvr.md)
provides an interpreter for derivations with one hidden pivot and one linked
pair.

Use [the proof projection](mg/derivations.qvr.md#inspecting-a-proof) to inspect Merge and Move and align repeated or silent leaves with an input.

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

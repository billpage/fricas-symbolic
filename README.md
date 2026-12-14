# fricas-symbolic

Symbolic (unevaluated) expressions for [FriCAS](https://fricas.github.io): expressions that keep the form in which they were written, together with library algorithms (integration, summation, limits, rewrite rules) that still give correct answers.

The package is developed outside the FriCAS source tree, against an unmodified FriCAS release. Its code directories mirror FriCAS's own layout (`src/algebra/*.spad`, `src/input/*.input`), so that a finished piece can be proposed to [fricas/fricas](https://github.com/fricas/fricas) file for file.

## Status

Released for review and use, December 2026. The design is fixed by a mathematical specification, [`docs/spec/sexpr-spec.md`](docs/spec/sexpr-spec.md), which is open for review; the code implements it. The tests pass on FriCAS 1.4.0 and on the development version of FriCAS ([INDEX](docs/INDEX.md#verification)), and no problems are known ([tutorial §7](docs/tutorial/tutorial.md#7-known-issues)).

| Constructor | File | What it is | State |
|---|---|---|---|
| `SymbolicExpression(R, A)` | `src/algebra/symexpr.spad` | A presentation of `Expression R`: every element carries its written form and its value. Spec §4.3. `R` may be `Float` or `DoubleFloat`, with decimal float numerals (decision 0010). The usual choice is `A = [basic]`, the presentation axioms $`A_P`$ (decisions 0002, 0016). | All axiom groups and presets; library algorithms (integration, summation, limits) give the answers of `Expression R` |
| `Symbolic(R, A)` | `src/algebra/symbolic.spad` | Terms modulo the axiom groups $`A`$, equality by identity of normal forms (decisions 0008, 0009) | All groups, from `basic` to `polynomial` and `rational` (plan steps 2–5); `eval` into any ring satisfying $`A`$ by `SymbolicEvaluation`, and read-back from forms (decision 0011) |

$`A`$ is a list of axiom groups and presets (`basic`, `polynomial`, `rational`), written in one canonical spelling (spec §5.2, decision 0016).

[`ORIENTATION.md`](ORIENTATION.md) explains the idea in a few pages, with examples: start there.

## Quick start

Requires FriCAS 1.4.0 or later (the Linux binary from the [FriCAS releases](https://github.com/fricas/fricas/releases) is enough).

```
git clone https://github.com/billpage/fricas-symbolic.git
cd fricas-symbolic
make check            # compiles each package and runs its unit tests
```

In a FriCAS session started in the repository directory (`Symbolic` also needs `)compile src/algebra/symbolic.spad`, after `symexpr.spad`):

```
)compile src/algebra/symexpr.spad
x : SymbolicExpression(Integer, [basic]) := 'x
(x+1)^2 - (x^2+2*x+1)          -- displayed as written
zero? %                        -- true: equality is that of Expression Integer
sum(x, 'x=1..10)               -- 55
integrate(sin(x)*cos(x), 'x)   -- correct, unlike the 2017 domain
```

In a later session, load the libraries that `make check` compiled instead of compiling again:

```
)lib )dir build/symbolic
```

The [tutorial](docs/tutorial/tutorial.md) goes on from here. It is also a notebook for the [jFriCAS](https://github.com/fricas/jfricas) Jupyter kernel, [`docs/tutorial/tutorial.ipynb`](docs/tutorial/tutorial.ipynb).

## Layout

| Path | Contents |
|---|---|
| `docs/spec/` | The specification: `sexpr-spec.md` (the mathematics), `realisation.md` (the realisation in FriCAS) and `proofs.md` (Appendix A). **Normative**: the code follows it, and a design change is a change to it first. |
| `docs/rationale.md` | Why the specification is as it is: the sources of the goals, the alternatives at each choice, and what was found on the way. Not normative. |
| `docs/decisions/` | Numbered decision records: what was decided, by whom, why, and what it rules out. |
| `docs/notes/` | Analyses and design notes. Not normative; the specification wins where they differ. |
| `docs/tutorial/` | A tutorial with interpreter transcripts: history, design, use cases, known issues. Start here to learn to use the package. Also as a jFriCAS notebook, `tutorial.ipynb`. Both are generated: edit `tutorial.src.md`; see `tools/tutorial/README.md`. |
| `docs/future-work.md` | Proposals beyond v0.1.0: open questions, noncommutative and graded rungs, Cartan's calculus, EXCALC. Not normative. |
| `docs/runs/` | The FriCAS scripts behind the examples in `ORIENTATION.md` and the rationale, with their recorded transcripts. |
| `docs/INDEX.md` | Every labelled goal, axiom and result in the specification, with its section, its standing and the tests that check it. |
| `src/algebra/` | Spad source, as in FriCAS: `symexpr.spad` (`SymbolicExpression`, `SymbolicAxiomGroups`, `SymbolicTermOrder`, `SymbolicNumeral`, `InputFormEvaluation`), `symbolic.spad` (`Symbolic`, `SymbolicEvaluation`; needs `symexpr.spad` compiled first). |
| `src/input/` | Tests, written with FriCAS's unit-test package, as in FriCAS's `src/input`. |
| `references/` | Bibliography. |
| `tools/` | `check_summary.py` (judges a test log), `check_md_math.py` (checks math in the markdown) and `tutorial/` (generates the tutorial from its template and recorded transcripts). |

## Contributing

See [`CONTRIBUTING.md`](CONTRIBUTING.md). In short: questions and ideas go to Issues or Discussions; a change of design starts as a pull request against the specification; an implementation pull request cites the specification labels it implements and adds tests named by them. Changes that would touch FriCAS's core algebra or language are discussed on [fricas-devel](https://groups.google.com/g/fricas-devel) first.

## History

The work began on fricas-devel in the thread "Symbolic (unevaluated) Expressions" (November 2016 to February 2017), with contributions from Kurt Pagani, Qian Yun, Ralf Hemmecke and Waldek Hebisch. Its git history, from the first commit of 14 November 2016, was carried over from the `symbolic-expressions` branch of [billpage/fricas-dev](https://github.com/billpage/fricas-dev) together with the 2026 port. Kurt Pagani's 2017 test suite, `sexpr2.input`, was updated for FriCAS 1.4.0 and, when the 2017 `Symbolic(R, A)` was retired on 2026-11-26, its normal-form tests were ported to `src/input/symbolic.input` ([note](docs/notes/2026-11-26-retiring-symbolic.md)). The name `Symbolic` now belongs to the domain of terms modulo axioms, the successor of the 2017 domain (decision 0016).

## Licence

- Code (`src/`, `tools/`, `Makefile`): BSD 3-clause, the same terms as FriCAS. See [`LICENSE`](LICENSE).
- Documentation: Creative Commons Attribution 4.0 International, or, at your option, the BSD terms of `LICENSE`, so that FriCAS can include any part of it under its own licence. See [`LICENSE-DOCS`](LICENSE-DOCS).

AI assistance in this repository is described in [`AI-USE.md`](AI-USE.md).

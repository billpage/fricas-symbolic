# 0016. Names for the first release: `Symbolic(R, A)`, `SymbolicExpression(R, A)`, presets, and one spelling for each axiom set

- Status: Proposed
- Date: 2026-12-11
- Decided by: Bill Page, 2026-12-11, for the names `Symbolic`, `SymbolicExpression` and `SymbolicEvaluation`, and for warnings on redundant groups; the name of the first preset is open (question 1)
- Spec: §3.2 and §3.3 (names), §3.4 (axiom groups, admissible sets), §5; amends decisions [0006](0006-name.md), [0007](0007-symbolic-hidden-rewrites.md), [0009](0009-symbolic-term-groups.md) and [0011](0011-bridge-by-evaluation.md)

## Context

Before a first release the package should have short, consistent names, and no hidden second domain. Three problems:

1. **The extra domain.** `SymbolicExpression(R)` is a bare alias: its implementation is `GeneralSymbolicExpression(R, [identities, annihilation, involutions, numerals])` and nothing else (decision 0007). In some sessions it gives wrong integrals and sums, depending on what the session did first (tutorial, known issue 1: $`\int 1/(x^2+1)\,dx = 0`$, $`\sum_{x=1}^{10} x = 100`$). The kernels are cached under two domains that compare unequal across the alias. Making it a domain of its own fixed it (2026-11-30). The same mechanism in plain FriCAS is the upstream report in [`docs/upstream/alias-kernel-cache`](../upstream/alias-kernel-cache/README.md).
2. **The names.** `GeneralSymbolicExpression` is long, and "General" suggests a more general version of a simpler domain, which after (1) need not exist. `SymbolicTerm` is accurate but longer than it needs to be beside `SymbolicExpression`. `SymbolicTermFunctions2` does not follow FriCAS's meaning of `…Functions2` (question 3 of the first draft of this record).
3. **Spellings.** FriCAS identifies a domain by its arguments as written, so `[identities, numerals]` and `[numerals, identities]` are two domains that do not interoperate, though they have the same axioms. A long list such as $`A_P`$ is also tedious to write and to read in every `Type:` line.

Bill proposed (2026-11-30) renaming the domain of design (I) to `SymbolicExpression`, and adding names in the axiom list for well-behaved collections of groups. On 2026-12-11 he chose `Symbolic` for design (II), `SymbolicEvaluation` for the bridge package, and a warning, not an error, for redundant groups.

## Checks (FriCAS 1.4.0, release, 2026-12-11)

- **One constructor per name.** After loading a two-argument `PresetToy(R, A)` and a one-argument `PresetToy(R)`, the later one replaces the earlier: `PresetToy(Integer)` then fails with "takes 2 arguments" (run `sexpr-rename-two-arities`). So `SymbolicExpression(R)` cannot coexist with `SymbolicExpression(R, A)`.
- **Names free.** `SYMB`, `SYMEXPR` and `SYMEVAL` are free, and no constructor is named `Symbolic…` (`sexpr-rename-names-free`, `redundancy-compile-main`, `sexpr-rename-functions2-convention`). `SYMB` was the abbreviation of the 2017 `Symbolic`, retired by decision 0009.
- **The rename removes defect 1.** `gsexpr.spad` at `main` `73bb9b7`, with the alias deleted, `GeneralSymbolicExpression` renamed `SymbolicExpression` and the abbreviation `SYMEXPR`, compiles (`sexpr-rename-compile`). In fresh sessions, integrals first and sums first, `integrate(1/(x^2+1), 'x)` is `atan(x)`, `integrate(1/(x^2+2), 'x)` is `atan((x*nthRoot(2, 2))/2)/nthRoot(2, 2)`, `sum(x, 'x=1..10)` is `55` and `sum(x, 'x)` is `(x-1)*(1/2+1/2*(x-1))` (runs `sexpr-rename-defect1-integrate-first`, `sexpr-rename-defect1-sum-first`).
- **Presets in a `List Symbol` work.** A toy domain with the presets and the spelling rule below (`preset-warning-toy`; earlier `sexpr-rename-preset-toy1`, `-toy2`, `-toy4`):
  - `[basic]`, `[polynomial]` and `[rational]` expand to their groups; `[basic]` and `['basic]` are the same domain and print as `[basic]`.
  - `[polynomial, rational]` is rejected with "write the axiom groups as [rational]", the groups of `polynomial` written out with "… as [polynomial]", and `[associativity, basic]` with "… as [basic,associativity]".
  - `[basic, polynomial]` prints "warning: annihilation is redundant with linear or powers" and is created; `[basic, rational]` prints that and "involutions is redundant with linear and quotients". A second use of the same domain prints nothing: the check runs once, when the domain is instantiated.
  - As for group names today, a user variable named like a preset breaks the unquoted form ("Cannot convert … List(Polynomial(Integer)) to List(Symbol)"); the quoted form still works.
- **Which groups are redundant** (`redundancy-probe`, `main` at `73bb9b7`). 215 terms: 15 chosen ones (`0*x`, `x*0`, `-(-x)`, `1/(1/x)`, `1/(1/(x+y))`, `(x+y)/(1/(x+y))`, …) and 200 random ones of depth 2 to 4 over `x`, `y`, `sin(x)` and the numerals $`0, \pm1, 2`$, with no division by a term that can be zero. Each is read into `SymbolicTerm(Integer, B)` and into $`B`$ plus one group, and the forms are compared. Number of terms whose forms differ:

  | $`B`$ (each with `commutativity`, `associativity`, `identities`, `numerals`) | + `annihilation` | + `involutions` |
  |---|---|---|
  | nothing more (P3/M3) | 23 (`0*x`: `0*x` vs `0`) | 84 (`-(-x)`: `-(-(x))` vs `x`) |
  | `linear` | 0 | 55 (`1/(1/x)` vs `x`) |
  | `powers` | 0 | 79 (`-(-x)`) |
  | `powers`, `quotients` | 0 | 35 (`-(-x)`) |
  | `linear`, `powers` | 0 | 55 (`1/(1/x)`) |
  | `linear`, `powers`, `quotients` | 0 | 0 |
  | `linear`, `powers`, `ring` | 0 | 55 (`1/(1/x)`) |
  | `linear`, `powers`, `quotients`, `ring`, `field` | 0 | 0 |

  For `linear` and `quotients` this follows from the rules (spec §3.4): `linear` contains $`0\cdot x \to 0`$ and gives $`-(-x) = (-1)\cdot((-1)\cdot x) = x`$, and `quotients` gives $`1/(1/x) = (x^{-1})^{-1} = x`$. For `powers` it does not: see the finding below.

## Finding: `powers` collapses $`0\cdot x`$ without `annihilation`

Under `[commutativity, associativity, identities, numerals, powers]`, `0*x`, `x*0`, `0*x*y` and `(0*x)^2` all have the form `0`, and so does `0*x` with `quotients` added (`powers-annihilation-check`). No rule of `powers` or `quotients` in spec §3.4 rewrites $`0\cdot x`$, and the Lean plan (§5.6) takes the free algebra of M4 to be $`\mathbb{Q} \times`$ power products, where $`0\cdot x \neq 0`$, and excludes `annihilation` from M4 and M5 because it "changes the free algebra". So for these two rungs the Spad normaliser identifies more than $`=_A`$, and (N1) fails: $`N_A(0\cdot x) = 0`$ but $`0\cdot x \neq_A 0`$. Values are unaffected, since $`0\cdot x`$ and $`0`$ have the same value. The flat theorems R3/R6 for M4 and M5 are about the free algebra, not the Spad code, so no proved theorem is wrong.

This is a defect on `main`, independent of the names. It is left to a decision of its own (0017): either `powers` gets the rule $`0\cdot x \to 0`$ in the spec and Lean (then `annihilation` is redundant with `powers` by the rules), or the normaliser keeps $`0\cdot x`$ under `powers` without `annihilation`. Until then the warning below names `powers` only as the code behaves.

## Options

1. **Keep `SymbolicExpression(R)` as a real one-argument domain** beside `GeneralSymbolicExpression(R, A)`. Fixes defect 1, keeps two names and a second copy of the domain, does nothing for (3).
2. **One constructor of each design, `A : List Symbol`, presets as names in the list, one spelling for each set, and a warning for redundant groups** (proposed).
3. As 2, with the parameter `Union(Symbol, List Symbol)`, so `SymbolicExpression(Integer, basic)` needs no brackets. Saves two characters, uses an unusual parameter type untested under the `)lib` COSIG bug, and gives each preset two spellings again.
4. As 2, with each group implying the groups it requires, so `[field]` means the Field rung. Shorter lists without presets, but it reverses decision 0009 for every group, and the shortest spelling of a set is harder to state.

## Proposal

Option 2.

**Names.**

| Constructor | Abbreviation | File | Was |
|---|---|---|---|
| `Symbolic(R, A)` | `SYMB` | `src/algebra/symbolic.spad` | `SymbolicTerm(R, A)`, `SYMTERM`, `symterm.spad` |
| `SymbolicExpression(R, A)` | `SYMEXPR` | `src/algebra/symexpr.spad` | `GeneralSymbolicExpression(R, A)`, `GSEXPR`, `gsexpr.spad` |
| `SymbolicEvaluation(R, A, D)` | `SYMEVAL` | `symbolic.spad` | `SymbolicTermFunctions2(R, A, D)`, `SYMTF2` |
| `SymbolicNumeral(R)`, `SymbolicTermOrder`, `SymbolicAxiomGroups`, `InputFormEvaluation` | `SYMNUM`, `SYMORD`, `SYMGRP`, `INFEVAL` | `symexpr.spad` | unchanged |

`SymbolicExpression(R)`, abbreviation `SEXPR`, is deleted. Tests move to `src/input/symbolic.input` and `src/input/symexpr.input`, with `make check-symbolic` and `make check-symexpr`. `SymbolicTermOrder` keeps its name: it is the term order $`\prec`$ of §3.5, on terms of both constructors.

The pair reads as the spec's two equalities: `Symbolic(R, A)` is equality modulo $`A`$, and `SymbolicExpression(R, A)` is equality of values in `Expression R`, written with the normal forms of $`A`$. `Symbolic` was also the name of the 2017 domain, which decision 0009 retired; the new `Symbolic` is its successor, minus the `FunctionSpace` it could not honestly claim (decision 0001).

**Presets.** Names that may appear in $`A`$ and stand for a set of groups. None contains a redundant group:

| Preset | Groups | Rung |
|---|---|---|
| `basic` (question 1) | `identities`, `annihilation`, `involutions`, `numerals` | $`A_P`$ (§4.1): remove identity elements, zero factors, double negations and reciprocals, and evaluate numerals; nothing is reordered |
| `polynomial` | `identities`, `numerals`, `associativity`, `commutativity`, `linear`, `powers`, `ring` | Ring: the axioms of a commutative ring with numerals |
| `rational` | those of `polynomial`, and `quotients`, `field` | Field: reduced fractions |

So the old `SymbolicExpression(Integer)` is `SymbolicExpression(Integer, [basic])`, and terms modulo the commutative-ring axioms are `Symbolic(Integer, [polynomial])`. `polynomial` leaves out `involutions` because $`1/(1/x) \to x`$ is not an axiom of a commutative ring; `[polynomial, involutions]` adds it. This amends decision 0009 ("requirements are listed, not implied") for presets only. The name `Expression` is not used: it is a constructor name, so it would need quoting, and it would suggest the equality of `Expression R`, which no axiom set reaches (§3.4, linking axioms).

**One spelling for each set.** Let $`S`$ be the groups of $`A`$ with its presets expanded. The *canonical spelling* of $`S`$ is the presets contained in $`S`$ that are maximal among them (`rational` absorbs `polynomial`), in the order `basic`, `polynomial`, `rational`, followed by the groups of $`S`$ that none of those presets contains, in the order of the vocabulary (§3.4 table). Both constructors reject, at instantiation, an admissible $`A`$ that is not the canonical spelling of its set, with an error naming the canonical spelling. Admissibility (decision 0009) is checked on $`S`$, as now. `[]` stays the empty set (P0/M0).

**Redundant groups.** A group of $`S`$ is *redundant* if the other groups of $`S`$ already identify every pair of terms it identifies. The constructor creates the domain and prints a warning, once, when it is instantiated:

- `annihilation` is redundant if $`S`$ contains `linear` (by the rule $`0\cdot x \to 0`$ of `linear`), or `powers` (as the code behaves; see the finding);
- `involutions` is redundant if $`S`$ contains both `linear` and `quotients`.

No other group can be redundant: `identities`, `numerals`, `associativity` and `commutativity` are required by every rung above P3/M3, and `ring` and `field` are each required by a rung. The two conditions are lemmas for the spec (§3.4) and for Lean (plan part 3), with the probe above as their regression test.

## Consequences

- Defect 1 disappears: there is no alias. Known issue 1 of the tutorial and `docs/tutorial/known-issue-*.input` are retired (kept in history); the upstream report on aliases of `Expression Integer` is unaffected.
- Users write a macro for a short local name, as in the tutorial: `SE ==> SymbolicExpression(Integer, [basic])`. FriCAS has no default arguments, so there is no one-argument form.
- A redundant group makes a domain distinct from, but with the same terms as, the one without it; the warning says so, and does not stop the user.
- Code: the renames in both `.spad` files, both `.input` files, `Makefile`, `lean/crosscheck/*.spad`; `SymbolicAxiomGroups` gains `presets`, `expand`, `canonical` and `redundant`, and `checkGroups` the spelling check and the warnings. New tests: the expansion of each preset, must-fail tests for a non-canonical spelling of each preset and for an unsorted list, and the redundancy probe as a recorded test (both conditions, and `xftest` cases where a group is not redundant). Existing tests that write $`A_P`$ out in full use `[basic]`.
- Docs: spec §3.2, §3.3, §3.4 (presets, spelling, redundancy), §5; ORIENTATION, GLOSSARY, README, INDEX, the plans; the tutorial is regenerated from new runs. Decision records keep the names of their date. The Lean files mention `GeneralSymbolicExpression` and `SymbolicTerm` only in comments; no theorem changes.

## Questions for Bill

1. **The name of $`A_P`$'s preset.** You found `presentation` unclear without explanation. The four groups only remove or evaluate: identity elements, zero factors, double negations and reciprocals, numerals; they never reorder. Candidates: `basic` (used above), `elementary`, `trivial` (as in "trivial simplifications"), `cleanup`.
2. **The finding on `powers`**: should $`0\cdot x \to 0`$ become a rule of `powers` (spec, Lean M4/M5 free algebras with an absorbing zero), or should the normaliser stop collapsing it? I'd write that up as decision 0017, before the rename is implemented, so the warning rule is stated once.

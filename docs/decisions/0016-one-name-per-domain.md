# 0016. One name per domain: `SymbolicExpression(R, A)`, presets, and one spelling for each axiom set

- Status: Proposed
- Date: 2026-12-11
- Decided by:
- Spec: §3.3 (name), §3.4 (axiom groups, admissible sets), §5; amends decisions [0006](0006-name.md), [0007](0007-symbolic-hidden-rewrites.md) and [0009](0009-symbolic-term-groups.md)

## Context

Before a first release the package should have names that are short, consistent, and do not hide a second domain. Three problems:

1. **The extra domain.** `SymbolicExpression(R)` is a bare alias: its implementation is `GeneralSymbolicExpression(R, [identities, annihilation, involutions, numerals])` and nothing else (decision 0007). In some sessions it gives wrong integrals and sums, depending on what the session did first (tutorial, known issue 1: $`\int 1/(x^2+1)\,dx = 0`$, $`\sum_{x=1}^{10} x = 100`$). The kernels are cached under two domains that compare unequal across the alias. Making it a domain of its own fixed it (2026-11-30). The same mechanism in plain FriCAS is the upstream report in [`docs/upstream/alias-kernel-cache`](../upstream/alias-kernel-cache/README.md).
2. **The names.** `GeneralSymbolicExpression` is long, and "General" suggests a more general version of a simpler domain, which after (1) need not exist. Decision 0006 already flagged the name for review.
3. **Spellings.** FriCAS identifies a domain by its arguments as written, so `[identities, numerals]` and `[numerals, identities]` are two domains that do not interoperate, though they have the same axioms. A long list such as $`A_P`$ is also tedious to write and to read in every `Type:` line.

Bill proposed (2026-11-30): rename the domain to `SymbolicExpression`, and add names in the axiom list that stand for well-behaved collections of groups.

## Checks (FriCAS 1.4.0, release, 2026-12-11)

- **One constructor per name.** After loading a two-argument `PresetToy(R, A)` and a one-argument `PresetToy(R)`, the later one replaces the earlier: `PresetToy(Integer)` then fails with "takes 2 arguments" (run `sexpr-rename-two-arities`). So `SymbolicExpression(R)` cannot coexist with `SymbolicExpression(R, A)`: the rename removes the one-argument form, it does not keep it beside the other.
- **Names free.** `SYMEXPR`, `SYMTERM` and `SYMEVAL` are free, and there is no constructor named `Symbolic…` (`sexpr-rename-names-free`, `sexpr-rename-functions2-convention`).
- **The rename removes defect 1.** `gsexpr.spad` at `main` `73bb9b7`, with the alias deleted, `GeneralSymbolicExpression` renamed `SymbolicExpression` and the abbreviation `SYMEXPR`, compiles (`sexpr-rename-compile`). In fresh sessions, with integrals first and with sums first, `integrate(1/(x^2+1), 'x)` is `atan(x)`, `integrate(1/(x^2+2), 'x)` is `atan((x*nthRoot(2, 2))/2)/nthRoot(2, 2)`, `sum(x, 'x=1..10)` is `55` and `sum(x, 'x)` is `(x-1)*(1/2+1/2*(x-1))` (runs `sexpr-rename-defect1-integrate-first`, `sexpr-rename-defect1-sum-first`).
- **Presets in a `List Symbol` work** in a toy domain that expands them and rejects other spellings at instantiation (`sexpr-rename-preset-toy1`, `-toy2`, `-toy4`): `PresetToy(Integer, [presentation])` and `PresetToy(Integer, ['presentation])` are the same domain and print as `PresetToy(Integer, [presentation])`; `[commutativity, presentation]` is rejected with "write the axiom groups as [presentation,commutativity]", and the four groups of $`A_P`$ written out with "write the axiom groups as [presentation]". As for the group names today, a user variable named `presentation` breaks the unquoted form ("Cannot convert … List(Polynomial(Integer)) to List(Symbol)"); `'presentation` still works.

## Options

1. **Keep `SymbolicExpression(R)` as a real one-argument domain** beside `GeneralSymbolicExpression(R, A)`. This fixes defect 1 but keeps two names and a second copy of the domain, and does nothing for (3).
2. **One constructor `SymbolicExpression(R, A)`, `A : List Symbol`, with presets as names in the list, and one spelling for each set** (proposed).
3. As 2, but with the parameter `Union(Symbol, List Symbol)`, so that `SymbolicExpression(Integer, presentation)` needs no brackets. This saves two characters at the price of an unusual parameter type, untested under the `)lib` COSIG bug, and gives every preset two spellings again, `presentation` and `[presentation]`.
4. As 2, but with each group name implying the groups it requires, so `[field]` means the whole Field rung. This shortens lists without presets, but reverses decision 0009 for every group, not only for named collections, and the shortest spelling of a set is harder to state.

## Proposal

Option 2.

**Names.**

| Constructor | Abbreviation | File | Was |
|---|---|---|---|
| `SymbolicExpression(R, A)` | `SYMEXPR` | `src/algebra/symexpr.spad` | `GeneralSymbolicExpression(R, A)`, `GSEXPR`, `gsexpr.spad` |
| `SymbolicTerm(R, A)` | `SYMTERM` | `src/algebra/symterm.spad` | unchanged |
| `SymbolicNumeral(R)`, `SymbolicTermOrder`, `SymbolicAxiomGroups`, `InputFormEvaluation` | `SYMNUM`, `SYMORD`, `SYMGRP`, `INFEVAL` | `symexpr.spad` | unchanged |
| `SymbolicTermFunctions2(R, A, D)` | `SYMTF2` | `symterm.spad` | see question 3 |

`SymbolicExpression(R)`, abbreviation `SEXPR`, is deleted. Tests move to `src/input/symexpr.input` and `make check-symexpr`. The abbreviation prefix `SYM` and the file names then match the constructor names.

**Presets.** Names that may appear in $`A`$ and stand for a set of groups. They form a chain, each containing the one before:

| Preset | Groups | Rung |
|---|---|---|
| `presentation` | `identities`, `annihilation`, `involutions`, `numerals` | $`A_P`$ (§4.1) |
| `polynomial` | those of `presentation`, and `associativity`, `commutativity`, `linear`, `powers`, `ring` | Ring |
| `rational` | those of `polynomial`, and `quotients`, `field` | Field |

So the old `SymbolicExpression(Integer)` is `SymbolicExpression(Integer, [presentation])`, and terms modulo the axioms of a commutative ring are `SymbolicTerm(Integer, [polynomial])`. This amends decision 0009 ("requirements are listed, not implied") for presets only: a preset is a deliberate abbreviation, and the spec lists what each contains. The name `Expression` is not used as a preset: it is a constructor name, so it would need quoting, and it would suggest the equality of `Expression R`, which no axiom set reaches (§3.4, linking axioms).

**One spelling for each set.** Let $`S`$ be the set of groups of $`A`$ with its presets expanded. The *canonical spelling* of $`S`$ is the largest preset contained in $`S`$, if any, followed by the other groups of $`S`$ in the order of the vocabulary (spec §3.4 table); with no preset contained in $`S`$, the groups of $`S`$ in that order. Both constructors reject, at instantiation, an admissible $`A`$ that is not the canonical spelling of its set, with an error naming the canonical spelling. Admissibility (decision 0009) is checked on $`S`$, as now. `[]` stays the empty set (P0/M0).

## Consequences

- Defect 1 disappears: there is no alias left. Known issue 1 of the tutorial and `docs/tutorial/known-issue-*.input` are retired (kept in history); the upstream report on aliases of `Expression Integer` is unaffected.
- Users write a macro for a short local name, as in the tutorial: `SE ==> SymbolicExpression(Integer, [presentation])`. FriCAS has no default arguments, so there is no one-argument form.
- Code: rename in `gsexpr.spad` → `symexpr.spad`, `symterm.spad`, the two `.input` files and `Makefile`; `SymbolicAxiomGroups` gains `presets`, `expand` and `canonical`, and `checkGroups` the spelling check; must-fail tests for a non-canonical spelling of each preset and for an unsorted list. Existing tests that write $`A_P`$ out in full must use `[presentation]`.
- Docs: spec §3.3 title and text, §3.4 (presets, canonical spelling), §5; ORIENTATION, GLOSSARY, README, INDEX, the plans; the tutorial is regenerated from new runs. Decision records keep the names of their date. The Lean files mention `GeneralSymbolicExpression` only in comments and in the cross-check Spad files; those are updated, and no theorem changes.
- The old name `SymbolicExpression` of the 2017 domain (retired, decision 0009) is reused for a different domain. Old fricas-devel links point to the 2017 branch, so the README says which is which.

## Questions for Bill

1. The preset names `presentation`, `polynomial`, `rational`, and whether these three are the right collections. A preset for P4 + M4 or P4 + M5 without `ring` could be added later without changing anything else.
2. Whether `annihilation` and `involutions` change any normal form once `linear` (and `quotients`) are present. If they do not, `polynomial` with and without them would be two domains with the same terms. Not yet tested; I would test it with the implementation, and either drop such groups from the canonical spelling or keep them in the presets as above.
3. `SymbolicTermFunctions2(R, A, D)`. In FriCAS a `…Functions2(R, S)` package lifts a map `R -> S` to the domain constructor, for example `map : ((R -> S), Expression(R)) -> Expression(S)` in `ExpressionFunctions2`. Ours evaluates a term in a ring `D` by a map of the symbols. `SymbolicTermEvaluation(R, A, D)`, abbreviation `SYMEVAL` (free), would say what it does. Rename now, or leave it?

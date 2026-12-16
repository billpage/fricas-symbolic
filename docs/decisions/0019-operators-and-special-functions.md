# 0019. The operators of `SymbolicExpression` are its own, and it exports the special functions

- Status: Accepted
- Date: 2026-12-15
- Decided by: Bill Page, 2026-12-15
- Spec: Realisation §1 (new paragraphs "Operators and kernels" and "Special functions"); new label (K). The spec itself does not change: §4.3 already defines the semantic primitives through the value.

## Context

Two defects of `SymbolicExpression(R, A)` in v0.1.0, both found on 2026-12-15. The analysis is in the note [Kernels and operators of `SymbolicExpression`](../notes/2026-12-15-kernels-and-operators.md); this record keeps the decision and its evidence.

**1. Some kernels stop FriCAS.** Kernels whose operator is `nthRoot`, `summation`, `%diff` or `rootOf` stop with a Lisp error of the form `The value #(... |%lift| ...) is not of type CONS`. For `nthRoot`, `summation` and `%diff` this happens when the kernel is displayed or converted to `InputForm`. For two `rootOf` kernels it happens in the computation itself: `kernels(a + b)` and `numer(a + b)` (runs `20261215-152526-kernel-note-survey2`, `20261215-152512-kernel-note-survey`).

The cause: FriCAS gives each function space its own copy of an operator, and the packages over a function space $`F`$ put functions typed for $`F`$ on that copy, under six property keys (`%specialDisp`, `%specialInput`, `%specialEqual`, read by `Kernel F`; `%specialDiff`, `%eval`, `%diff`, read by library packages over $`F`$). `SymbolicExpression` used the copies of `Expression R` in its own kernels, so `Kernel %` called functions written for `Expression R` with arguments of `SymbolicExpression`.

**2. Special functions leave the domain.** `SymbolicExpression` exported neither `LiouvillianFunctionCategory` (`erf`, `Ei`, `li`, …) nor `SpecialFunctionCategory` (`abs`, `Gamma`, `besselJ`, … 68 operations), which `Expression R` exports. For `x` in `SymbolicExpression(Integer, [basic])`, the interpreter therefore built `abs(x)` in `Expression(SymbolicExpression(Integer, [basic]))`, where `x` is a constant coefficient, not a variable. The answers were wrong without any error (run `20261215-162025-special-functions-tower`):

| | In the tower | Right |
|---|---|---|
| `D(abs(x), 'x)` | `0` | `abs(x)/x` |
| `D(Gamma(x), 'x)` | `0` | `Gamma(x)*digamma(x)` |
| `D(abs(x) + x^2, 'x)` | `0` | `(abs(x)+2*x^2)/x` |
| `eval(abs(x), x = -2)` | `abs(x)` | `2` |
| `eval(Gamma(x), x = 3)` | `Gamma(x)` | `2` |

In the tower there is no `form` and no `check`, `integrate(abs(x)*x, 'x)` finds no operation, and there is no way back into `SymbolicExpression`. This is the situation of decision 0018 (one name at two levels), outside its reach, because `Expression R` accepts any `R`.

## Options

For defect 1 (the note's §3 sets them out in full):

1. **Twins whose functions go through the value.** For each operator of `Expression R` that carries one of the six keys, `SymbolicExpression` keeps a copy, its *twin*, whose functions are those of `Expression R` conjugated by the value: the arguments are replaced by their values, the function of `Expression R` is applied, and a result in `Expression R` is lifted. The kernels of `%` use the twins; an operator passed to `Expression R` is the original. Operators without such functions are their own twins.
2. **Operators from FriCAS's packages over `%`**, as `Expression R` gets them. Rejected: those functions would build written forms by rules the package does not control (G1, G3), and every package must be instantiable over `%`.
3. **Strip the functions.** Rejected: `BasicOperator`'s `=` compares the sets of property keys, so a stripped copy is not `=` to the operator of `Expression R`, and kernels differing only in a bound variable would no longer be identified.

For defect 2:

1. **Export both categories, each operation through the value**: an operator node whose value is the function in `Expression R`, as `sin` is now. `hypergeometricF` and `meijerG`, whose arguments include lists, are computed on the values and lifted.
2. **Refuse `Expression(SymbolicExpression …)`.** Not possible: the tower is built by `Expression R`, a FriCAS domain.

## Decision

Option 1 for each defect.

**Operators and kernels.** `liftK` and `lowerK` are mutually inverse bijections between the kernels of `%` and those of `Expression R`, and they commute with what an operator's functions do: displaying a kernel, converting it to `InputForm`, comparing it in the kernel cache, evaluating, differentiating. The exported `operator` returns the twin, so a library package over `SymbolicExpression` gets functions on `SymbolicExpression`.

**Special functions.** `SymbolicExpression` exports `LiouvillianFunctionCategory` and `SpecialFunctionCategory`. Each operation builds an operator node, `f(x)` with the written operands, whose value is `f` applied to the values in `Expression R`. Both evaluators of written forms (`check`'s, and `InputFormEvaluation`) read the list arguments of `hypergeometricF` and `meijerG`, written `(construct …)`.

The prototype is branch `claude/decision-0019-prototype` (`549aac8`), changing only `src/algebra/symexpr.spad`:

- **Kernels** (run `20261215-152806-twins-probe`): all the cases of defect 1 work. The kernels display as `sqrt(x)`, `sqrt(2)`, `sum(x, x)`, `prime(f, 1)(x)`. `kernels(a + b)` is `[b, a]` and `numer(a + b)` is `b+a` for two `rootOf` kernels. Lowering the kernels of `a + b` gives exactly `kernels value(a + b)`. The twin of `nthRoot` is `=` to `Expression Integer`'s, and `evaluate` and `derivative` on a twin act on `SymbolicExpression`.
- **Special functions** (runs `20261215-162418-d0019-proto-probe`, `20261215-162710-d0019-proto-checks5`): every row of the table above now gives the right answer in `SymbolicExpression(Integer, [basic])`, with `check` true: `abs(x)` has form `(abs x)`, `D(abs(x) + x^2, 'x)` is `(abs(x)+2*x^2)/x`, and `eval(abs(x), x = -2)` is `abs(-2)`, whose value is `2`, the written form following (Sub). `integrate(exp(-x^2), 'x)` gives `(erf(x)*nthRoot(%pi, 2))/2` with `check` true. `hypergeometricF([1, 2], [3], x)` and `meijerG` pass `check`, also after `D`, and read back into `Symbolic(Integer, [polynomial])`.
- **Every export is implemented**: the check of `docs/runs/exports.input` finds 345 exported signatures with a true condition for `Integer` (342 for `Float` and `DoubleFloat`), none missing. It first found six that a generator had skipped (run `20261215-162424-d0019-proto-checks`), which is what it is for.
- `make check`: 261 and 415 tests, 0 unexpected failures or passes (run `20261215-162710-d0019-proto-checks5`).

## Consequences

- Implemented on branch `claude/decision-0019-impl`, changing `src/algebra/symexpr.spad` and `src/input/symexpr.input`. Two things beyond the prototype:
  - Both evaluators of written forms (`check`'s and `InputFormEvaluation`) choose `Gamma`, `Beta` and `ellipticE` by their number of arguments. `CommonOperators` gives the first operator of a name, so `check` of `Beta(x, y, 2)`, `Gamma(x, y)` or `ellipticE(x, y)` stopped with "Wrong number of arguments" (run `20261215-220030-d0019-impl-probe-failures`). These are the only names of `CommonOperators` with two arities.
  - A survey of every operator of `CommonOperators` that `Expression Integer` uses found 22 property keys (run `20261215-215834-d0019-keys-survey3`). Besides the six that the twins wrap there are 16 others: the markers `%alg`, `%dummyVar`, `any`, `linear`, `elem`, `trig`, `rtrig`, `htrig`, `prim`, `comb`, `special`, `odd` and `even`, and three functions that do not depend on $`F`$ (`%display` on `OutputForm`, `%input` on `InputForm`, `%diffDisp` on `OutputForm`, set for `hypergeometricF` and `meijerG`). The twins copy those as they are.
- `make check`: 298 and 415 tests, 0 unexpected failures or passes (run `20261215-220112-d0019-impl-make-check2`). The new tests run against `main`'s code fail 28 times: 9 of the 13 in "(K)" and 19 of the 21 for special functions (run `20261215-220138-d0019-tests-against-main`). The guard, given a list without `%diffDisp`, names it (same run).
- FriCAS's unit-test package compares the two sides of `testEquals` by `InputForm`, which for `SymbolicExpression` is the written form; tests that mean equality of values use `testTrue` with `=`.
- Realisation §1 gains two paragraphs, "Operators and kernels" and "Special functions", and the INDEX a label (K) for the correspondence of kernels.
- Tests, in `src/input/symexpr.input`:
  - A testcase "(K): the kernels of `%` and their operator functions correspond to those of the value (Realisation §1, decision 0019)". It covers display and `InputForm` of `nthRoot`, `summation`, `%diff` and `integral` kernels; `kernels` and `numer` with two `rootOf` kernels; lowered kernels equal to the value's kernels; and a twin `=` to the operator of `Expression R`.
  - A testcase "(K) guard": every property key on the operators of `Expression Integer` is one of the 22 known ones, so that a key added by a later FriCAS fails a test instead of a computation; each of the six wrapped keys occurs; and the twin of every operator is `=` to the original.
  - A testcase "special functions stay in the domain (Realisation §1, decision 0019)" with the rows of the table above, other arities (`Beta`, `Gamma(x, y)`, `ellipticE`, `legendreP`, `jacobiP`), `erf` and its derivative, `hypergeometricF` and `meijerG` with `check`, and the type of `abs(x)`.
- `docs/runs/exports.out` is recorded again; the counts change from 260 to 345.
- Limits:
  - The six keys are those of FriCAS 1.4.0; the key guard watches for others.
  - A function that a user sets on a user operator is shared by both domains, as now, because a user operator is its own twin. That keeps its pattern-matching assertions.
- Not in this decision: a lifted square root is written `(nthRoot 2 2)` rather than `(sqrt 2)` (the note's §5); `lift` could write `(sqrt a)` when the index is 2.

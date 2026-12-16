# Problems found in FriCAS

Defects and limitations of FriCAS itself, found while building fricas-symbolic. Each is independent of this package, unless noted. The list is meant as the starting point for fixing them upstream.

How such work goes (project rules): one problem per branch and pull request, based on current upstream `master`, in upstream's style, with a test in `src/input/` where upstream would expect one and a `ChangeLog` entry. A change to core algebra or to the language goes to fricas-devel for discussion before any code. Bill opens the pull requests and posts to the list.

Status as of 2026-12-16.

## Summary

| # | Problem | Kind | Status |
|---|---|---|---|
| 1 | [TeX output of special characters in symbols](#1-tex-output-of-special-characters-in-symbols) | bug | Pull request open; Waldek Hebisch: "For me looks OK" (2026-12-14) |
| 2 | [Missing factorization exports](#2-missing-factorization-exports) | bug | Fix ready on fricas-dev, pull request not yet opened |
| 3 | [Kernels of an alias of `Expression Integer`](#3-kernels-of-an-alias-of-expression-integer) | bug | Draft report for fricas-devel |
| 4 | [Constructor signatures depend on `)lib` order](#4-constructor-signatures-depend-on-lib-order) | bug | Minimal repro exists, not in this repo |
| 5 | [`)compile` and `)lib` reset the output format](#5-compile-and-lib-reset-the-output-format) | bug | Noted only |
| 6 | [No compiler warning for a missing export](#6-no-compiler-warning-for-a-missing-export) | missing warning | Noted only |
| 7 | [Categories that depend on a parameter's value](#7-categories-that-depend-on-a-parameters-value) | language limitation | Worked around (free algebra plus `eval`) |

## The problems

### 1. TeX output of special characters in symbols

`TexFormat` escapes only `_` in symbols, so `^ & # $ % ~ { } \` give invalid TeX; `latex('^)` is `"^"`.

- **Seen on:** 1.4.0, master.
- **Evidence:** [fricas/fricas#252](https://github.com/fricas/fricas/pull/252).
- **Next step:** Wait for the commit upstream.

### 2. Missing factorization exports

The category `PolynomialFactorizationExplicit` exports `squareFreePolynomial` and `factorSquareFreePolynomial`, but has no default for them, and several of its domains do not implement them:

| Domain | `squareFreePolynomial` | `factorSquareFreePolynomial` |
|---|---|---|
| `Expression R`, `AlgebraicNumber`, `SimpleAlgebraicExtension` | missing | missing |
| `Fraction`, `Polynomial`, `Complex` | missing | present |

This is visible without calling them directly: `factor(y^2 - x^2)` in `UP('y, UP('x, EXPR INT))` stops with "factorSquareFreePolynomial … is missing from domain Expression(Integer)", and likewise over `AlgebraicNumber` and `SimpleAlgebraicExtension`.

- **Seen on:** 1.4.0; `master` at `33e2f42` (2026-12-15).
- **Evidence:** runs `20261216-111052-expr-pfe-repro`, `20261216-111124-pfe-missing-survey` and `20261216-111150-pfe-user-visible`; first found in [`docs/runs/exports.out`](../runs/exports.out), section `control`. Ralf Hemmecke reported the missing `squareFreePolynomial` of `Fraction Integer` on fricas-devel ("bugs connected to PolynomialFactorizationExplicit", 2019-12-10); Waldek Hebisch answered that parts of this machinery are still unimplemented.
- **Fix:** two defaults in the category (`src/algebra/catdef.spad`), `squareFree(p)$P` and `factorPolynomial(p)`, on branch [`claude/upstream-pfe-defaults`](https://github.com/billpage/fricas-dev/tree/claude/upstream-pfe-defaults) of fricas-dev (`6eb8593`), with a test in `bugs2026.input`. The 10 new tests fail on `master` and pass with the fix; the outputs of the test suite and the example inputs (172 files) are otherwise the same on both builds.
- **Next step:** Bill opens the pull request.

### 3. Kernels of an alias of `Expression Integer`

A domain defined as an alias of `Expression Integer` (`Implementation ==> Expression Integer`) makes `Expression Integer` return the alias's kernels, and wrong integrals.

- **Seen on:** 1.4.0, master build of 2026-11-24.
- **Evidence:** [`alias-kernel-cache/`](alias-kernel-cache/README.md): report, `.spad`, repro and unit test.
- **Next step:** Bill posts it; the questions in the report decide whether a fix is wanted.

### 4. Constructor signatures depend on `)lib` order

`)lib` computes constructor signatures (COSIG) in load order, and `)lib )dir` loads in reverse alphabetical order; a domain whose argument's category is loaded later gets `NIL`, so its types print as `(error "Bad value")` and declarations fail. Workaround: `)lib` twice.

- **Seen on:** 1.4.0.
- **Evidence:** Runs `ASUS-20261124-193719-cosig-repro4` and `…-cosig-lib-order`; cause in `set_dbstruct` / `compute_cosig`.
- **Next step:** Put the repro here as a report; check on current `master`.

### 5. `)compile` and `)lib` reset the output format

`)compile` and `)lib` reset the `Format1D` output format set by `setFormat!$JFriCASSupport`, probably by instantiating `JFriCASSupport` again.

- **Seen on:** 1.4.0.
- **Evidence:** Seen in the run tool, which re-applies the format after each system command, and in the jFriCAS notebook's set-up cells.
- **Next step:** Make a repro in a bare session; check on `master`.

### 6. No compiler warning for a missing export

The Spad compiler accepts a domain that leaves an export of its categories without an implementation or default; the call then fails at run time with "The function … is missing".

- **Seen on:** 1.4.0.
- **Evidence:** Pull request #59 of this repo: nine such exports of `SymbolicExpression` compiled without a warning; [`docs/runs/exports.input`](../runs/exports.input) finds them afterwards.
- **Next step:** Ask on fricas-devel whether the compiler, or a library check like `exports.input`, should report them.

### 7. Categories that depend on a parameter's value

A category that depends on the value of a domain parameter, such as `if member?('ring, A) then CommutativeRing`, fails with `System error: formatInfo`.

- **Seen on:** 1.4.0.
- **Evidence:** [Decision 0011](../decisions/0011-bridge-by-evaluation.md).
- **Next step:** Minimal repro; ask on fricas-devel whether it is meant to work.

## Not FriCAS problems

Things that looked like FriCAS defects and are not, kept so they are not reported by mistake:

- `operator('Beta)$CommonOperators` gives the 2-argument `Beta`; the 3-argument one is a separate operator named `Beta3` internally (likewise `Gamma` and `ellipticE`). FriCAS's own `InputForm` round trip of `Beta(x, y, z)` works (run `20261216-092859-upstream-arity-roundtrip`). Code that rebuilds an operator from its name must choose by the number of arguments, as decision 0019 does.
- `is?(k, operator('nthRoot)$CommonOperators)` is `false` for a kernel of `Expression Integer`: `CommonOperators` hands out a fresh copy without the properties that the packages add, and `BasicOperator`'s `=` compares the sets of property keys (run `20261215-152834-twins-controls`).
- `testEquals` of FriCAS's unit-test package compares the two sides by `InputForm` when the domain has `ConvertibleTo InputForm`. That is documented behaviour; for `SymbolicExpression` it compares written forms, so tests of value equality use `testTrue` with `=`.
- Each function space has its own copies of the operators, with functions typed for it; a domain that uses another domain's copies in its own kernels breaks. That is FriCAS's design, and the reason for decision 0019.

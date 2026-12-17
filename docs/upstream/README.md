# Problems found in FriCAS

Defects and limitations of FriCAS itself, found while building fricas-symbolic. Each is independent of this package, unless noted. The list is meant as the starting point for fixing them upstream.

How such work goes (project rules): one problem per branch and pull request, based on current upstream `master`, in upstream's style, with a test in `src/input/` where upstream would expect one and a `ChangeLog` entry. A change to core algebra or to the language goes to fricas-devel for discussion before any code. Bill opens the pull requests and posts to the list.

Status as of 2026-12-16.

## Summary

| # | Problem | Kind | Status |
|---|---|---|---|
| 1 | [TeX output of special characters in symbols](#1-tex-output-of-special-characters-in-symbols) | bug | Pull request open; Waldek Hebisch: "For me looks OK" (2026-12-14) |
| 2 | [Missing factorization exports](#2-missing-factorization-exports) | bug | Pull request open (2026-12-16) |
| 3 | [Kernels of an alias of `Expression Integer`](#3-kernels-of-an-alias-of-expression-integer) | bug | Draft report for fricas-devel |
| 4 | [Constructor signatures depend on `)lib` order](#4-constructor-signatures-depend-on-lib-order) | bug | Fix ready on fricas-dev, pull request not yet opened |
| 5 | [`)compile` and `)lib` reset the output format](#5-compile-and-lib-reset-the-output-format) | bug | Noted only |
| 6 | [No compiler warning for a missing export](#6-no-compiler-warning-for-a-missing-export) | missing warning | Noted only |
| 7 | [Categories that depend on a parameter's value](#7-categories-that-depend-on-a-parameters-value) | language limitation | Worked around (free algebra plus `eval`) |
| 8 | [Operations of Aldor constructors are not indexed](#8-operations-of-aldor-constructors-are-not-indexed) (Aldor) | bug | Cause found, not reported |
| 9 | [Aldor categories cannot be loaded](#9-aldor-categories-cannot-be-loaded) (Aldor) | bug | Fix ready on fricas-dev, pull request not yet opened |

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
- **Next step:** wait for review upstream.

### 3. Kernels of an alias of `Expression Integer`

A domain defined as an alias of `Expression Integer` (`Implementation ==> Expression Integer`) makes `Expression Integer` return the alias's kernels, and wrong integrals.

- **Seen on:** 1.4.0, master build of 2026-11-24.
- **Evidence:** [`alias-kernel-cache/`](alias-kernel-cache/README.md): report, `.spad`, repro and unit test.
- **Next step:** Bill posts it; the questions in the report decide whether a fix is wanted.

### 4. Constructor signatures depend on `)lib` order

The COSIG of a constructor records which of its arguments are types. `)lib` computes it when it loads the constructor, and takes an argument for a non-type if its category is not known yet. `)lib )dir` loads in reverse alphabetical order of the abbreviations, so this happens whenever the category's abbreviation sorts before that of a domain using it. Then, for `ACat`, `BDom` and `PairDom(A : ACat, B : ACat)` in one library:

- the type prints as `PairDom((|BDom|),(|BDom|))`, and its `InputForm` contains `(error "Bad value")`, so it cannot be read back;
- an assignment that should be refused with "Cannot convert" stops with a Lisp `System error` instead.

Workaround: `)lib` twice. Building the databases is not affected, because it computes every COSIG again at the end. The current fricas-symbolic is not affected either: none of its constructors takes an argument from one of its own categories. The 2017 `sexpr.spad`, where this was found, did.

- **Seen on:** 1.4.0; `master` at `33e2f42` (2026-12-15).
- **Evidence:** [`lib-order/`](lib-order/repro.input): library and repro; on 1.4.0 runs `20261216-114505-lib-order-compile` and `20261216-114511-lib-order-repro`. Cause in `set_dbstruct` / `compute_cosig` (`src/interp/gdata.boot`).
- **Fix:** compute COSIG again after all constructors given to the command are loaded, on branch [`claude/upstream-lib-cosig`](https://github.com/billpage/fricas-dev/tree/claude/upstream-lib-cosig) of fricas-dev (`7fa6f47`), with a test in `ts_spad.input`. The test fails on `master` and passes with the fix; the outputs of the other test and example inputs (171 files) and the databases are the same on both builds, apart from timestamps. Not covered: Aldor libraries (`.asy`), and a category loaded by a later, separate `)lib` command.
- **Next step:** Bill opens the pull request.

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

## Aldor

Problems in FriCAS's interface to the [Aldor](https://github.com/aldorlang/aldor) compiler. They do not affect fricas-symbolic, which is written in Spad; they were found while adding Aldor to the FriCAS container ([billpage/fricas-docker](https://github.com/billpage/fricas-docker)).

### 8. Operations of Aldor constructors are not indexed

After `)compile` of an Aldor file, the interpreter does not find the operations of its packages and domains by name, and `)what op` does not list them, although FriCAS reports the constructor as exposed. The same package in Spad is found. With

```
#include "fricas"
APk: with { asq: Integer -> Integer } == add {
    asq(n: Integer): Integer == n*n;
}
```

`asq 3` stops with "There are no library operations named asq"; `asq(3)$APk` gives `9`.

An operation of an Aldor *domain* is still found when the domain is known from an argument or a declared type, because the interpreter then looks in that domain; a function at the top level of the file is found too. Workaround: name the constructor, `asq(3)$APk`, in nested calls as well.

- **Seen on:** 1.4.0; `master` at `33e2f42` (2026-12-15); both with Aldor `7814859a`.
- **Evidence:** run `20261216-224827-aldor-op-lookup` (1.4.0), the example above beside a Spad package; the same result on `master` in Claude's workspace.
- **Cause:** the database entry `MODEMAPS` of an Aldor constructor is empty (`OPERATIONALIST` is right), so `add_operations` (`src/interp/gdata.boot`) has nothing to index. `asMakeAlist` (`src/interp/as.boot`) builds the modemaps with `asGetExports` from the constructor's category, but in the `.asy` file that Aldor writes, a category given by `with { … }` appears as an empty `(|With|)`. The signatures are in the separate `domExports` property, which FriCAS uses only for the operation list. As a trial, `asGetExports` was made to fall back to that list when it finds nothing: `asq 3`, `)what op asq` and operations of Aldor domains then work on 1.4.0, and `asq 3` on `master`. The trial was not run against the test suite.
- **Separate symptom:** `)show APk` stops with "key not in table", with the trial too; cause not looked for. `)show` worked for an Aldor domain and for an Aldor package with a parameter.
- **Next step:** Ask on fricas-devel whether FriCAS should read `domExports` here or Aldor should write the signatures into the type; then a pull request with a test beside `aldor1.input`.

### 9. Aldor categories cannot be loaded

`)compile` of an Aldor file that defines a category stops while FriCAS loads the result, so nothing after the category in that file is usable either:

```
#include "fricas"
MapCategory: Category == with { f: Integer -> Integer };
SquareMap: MapCategory == add { f(n: Integer): Integer == n*n; }
```

stops with "The function BOOT::ASHARPMKAUTOLOADFUNCTOR is undefined". Aldor itself compiles the file without complaint. Workarounds: give the exports by `with { … }` in each constructor instead of naming a category, or define the Lisp function under its old name in the session.

- **Seen on:** 1.4.0; `master` at `33e2f42` (2026-12-15); both with Aldor `7814859a`.
- **Evidence:** run `20261216-230609-aldor-category` (1.4.0), the example above.
- **Cause:** commit `5b7d3163` (2024-03-02, "Implement part of database handling in Boot") renamed the Lisp functions that set up autoloading of Aldor constructors to `set_asharp_autoload_functor` and `set_asharp_autoload_category`. The second still calls the first by its old name (`src/interp/daase.lisp`). The three Aldor tests define no category, so they did not notice.
- **Fix:** use the new names, on branch [`claude/upstream-aldor-category`](https://github.com/billpage/fricas-dev/tree/claude/upstream-aldor-category) of fricas-dev (`1943db0`). It also corrects two such calls in `src/interp/lisplib.boot`, which run at startup only for a database that contains Aldor constructors; those two were not tested. A new test, `aldor4.input`, covers categories with and without a parameter, default implementations and `has`. Its 7 tests fail on `master` and pass with the fix; the outputs of the other 73 test inputs are the same on both builds, apart from timings and timestamps.
- **Together with problem 8:** independent of it. With this fix, operations still need the constructor's name (`f(3)$SquareMap`); with the trial change of problem 8 as well, `f 3` works.
- **Next step:** Bill opens the pull request.

### Other limitations noted

Seen while working on problems 8 and 9, on `master` with the fix of problem 9 except where noted; causes not looked for.

- **Spad code cannot use an Aldor category.** A Spad domain declared in one, or a Spad package with a parameter from one, stops in the compiler with a Lisp error ("… is not of type LIST"). A Spad package that uses an Aldor *domain* works (1.4.0, run `20261216-202216-dual-aldor`).
- **`)show` lists no operations for an Aldor category,** with the trial change of problem 8 too.
- **Automatic abbreviations collide within a file.** FriCAS derives the abbreviation of an Aldor constructor from its name, for a long name the first seven letters. It checks for a clash only with constructors already loaded, so `FirstLongDomainName` and `FirstLongDomainType` in one file both get `FIRSTLO`, which then means the last one (1.4.0; `asyAbbreviation` in `src/interp/as.boot`). A comment line `+++ Abbrev: NAME` before the constructor sets the abbreviation.
- **A failed Aldor compilation is not an error.** FriCAS prints Aldor's messages and goes on with the script, even with `)set breakmode quit` (1.4.0). The `run_fricas` tool adds a check of its own.

## Not FriCAS problems

Things that looked like FriCAS defects and are not, kept so they are not reported by mistake:

- `operator('Beta)$CommonOperators` gives the 2-argument `Beta`; the 3-argument one is a separate operator named `Beta3` internally (likewise `Gamma` and `ellipticE`). FriCAS's own `InputForm` round trip of `Beta(x, y, z)` works (run `20261216-092859-upstream-arity-roundtrip`). Code that rebuilds an operator from its name must choose by the number of arguments, as decision 0019 does.
- `is?(k, operator('nthRoot)$CommonOperators)` is `false` for a kernel of `Expression Integer`: `CommonOperators` hands out a fresh copy without the properties that the packages add, and `BasicOperator`'s `=` compares the sets of property keys (run `20261215-152834-twins-controls`).
- `testEquals` of FriCAS's unit-test package compares the two sides by `InputForm` when the domain has `ConvertibleTo InputForm`. That is documented behaviour; for `SymbolicExpression` it compares written forms, so tests of value equality use `testTrue` with `=`.
- Each function space has its own copies of the operators, with functions typed for it; a domain that uses another domain's copies in its own kernels breaks. That is FriCAS's design, and the reason for decision 0019.

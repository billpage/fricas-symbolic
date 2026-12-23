# Problems found in FriCAS

Defects and limitations of FriCAS itself, found while building fricas-symbolic. Each is independent of this package, unless noted. The list is meant as the starting point for fixing them upstream.

How such work goes (project rules): one problem per branch and pull request, based on current upstream `master`, in upstream's style, with a test in `src/input/` where upstream would expect one and a `ChangeLog` entry. A change to core algebra or to the language goes to fricas-devel for discussion before any code. Bill opens the pull requests and posts to the list.

Status as of 2026-12-22.

## Summary

| # | Problem | Kind | Status |
|---|---|---|---|
| 1 | [TeX output of special characters in symbols](#1-tex-output-of-special-characters-in-symbols) | bug | Fixed upstream (`d7676f0`, #252, 2026-12-19) |
| 2 | [Missing factorization exports](#2-missing-factorization-exports) | bug | Fixed upstream (`2b6ffa6`, #254, 2026-12-20) |
| 3 | [Kernels from two caches compare equal](#3-kernels-from-two-caches-compare-equal) | bug | Reported; prototype fix in `Kernel` on fricas-dev |
| 4 | [Constructor signatures depend on `)lib` order](#4-constructor-signatures-depend-on-lib-order) | bug | Fixed upstream (`9ae954ab`, #257, 2026-12-21) |
| 5 | [`)compile` and `)lib` reset the output format](#5-compile-and-lib-reset-the-output-format) | bug | Noted only |
| 6 | [No compiler warning for a missing export](#6-no-compiler-warning-for-a-missing-export) | missing warning | Fix on fricas-dev `claude/upstream-missing-exports`, not yet proposed |
| 7 | [Categories that depend on a parameter's value](#7-categories-that-depend-on-a-parameters-value) | language limitation | Worked around (free algebra plus `eval`) |
| 8 | [Operations of Aldor constructors are not indexed](#8-operations-of-aldor-constructors-are-not-indexed) (Aldor) | bug | Fixed upstream (`2938ecd7`, #258, 2026-12-21) |
| 9 | [Aldor categories cannot be loaded](#9-aldor-categories-cannot-be-loaded) (Aldor) | bug | Fixed upstream (`1d313dc`, #255, 2026-12-19) |
| 10 | [Aldor cannot index a `Matrix`](#10-aldor-cannot-index-a-matrix) (Aldor) | bug | Fixed upstream (`fc4799d` and `fe54a75`, #256, 2026-12-20) |
| 11 | [`extend` of a FriCAS domain breaks the session](#11-extend-of-a-fricas-domain-breaks-the-session) (Aldor) | bug | Noted only |
| 12 | [`)lib` of an Aldor `.ao` file without `.asy`](#12-lib-of-an-aldor-ao-file-without-asy) (Aldor) | bug | Pull request #259 open (2026-12-21) |
| 13 | [Spad code cannot use an Aldor category](#13-spad-code-cannot-use-an-aldor-category) (Aldor) | limitation | Noted only |
| 14 | [`)show` of an Aldor category lists no operations](#14-show-of-an-aldor-category-lists-no-operations) (Aldor) | bug | Noted only, cause known |
| 15 | [Spad accepts an argument that lacks the required category](#15-spad-accepts-an-argument-that-lacks-the-required-category) | bug | Noted only, cause known |
| 16 | [A type without its arguments is accepted](#16-a-type-without-its-arguments-is-accepted) | bug | Reported by Ralf Hemmecke (#261); [#262](https://github.com/fricas/fricas/pull/262) open |
| 17 | [A parameter hides an operation of the same name](#17-a-parameter-hides-an-operation-of-the-same-name) | bug | Fix on fricas-dev `claude/upstream-parameter-name` |

## The problems

### 1. TeX output of special characters in symbols

`TexFormat` escapes only `_` in symbols, so `^ & # $ % ~ { } \` give invalid TeX; `latex('^)` is `"^"`.

- **Seen on:** 1.4.0, master.
- **Evidence:** [fricas/fricas#252](https://github.com/fricas/fricas/pull/252).
- **Merged** by Waldek Hebisch as `d7676f0`, unchanged.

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
- **Review** (Waldek Hebisch on fricas-devel, 2026-12-20): the defaults call in the wrong direction (the design is for `squareFree` of the polynomial domain to call `squareFreePolynomial`), and such defaults can lead to infinite recursion.
- **Revision** (2026-12-20, `ab66e24` on the same branch): the category defaults are removed. `squareFreePolynomial` is defined in `Expression` (also used by `AlgebraicNumber`), `SimpleAlgebraicExtension`, `Fraction`, `Complex` and `PolynomialCategory` as a direct call of `UnivariatePolynomialSquareFree`, as `Integer` and the finite fields do; `factorSquareFreePolynomial` in `Expression` and `SimpleAlgebraicExtension` calls the same factorizer as their `factorPolynomial` (`ExpressionFactorPolynomial`, `InnerAlgFactor`), which does not use it. 13 tests: all fail on `master`, all pass with the revision; of 172 test and example outputs only `bugs2026` (the new test) and `i_bugs` (trace line numbers of `expr.spad`) differ. Bill replied on fricas-devel with this outline and code excerpts (2026-12-20), adding for the Aldor part that if Aldor changes upstream to include the cosig, or recommends another way, the fix can be revised.
- **Merged** by Waldek Hebisch as `2b6ffa6` ("Define some missing functions", 2026-12-20), the revised version unchanged.

### 3. Kernels from two caches compare equal

`Kernel` compares kernels by their positions in its cache, and each `Kernel(F)` has its own cache. A domain built on another function space, `D == E add …` or `D == E`, runs `E`'s own functions with `E`'s cache, but takes its category defaults with `D`'s, so kernels from both caches meet and two different ones with the same position compare equal. `AlgebraicNumber` is built so (`Expression Integer add`): with `w := sqrt(2)` and `v := kernel(op, [5, 2])`, `v = w` is `true` and `v - w` is `0`. A user domain defined as `Expression Integer` makes `sin(e)` return `sin(a)` and `integrate(1/(e^2+1), 'e)` return `0` in `Expression Integer`.

- **Seen on:** 1.4.0; `master` at `2938ecd7` (2026-12-21).
- **Evidence:** [`alias-kernel-cache/`](alias-kernel-cache/README.md): report with the traced cause, `.spad`, repro and unit test (3 unexpected failures on both builds).
- **History:** first noted (2026-11-29) for a user alias of `Expression Integer` only; traced on 2026-12-21, which found `AlgebraicNumber`.
- **Posted** 2026-12-21. Waldek: do not write such aliases (delegate to `Rep` instead); `AlgebraicNumber` is unsound but works as intended; a kernel domain of its own for it later.
- **Prototype** of a fix in `Kernel` (each kernel records its cache): fricas-dev branch `claude/kernel-cache-tag`; fixes both examples and the case left open by #243, no memory cost, about 1 % slower on `integ.input`, other test outputs unchanged. Results offered on the list.
- **Background:** [`inheritance/`](inheritance/README.md): what `D == E add …` means, the two meanings of `%`, when inheriting an operation on `T(%)` is right, the same examples without kernels, and a comparison with Aldor.
- **Not only `AlgebraicNumber`** (2026-12-22): `JetBundleExpression`, also `Expression Integer add`, has the same defect; with `w := sqrt(2)`, a kernel for `sqrt(4)` compares equal to `w`. Waldek's patch for `AlgebraicNumber` does not change that, the prototype in `Kernel` does ([`inheritance/checks.md`](inheritance/checks.md), section 5).

### 4. Constructor signatures depend on `)lib` order

The COSIG of a constructor records which of its arguments are types. `)lib` computes it when it loads the constructor, and takes an argument for a non-type if its category is not known yet. `)lib )dir` loads in reverse alphabetical order of the abbreviations, so this happens whenever the category's abbreviation sorts before that of a domain using it. Then, for `ACat`, `BDom` and `PairDom(A : ACat, B : ACat)` in one library:

- the type prints as `PairDom((|BDom|),(|BDom|))`, and its `InputForm` contains `(error "Bad value")`, so it cannot be read back;
- an assignment that should be refused with "Cannot convert" stops with a Lisp `System error` instead.

Workaround: `)lib` twice. Building the databases is not affected, because it computes every COSIG again at the end. The current fricas-symbolic is not affected either: none of its constructors takes an argument from one of its own categories. The 2017 `sexpr.spad`, where this was found, did.

**Aldor libraries** (checked 2026-12-18 on the dev build, which has the fix of problem 9) have the same problem in two forms:

- *A category defined after the domains that use it, in one file.* The `.asy` lists the constructors in source order, so the domain is registered first and gets the wrong COSIG, even in the session that compiled the file. It is worse than for Spad: the autoload function decides by the COSIG whether to wrap an argument as a domain, so the first use, `prl(3)$PairDomL(BDomL, BDomL)`, stops with "The value |BDomL| is not of type SIMPLE-VECTOR".
- *A category in another file, loaded after the domain's file* (`)lib adom zcat`). Translating `adom.asy` decides from what is already loaded whether a name is a constructor, so `ZCat` stays a bare symbol in the modemap and the list of ancestors, and `)lib` stops with "The value |ZCat| is not of type LIST"; `YPair` is never registered.

A second `)lib`, or loading the category's file first, avoids both.

- **Seen on:** 1.4.0; `master` at `33e2f42` (2026-12-15).
- **Evidence:** [`lib-order/`](lib-order/repro.input): library and repro; on 1.4.0 runs `20261216-114505-lib-order-compile` and `20261216-114511-lib-order-repro`. Cause in `set_dbstruct` / `compute_cosig` (`src/interp/gdata.boot`).
- **Evidence for Aldor:** runs `20261218-174719-aldor-cosig-compile2`, `20261218-174728-aldor-cosig-effects` and `20261218-174757-aldor-load-order-backtrace2` (dev build).
- **Fix:** on branch [`claude/upstream-lib-cosig`](https://github.com/billpage/fricas-dev/tree/claude/upstream-lib-cosig) of fricas-dev, two commits, rebased on 2026-12-19 onto `1d313dc` (the merged #255), where both CI runs pass:
  - `14ed8c0` (was `7fa6f47`): compute COSIG again after all constructors given to the command are loaded; test in `ts_spad.input`. The test fails on `master` and passes with the fix; the outputs of the other test and example inputs (171 files) and the databases are the same on both builds, apart from timestamps.
  - `1f06153` (was `384fa4f`): for Aldor, collect the constructors declared in all `.asy` files of the command before translating any of them, and set up the autoload functions only after COSIG is computed again. Test `aldor6.input` (with `lorder.as`, `lcat.as`, `ldom.as`; named so, because problem 10's test is `aldor5.input`). It uses Aldor categories, so it needed the fix of problem 9, now upstream. On the dev build all 4 of its tests fail; a trial build of the branch merged with problem 9's branch, with Aldor, passes the full `make check` (3682 tests, 0 unexpected failures, the Aldor tests included). Runs `20261218-175059-aldor5-on-devel`, `…-175124-trial-aldor-lib-order` to `…-180124-trial-original-cases`.
- **Review** (Waldek Hebisch, 2026-12-20): cosig is determined when compiling, so store it in `index.KAF` rather than recompute it; for Aldor, the same if Aldor can be changed, otherwise the workaround.
- **Revision** (2026-12-20, `a705463` on the same branch): `finalizeLisplib` (`lisplib.boot`) writes `"cosig"` to `index.KAF`, and `set_dbstruct` uses it; only constructors without a stored cosig (Aldor libraries, NRLIBs compiled before the change) are recomputed after the batch. This also covers a category loaded by a later, separate `)lib`: with the revision, `PairDom` loaded alone before `ACat` is known gets `(NIL T T)`, where 1.4.0 gives `(NIL NIL NIL)`; an NRLIB compiled by 1.4.0 still gets the right cosig from the recompute. Trial build with Aldor: full `make check` with no unexpected failures. Runs `20261220-134229-trial-cosig-stored`, `…-135045-trial-cosig-cases`, `…-135054-trial-cosig-cases2`.
- **Second review** (Waldek Hebisch, 2026-12-20): recomputing the cosig for NRLIBs compiled before the change is not needed, because loading libraries compiled by a different FriCAS version is not supported.
- **Second revision** (2026-12-20, `4bf6314`): the recompute after the batch is kept only for Aldor constructors; the loading of NRLIBs is the same as on `master` again. So the Spad part of the fix is only the write in `finalizeLisplib` and the read in `set_dbstruct`. An NRLIB compiled by 1.4.0 and loaded in a newer FriCAS keeps the old behaviour. Trial build with Aldor: full `make check` with no unexpected failures (run `20261220-155310-trial-cosig-aldor-only`); both CI runs pass.
- **Pull request:** [fricas/fricas#257](https://github.com/fricas/fricas/pull/257), opened 2026-12-19.
- **Merged** by Waldek Hebisch as `9ae954ab` ("Fix handling of cosig when compiling and loading", 2026-12-21), with our code and tests unchanged.

### 5. `)compile` and `)lib` reset the output format

`)compile` and `)lib` reset the `Format1D` output format set by `setFormat!$JFriCASSupport`, probably by instantiating `JFriCASSupport` again.

- **Seen on:** 1.4.0.
- **Evidence:** Seen in the run tool, which re-applies the format after each system command, and in the jFriCAS notebook's set-up cells.
- **Next step:** Make a repro in a bare session; check on `master`.

### 6. No compiler warning for a missing export

The Spad compiler accepts a domain that leaves an export of its categories without an implementation or default; the call then fails at run time with "The function … is missing".

- **Seen on:** 1.4.0.
- **Evidence:** Pull request #59 of this repo: nine such exports of `SymbolicExpression` compiled without a warning; [`docs/runs/exports.input`](../runs/exports.input) finds them afterwards.
- **A parent without the promised category** (2026-12-21, 1.4.0 and dev build): `NotAField() : Field == Integer` also compiles without an error, and then `NotAField has Field` is `true` ([`inheritance/notafield.spad`](inheritance/notafield.spad)). The Aldor compiler rejects a parent that lacks an export ([`inheritance/aldor-notafield.as`](inheritance/aldor-notafield.as)). Cause: `compAdd` in `define.boot` never compares the parent's category with the declared one ([details](inheritance/README.md#4-what-is-checked)).
- **In the library** (2026-12-22): 374 exports without an implementation, in 109 of 1012 constructors, such as `convert : % -> Float` of `MachineFloat` and `<` of `MachineComplex`. List and method: [`inheritance/checks.md`](inheritance/checks.md).
- **Fix:** branch `claude/upstream-missing-exports` (`a5be480`), a warning. 208 unconditional exports in 80 constructors; [the list](missing-exports/README.md).
- **Prototype:** fricas-dev branch `claude/strict-short-form`. Error for a short form whose parent lacks a declared category, warnings for missing exports. For discussion.
- **Next step:** Ask on fricas-devel whether the compiler, or a library check like `exports.input`, should report them.

### 7. Categories that depend on a parameter's value

A category that depends on the value of a domain parameter, such as `if member?('ring, A) then CommutativeRing`, fails with `System error: formatInfo`.

- **Seen on:** 1.4.0.
- **Evidence:** [Decision 0011](../decisions/0011-bridge-by-evaluation.md).
- **Next step:** Minimal repro; ask on fricas-devel whether it is meant to work.

### 15. Spad accepts an argument that lacks the required category

With `NeedField(F : Field)`, a Spad package that calls `g(x)$NeedField(Integer)` compiles. There is a warning, "not known that (Field) is of mode (CATEGORY …)", and the call stops at run time with "inv : % -> % is missing from domain: Integer". The interpreter refuses the type `NeedField(Integer)`.

- **Seen on:** 1.4.0; `master` at `50fcb9c9`; the code is the same in the sources of 2007.
- **Evidence:** [`inheritance/needfield.spad`](inheritance/needfield.spad), runs `20261222-103030-inh-checks-release` and `20261222-103036-inh-checks-dev`.
- **Cause:** `extendsCategoryForm` (`src/interp/c-util.boot`) answers *true* to every question about a category as soon as the domain's own category has a `with` part.
- **A second gap in the same function:** the condition of a conditional category is ignored, without a warning. `NeedGcd(Complex Polynomial Integer)` compiles, and the call stops with a missing `gcd` ([`claims.spad`](inheritance/claims.spad), runs `20261222-165754-category-claims-release` and `20261222-165756-category-claims-dev`).
- **In the library** ([`inheritance/claims.md`](inheritance/claims.md)): answering *false* stops 46 of 357 files. Of the 100 claims in them, 99 are not errors and one is a missing `CharacteristicZero`. The second gap hides 15 constructors whose declaration promises too much; three of them fail in our tests.
- **Next step:** not a one-line fix; the test must first evaluate conditions. For fricas-devel, after the missing exports and the short forms.

### 16. A type without its arguments is accepted

Reported by Ralf Hemmecke as [#261](https://github.com/fricas/fricas/issues/261) on 2026-12-22. In a Spad function, `p : Polynomial := 0` compiles although `Polynomial` needs an argument.

- **Seen on:** 1.4.0; `master` at `50fcb9c9`.
- **Cause:** `compColon` (`src/interp/compiler.boot`) looks the bare name up among the domains in scope and takes the first entry with that name, the one added last. So the meaning depends on the order of the text: with `Polynomial(Integer)` and `Polynomial(Fraction Integer)` both in use, `p` has the type mentioned last. With none in scope, the compiler stops with a Lisp error, "The value Polynomial is not of type LIST".
- **Fix:** branch `claude/upstream-bare-type-name` (`b471bb2`, pull request [#262](https://github.com/fricas/fricas/pull/262)): an error in both cases, after a suggestion by Ralf Hemmecke with the text "Polynomial needs arguments, Polynomial(R) expected". Two places in the library used the shorthand, `normalDeriv` in `facutil.spad` and `weightedDistanceMatrix` in `graph.spad`. Test in `ts_spad.input` with `ts2.spad`.
- **Not covered:** `List Polynomial`, `x :: Polynomial` and `0$Polynomial` are refused before and after, with the Lisp error. A bare type in the signature of an exported function is refused with "is an unknown mode", except for an argument that the function does not use.

### 17. A parameter hides an operation of the same name

If a constructor has a parameter with the name of one of its operations, neither the interpreter nor other Spad code can find that operation. The same holds for a category, and for the domains that belong to it. In the library, `JetLazyFunction(JB, D)` and `JetBundleLinearFunction(JB, D)` export `D : (%, Symbol) -> %`, but `D(f, 'x)` stops with "The function D is not implemented"; `differentiate(f, 'x)` works.

- **Seen on:** 1.4.0 (run `20261222-151609-p17-release`); `master` at `50fcb9c9`.
- **Evidence:** [`parameter-name.spad`](parameter-name.spad): the same domain with a parameter `D` and with a parameter `R`.
- **Cause:** `sub_in_oplist` (`src/interp/nruncomp.boot`) replaces parameters by `#1`, `#2` … in the list of exports, and replaces the name of the operation too. The database then has an operation `#2` in place of `D`.
  The same happens to the signatures in a `with` and in a category (`define.boot`).
- **Fix:** branch `claude/upstream-parameter-name` (`a71e867`): only the types in a signature are changed. After a full build, 2 of 10,003 database entries differ from `master`, the operation lists of the two jet domains. Test in `ts_spad.input`.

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
- **Second cause, conditional exports:** an export under a condition (`if R has Field then ahalf: R -> R`) got no modemap even when the constructor's category is named: `asGetExports` spliced the condition into the entry, and the pattern `[sig0, pred]` in `asGetModemaps` then skipped it (a Boot pattern in a `for` loop skips items of another length).
- **`)show`:** stopped with "key not in table" for the same reason: `BrowserInformation` builds a table of the signatures from the stored category and looks up every signature of the operation list in it.
- **Fix:** on branch [`claude/upstream-aldor-ops`](https://github.com/billpage/fricas-dev/tree/claude/upstream-aldor-ops) of fricas-dev (`062d305`, on `1d313dc`): `asMakeAlist` adds the signatures of the operation list that the category lacks to the stored category, as `SIGNATURE` and `IF` forms, so the modemaps and `)show` both follow from it; and the condition of an export is kept as one element and used in its modemap (`interactiveModemapForm` turns `has` into `ofCategory`, as for Spad). Test `aldor7.input` with `aops.as` (a package, a domain, and a package with a conditional export): all 5 tests fail without the fix and pass with it. A clean trial build with Aldor passes the full `make check`; the generated databases are the same as without the fix, apart from timestamps. Runs `20261219-151425-trial-p8-p12-start` to `…-153052-trial-controls-dbs`.
- **Not looked at:** the category of `AOpsDom: SetCategory with { … }` is stored without `SetCategory`, and its ancestors are empty.
- **Pull request:** [fricas/fricas#258](https://github.com/fricas/fricas/pull/258), opened 2026-12-19.
- **Merged** by Waldek Hebisch as `2938ecd7` ("Add signatures given by 'with' to category of Aldor constructors", 2026-12-21), with our code and tests unchanged.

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
- **Pull request:** [fricas/fricas#255](https://github.com/fricas/fricas/pull/255), opened 2026-12-18 and announced on fricas-devel the same day, with problems 2, 4 and 10.
- **Merged** by Waldek Hebisch as `1d313dc` (2026-12-19), unchanged.

### 10. Aldor cannot index a `Matrix`

Element access of a FriCAS `Matrix` from Aldor fails at run time: `m(i, j)`, `qelt(m, i, j)` and `m(i, j) := v` all stop with

```
The value #2A((11 12) (21 22)) is not of type VECTOR
```

Other matrix operations, such as `row`, `determinant` and `rank`, work. Worse, the failure leaks into Spad code: once Aldor code has instantiated a package with a `Matrix` parameter, such as `LinearSystemMatrixPackage(Q, Vector Q, Vector Q, Matrix Q)`, that instance is shared with the interpreter, and its `solve` and `particularSolution` then fail in the same way for the rest of the session, also when called from the interpreter. If the interpreter instantiates the package first, everything works.

- **Seen on:** 1.4.0 and the dev build (`master` with the fixes of problems 1, 2, 4 and 9); Aldor `7814859a`.
- **Evidence:** runs `20261218-120414-aldor-matrix-index` (indexing, dev), `20261218-120243-lsmp-aldor-first` (dev) and `20261218-120258-lsmp-aldor-first-release` (1.4.0): the interpreter's `particularSolution` fails after Aldor called `rank`.
- **Cause:** the `extend Matrix` in `src/aldor/aldor/axextend.as` still treats a matrix as a vector of row vectors, while FriCAS stores it as a two-dimensional Lisp array. The extension also redefines `qelt` and `qsetelt!`, so a `Matrix` domain passed from Aldor carries these versions, and `LinearSystemMatrixPackage`'s `aSolution` calls them (SBCL backtrace: `LSMP;aSolution` → `C140-axextend-qelt`). The extension dates from before the change of representation; it was last changed in 2016 ("generalize Matrix in Aldor interface").
- **Fix:** define the extension's `apply` and `set!` by FriCAS's own `qelt` and `qsetelt!`, and drop its copies of those two: branch [`claude/upstream-aldor-matrix`](https://github.com/billpage/fricas-dev/tree/claude/upstream-aldor-matrix) of fricas-dev (`7092d56`). The new test `aldor5.input` (element access, assignment, and the shared package) fails in 5 of its 6 tests on 1.4.0 and passes with the fix; `aldor1`–`aldor3` still pass. fricas-dev's CI with Aldor, which builds the interface in full, passes with no unexpected failures (run 50346584085).
- **Pull request:** [fricas/fricas#256](https://github.com/fricas/fricas/pull/256), opened 2026-12-19. It touches the same line of `src/input/Makefile.in` as the fix of problem 9 (now merged), so it now conflicts there and in `ChangeLog`; rebase only if asked (Bill, 2026-12-19).
- **Merged** by Waldek Hebisch as `fc4799d`, with our files unchanged; he resolved the conflict himself and added the dropped `Makefile.in` lines in `fe54a75` ("Add chunk missed in previous commit").

### 11. `extend` of a FriCAS domain breaks the session

An Aldor file that extends a domain of the FriCAS library compiles, but loading it makes FriCAS take the file as the definition of that domain ("Integer will be automatically loaded when needed from" the file). The next use of the domain recurses until the control stack is exhausted:

```
#include "fricas"
extend Integer: with { triple: % -> % } == add {
    triple(n: %): % == n + n + n;
}
```

- **Seen on:** dev build, Aldor `7814859a`; run `20261218-120750-aldor-full-E-extend`.
- **Cause:** not looked for. The extensions in `axextend.as` work because they are built into `libfricas.al`, not loaded with `)library`.
- **Workaround:** do not `extend` FriCAS domains in user files; put the operations in a package.

### 12. `)lib` of an Aldor `.ao` file without `.asy`

`)lib name` takes `name.asy` if it exists, otherwise `name.ao`, which it first has to translate. That second path stops at once with "The function BOOT::OBEY is undefined" (for example with only `zcat.ao` in the directory). The same code also passes a misspelled variable, `make-database?`, which Boot reads as `make - database?`; the fix of problem 4 corrects the spelling but not `OBEY`.

- **Seen on:** the dev build (2026-12-18), `master` source at `33e2f42`.
- **Evidence:** run `20261218-174840-aldor-ao-only`. `ASHARP` (`src/interp/daase.lisp`) calls `obey`, which no longer exists, on `$spadroot/compiler/bin/aldor`, an old location of the compiler; the `.ao` branch of `merge_info_from_objects` is in `src/interp/gdata.boot`.
- **Workaround:** compile with `-Fasy` (as `)compile` does) and load the `.asy`.
- **Fix:** on branch [`claude/upstream-aldor-ao`](https://github.com/billpage/fricas-dev/tree/claude/upstream-aldor-ao) of fricas-dev (first `fee5993`): for a `.ao` without `.asy`, `)library` now runs the code of `)compile name.ao` without its `)library` step, then loads the result with the other files; `ASHARP` is removed. The branch is on top of the fix of problem 4, which rewrites the same loop, so it goes upstream after it. Test `aldor8.input` with `aao.as`: fails with "OBEY is undefined" without the fix, passes with it; a trial build with Aldor passes the full `make check`, and so does fricas-dev's CI.
- **Rebased** (2026-12-21) onto upstream `master` `2938ecd7`, which has the fixes of problems 4 and 8: one commit, `c2aadc0`. Its code equals fricas-dev's `dev` at `43d0d8e`, whose trial build with Aldor passes the full `make check` (run `20261220-193904-trial-dev-merge-3`); both CI runs pass.
- **Pull request:** [fricas/fricas#259](https://github.com/fricas/fricas/pull/259), opened 2026-12-21. It is the last open pull request from this list.
- **Next step:** wait for review upstream.

### 13. Spad code cannot use an Aldor category

A Spad domain declared in an Aldor category, or a Spad package with a parameter from one, stops in the Spad compiler with a Lisp error. With the Aldor file

```
#include "fricas"
MapCategory: Category == with { f: Integer -> Integer };
SquareMap: MapCategory == add { f(n: Integer): Integer == n*n; }
```

compiling

```spad
)abbrev package USECAT UseCat
UseCat(M : MapCategory) : with
    g : Integer -> Integer
  == add
    g(n) == f(n)$M + 1
```

stops with "The value #((#<FUNCTION FOAM-USER::|C1-…-MapCategory|> …) …) is not of type LIST". A Spad package that uses an Aldor *domain* works (also in 1.4.0, run `20261216-202216-dual-aldor`), and so does the interpreter with the category (`SquareMap has MapCategory` is `true`).

- **Seen on:** `master` with the fix of problem 9 (2026-12-18), and the dev build of 2026-12-21 (`dev` at `43d0d8e`, upstream `master` with the fixes of problems 4, 8, 9, 10, 12), run `20261221-125330-skill-spad-uses-aldor-cat-dev`.
- **Cause:** not traced. The value in the message is Aldor's run-time object for the category (a FOAM vector), where the Spad compiler expects a FriCAS category form, a list.
- **Workaround:** declare the category in Spad and use it from Aldor (`aldor_uses_spad=True` in the `run_fricas` tool), or give the Spad code an Aldor domain instead.

### 14. `)show` of an Aldor category lists no operations

`)show MapCategory`, for the category of problem 13, prints its name and abbreviation but no operations. Its domains are fine: `)show SquareMap` lists `f`, and `f 3` gives 9 (dev build).

- **Seen on:** the dev build of 2026-12-21 (run `20261221-125325-skill-aldor-dev-recheck`); before the fix of problem 8 also with the trial change of that problem (run `20261218-120735-aldor-full-D2-categories`). In 1.4.0 an Aldor category cannot be loaded at all (problem 9).
- **Cause:** the same as problem 8, for categories. Aldor writes the body of `MapCategory` in the `.asy` as an empty `(|With|)` and its signatures in the property `catExports`. FriCAS stores the empty body as the category, `CONSTRUCTORCATEGORY` = `(CATEGORY |domain|)`, so `MODEMAPS` is empty, while `OPERATIONALIST` has `f` (run `20261221-130201-aldor-cat-asy-look`). The fix of problem 8 (`asAddSignatures` in `src/interp/as.boot`) adds the `domExports` signatures to the category of a domain or package, but is not applied to categories.
- **Likely fix:** apply the same step to categories, with `catExports`. Not tried.

### Other limitations noted

Seen while working on problems 8–11, on `master` with the fix of problem 9 except where noted; causes not looked for unless stated.

- **Aldor code cannot see Spad code compiled in the same session**, only the library built into FriCAS ("No meaning for identifier"). The interface's own generator bridges this (dev build, run `20261218-120957-aldor-full-G3-spad-bridge`, a package and a domain with a parameter): after `)compile` of the Spad file, `)lisp (progn (|setForeignStyle| '|ForeignImport|) (|setConditionalCast| nil) (with-open-file (s "spadlib.ap" :direction :output :if-exists :supersede) (let ((*print-circle* nil)) (pprint (|makeAxExportForm| "x" '(|MySp| |MyCounter|)) s))) (set (foam::axiomxl-file-init-name "spadlib") NOPfuncall))`, then `)system aldor -Y $FRICAS/algebra -L FriCASLib=fricas -fao=spadlib.ao spadlib.ap`, and in the Aldor file `#library SpadLib "spadlib.ao"` and `import from SpadLib`. The no-op initializer is what FriCAS itself gives its library unit `fricas` (`createInitializers` in `src/interp/daase.lisp`). The `run_fricas` tool now does all of this with `aldor_uses_spad=True` ([billpage/fricas-docker](https://github.com/billpage/fricas-docker) branch `claude/aldor-spad-bridge`); it also works for Spad categories.
- **A conditional default looks unconditional to Aldor.** `AbelianGroup`'s default for `*: (Integer, %) -> %` applies only `if not (% has Ring)`, so every ring must define it. The interface passes the default to Aldor without the condition, so an Aldor ring that leaves it out compiles, and the first polynomial over it stops with "Function: ?*? : (Integer, %) -> % is missing from domain" (dev build, run `20261218-120507-aldor-full-C-field`; with the operation defined, run `20261218-120523-aldor-full-C2-field`).
- **Automatic abbreviations collide within a file.** FriCAS derives the abbreviation of an Aldor constructor from its name, for a long name the first seven letters. It checks for a clash only with constructors already loaded, so `FirstLongDomainName` and `FirstLongDomainType` in one file both get `FIRSTLO`, which then means the last one (1.4.0; `asyAbbreviation` in `src/interp/as.boot`). A comment line `+++ Abbrev: NAME` before the constructor sets the abbreviation.
- **A failed Aldor compilation is not an error.** FriCAS prints Aldor's messages and goes on with the script, even with `)set breakmode quit` (1.4.0). The `run_fricas` tool adds a check of its own.

## Not FriCAS problems

Things that looked like FriCAS defects and are not, kept so they are not reported by mistake:

- `operator('Beta)$CommonOperators` gives the 2-argument `Beta`; the 3-argument one is a separate operator named `Beta3` internally (likewise `Gamma` and `ellipticE`). FriCAS's own `InputForm` round trip of `Beta(x, y, z)` works (run `20261216-092859-upstream-arity-roundtrip`). Code that rebuilds an operator from its name must choose by the number of arguments, as decision 0019 does.
- `is?(k, operator('nthRoot)$CommonOperators)` is `false` for a kernel of `Expression Integer`: `CommonOperators` hands out a fresh copy without the properties that the packages add, and `BasicOperator`'s `=` compares the sets of property keys (run `20261215-152834-twins-controls`).
- `testEquals` of FriCAS's unit-test package compares the two sides by `InputForm` when the domain has `ConvertibleTo InputForm`. That is documented behaviour; for `SymbolicExpression` it compares written forms, so tests of value equality use `testTrue` with `=`.
- Each function space has its own copies of the operators, with functions typed for it; a domain that uses another domain's copies in its own kernels breaks. That is FriCAS's design, and the reason for decision 0019.

# Can the compiler check inheritance?

A follow-up to [Domain inheritance and the two meanings of `%`](README.md), 2026-12-22. That document found that Spad does not compare the category of a parent with the declared one, so that `NotAField() : Field == Integer` compiles. Here: a compiler change that refuses it, what it costs the library, and what the same kind of check finds there.

FriCAS source references are to upstream `master` at [`50fcb9c9`](https://github.com/fricas/fricas/tree/50fcb9c9b8f54e25e7da96bcaa9be09981016541). The compiler change is a prototype on a fricas-dev branch, for discussion; nothing has been proposed upstream.

## Results

1. **Yes, for the short form.** The rule "in `D : C == E`, the parent `E` must belong to every category named in `C`" refuses `NotAField`. Two definitions of the library break it, `IndexedVector` and `ModularField`; both can be written with `add`.
2. **A check for missing operations is not enough** to refuse `NotAField`. `Field` has a default for `inv`, which calls `recip` and stops with "not invertible".
3. **The gap is wider than inheritance.** The compiler accepts `NeedField(Integer)` for `NeedField(F : Field)`, with a warning only (§3).
4. **Exports without an implementation:** 374 in 109 of 1012 constructors (§4).
5. **Condition (1)** of the main document fails in the library through `Kernel`, and not only in `AlgebraicNumber`: `JetBundleExpression` has the same defect. The patch for `AlgebraicNumber` does not help there; the change to `Kernel` does (§5).
6. **Condition (2):** no violation found that changes a result (§5).

## 1. The rule

Aldor makes a distinction that Spad lost. Take a category `Inv` with a default for `inv`, and a domain `Base` without `inv` (run `20261222-101259-strict-aldor-default`):

| Definition | Aldor |
|---|---|
| `D: Inv with {…} == Base` | refused: "There are 0 meanings for \`Base' in this context" |
| `D: Inv with {…} == Base add { }` | accepted; the default supplies `inv` |

A short form only gives a type to a value, so the value must have that type. `add` builds a new domain, which may have more. FriCAS turns the first into the second (`addEmptyCapsuleIfNecessary`) and loses the difference. The prototype, branch [`claude/strict-short-form`](https://github.com/billpage/fricas-dev/compare/master...claude/strict-short-form), restores it in `define.boot`:

| Definition | Case | Prototype |
|---|---|---|
| `D : C == E` | `E` lacks a category named in `C` | error |
| `D : C == E add …` | the same, and the capsule defines no operation that is new with the category | warning |
| any | an unconditional export has no code in the capsule, is not exported by the parent and has no default | warning |

```
)abbrev domain NOTFLD NotAField
NotAField() : Field == Integer

   >> Apparent user error:
   Integer does not belong to Field ; a short form needs this, use 'add' to extend
```

What the rule cannot do is check axioms. `NotAField() : Field == Integer add …` with a wrong `inv` in the capsule still compiles. The word `add` then marks a claim by the author.

## 2. What it costs

All 357 `.spad` files of the library were compiled with the check. Errors: 2. Warnings of the second kind: 2. One more error is in FriCAS's test suite.

| Definition | Finding |
|---|---|
| `IndexedVector : VectorCategory R == IndexedOneDimensionalArray` | sound: the new operations are defaults. Needs `add` |
| `ModularField : Field with … == ModularRing` | a claim about the arguments: a field only if the modulus is irreducible. Needs `add` |
| `MachineComplex : FortranMachineTypeCategory … == Complex MachineFloat add` | **wrong:** the category includes an order, and complex numbers have none here. `<` is missing, `min` fails |
| `ThreeDimensionalMatrix : HomogeneousAggregate R == PrimitiveArray … add` | `map` is missing; the source says "Currently unused" |
| `CompilerTestsInteger : CompilerTestsCategory == Integer`, in `src/input/ts1.spad` | sound, and our own (#257). It puts `Integer` into a new category that adds no operation |

The last one is an idiom that users may have in their code: a short form as the way to declare that an existing domain belongs to a new category. The rule refuses it, as Aldor does. It is the main cost of the rule, and an argument for a warning in place of the error.
With `add` in these three places, FriCAS builds from scratch with the check active, and `make check` gives the same results as `master` (70 test files; the one failure, `files.input`, comes from running as root and is there on `master` too). While the library is being built, the warning for missing exports also reports operations whose default package is not yet known; on a finished build it does not.

One practical point: Spad has no way to write an empty capsule. `E add` with nothing after it, `add ()` and `add {}` gave syntax errors in our tests, and so did a capsule of one line. The prototype uses two harmless lines, `Rep := …` and an `import`.

## 3. The general category test

[`needfield.spad`](needfield.spad) defines `NeedField(F : Field)` and calls `g(x)$NeedField(Integer)` from another package. It compiles. The call stops with "inv : % -> % is missing from domain: Integer". The interpreter refuses the type `NeedField(Integer)`.

The cause is in `extendsCategoryForm` ([`c-util.boot`, line 488](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/c-util.boot#L488)):

```boot
  form is ["CATEGORY",.,:l] =>
    member(form',l) or
      stackWarning ['"not known that ",form','" is of mode ",form] or true
```

`form` is the category of the domain at hand. As soon as it has a `with` part of its own, as `Integer` does, the answer is *true* for every category asked for. The code is the same in the sources of 2007 and in OpenAxiom. A build of the library prints the warning 221 times.

Answering *false* there, when a category is asked for, refuses `NeedField(Integer)`. It also stops 46 of the 357 library files, each at its first such place. In the cases we looked at, the claim is true or plausible, but the compiler cannot see it:

- the category is conditional: `Expression R` is a `TranscendentalFunctionCategory` if `R` is an `IntegralDomain`, and the test does not evaluate the condition;
- a type is known only by its value: `Matrix FSUP` against `MatrixCategory(FSUP, VFSUP, VFSUP)`, with `VFSUP` a name for `Vector FSUP`;
- in a default package, `S` is known only by the operations listed for it, not as a member of its own category.

So this is not a one-line fix. The test would first have to evaluate conditions, substitute known values, and know the category of `S` in default packages.

The claims in the 46 files are examined one by one in [`claims.md`](claims.md): 99 of 100 are not errors. The same function also ignores the condition of a conditional category, without a warning, and that hides real errors in 15 library constructors.

## 4. Exports without an implementation

[`library-checks.lisp`](library-checks.lisp) reads the databases of a finished build, in seconds. For each export without code in the capsule it asks whether the parent exports it or a default package defines it.

| | |
|---|---|
| constructors examined (domains and packages, without default packages) | 1012 |
| with a missing export | 109 |
| missing exports | 374, of which 220 are unconditional, in 83 constructors |
| provided only under conditions that we could not derive from those of the export | 39, in 16 constructors (not examined further) |

*Control:* for the 240 constructors without parameters, `compiledLookup` was asked for every export at run time. All 132 that the static check calls missing are missing there. Run time finds 19 more, about half of them because an export is missing in the parent, where the static check reports it once. The others were not traced.

Examples, called from the interpreter: `convert(a)@Float` for a `MachineFloat`; `z < z` in `MachineComplex`; `characteristic()` in `DirichletRing(Integer)`. The longest list is that of `DoubleFloat`, 45 operations, nearly all special functions.

The compiler has a report "Missing Exported Functions" (`displayMissingFunctions` in `define.boot`), but the list it prints, `$CheckVectorList`, is always empty. The code that filled it, `NRTcheckVector`, was removed on 2026-10-19 (`f2ebcb9e`, "Misc cleanups"). It was in 1.4.0, which already did not report such exports (problem 6), so it had stopped working earlier.

## 5. The two conditions in the library

The compiled code of a constructor `T` records which operations of its argument it calls. So both conditions of the main document can be narrowed down mechanically.

167 domains inherit from a constructor, and 97 of them inherit code with a signature that mentions some `T(%)`. Only a few `T` occur: `Union`, `Record`, `Mapping`, `List`, `Vector`, `Matrix`, `SparseUnivariatePolynomial`, `Factored`, `Equation`, `Kernel`, `PatternMatchResult`, `SegmentBinding` and `SparseEchelonMatrix`.

**Condition (1), `T` keeps no state.** Of these, `Kernel` has a cache that shows in results. (`SparseUnivariatePolynomial` and `Factored` have variables in the instance, but these hold constants or flags computed from the argument. `SparseEchelonMatrix` has settings; it occurs once, and we did not examine it.) Four domains inherit operations on `Kernel(%)`:

| Domain | Parent | Two different kernels compare equal? |
|---|---|---|
| `AlgebraicNumber` | `Expression Integer` | yes (problem 3) |
| `JetBundleExpression(JB)` | `Expression Integer` | **yes** ([`jetbundle.input`](jetbundle.input)) |
| `JetBundleXExpression(JB)` | `JetBundleExpression(JB)` | not tested |
| `FortranExpression(…)` | `Expression R` | not tested |

For `JetBundleExpression`:

| Build of `50fcb9c9` | the kernels for `sqrt(3)`, `sqrt(4)`, `sqrt(5)` equal `sqrt(2)`? |
|---|---|
| unchanged | false, **true**, false |
| patch for `AlgebraicNumber` | false, **true**, false |
| change to `Kernel` | false, false, false |

**Condition (2), the new domain changes nothing that `T` uses.** The check finds `DRev` of the main document. In the library, most of the reported changes are of `coerce` and `convert`, which affect only how a value is shown. No domain changes an order or a hash function that such a `T` uses directly. Some change `=`, used by `List` and `SparseUnivariatePolynomial`, for instance `NewSparseMultivariatePolynomial` and `XDistributedPolynomial`. These constructors compare when asked and store nothing that depends on the result, so a value made by the parent is not wrong; whether the new `=` agrees with the old one we did not check. Uses inside nested constructors were followed two levels deep and are too many to read one by one.

## 6. Suggestions

In order of cost. All are questions for fricas-devel first.

1. Report missing exports again, as a warning. It needs only what the compiler has at that point, and restores something that once existed.
2. Refuse a short form whose parent lacks a declared category. Two library definitions change.
3. Allow an empty capsule, so that `E add` can say "extend" and nothing more.
4. Make the general test in §3 decide, instead of answering *true*. This is the real gap in the type system, and real work.

A check for the two conditions themselves belongs outside the compiler, as a library tool: whether a constructor's state shows, or whether two equalities agree, cannot be decided from signatures.

## 7. Runs

Local builds of `50fcb9c9` (SBCL 2.2.9), 2026-12-22, with and without the changes named; `library-checks.lisp` on the unchanged build. On the server, with the files at commit `78d53ab`:

| Run | Result |
|---|---|
| `20261222-103036-inh-checks-dev` (dev build `43d0d8e`) | `jetbundle.input` gives false, true, false; the counts of §4 and §5, identical; `needfield.spad` compiles and the call fails |
| `20261222-103030-inh-checks-release` (1.4.0) | the same results; 388 missing exports in 117 of 1009 constructors |
| `20261222-101259-strict-aldor-default` | the two Aldor definitions of §1 |

The prototype itself has not been built on the server.

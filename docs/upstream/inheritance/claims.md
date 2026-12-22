# Which category claims in the library are wrong?

*Supplement to problem 15 and to [`checks.md`](checks.md), section 3. Upstream `master` at `50fcb9c9`, 2026-12-22. For our own use until we post on problem 15.*

When Spad code uses `NeedField(D)`, it claims that `D` is a `Field`. The compiler answers *yes* too easily. A strict test stopped 46 of the 357 library files, each at its first claim. This note goes through all claims in those files.

## 1. Result

- **The 46 files make 100 such claims. 99 are not errors.** The one that is wrong does no harm that we could find: a missing `CharacteristicZero` in `TrigonometricManipulations`.
- **There is a second gap, and the real errors are there.** The compiler also ignores the *condition* of a conditional category. This time there is not even a warning. Fifteen library constructors have a declaration that promises too much because of it, and three of them fail in our tests.

A picture: the compiler is a doorman with a guest list. The first gap: anyone who brings a list of their own is let in. The second gap: the guest list says "Smith, if he has a ticket", and the doorman reads only "Smith".

## 2. The first gap: 100 claims in 46 files

[`category-claims.lisp`](category-claims.lisp) records every claim that the compiler accepts only because the domain's category has a `with` part. It then tries to derive the claim with a stronger test, which evaluates conditions, replaces local names by their values, and knows the category of `S` in a default package. A claim is a constructor, a domain and a category; one file can have several kinds.

| Why the compiler cannot derive the claim | Claims | Files | Example |
|---|---|---|---|
| The category is conditional, or stated with `%` | 34 | 18 | `Expression(R)` is a `TranscendentalFunctionCategory` if `R` is an `IntegralDomain`, and here it is |
| In a default package, `S` is known by its operations only | 27 | 13 | `Field&(S)` uses `S` as an `IntegralDomain` |
| A type has a local name | 13 | 8 | `Uls := UnivariateLaurentSeries(FE, x, a)` |
| The type is known from an `is` test | 4 | 4 | `if F is Expression(Integer)` in `ElementaryIntegration` |
| *These 78 are derived by the stronger test* | | | |
| Not a claim of the program (see below) | 16 | 13 | "the package `AlgebraicFunction(R, F)` is a `ComparableRepresentation`" |
| The compiler tries a coercion on a dummy value | 5 | 4 | the same claim about the real type is among the 78 |
| **Wrong** | **1** | **1** | `TrigonometricManipulations`, section 3 |

**The 16.** A package belongs to no category, so these are false as they stand. They come from the compiler's own table. For an operation of `F` with `Kernel(F)` in its signature, `genDeltaEntry` ([`nruncomp.boot`](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/nruncomp.boot#L192)) writes `%` for `F`, meaning "the domain where the operation is looked up", and stores `Kernel(%)`. The next step reads `%` as the package itself. The claim that the program makes is that `F` is a `ComparableRepresentation`, and it is. A strict test must not be applied to these table entries.

## 3. The second gap: a condition is ignored

`Complex(R)` is a `GcdDomain` only under a condition, and `Complex(Polynomial Integer)` does not meet it:

```
NeedGcd(R : GcdDomain) : with h : (R, R) -> R == add
    h(x, y) == gcd(x, y)

k(x, y) == h(x, y)$NeedGcd(Complex Polynomial Integer)   -- in another package
```

This compiles without a warning. The call stops with "gcd : (%, %) -> % is missing from domain". The interpreter refuses the type. The cause is the last line of the same function ([`c-util.boot`](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/c-util.boot#L508)), which goes through the inherited categories as `[cat,:.]` and drops the condition.

The tool finds 42 claims of this kind, in 18 files, that it cannot derive. We read them all. Eleven are correct. In these the tool misses that a `Record` of sets is a set, what `%` is inside a category, or that a type occurs only under an `if` (three claims about `Complex`). The other 31 are in 15 constructors:

| Constructor | What it uses | What its declaration allows | Seen to fail? |
|---|---|---|---|
| `ComplexTrigonometricManipulations` | `Complex(R)` is `LinearlyExplicitOver(Integer)`; characteristic 0 | an `R` without either | **yes**, `complexNormalize` over `Interval(Float)` |
| `SystemSolvePackage` | `Polynomial(R)` is a `GcdDomain` | any `IntegralDomain` | **yes**, `triangularSystems` over `Complex Polynomial Integer` |
| `CoerceVectorMatrixPackage` | `Fraction(Polynomial(R))` | any `CommutativeRing` | **yes**: over `IntegerMod(4)` it makes a "fraction" `2` with `2*2 = 0` and an inverse `1/2` |
| `GenericNonAssociativeAlgebra` | the same | the same | not tried |
| `GuessPolynomial`, `GuessPolynomialFunctions` | `Fraction(Polynomial(R))` | any `Ring` | the interpreter accepts `GuessPolynomial(SquareMatrix(2, Integer))` and refuses the fractions in it |
| `GaloisGroupPolynomialUtilities` | `Factored(UP)` in an exported signature | any `Ring` | the interpreter accepts the package over `IntegerMod(4)` and refuses that type |
| `SimpleAlgebraicExtension` | `InnerAlgFactor`, for characteristic 0 | any field with factorization | correct in 4 tests over GF(3). `t^3 - z` over GF(3)(w)[z]/(z^2 - w) stops, but with a missing `conditionP`, which is another gap |
| `FunctionSpaceIntegration`, `FunctionSpaceComplexIntegration` | `Complex(R)` is a `GcdDomain` with factorization | for instance `Polynomial(Integer)` | not from this: 4 of 5 integrals gave an answer, one stopped elsewhere (section 5) |
| `TrigonometricManipulations`, `FunctionSpaceSum`, `ExpressionToUnivariatePowerSeries`, `PowerSeriesLimitPackage` | `F` is an `Algebra(Fraction(Integer))` | an `R` not declared to have characteristic 0 | no, and we found no library domain that could |
| `Expression` | conversion to `Pattern`, in `patternMatch` | an `R` with `PatternMatchable` only | no, and we found no such library domain |

**Where the last-but-one row comes from.** Until March 2026 every division ring was declared an algebra over the rationals, also in characteristic *p*. Waldek Hebisch corrected this in `8093a181` (2026-03-07), and `DivisionRing` now has the category only if `%` has `CharacteristicZero`. Four packages, and `ComplexTrigonometricManipulations`, still rely on the old promise. They compile only because the condition is ignored. These rings are `RetractableTo(Integer)`, which in practice means characteristic 0, so the repair is to add `CharacteristicZero` to the declaration, as the integration packages already have it. We have not tried this.

**A related wrong answer.** `solve` in `SystemSolvePackage` does test for a `GcdDomain`. Without one it returns `[[]]`, silently ([`syssolp.spad`](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/algebra/syssolp.spad#L237)). For $x^2 = y,\ y^2 = x$ over `Complex Polynomial Integer` that reads as "one solution, with no equations". Over `Integer` it finds all solutions. This is a choice in the library, not a fault of the compiler, but an error message would be better.

## 4. What this means for problem 15

1. A strict test is less far away than `checks.md` suggested. If it evaluates conditions, follows local names and `is` tests, knows `S` in default packages, and leaves the compiler's table alone, then one of the 46 files needs a change.
2. The same test closes the second gap. That is where it would find real errors: 15 constructors, mostly a one-line change to a declaration, though each changes what a user may write.
3. A first step could be a *warning* for a claim that cannot be derived. It changes no behaviour.
4. The five missing `CharacteristicZero` could be a small pull request of their own, without any discussion of the compiler.

## 5. Limits

- "Derived" means derived from the declared categories. Whether a domain declared a `GcdDomain` has a correct `gcd` is another question.
- The stronger test is a prototype of ours. As a control, it derives `Field` for `Fraction(Integer)` and refuses it for `Integer`; and for nine types like those in section 2, with `Integer` or a similar parameter, `has` in the interpreter gave the same answer. An error in it could hide a wrong claim.
- For the 16 claims from the compiler's table we read the code. We did not test each package.
- Claims are recorded where the compiler asks. `pretend` and code that is never asked about are not covered.
- `integrate(1/(x^2 + a), x)` in `FunctionSpaceIntegration` with `R = Polynomial(Integer)` stops with "impossible", from `fpoly_factor` in `intpar.spad`. With `R = Integer` it works. We did not look for the cause.

## 6. Reproducing it

Tool: `CLAIMS=out.txt fricas -nosman`, then `)lisp (load "category-claims.lisp")` and `)compile file.spad`. All 357 files take about three minutes on two cores. Local build of `50fcb9c9` (SBCL 2.2.9): 100 claims of the first kind in 46 files, 78 of them derived; 42 of the second kind in 18 files.

Tests: [`claims.spad`](claims.spad) and [`claims.input`](claims.input) at commit `f19328d`:

| Run | Result |
|---|---|
| `20261222-165754-category-claims-release` (1.4.0) | 17 tests, no unexpected failures or passes |
| `20261222-165756-category-claims-dev` (dev build) | the same |

The two interpreter checks in the table (`GuessPolynomial`, `GaloisGroupPolynomialUtilities`), the integrals and the GF(3) factorizations were run in the local build only.

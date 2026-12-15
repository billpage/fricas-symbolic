# 0018. The coefficient domain's elements are numerals: refuse other coefficient domains when the type is built

- Status: Accepted
- Date: 2026-12-14
- Decided by: Bill Page, 2026-12-15
- Spec: §3.1 (new hypothesis (Coef)), §4.3 Proposition 2 and its proof (A.4), Realisation §1

## Context

Kurt Pagani's reply to the v0.1.0 announcement on fricas-devel ("[ANN] fricas-symbolic 0.1.0", 2026-12-13) mixed two domains in one expression:

```text
B := 'B::SymbolicExpression(Integer,[basic])
P := 'P::SymbolicExpression(Integer,[polynomial])
B*P-P*B      -- displayed P*B-B*P
P*B-B*P      -- displayed 0
```

Taking it apart (FriCAS 1.4.0 release, v0.1.0 libraries; runs `kurt-ps-towers` to `kurt-ps-towers-4`, 2026-12-14):

- There is no `*` between the two domains, so the interpreter builds a tower with `FunctionSpaceFunctions2` `map`, the left operand's domain outside: `B*P` lands in `SymbolicExpression(SymbolicExpression(Integer,[polynomial]),[basic])`, `P*B` in `SymbolicExpression(SymbolicExpression(Integer,[basic]),[polynomial])`, and the difference in a type with three levels. One name then denotes two different elements: in `B*P`, `B` is a variable of the outer domain and `P` a constant of its coefficient ring; in `P*B` it is the other way round.
- In the outer domain with `[basic]` the difference is not zero (`zero?` gives `false`), which is right for that tower. In the outer domain with `[polynomial]` it is `0`, although the two products have different values (`zero?(value a - value b)` gives `false`): the normaliser cancels `(* B P)` against `(* B P)` by name. That is a wrong result.
- `check`, which tests (Val), already returns `false` for the two products once they are in the tower.

The interpreter is not needed to reach this. With `R = Polynomial Integer` (run `d0018-coefficient-rings`), the constant `x` of `R` and the variable `x` both have the written form `x`; `check` is `false` for both, and their difference normalises to `0` under `[polynomial]`. `Expression(Polynomial(Integer))`, the value domain of that `SymbolicExpression`, is refused by the interpreter itself as "not a valid type".

The cause is a hypothesis that the specification uses but does not state. §3.1 makes the numerals (the elements of $`K = \mathrm{Frac}(R)`$) the constants of the term language, and evaluation maps every symbol to the variable of `Expression R`. The proof of Proposition 2 (A.4) is an induction over the operations whose base case, the leaves, is not written out: a variable $`x`$ has form $`x`$ and value $`x`$, and a constant $`c \in R`$ has form $`\mathrm{convert}(c)`$ and value $`c`$, so (Val) at a leaf needs $`[\![\mathrm{convert}(c)]\!] = c`$. That holds when $`c`$ is a numeral and fails when its form contains a variable. The code requires of $`R`$ only `Join(ComparableRepresentation, GcdDomain, CharacteristicZero, RetractableTo Integer, ConvertibleTo InputForm)`, which admits `Polynomial Integer`, `Fraction Polynomial Integer`, `Expression Integer`, `Complex Integer` and `SymbolicExpression` itself; `Symbolic` admits `Polynomial Integer` and `SymbolicExpression(…)` (run `d0018-coefficient-rings`).

What the package needs (runs `d0018-coefficient-rings`, `d0018-mixing-and-numeric`):

- The test suites, the tutorial and the recorded runs use `Integer`, `Float` and `DoubleFloat` only; the specification and Realisation §3 also name `Fraction Integer`. `check` holds for `Fraction Integer` and `Float`.
- `Complex Integer` fails (Val) already for a constant: `1+2*%i` has the form `(/ (complex 1 2) (complex 1 0))` and `check` is `false`. Complex coefficients are not supported in practice either.
- Mixing with `Expression Integer` and `Polynomial Integer` does not build towers: `x + y` with `y` of either type resolves to `SymbolicExpression(Integer, [basic])`, and `check` holds.

## Options

1. **State the hypothesis in the specification only.** The interpreter would still build the towers without being asked, as in Kurt's session, and give wrong results.
2. **State it and enforce it when the type is built** (proposed). Admit as $`R`$ exactly the domains whose elements are numerals: `Integer`, `Fraction Integer`, `Float` and `DoubleFloat`, tested by category (`IntegerNumberSystem`, `QuotientFieldCategory(Integer)`, `FloatingPointSystem`), as the admissibility of $`A`$ is checked now (decisions 0009, 0016).
3. **Make constants unambiguous in the written form,** for example a node `(%coef c)` whose value is the constant $`c \in R`$, so that towers become correct. This extends the constants of $`\Sigma`$ from $`K`$ to $`R`$ and changes the term language, (Disp), the term order, every normaliser (a constant with variables inside is neither a numeral nor an atom) and the Lean model, whose coefficients are $`\mathbb Q`$. It rests on `Expression R` for such $`R`$, which the interpreter refuses as a type. No use is known that needs it.
4. **Conversions between axiom lists,** `SymbolicExpression(R, A1)` to `SymbolicExpression(R, A2)` and the same for `Symbolic`, so that a mixed expression could resolve to one flat domain. Complementary to option 2, not a fix by itself: it does not stop towers over `Polynomial Integer`, and whether the interpreter would prefer it to a tower is untested.

## Decision

Option 2. New hypothesis **(Coef)** in spec §3.1: every element of $`R`$ is a numeral, so $`[\![\mathrm{convert}(c)]\!] = c`$ for every $`c \in R`$; in FriCAS this means that $`R`$ is one of `Integer`, `Fraction Integer`, `Float` and `DoubleFloat`. Proposition 2 states (Coef) as a hypothesis and its proof gains the base case for leaves. `SymbolicExpression(R, A)` and `Symbolic(R, A)` signal an error when they are instantiated with any other $`R`$.

A prototype (branch `claude/decision-0018-prototype`, commit `05e0161`, runs `d0018-proto-probes` and `d0018-proto-make-check`) adds the check to both constructors. The four domains are admitted; `Polynomial Integer`, `Fraction Polynomial Integer`, `Expression Integer`, `Complex Integer`, `SymbolicExpression(Integer,[basic])` as $`R`$ of either constructor are refused with "the coefficient domain must be Integer, Fraction Integer, Float or DoubleFloat"; Kurt's `B*P`, `B*P-P*B` and `P*B-B*P` stop with that error instead of giving a result; `x + y` with `y` an `Expression Integer` or `Polynomial Integer`, and `x + 1/2`, are unchanged; `make check` gives 236 and 407 tests with 0 unexpected failures or passes, as on `main`.

Implemented as the prototype's check (comments now cite Realisation §1), with the tests listed under Consequences. `make check` gives 248 and 415 tests with 0 unexpected failures or passes (run `d0018-impl-make-check`, branch `claude/decision-0018-impl`, commit `ae409c2`); run `d0018-impl-probe-messages` shows that each must-fail case stops with the constructor's message, not with another error.

Option 4 is left open, for a later decision if a use appears. Option 3 is recorded as future work.

## Consequences

- (Val) and Proposition 2 hold for every domain that can be built; the wrong `0` of Kurt's example cannot occur.
- Mixing two axiom lists in one expression is an error, with a message, instead of a silent tower. To combine elements of two axiom lists, read one into the other's domain, for example `convert(form B)@Symbolic(Integer,[polynomial])` (run `d0018-proto-probes`: then `B*P - P*B = 0` is `true`).
- `Complex Integer` and other coefficient domains are no longer accepted. They were not tested or documented, and `Complex Integer` failed (Val) already.
- No test, document or recorded run uses another coefficient domain, so nothing else changes. The Lean development is unaffected: its model already takes numerals from $`\mathbb Q`$.
- The prototype's message names the constructor but not the offending domain; naming it would help when the interpreter built the type.
- Tests: in `symexpr.input` and `symbolic.input`, the testcase "(Coef): the coefficient domain's elements are numerals (spec 3.1, decision 0018)". It builds both constructors over the four admitted domains, and has must-fail cases (`testLibraryError`) for `Polynomial Integer`, `Expression Integer`, `Complex Integer` and `SymbolicExpression(Integer, [basic])` as $`R`$ of each constructor. In `symexpr.input` it also has Kurt's `B*P` and `P*B-B*P` as must-fail cases, checks that mixing with `Expression Integer`, `Polynomial Integer` and `1/2` keeps (Val), and that reading both into `Symbolic(Integer, [polynomial])` gives `B*P - P*B = 0`.
- Separate from this decision: in the same runs `x + sqrt(2)` on `SymbolicExpression(Integer, [basic])` stops with "The function coerce with signature AlgebraicNumber -> % is missing" (run `d0018-mixing-and-numeric`); to be recorded and fixed on its own.

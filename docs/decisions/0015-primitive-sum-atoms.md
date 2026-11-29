# 0015. Sum factors are primitive, and a negative product is a negated product

- Status: Accepted
- Date: 2026-11-29
- Decided by: Bill Page (option 1, with the sign rule), 2026-11-29
- Spec: §3.4 (atoms, trees of P4, M4 and M5, the paragraph on numeral times sum); plan [`lean-presentation-axioms.md`](../plans/lean-presentation-axioms.md) §5.8 and §8 question 7

## Context

(N2) fails in the Spad normaliser for the rungs that have `linear` without `ring`: P4, P4 + M4 and P4 + M5 (plan §5.8, run `20261128-164853-nested-atoms-n2`). With `linear`, $`n\cdot(x+y) = n\cdot x + n\cdot y`$, so a sum that is a factor of a product is fixed only up to a numeral, and the normaliser keeps whatever numeral was written inside it. `z*(2*x+2*y)` and `2*z*(x+y)` are equal under the axioms and have different forms.

Reproducing this turned up a second, independent failure that the plan does not list. **A product with a negative numeral coefficient has two trees.** `(-1)*x` is stored with a leading negative numeral, while `-x` goes through the signed-sum path and is stored as a unary minus. They are equal under `linear` and differ as trees (runs `nested-probe-minus-one` and `nested-probe-negative-monomial`, `main` at `d080f4e`). It has nothing to do with sums as factors, so Option 1 of the plan alone would not close it.

A property test, which needs no oracle, finds both failures on `main`. For random terms $`a, b`$ and a numeral $`n`$ it compares the normal forms of the two sides of one instance of an axiom, for example $`n(a+b)`$ against $`na+nb`$, and $`(na+nb)^2`$ against $`n^2(a+b)^2`$ (run `nested-fuzz-identities`). No existing test covers (N2) on random terms of P4, P4 + M4 or P4 + M5; the random tests of (N2) are for Ring and Field.

## Options

1. **Make the sum factor primitive and move its content into the coefficient** (proposed). A sum that is an atom of $`\cdot`$ is stored as $`k\cdot s`$ with $`s`$ primitive: its coefficients, the constant included, are coprime integers, and its first term in $`\prec`$ order is positive. The content $`k`$ is a positive rational times the sign of that first term, and it joins the numeral coefficient of the enclosing product. A product with a negative numeral coefficient $`c`$ is stored as the negation of the product with coefficient $`\lvert c\rvert`$, as the first term of a sum already is (§3.4, sums of P4).
2. **Restate what the axiom sets promise.**
   - (2a) *Equality finer than $`=_A`$* on these rungs: two terms are equal only if they have the same normal form, whether or not the axioms identify them. Then $`T/{=}`$ is not the free algebra in the variety of $`A`$, and `eval` (decision 0011) would not be the universal map, since two terms that every model of $`A`$ identifies would be distinct elements. Lean's R2, R3 and E2 for these rungs, and (N2) itself, would have to be restated.
   - (2b) *Refuse `linear` without `ring`.* Then there are no nested atoms to normalise. It removes P4, P4 + M4 and P4 + M5, and with them `GeneralSymbolicExpression(R, [..., linear, powers])`, which decisions 0008 and 0009 admit. It also contradicts them: they define `linear` and `commutativity` for both operators with no `ring` required.
   - (2c) *Restrict (N2)* to terms without a sum factor and without a lone negative monomial. This is correct but it is a weaker promise than the free algebra, and it leaves the user to know which terms are outside it.

## Decision

Option 1. It is the only option that keeps what the design already promises: that for an admissible $`A`$ on the ladder, $`s =_A t`$ if and only if $`N_A(s) = N_A(t)`$ (§3.4), that `SymbolicTerm(R, A)` is the free algebra (§3.2), and that the bridge of decision 0011 is the universal map. Option 2 changes those promises to fit the code.

It also keeps G1 and (Disp). The change of structure is made by an axiom of the active set, and not by the display: factoring a numeral out of a sum is the axiom `linear` read from right to left, and the product is rearranged by `commutativity` and `associativity`, both of which the rungs require. The display shows the stored form, and reading it back gives the stored form (below).

The spec changes (§3.4):

- *Atoms.* Under `linear`, an atom of $`\cdot`$ that is a sum is primitive, and its content is a factor of the enclosing product.
- *Trees of both operators.* A product with a negative numeral coefficient $`c`$ is the unary minus of the product with $`\lvert c\rvert`$. This gives $`-x = (-1)\cdot x`$ the single tree `-x`, and $`(-2)xy`$ the tree `-(2*x*y)`.
- *Numeral times sum.* A numeral times a sum is scalar multiplication, and the nested case follows from it: the sum factors of a product are made primitive.

The Field rung already has the same convention for its fractions ("integer coefficients with no common factor, the first term of $`q`$ positive"). So the ladder gets one convention, and the Field rung is unchanged: it has no nested atoms, since distributivity expands them.

## What was checked, on a prototype

The patch is not in the repository. It adds `primSum` and `snorm` to `gsexpr.spad` (about 60 lines, kept in the project note `claude/sexpr-nested-atoms.md`). All runs are on FriCAS 1.4.0, `main` at `d080f4e` plus the patch.

- **Property fuzz** (`nested-proto-fuzz2`): 400 random trials for each of 14 identities in P4 + M4 and 10 in P4 + M5, covering numerals times sums, sums under powers, negative powers under quotients, quotients by numeral multiples, and signs. 0 failures in all 24. Several of them fail on `main` (`nested-fuzz-identities`). The same fuzz without `powers` (P4 alone, eight identities) also had no failures on the patch (`nested-proto-fuzz`). A first version of the patch had left failures in `powers` (`nested-proto-fuzz`), because the sign rule was also applied to sums; it is applied to products only.
- **The five pairs of plan §5.8**, and the extra cases `(2*x+2*y)^2 = 4*(x+y)^2`, `(2*x+2*y)^(-1) = (1/2)*(x+y)^(-1)` and `(-1)*x = -x`: all true (`nested-proto-pairs2`).
- **Existing tests, unchanged:** symterm 239 tests and gsexpr 199 tests, 0 unexpected failures or passes (`nested-proto-check-symterm`, `nested-proto-check-gsexpr`).
- **(Disp):** the display reads back as the stored form for 15 new shapes, among them `z*(-x-y)`, `(-2*x-2*y)^2`, `z/(-x-y)`, `-(3*(x+2))` and `(-1/2)*x*(y+1)` (`nested-proto-disp`).
- **Tutorial:** the walkthrough `docs/tutorial/tutorial.input` gives the same output on `main` and on the prototype (runs `nested-tutorial-main` and `nested-tutorial-proto`, compared by reading). It uses `linear` only on sums.
- **Floats:** three examples in $`R = \text{Float}`$ behave as expected, e.g. `v*(2.0*u+4.0*v)` and `2.0*v*(u+2.0*v)` have the same form. This is not a proof: decision 0010 excuses (N2) where numerals round, and the content $`k`$ is a numeral that may round.

Not checked: the Field and Ring rungs under the fuzz (their code is not touched, and their existing tests pass), a rung with `annihilation` or `involutions` and `linear`, and speed. The content needs a gcd and an lcm of the coefficients of each sum factor at each construction; the cost has not been measured.

## Consequences

- The forms change for a product that has a sum factor with a numeral content or a negative first term, and for a lone negative monomial, in the rungs with `linear`:

  | Term | Form on `main` | Form after this decision |
  |---|---|---|
  | `z*(2*x+2*y)` | `z*(2*x+2*y)` | `2*z*(x+y)` |
  | `z*(-x-y)` | `z*(-x-y)` | `-(z*(x+y))` |
  | `(2*x+2*y)^2` | `(2*x+2*y)^2` | `4*(x+y)^2` |
  | `(-1)*x` | `(-1)*x` or `-x`, by how it was built | `-x` |

  Sums, `2*(x+y)` (a sum), and products whose sum factors are already primitive keep their forms: `x*(y+z)` and `(x+y)*(x-y)` are as before.
- `GeneralSymbolicExpression(R, A)` with these groups changes in the same way, since it uses the same library; `SymbolicExpression(R)`, which has no `linear`, does not. (I) needs only (S) and (N1), so the alias and the value are unaffected.
- (N2) for these rungs becomes testable, and the property test above is added to `symterm.input` with the implementation, with must-fail tests (`xftestTrue`) for the old forms.
- In Lean, `N2_counterexample` stays as a regression theorem for the old rule set, as L10 does. The nested normal form of `Nested.lean` is to mirror the new one, including the sign rule, and R2 and R3 are then proved for it (plan §5.8).
- No change to the properties of the ladder: soundness of the groups (E1) and the order $`\prec`$ are as before, and the new forms are reached by steps of the axioms between defined terms.

## Implementation

Done in one branch and one pull request (`claude/nested-atoms-impl`): `gsexpr.spad` (`primSum`, `snorm`, and their use in the product, quotient and power constructors), the tests (`symterm.input`: three testcases "nested atoms, P4 / M4 / M5", with the property test of 46 axiom-instance identities and must-fail tests for the old forms; `gsexpr.input`: the new forms and (Val)), and the status lines in `docs/INDEX.md`. The tutorial output does not change. With the patch, symterm has 356 tests and gsexpr 205, with 0 unexpected failures and 0 unexpected passes (runs `impl-check-both`, FriCAS 1.4.0, commit `23f7ab9`). The new symterm tests against the unpatched library give 89 unexpected failures and 6 unexpected passes (`impl-new-tests-on-main`), so they do detect the defect.

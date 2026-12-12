# 0017. `eval` is a function of the element: substitute into the value when the written form becomes undefined

- Status: Accepted
- Date: 2026-12-12
- Decided by: Bill Page, 2026-12-12
- Spec: §3.3, property (Sub); §2.5 ([decision 0014](0014-equality-on-defined-terms.md)) is unchanged

## Context

Known issue 1 of the tutorial: on `SymbolicExpression(Integer, [basic])`, `sum(x^2, 'x=1..3)` stopped with `catdef: division by zero`, where `Expression Integer` gives 14. Taking it apart (FriCAS 1.4.0, release, `main` at `b696b05`, runs `sumdiv-dissect` and `sumdiv-depth`, 2026-12-12):

- The library sums by an antidifference $`g`$, with $`\sum_{x=a}^{b} f = g(b+1) - g(a)`$. For $`f = x^2`$ the value of $`g`$ is right, $`(2x^3-3x^2+x)/6`$, but its written form is $`(x-1)^2\cdot\big(\tfrac16+\tfrac12(x-1)+\tfrac13(x-1)^2\big)/(x-1)`$. The denominator cancels in the value, not in the form.
- `eval` substituted into the written form and rebuilt it node by node through the operations, each of which computes its value first (§2.5). At $`x = 1`$ the node $`\ldots/(x-1)`$ divides by zero, though the whole has the defined value $`0`$.
- So sums from $`1`$ of `x^2`, `x^3` and `x*x` failed, and so did `sum(x^2, 'x=1..n)`; sums from $`0`$ or $`2`$ worked, and so did `x`, `2*x` and `x^2+1`, whose antidifferences have no such denominator. `[identities]` and `[polynomial]` failed too; `[rational]` worked, because the field normaliser reduces the fraction.
- The cause is not summation: `eval((x^2-1)/(x-1), x = 1)`, `eval(x/x, x = 0)` and `eval(x*(1/x), x = 0)` failed in the same way, where `Expression Integer` gives `2`, `1` and `1`. `limit((x^2-1)/(x-1), x = 1)` gave `2`.

In design (I) equality is equality of values, so $`(x^2-1)/(x-1)`$ and $`x+1`$ are the same element. `eval` gave `2` for one and an error for the other: it was not a function on the domain. No result was wrong; the failures were all errors.

## Options

1. **Keep the written substitution** and document the error. Consistent with "only defined terms are built" (§2.5), but `eval` does not respect `=`, and library algorithms that evaluate antidifferences or antiderivatives fail where `Expression` succeeds (goal G6).
2. **Substitute into the value always,** and lift the result. Correct, but the written form is lost even where it could be kept, against G1.
3. **Substitute into the written form when every node of the rebuilt tree is defined, otherwise into the value** (proposed). `subst` already did the second for a kernel that is not a symbol.
4. **Simplify the forms that library algorithms produce** (cancel common factors). Treats one source of removable singularities, not those a user writes, and changes forms that (Disp) says are kept.

## Decision

Option 3: property (Sub) of spec §3.3. The value of `eval((t, v), σ)` is always $`v\sigma_E`$, the substitution in `Expression R`. Its form is the written substitution $`\mathrm{nf}_A(t\sigma)`$ if every node of $`t\sigma`$ is defined, and otherwise the form of $`v\sigma_E`$, as for results of library algorithms. Where $`v\sigma_E`$ is undefined (a pole), `eval` stops with the error of `Expression R`.

A prototype (branch `claude/eval-removable`, commit `5e98d0f`, runs `eval-removable-check` and `eval-removable-probes`) gave `sum(x^2, 'x=1..3)` = 14, `sum(x^3, 'x=1..3)` = 36, `sum(x^2, 'x=1..n)` equal to $`n(n+1)(2n+1)/6`$ with `check` true, `eval((x^2-1)/(x-1), x = 1)` = 2, `eval(x/x, x = 0)` = 1, and `eval(1/(x-1), x = 1)` still an error; `make check` passed unchanged.

## Consequences

- `eval` and `subst` respect equality, and keep (Val).
- Known issue 1 of the tutorial is fixed and retired.
- Where the written substitution is undefined, the result shows the value's form, not the written one. The written form of other results is unchanged.
- The forms that `sum` produces still show the algorithm's structure, for example `(1+n-1)^2*(…/(1+n-1))` for `sum(x^2, 'x=1..n)`. Correct, and kept by (Disp); simplifying them is a separate question.
- `Symbolic(R, A)` is not affected: its equality is $`=_A`$, under which $`(x^2-1)/(x-1)`$ and $`x+1`$ are different terms unless $`A`$ contains `field`.
- Tests: `symexpr` "eval is a function of the element", with the cases above, sums with lower bound 1 and a symbolic bound, a pole that must still fail, a written form that must be kept, and must-fail cases. Implemented at `280c5b4` (branch `claude/decision-0017`): `make check` gives 236 and 407 tests with 0 unexpected failures or passes (run `d0017-make-check`); the same `symexpr.input` against `main` at `b696b05` gives 15 unexpected failures (run `d0017-tests-vs-main`).

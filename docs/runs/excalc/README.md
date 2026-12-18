# EXCALC acceptance corpus: Kurt Pagani's examples

These are computations that Kurt Pagani made with REDUCE's exterior-calculus package EXCALC and with his own FriCAS package `extcalc`. He sent them in the release thread (fricas-devel, "[ANN] fricas-symbolic 0.1.0", archives of 2026-12-16 and 2026-12-17) and gave permission to use them (same thread, 2026-12-17). They are the first entries of the acceptance corpus that [future-work §5](../../future-work.md#5-excalc-as-a-source-of-requirements) asks for: real uses that a design for exterior forms in fricas-symbolic should be able to reproduce.

Each script is a **recorded run**. It has must-pass checks and must-fail variants (a sign or a term changed), so that a check that cannot fail is noticed. The transcript beside each script is the run's own output.

| Script | What it computes | Transcript | Result |
|---|---|---|---|
| [`formulary_r4.red`](formulary_r4.red) | Kurt's formulary: Maxwell's equations in forms on $`\mathbb R^4`$ (his file, unchanged) | | |
| [`formulary_r4_checks.red`](formulary_r4_checks.red) | the 23 identities of the formulary as checks | [`.out`](formulary_r4_checks.out) | `CHECKS 28`, `FAILURES {}` |
| [`formulary_r4_extcalc.input`](formulary_r4_extcalc.input) | the same formulary in FriCAS with `extcalc`, extended to 37 identities | [`.out`](formulary_r4_extcalc.out) | 47 tests, 0 unexpected failures, 0 unexpected passes, 6 expected failures |
| [`ineq2.red`](ineq2.red) | the algebra behind an inequality on a Riemannian manifold (his file, unchanged) | | |
| [`ineq2_checks.red`](ineq2_checks.red) | checks on `ineq2.red`, the key one $`r_5 = 0`$ | [`.out`](ineq2_checks.out) | `CHECKS 8`, `FAILURES {}` |
| [`ineq0.red`](ineq0.red) | a session with a $`p`$-form and a $`(p+1)`$-form in dimension $`n`$, rebuilt from its transcript | [`.out`](ineq0.out) | |
| [`ineq0_checks.red`](ineq0_checks.red) | checks on the identities of `ineq0`, and two limitations of REDUCE | [`.out`](ineq0_checks.out) | `CHECKS 9`, `FAILURES {}` |

The notes and TeXmacs sessions that came with the scripts (the PDFs "Formulary: Lorentz R4", "Inequality", "Formulary" with Lemma 1, "p-vector fields", "Generic forms in $`\mathbb R^{3+1}`$", "Moving frames I", "Pull back vs. Hodge") are Kurt's own papers and are not copied here. Two sessions survive only as PDF transcripts; `ineq0.red` was rebuilt from one of them.

## 1. Maxwell's equations on $`\mathbb R^4`$

**Setting.** Coordinates $`x^1, x^2, x^3`$ for space and $`x^4`$ for time, the coframe $`\sigma^i = dx^i`$ and the metric of signature $`(-,-,-,+)`$. For a function $`f`$ and a vector $`v = (v_1, v_2, v_3)`$ of functions of all four coordinates, the formulary writes the forms of 3-dimensional vector analysis as

```math
[f]_0 = f, \qquad [v]_1 = v_1\, dx^1 + v_2\, dx^2 + v_3\, dx^3, \qquad
[v]_2 = v_1\, dx^{23} - v_2\, dx^{13} + v_3\, dx^{12}, \qquad [f]_3 = f\, dx^{123},
```

where $`dx^{ij} = dx^i \wedge dx^j`$ (`vecfrm` in the REDUCE file, `VF0` to `VF3` in the FriCAS file). The fields are two vectors $`D`$ and $`H`$, a charge density $`\rho`$ and current $`j`$, and a potential $`(a, \Phi)`$. They enter three forms on $`\mathbb R^4`$:

```math
F = [D]_2 - [H]_1 \wedge dx^4, \qquad J = [\rho]_3 - [j]_2 \wedge dx^4, \qquad A = [a]_1 - \Phi\, dx^4 .
```

**The split of $`d`$.** On a form with coefficients in all four coordinates, $`d = d' + dx^4 \wedge \partial_4`$, where $`d'`$ differentiates in space only (Kurt's `d3`). On the 3-dimensional pieces, $`d'`$ is vector analysis:

```math
d'[f]_0 = [\mathrm{grad} f]_1, \qquad d'[v]_1 = [\mathrm{curl} v]_2, \qquad d'[v]_2 = [\mathrm{div} v]_3 .
```

Every identity of the formulary is a statement in 3 dimensions plus a part with $`dx^4`$. For example (eqs 13 and 14):

```math
dF = [\mathrm{div} D]_3 + \bigl[\partial_4 D - \mathrm{curl} H\bigr]_2 \wedge dx^4, \qquad
d{\star F} = [\mathrm{div} H]_3 + \bigl[\partial_4 H + \mathrm{curl} D\bigr]_2 \wedge dx^4 .
```

So $`dF = J`$ is the pair $`\mathrm{div} D = \rho`$, $`\partial_4 D = \mathrm{curl} H - j`$, and $`d{\star F} = 0`$ is the pair $`\mathrm{div} H = 0`$, $`\partial_4 H = -\mathrm{curl} D`$. Kurt's `example_eq0` prints these component by component; they are at the end of [`formulary_r4_checks.out`](formulary_r4_checks.out). From $`dd = 0`$, $`dF = J`$ gives $`dJ = 0`$, which is the continuity equation (eq 12):

```math
dJ = -\bigl[\partial_4 \rho + \mathrm{div} j\bigr]_3 \wedge dx^4 .
```

Kurt adds (2026-12-17) that $`dJ = 0`$ and the Minkowski signature already give this structure, and that the signature is what gives Lenz's rule: with a Euclidean signature, $`H`$ becomes $`-H`$ in $`\star F`$. The FriCAS run checks that remark: with the metric $`\mathrm{diag}(1,1,1,1)`$, $`\star F = -[H]_2 + [D]_1 \wedge dx^4`$ and $`\star\star F = F`$, against $`\star F = [H]_2 + [D]_1 \wedge dx^4`$ and $`\star\star F = -F`$ for $`(-,-,-,+)`$.

**The identities checked.** In the REDUCE file, `eqs(1)` to `eqs(23)`:

| eqs | content |
|---|---|
| 1–4 | $`J`$, $`F`$, $`\star F`$ and $`A`$ in 3+1 form |
| 5–11 | the Hodge star on each piece; $`\star\star F = -F`$, since $`\star\star = (-1)^{p(n-p)}\,s`$ with $`p = 2`$, $`n = 4`$ and $`s = \mathrm{sign}\det g = -1`$ |
| 12–14 | $`dJ`$, $`dF`$ and $`d{\star F}`$ |
| 15–21 | $`dA`$, $`\star dA`$, $`d{\star dA}`$, $`{\star d \star dA}`$, $`d{\star A}`$ (the Lorenz-gauge expression $`\partial_4\Phi + \mathrm{div} a`$), $`{\star d\star A}`$ and $`d{\star d \star A}`$ |
| 22–23 | the Laplace–de Rham operator $`\Delta = d\delta + \delta d`$ with $`\delta = \star d \star`$ (Kurt's note: this sign holds in every degree when $`n = 4`$) acts on $`A`$ componentwise as the wave operator $`\Delta_3 - \partial_4^2`$ |

The FriCAS file has the same equations as `eq3` and `eq5` to `eq23` (eqs 1, 2 and 4 are its definitions of $`J`$, $`F`$ and $`A`$) and adds:

| eqs | content |
|---|---|
| 27–28 | the interior product of a vector field $`u`$ with $`F`$ and $`\star F`$ |
| 29–32 | the invariants $`F \wedge F = -2\, (D \cdot H)\, \eta`$, $`F \wedge \star F = (\lvert D\rvert^2 - \lvert H\rvert^2)\, \eta`$, $`A \wedge \star A`$ and $`A \wedge J`$, with $`\eta = dx^{1234}`$ |
| 33–45 | energy and momentum: interior products with $`D' = (D, 0)`$ and $`H' = (H, 0)`$; eq 39 is Poynting's theorem in this notation, $`d\star\bigl(i_{D'}{\star F} - i_{H'} F\bigr) = \bigl(\partial_4(\lvert D\rvert^2 + \lvert H\rvert^2) + 2 \mathrm{div}(D \times H)\bigr)\,\eta`$ |

**Must-fail variants.** Both runs check five variants, each with one sign changed: $`\star\star F = +F`$; $`dJ`$ with the opposite sign; $`dF`$ with $`+\mathrm{curl} H`$; the wave operator with $`+\partial_4^2`$; and $`\star[\rho]_3 = +\rho\, dx^4`$. The FriCAS run also checks that the Minkowski formula for $`\star F`$ fails for the Euclidean metric.

**Notes from Kurt's file.** `grad`, `div` and `curl` were renamed `grad3`, `div3` and `curl3` because those names are already defined when REDUCE starts. A wedge product inside a larger expression needs `tmp := ...` around its first factor. For second derivatives in $`x^4`$ only `@(f, x(4), x(4))` works, not `df(f, x(4), 2)`.

**What `extcalc` is.** Kurt's FriCAS package `ExteriorCalculus` ([nilqed/spadlib](https://github.com/nilqed/spadlib/tree/master/extcalc), MIT licence) works over FriCAS's `DeRhamComplex(Integer, [x1, ..., xn])`: forms in a fixed list of coordinates, with a metric as a matrix, the Hodge star, the interior product and the codifferential computed on coefficients. Kurt notes that it is not comparable with EXCALC. The formulary is a fixed-dimension computation, though, and any exterior calculus in coordinates can check it; it passes in both systems.

## 2. An inequality on a Riemannian manifold (`ineq2`)

**The question.** Kurt's note "Inequality" takes a compact Riemannian manifold $`M`$ of dimension $`n`$, a function $`u`$, a function $`f`$ of one variable and a vector field $`X`$, and expands the norm of the form $`{\star du} + f'(u)\, i_X \eta`$, where $`\eta`$ is the volume form. The cross term becomes a divergence term and a boundary term, and the expansion leads to a lower bound for $`\lVert du\rVert^2 \lVert f'(u)\, i_X \eta\rVert^2`$ with equality if and only if $`{\star du} + f'(u)\, i_X\eta = 0`$. The REDUCE session checks the pointwise algebra of that expansion; the integration and Stokes's theorem are done by hand.

**The script.** In `ineq2.red` the function is called $`f`$ and the function of it $`\Phi`$, the vector field $`v`$, and the form is

```math
\omega = df + \Phi'(f)\, \star(v \lrcorner \eta),
```

with `spacedim n` symbolic, the metric sign `sgn` symbolic, `tvector v` and `fdomain Phi = Phi(f)`, so that $`d\Phi = \Phi'(f)\, df`$. Then:

- `q2` is $`\omega \wedge \star\omega = df \wedge \star df + \mathrm{sgn}\, \Phi'^2\, (v \lrcorner \eta) \wedge \star(v \lrcorner \eta) + 2\, \mathrm{sgn}\, \Phi'\, (v \lrcorner \eta) \wedge df`$;
- `r3` is the Leibniz rule $`d\bigl(\Phi\, (v \lrcorner \eta)\bigr) = \Phi\, d(v \lrcorner \eta) - (-1)^n\, \Phi'\, (v \lrcorner \eta) \wedge df`$;
- `r5` subtracts the square terms and $`2\, \mathrm{sgn}\, (-1)^n`$ times $`\Phi\, d(v \lrcorner \eta) - d\bigl(\Phi\, (v \lrcorner \eta)\bigr)`$.

The run gives `r5 := 0`, so

```math
\omega \wedge \star\omega = df \wedge \star df + \mathrm{sgn}\, \Phi'(f)^2\, (v \lrcorner \eta) \wedge \star(v \lrcorner \eta)
  + 2\, \mathrm{sgn}\, (-1)^n \Bigl( \Phi(f)\, d(v \lrcorner \eta) - d\bigl(\Phi(f)\, (v \lrcorner \eta)\bigr) \Bigr).
```

Integrated over $`M`$, $`d(v \lrcorner \eta) = (\mathrm{div} v)\, \eta`$ (Cartan's formula for $`L_v \eta`$), and Stokes's theorem turns the exact form into an integral over $`\partial M`$. Since the left side integrates to $`\lVert \omega \rVert^2 \ge 0`$ for every scaling $`v \to t v`$, the quadratic in $`t`$ has no two real roots, and that is the Cauchy–Schwarz-type bound of the note.

An earlier session (`ineq1`, kept only as a PDF transcript) had `q2 := q ^ # q` where `q1` was meant; with `q` undeclared, REDUCE treats it as a scalar, `q2` becomes `#(1)*q**2`, and `r5` does not vanish. Kurt has since found `ineq2.red`, which uses `q1`. The must-fail checks include that typo, the cross term with the opposite sign or without `sgn`, and $`\star\star df = (-1)^n\, \mathrm{sgn}\, df`$ in place of the correct $`(-1)^{n-1}\, \mathrm{sgn}\, df`$.

## 3. A $`p`$-form and a $`(p+1)`$-form in dimension $`n`$ (`ineq0`)

**The question.** Lemma 1 of Kurt's note "Formulary" bounds $`\lVert d\alpha\rVert^2 \lVert\beta\rVert^2`$ for a $`p`$-form $`\alpha`$ and a $`(p+1)`$-form $`\beta`$ by boundary and interior terms, by the same device: expand a square, rewrite the cross term with the Leibniz rule for $`d(\alpha \wedge \star\beta)`$, apply Stokes, and optimize a quadratic. The session works with $`\omega = d\alpha + \star\beta`$ with $`p`$ and $`n`$ symbolic.

**What is checked** ([`ineq0_checks.red`](ineq0_checks.red)):

- the double star, $`\star\star\alpha = (-1)^{np + p^2}\, \mathrm{sgn}\, \alpha`$, which is the textbook $`(-1)^{p(n-p)}\, \mathrm{sgn}`$, since $`p^2`$ and $`-p^2`$ have the same parity;
- the Leibniz rule $`d(\alpha \wedge \star\beta) = d\alpha \wedge \star\beta + (-1)^p\, \alpha \wedge d{\star\beta}`$;
- with $`\mathrm{sgn} = 1`$ as in the session, the cross terms of $`\omega \wedge \star\omega`$:

```math
D = \omega \wedge \star\omega - d\alpha \wedge \star d\alpha - \beta \wedge \star\beta
  = -(-1)^{n^2 + p^2}\, \star d\alpha \wedge \star\beta - (-1)^{np + n + p^2}\, d\alpha \wedge \beta .
```

**Signs need rules in REDUCE.** EXCALC writes the signs as powers of $`-1`$ with polynomial exponents and simplifies them only by rules that the user supplies. The session's rule `let (-1)**(2*q) = 1` has no tilde, so it applies to the symbol `q` alone; and even `(-1)**(2*~q)` does not match an exponent such as $`2np + 2n + 2p^2`$, because REDUCE does not factor it. With only the session's second rule, `let (-1)**(2*(n*p+p**2)) = 1`, the terms $`(-1)^{2n}\, \beta \wedge \star\beta - \beta \wedge \star\beta`$ remain; with `let (-1)**(2*n) = 1` as well (the third line of the `ineq1` session), $`D`$ is as above and agrees with Kurt's transcript. Both cases are in the checks.

**Two limitations, recorded as such.** REDUCE does not identify $`(-1)^{p(n-p)}`$ with $`(-1)^{np+p^2}`$, nor $`(-1)^{n^2+p^2}`$ with $`(-1)^{n+p}`$, although in each pair the exponents have the same parity for all integers. The checks record both as expected non-identities. With parity decided, the cross terms would read

```math
D = -(-1)^{n+p}\, \star d\alpha \wedge \star\beta - (-1)^{np+n+p}\, d\alpha \wedge \beta .
```

## 4. What the corpus asks of fricas-symbolic

| Feature used | In the examples | Proposal |
|---|---|---|
| symbolic degree `pform alpha = p` | `ineq0` | FW19 |
| symbolic dimension `spacedim n` | `ineq0`, `ineq2` | FW20 |
| functions with dependencies, `fdomain Phi = Phi(f)` | `ineq2`, the formulary | FW17, FW21 |
| metric, signature, Hodge star; a symbolic metric sign `sgn` | all | FW22 |
| interior product with a vector field, `tvector` | `ineq2`, FriCAS eqs 27–45 | FW15 |
| coordinates and a fixed frame | the formulary | FW18: a coordinate model as an `eval` target |
| signs $`(-1)^{e}`$ with $`e`$ a polynomial in $`n, p`$, decided by parity | `ineq0`, `ineq2` | FW26 |

The last row is the clearest gain over EXCALC. There each sign needs a rule by hand, and REDUCE cannot see that $`n^2 + n`$ is even. With exponents in the integer-valued polynomials, the parity of an exponent is decidable: written in the binomial basis, $`e = \sum_k c_k \binom{n}{k}`$ with integers $`c_k`$ (and likewise in several parameters), $`e`$ is even for all integer values exactly when every $`c_k`$ is even. These signs would then simplify without rules.

## 5. How the runs were made

**REDUCE.** Snapshot 2026-03-08, revision 7335, PSL build, run on 2026-12-17 with the runner of the `research:reduce` skill (`run_reduce.py SCRIPT.red`), which reports an error that REDUCE itself would pass over. A run passes when its status is `ok` and it ends with the `CHECKS` count stated at the top of the script and `FAILURES {}`. The `.out` files are the runner's cleaned copies of the output. To re-run, in this directory:

```
python3 run_reduce.py formulary_r4_checks.red
python3 run_reduce.py ineq2_checks.red
python3 run_reduce.py ineq0_checks.red
```

**FriCAS.** FriCAS 1.4.0, run on 2026-12-17. The script fetches `extcalc.spad` from nilqed/spadlib at commit `c88ffd70b2043ccd9fa7955f791c6c97b45af55b` (sha256 `20c718c2c779a5b8d44bec0306ac70640ed0343ae472fda3ac8b4a33426297d8`, printed in the transcript) and compiles it in a FriCAS sub-process. The equations are Kurt's `new_formulary_r4.input` unchanged; only its first line, `quickLoad "extcalc"`, is replaced. To re-run: `fricas -nosman < formulary_r4_extcalc.input`, and judge it by the `statistics()` summary.

**Provenance.** `formulary_r4.red` (his comment dated 2025-07-06) and the FriCAS formulary came in the archive of 2026-12-16, `ineq2.red` in that of 2026-12-17; both `.red` files are copied unchanged. `ineq0.red` is rebuilt from the PDF of a TeXmacs session (REDUCE CSL revision 7287), in the session's order, with one added line marked in the file.

*Credit.* The formulary, the inequalities and the scripts are Kurt Pagani's. The `_checks` drivers, the rebuilt `ineq0.red`, the FriCAS test harness around his equations and this description were added here.

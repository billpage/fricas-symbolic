# Future work

*Proposals for extending fricas-symbolic beyond release v0.1.0. This document is not normative and nothing in it is decided unless it says so. Under the project's rule, specification first, a proposal becomes a decision record and a change to the [specification](spec/sexpr-spec.md) before any code. Each proposal gives its source, what it needs first, and a possible first step. Started 2026-12-13, to be revised as the work goes on.*

## 1. Where the proposals come from

- **The present design.** Questions left open by the specification are listed in [ORIENTATION §6](../ORIENTATION.md#6-what-is-open) and [rationale §13](rationale.md#13-possible-extensions-and-open-questions); §2 below collects them.
- **The operator-calculus package.** The project [`billpage/oziewicz`](https://github.com/billpage/oziewicz) specified a FriCAS package for Oziewicz's coordinate-free operator calculus, including Cartan's calculus: [`supplement/fricas_package_spec.md`](https://github.com/billpage/oziewicz/blob/main/supplement/fricas_package_spec.md) (*the package spec*; its §10.4 proposes a layer shared with fricas-symbolic), a [review from the FriCAS side](https://github.com/billpage/oziewicz/blob/main/supplement/fricas_package_review.md) (*the review*, suggestions S1–S12) and a [response](https://github.com/billpage/oziewicz/blob/main/supplement/fricas_package_review_response.md) (*the response*). Two decisions by Bill Page are recorded there: on 2 December 2026, to share foundational code with fricas-symbolic and to factor out noncommutative and anticommutative algebras; on 3 December 2026, to pause the package at its specification, with the note that it may still be built as an extension and demonstration of fricas-symbolic. §3 and §4 below are that extension.
- **EXCALC.** Kurt Pagani has uses in mind for fricas-symbolic, among them something like REDUCE's differential-geometry package EXCALC by Eberhard Schrüfer ([manual, §20.21](https://reduce-algebra.sourceforge.io/manual/manualse147.html)). §5 relates EXCALC's features to the proposals.

Proposals are numbered FW1, FW2, … so that they can be cited.

## 2. Open questions in the present design

| No. | Question | Source |
|---|---|---|
| FW1 | **Display order of `Symbolic`.** Terms follow the structural order $`\prec`$, not degree: `(x+1)^2` shows as `2*x+x^2+1` under `[polynomial]`. A degree order changes only which canonical tree is chosen, so (N1)–(N3) are unaffected. | [plan](plans/symbolic-ladder.md) §4 |
| FW2 | **User rewrite rules on `Symbolic`** (G4): see below. | decisions 0007, 0008; fricas-devel, March 2026 |
| FW3 | **Axiom groups beyond `field`**, such as trigonometric identities. | ORIENTATION §6 |
| FW4 | **`evalIfCan(t, φ) : Union(D, "failed")`** where `eval` would divide by zero in $`D`$, and a `Union`-valued read-back. | decision 0014 |
| FW5 | **`eval` into a target whose axioms hold only on a subset**, such as `Float` for `field`. | decision 0011 |
| FW6 | **Categories per rung**, as separate constructors, if they become worth their cost (FriCAS 1.4.0 cannot make categories depend on $`A`$). | decision 0011 |
| FW7 | **Tidying the forms of library results**, such as those `sum` builds, as an operation separate from (Disp). | decisions 0002, 0017 |

**FW2 in detail.** What FriCAS requires (checked 2026-12-13 on FriCAS 1.4.0, [`docs/runs/future-work-domains.input`](runs/future-work-domains.input); `rule.spad` on upstream master is unchanged since 2026-07-31):

- The three constructors behind user rules, `RewriteRule`, `ApplyRules` and `Ruleset`, all take `F : Join(FunctionSpace(R), PatternMatchable(Base), ConvertibleTo(Pattern(Base)))`, with `R` a `Ring`. So no rule can be built over `Symbolic`, which is not a `FunctionSpace`.
- The matcher itself does not need `FunctionSpace`: `PatternMatch(Base, Subject, Pat)`, which exports `is?`, needs only `Subject : PatternMatchable(Base)`.
- None of FriCAS's tree domains is `PatternMatchable`: `InputForm`, `SExpression` and `OutputForm` are not, while `Polynomial Integer` and `Expression Integer` are.

The fricas-devel thread "pattern matching" (23–25 March 2026) started from a request by Martin R. to match `InputForm`. Waldek Hebisch's answers: there is no matching for `InputForm`; `Pattern` assumes FriCAS expressions, with operators and kernels, so a matcher for `InputForm` should probably not use that machinery; a matcher for one tree domain is easy to write, and the hard parts are a notation for match variables (he suggested something like `?(x)`) and support in the language; `OutputFormTools` has simple structural tests for `OutputForm`. Peter Broadbery described work on matching in the Aldor language (aldor issue #175).

Three routes for `Symbolic`:

1. **Today:** carry the term to `SymbolicExpression` with `eval`, apply the rule there, and read the result back ([`docs/runs/symbolic-rewrite-rules.input`](runs/symbolic-rewrite-rules.input)). A rule built over `Expression Integer` and applied to a `Symbolic` term converts the term to `Expression` and loses its form.
2. **`Symbolic` as `PatternMatchable`:** implement `patternMatch` on normal forms, so that `is?` works. Rule application would still need a package of its own, since `ApplyRules` requires `FunctionSpace`. Matching must respect $`A`$: under `commutativity` a pattern has to match a sum whatever the order of its operands (AC matching), and patterns themselves must be normalised.
3. **A tree matcher for `InputForm`**, with explicit match variables, as Waldek outlined. It would be useful upstream independently of this package (Martin R. needed it), and `Symbolic` could match its normal forms with it. A candidate upstream contribution, to be discussed on fricas-devel first.

## 3. Noncommutative and graded rungs

The ladder of the specification (§5) builds every rung as a free algebra over commutative operations. The operator calculus needs the rungs it leaves out. The present rationale (§5) already assigns the 2017 axiom AntiCommutative to `Symbolic` "with a graded semantics and no conversion to $`E`$"; these proposals give it that home.

**FW8. Groups per operator.** `commutativity` and `associativity` act on $`+`$ and $`\cdot`$ together. A noncommutative algebra needs them separately: $`+`$ commutative, $`\cdot`$ associative only. *Needs:* a change to the vocabulary of spec §5.1 and to the canonical spelling of §5.2. *Already known:* Lean's E4 shows that evaluation into a noncommutative ring respects the groups that do not assume commutativity, and that $`xy \to yx`$ fails for 2×2 matrices (package spec §10.4, item 1).

**FW9. Three new rungs**, each a free algebra with a known basis, so that each normaliser builds a canonical form without completion, as decision 0008 requires (package spec §10.4, item 2):

| Rung | Relations on the product | Free algebra | In FriCAS 1.4.0 | In Mathlib |
|---|---|---|---|---|
| NC | associative, distributive, scalars central | $`K\langle X\rangle`$ | `XDistributedPolynomial` | `FreeAlgebra` |
| Graded | atoms with a degree; $`\omega\eta = (-1)^{\lvert\omega\rvert\lvert\eta\rvert}\,\eta\omega`$; an atom of odd degree squares to $`0`$ | free graded-commutative algebra | `AntiSymm` only for atoms of degree 1 on a fixed list of symbols | `ExteriorAlgebra` over `MvPolynomial` |
| Clifford | atoms of degree 1 with $`xy + yx = B(x, y) + B(y, x)`$ | $`Cl(W, B)`$, Chevalley basis | `CliffordAlgebra`, fixed rank, over a field | `CliffordAlgebra`, `changeForm` |

The Clifford rung with $`B = 0`$ is the Graded rung on atoms of degree 1; the Graded rung on atoms of even degree alone is the present Ring rung. *First step:* a decision record for the Graded rung (FW10, FW11), since both the operator calculus and EXCALC (§5) need it first.

**FW10. Atoms with a declared degree.** Forms need atoms of even degree: a named 2-form $`F`$ commutes with every form but is not a scalar, since $`\iota_X F \ne 0`$, and $`F \wedge F \ne 0`$ in rank 4 or more (response §3.1). So an atom must carry a degree, or a kind (vector, covector) and a degree. *Caution:* in `XDistributedPolynomial(Symbol, Polynomial Integer)` the interpreter confused generator symbols with scalar symbols (review S2), which argues for an atom type with no coercion from `Symbol`.

**FW11. Pairings and bilinear forms as indeterminates.** A value such as $`B(x, y)`$ or $`\xi x`$ that the kinds do not force to zero is an indeterminate of the coefficient ring, not a function-valued domain parameter. A concrete form is then a specialisation of coefficients, and the universal property carries every identity over to it (review S1, accepted by the response). A function as a domain argument would make types differ by closure.

**FW12. Side conditions and definitions.** Relations among the indeterminates that cannot be solved for one of them (a symmetric $`g`$, $`\alpha X = 1`$) make the coefficient ring a quotient by a Gröbner-reduced ideal. Definitions among atoms, such as $`\gamma = \alpha + f\beta`$, are substitutions: `eval` into the domain itself (response §3.2).

**FW13. The bridge for noncommutative targets.** `eval` with two maps, coefficients into the centre of `D` and atoms into `D`. For the NC rung `D` is any `Algebra R`, such as a matrix algebra. For the Graded and Clifford rungs no FriCAS category asserts the relations, so `eval` would check them on the images of the atoms when it is called, for example with `relationsHold?` (review S5; package spec §10.4, item 3).

**FW14. Lean.** The pattern of R4 and E2 (`MvPolynomial`, `aeval`) carries over with Mathlib's `FreeAlgebra`, `ExteriorAlgebra` and `CliffordAlgebra` and their `lift`. For testing, a differential test against FriCAS's `CliffordAlgebra` in ranks 1 to 6. The review's faithfulness result (S8: rank $`\max(k, l)`$ suffices for $`k`$ covectors and $`l`$ vectors; a shorter proof in the response, §5) makes a failure in the free model a counterexample in a concrete rank.

**Open: the order.** The package spec (FS-R15) puts the shared rungs into fricas-symbolic first. The review and the response suggest the reverse: build the operator algebra in its own package, then factor out what the two implementations actually share. Not decided.

## 4. Cartan's calculus

**FW15. Operations defined on generators.** A derivation or antiderivation given by its values on atoms and extended by the Leibniz rule. On the Graded rung, $`\iota_X`$ for a named vector $`X`$ sends a named form $`\omega`$ to a new named form $`\omega_X`$ of degree $`\lvert\omega\rvert - 1`$, with $`\omega_{XY} = -\omega_{YX}`$, and is extended as an antiderivation, $`\iota_X(\varphi\psi) = (\iota_X\varphi)\psi + (-1)^{\lvert\varphi\rvert}\varphi\,\iota_X\psi`$. Then $`\iota_X\iota_Y = -\iota_Y\iota_X`$ and $`\iota_X^2 = 0`$ hold on the whole algebra with no further relation, because the anticommutator of two odd antiderivations is an even derivation that vanishes on the generators (response §3.1). Example: $`\iota_X(F \wedge F) = 2\,F_X \wedge F`$. *In FriCAS 1.4.0:* `DeRhamComplex` has `exteriorDifferential` but no interior product or Lie derivative (no operation named `interior` or `lieDerivative`; [`docs/runs/future-work-domains.input`](runs/future-work-domains.input)). The other FriCAS domains named in §3 and §4 are checked by the same script.

**FW16. Cartan's relations as a decidable rung (milestone M4a of the package spec, as amended by the response §3.3).** Let $`\mathfrak L`$ be the free Lie algebra on the named vector fields, $`\varepsilon`$ an odd variable with $`\varepsilon^2 = 0`$, and

```math
\mathfrak g = (\mathfrak L \otimes K[\varepsilon]) \rtimes K\,\partial_\varepsilon, \qquad L_X = X \otimes 1, \quad \iota_X = X \otimes \varepsilon, \quad d = \partial_\varepsilon .
```

The brackets of $`\mathfrak g`$ give Cartan's relations, with graded commutators:

```math
[\iota_X, \iota_Y] = 0, \quad [d, \iota_X] = L_X, \quad [L_X, \iota_Y] = \iota_{[X, Y]}, \quad [L_X, L_Y] = L_{[X, Y]}, \quad [d, L_X] = 0, \quad [d, d] = 0 .
```

$`\mathfrak g`$ is a Lie superalgebra by construction, so the Jacobi identities need no check, and its enveloping algebra has a Poincaré–Birkhoff–Witt basis: ordered monomials in a basis of $`\mathfrak g`$, odd elements to power at most 1 (Kac). A basis of $`\mathfrak L`$ is a Lyndon basis; FriCAS 1.4.0 has `LiePolynomial`, `LyndonWord` and `LyndonBasis`. That makes M4a a rung with a canonical form, covering the package spec's tests T21–T23. *Caution:* adding left multiplication by a 1-form does not close, since $`[d, \mathrm{cr}_\xi] = \mathrm{cr}_{d\xi}`$ is multiplication by an even 2-form; M4a stays at operators.

**FW17. Functions as coefficients (milestone M4b).** With functions, $`df \ne fd`$ as operators, so functions cannot be central scalars. The structure is the enveloping algebra of a Lie–Rinehart pair: vector fields and functions with $`Xf - fX = X(f)`$ and $`[X, fY] = f[X, Y] + X(f)\,Y`$. Rinehart's Poincaré–Birkhoff–Witt theorem gives a normal form for a projective module of vector fields, but the bracket of the generators must be data (package spec §3.4, §10.4; response §3.3). Divergence, which needs a volume form, lies outside it.

**FW18. Coordinate models as `eval` targets.** A computation in coordinates is a choice of target and of images: `DeRhamComplex` for $`d`$ in coordinates, `CliffordAlgebra(n, K, B)` or matrices for the operator algebra. Identities decided in the free rungs are then checked, not proved, in a concrete rank (review S5).

## 5. EXCALC as a source of requirements

EXCALC computes with exterior forms and vectors in the notation of modern differential geometry, inside REDUCE ([manual §20.21](https://reduce-algebra.sourceforge.io/manual/manualse147.html); source and older manuals in the REDUCE repository). It is an old package: its user manual dates from 1986, and the current manual calls it the last release of version 2. A new design would subsume its functionality. Its value here is as a source of requirements and of applications: it was used in mathematical physics, and its worked examples (manual §20.21.16: heat-equation isovectors, Kepler symmetries, Navier–Stokes, Eguchi–Hanson self-duality, FRW cosmology with Gauss–Bonnet terms, a Riemann–Cartan example) and published uses, such as teaching Riemannian geometry ([physics/9812004](https://arxiv.org/abs/physics/9812004)), can motivate and test the design. Read against the proposals above, it is close to the Graded rung with Cartan's operations, plus a metric and coordinate layer. The table pairs its features with the proposals; "new" marks what the proposals above do not yet cover.

| EXCALC | What it does | Here |
|---|---|---|
| `pform u=1, w=k` | declares exterior forms by degree, a number or a symbol | FW10; a symbolic degree is **new** (FW19) |
| `^` | wedge, with factors reordered by the graded sign: `v^u` gives `-u^v`, `u^u` gives `0` | Graded rung, FW9 |
| `exdegree` | the degree of an expression | FW10 |
| `spacedim` | a product of degree above the dimension is 0 | **new** (FW20) |
| `@`, `fdomain` | partial derivatives; functions with declared dependencies | FW17, and the coefficient ring (FW21) |
| `d`, `xpnd d` / `noxpnd d` | exterior derivative with the product rule, $`dd = 0`$; the product rule can be switched off | FW15, FW16; the switch is the idea of selectable axiom groups (G5) |
| `_\|` | inner product, an antiderivation through products; repeated vectors ordered | FW15 |
| `\|_` | Lie derivative, through Cartan's formula $`L_u z = \iota_u dz + d\,\iota_u z`$; for two vectors antisymmetric, with functions differentiated out | FW16 (relations), FW17 (functions) |
| `#`, `coframe`, `frame`, metric, signature, `riemannconx`, `killing_vector` | Hodge dual, frames with a metric, connection forms, Killing equations | the metric and coordinate layer: **new** (FW22) |
| `vardf`, `noether` | variational derivative of a Lagrangian $`n`$-form; Noether currents | **new**, later (FW23) |
| indexed forms, `indexrange`, summation, `index_symmetries` | forms and tensors with symbolic indices | **new** (FW24) |
| `forder`, `keep` | the ordering of forms and vectors; naming subexpressions | the term order $`\prec`$; named atoms |

**The difference in approach.** EXCALC simplifies by rules inside REDUCE's simplifier, with switches. fricas-symbolic would decide equality on each free rung by a canonical form, keep what was written in `SymbolicExpression`, and reach coordinates through `eval`. An EXCALC switch such as `noxpnd d` corresponds to leaving a group out of $`A`$: the derivative stays as written, and in `SymbolicExpression` its value still decides equality.

**FW19. Symbolic degrees.** EXCALC accepts `pform w=k` and computes signs such as $`(-1)^k`$. On the Graded rung this needs degrees in a polynomial ring over $`\mathbb Z`$ and signs $`(-1)^{\text{degree}}`$ in the coefficient ring, a unit $`s`$ with $`s^2 = 1`$ for each degree symbol. Open: a term whose normal form depends on the parity of $`k`$, such as $`w \wedge w`$, needs either a case split or a declared parity.

**FW20. A dimension.** With a numeric dimension $`N`$, the Graded rung modulo all products of degree above $`N`$ still has a basis: the free algebra truncated in degree. That makes `dimension(N)` a candidate group. A symbolic dimension (EXCALC's `w=dim-1`) belongs with the dimension symbol of the package spec's wish list (W7).

**FW21. Functions with dependencies.** EXCALC's `fdomain` declares what a function depends on, so that `@` and `d` apply the chain rule. In fricas-symbolic the natural coefficient ring for this is `Expression R`, or a differential ring of the declared functions; it is the scalar side of FW17.

**FW22. Metric, frames and Hodge dual.** These depend on a dimension and a signature, so they are not rank-free. The proposal is to treat a coframe with a metric as an `eval` target (FW18) rather than a rung, and to add the Hodge dual there.

**FW23. Variational calculus.** `vardf` and `noether` act on a Lagrangian $`n`$-form built from fields with $`d`$, $`\#`$ and $`@`$. Later, after FW15–FW22.

**FW24. Indices.** Forms and tensors with symbolic indices, a summation convention and declared index symmetries are a separate extension of `Symbolic`. Its canonical forms, of tensor monomials under index symmetries and renaming of summed indices, are a known problem with known methods, but none is in FriCAS.

**First step for EXCALC.** Ask Kurt Pagani which of his uses come first, and collect EXCALC application code and papers that show what users computed with it. Then take the examples of the EXCALC manual for the Graded rung, $`d`$, the inner product and the Lie derivative as an acceptance corpus, each a must-pass test in `Unittest` form with its must-fail variants. Those tests fix the requirements of FW9, FW10, FW15 and FW16 before any design is chosen.

## 6. Smaller items

- **Upstream reports** prepared or noted in this project: the `)lib` ordering bug for constructor signatures (load twice), the `Format1D` reset by `)compile` and `)lib`, and the alias report in [`docs/upstream/alias-kernel-cache`](upstream/alias-kernel-cache/README.md).
- **`make check` robustness.** The Makefile's `FRICAS ?= fricas` is overridden by FriCAS's own environment variable of the same name inside a FriCAS session or its container; renaming the Makefile variable (e.g. `FRICAS_CMD`) would remove the trap.

## 7. A possible order

Each step is a decision record and a specification change first.

1. FW8 (groups per operator) and FW10 (atoms with a degree): the vocabulary.
2. FW9, Graded rung, with FW11 and FW13: the common prerequisite of the operator calculus and of EXCALC, and the sound home of the 2017 AntiCommutative axiom.
3. FW15, $`\iota_X`$ and $`d`$ as operations defined on generators, with the EXCALC corpus of §5 as acceptance tests.
4. FW16, the Cartan rung M4a.
5. FW9, the NC and Clifford rungs; FW12; FW14 in Lean alongside.
6. FW17 and FW21, functions as coefficients (M4b).
7. FW18 and FW22, coordinate and metric targets; then FW19, FW20, FW23 and FW24 as uses require.

The questions of §2 are independent of this order.

## References

- Z. Oziewicz, "From Grassmann to Clifford", in J. S. R. Chisholm and A. K. Common (eds.), *Clifford Algebras and Their Applications in Mathematical Physics*, NATO ASI Series C 183, Reidel (1986) 245–255.
- C. Chevalley, *The Algebraic Theory of Spinors*, Columbia University Press (1954).
- G. S. Rinehart, "Differential forms on general commutative algebras", *Trans. Amer. Math. Soc.* 108 (1963) 195–222.
- V. G. Kac, "Lie superalgebras", *Advances in Mathematics* 26 (1977) 8–96.
- C. Reutenauer, *Free Lie Algebras*, Oxford University Press (1993).
- E. Schrüfer, *EXCALC: A Differential Geometry Package*, in the REDUCE User's Manual, §20.21.

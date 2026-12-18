# Future work

*Proposals for extending fricas-symbolic beyond release v0.1.0. This document is not normative and nothing in it is decided unless it says so. Under the project's rule, specification first, a proposal becomes a decision record and a change to the [specification](spec/sexpr-spec.md) before any code. Each proposal gives its source, what it needs first, and a possible first step. Started 2026-12-13, to be revised as the work goes on.*

## 1. Where the proposals come from

- **The present design.** Questions left open by the specification are listed in [ORIENTATION §6](../ORIENTATION.md#6-what-is-open) and [rationale §13](rationale.md#13-possible-extensions-and-open-questions); §2 below collects them.
- **The operator-calculus package.** The project [`billpage/oziewicz`](https://github.com/billpage/oziewicz) specified a FriCAS package for Oziewicz's coordinate-free operator calculus, including Cartan's calculus: [`supplement/fricas_package_spec.md`](https://github.com/billpage/oziewicz/blob/main/supplement/fricas_package_spec.md) (*the package spec*; its §10.4 proposes a layer shared with fricas-symbolic), a [review from the FriCAS side](https://github.com/billpage/oziewicz/blob/main/supplement/fricas_package_review.md) (*the review*, suggestions S1–S12) and a [response](https://github.com/billpage/oziewicz/blob/main/supplement/fricas_package_review_response.md) (*the response*). Two decisions by Bill Page are recorded there: on 2 December 2026, to share foundational code with fricas-symbolic and to factor out noncommutative and anticommutative algebras; on 3 December 2026, to pause the package at its specification, with the note that it may still be built as an extension and demonstration of fricas-symbolic. §3 and §4 below are that extension.
- **EXCALC.** Kurt Pagani has uses in mind for fricas-symbolic, among them something like REDUCE's differential-geometry package EXCALC by Eberhard Schrüfer ([manual, §20.21](https://reduce-algebra.sourceforge.io/manual/manualse147.html)). §5 relates EXCALC's features to the proposals.
- **Symbolic exponents.** In the release thread (fricas-devel, "[ANN] fricas-symbolic 0.1.0", 2026-12-15), Kurt Pagani named two papers by Stephen M. Watt as topics where FriCAS lacks such a domain: on symbolic polynomials, whose exponents are polynomials in parameters, and on the future of computer algebra systems. FW26 takes up the first, and FW27 Kurt Pagani's question (2026-12-17) about declared properties such as "even" on its parameters; [rationale §7](rationale.md#7-structure-through-a-bridge-not-categories) relates the second to `Symbolic`.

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

**Matching without rules already exists in FriCAS.** `Polynomial Integer` is `PatternMatchable` but not a `FunctionSpace`, and this is a building block rather than a place for rules. `PolynomialCategory` gets `patternMatch` from `PatternMatchPolynomialCategory`, which decomposes a polynomial with `isPlus`, `isTimes` and `isExpt` and takes the matcher for its variables as an argument. `Expression`'s own `patternMatch` passes its representation, a polynomial over kernels, to that package, with `PatternMatchKernel` for the kernels; `Fraction` matches numerator and denominator through `PatternMatchQuotientFieldCategory`. Used directly ([`docs/runs/future-work-domains.input`](runs/future-work-domains.input), section "polynomial-matching"):

- `patternMatch(y^2+3, a^2+3, new())` on `Polynomial Integer` gives `[[key=a, entry=y]]`, and the pattern `a^3+3` does not match;
- `is?` works with the polynomial domain itself as pattern type, `PatternMatch(Integer, P, P)`; the third argument must be `ConvertibleTo Pattern Integer`, which `Pattern Integer` is not. Converting a polynomial to a pattern makes its symbols match variables, so a literal symbol cannot be written in such a pattern;
- `RewriteRule(Integer, Integer, Polynomial Integer)` is not a valid type, and a rule written in the interpreter, over `Expression Integer`, converts a polynomial before rewriting it.

So FriCAS separates matching, which any `PatternMatchable` domain may offer, from applying rules, which only a `FunctionSpace` gets. Route 2 below follows that division.

The fricas-devel thread "pattern matching" (23–25 March 2026) started from a request by Martin R. to match `InputForm`. Waldek Hebisch's answers: there is no matching for `InputForm`; `Pattern` assumes FriCAS expressions, with operators and kernels, so a matcher for `InputForm` should probably not use that machinery; a matcher for one tree domain is easy to write, and the hard parts are a notation for match variables (he suggested something like `?(x)`) and support in the language; `OutputFormTools` has simple structural tests for `OutputForm`. Peter Broadbery described work on matching in the Aldor language (aldor issue #175).

Three routes for `Symbolic`:

1. **Today:** carry the term to `SymbolicExpression` with `eval`, apply the rule there, and read the result back ([`docs/runs/symbolic-rewrite-rules.input`](runs/symbolic-rewrite-rules.input)). A rule built over `Expression Integer` and applied to a `Symbolic` term converts the term to `Expression` and loses its form.
2. **`Symbolic` as `PatternMatchable`:** implement `patternMatch` on normal forms, so that `is?` works. Rule application would still need a package of its own, since `ApplyRules` requires `FunctionSpace`. Matching must respect $`A`$: under `commutativity` a pattern has to match a sum whatever the order of its operands (AC matching), and patterns themselves must be normalised.
3. **A tree matcher for `InputForm`**, with explicit match variables, as Waldek outlined. It would be useful upstream independently of this package (Martin R. needed it), and `Symbolic` could match its normal forms with it. A candidate upstream contribution, to be discussed on fricas-devel first.
4. **A matcher with a proof** (FW25), which would give routes 2 and 3 a specification and a correctness theorem.

**FW25. Matching and rewriting with a proof.** Instead of a heuristic matcher, rules on `Symbolic` can rest on the theory of equational matching and unification, which is mature and partly machine-checked (Baader and Snyder; Baader and Nipkow, ch. 10).

*The problem.* A pattern is a term over $`\Sigma`$ with match variables $`V`$, disjoint from the symbols $`X`$. For an admissible $`A`$ and a normal form $`t`$, the $`A`$-matching problem $`p \le_A t`$ asks for substitutions $`\sigma : V \to T`$ with

```math
p\sigma =_A t, \qquad\text{equivalently}\qquad N_A(p\sigma) = t \quad\text{by (N1) and (N2)}.
```

A set $`M`$ of solutions is *complete* if every solution is an instance, modulo $`=_A`$, of a member of $`M`$. A matcher `matches(p, t)` would be required to be

- **(M1) sound:** $`N_A(p\sigma) = t`$ for every returned $`\sigma`$;
- **(M2) complete:** its result is a complete set of solutions;
- **(M3) minimal:** no member is an instance of another;
- **(M4) terminating.**

Whether finite complete sets exist depends on the theory, its *unification type*: syntactic unification is unitary, $`C`$ and $`AC`$ are finitary, $`A`$ is infinitary for unification. Matching is easier: the subject is fixed, and under $`A`$ and $`AC`$ each variable takes a non-empty part of it, so the solutions are finite; deciding $`AC`$-matching is NP-complete (Benanav, Kapur and Narendran).

*Two levels.*

1. **Structural matching** against the stored normal form, treating its container structurally: syntactically for P0/M0, modulo $`C`$ for P1/M1, by segments of a list for P2/M2, by sub-multisets for P3/M3 and for the term lists of P4, M4 and M5, with optional identity elements as in FriCAS's `optional`. Finite in every rung. Certified algorithms exist: syntactic matching and unification in Isabelle (AFP entry *First-Order Terms*), and matching for free, commutative and $`AC`$ symbols in Coq (Contejean 2004). Structural matching is sound for $`=_A`$ but not complete when $`A`$ has inverses or distributivity: under P4 the pattern $`x + y`$ matches $`a`$ with $`x \mapsto a - z,\ y \mapsto z`$ for every $`z`$, which no split of the subject produces.
2. **Theory matching**, complete modulo $`=_A`$, where an algorithm with a completeness theorem exists: $`C`$, $`AC`$ (Stickel's algorithm; certified in PVS by Ayala-Rincón et al. 2022), and the commutative/monoidal theories (abelian monoids and groups, the rungs P4, M4, M5) through linear Diophantine systems (Baader and Nutt). Matchers may then contain fresh variables: $`\{x \mapsto a - z,\ y \mapsto z\}`$ is one most general solution of the example above. Terms mixing these operators with free symbols ($`\sin`$, user operators) need the combination method of Baader and Schulz. For the Ring and Field rungs, matching means solving polynomial equations; no complete algorithm is proposed, and those rungs would stay structural.

*Rewriting.* A rule $`l \to r`$ applied to an element $`t`$ of `Symbolic(R, A)` matches $`l`$ against a subterm of the normal form and renormalises: $`t = C[l\sigma] \leadsto N_A(C[r\sigma])`$. This is Marché's normalised rewriting, which generalises rewriting modulo a theory $`E`$ and allows $`E`$ to be abelian groups or commutative rings; termination needs only a reduction ordering compatible with $`AC`$. Whether a user's rule set is confluent modulo $`A`$ is decided by critical pairs, and computing them needs $`A`$-unification, not only matching. That is where unification, rather than matching, enters.

*Verification, as for the rest of the package.* The labels (M1)–(M4) in a decision record and the specification; a Lean mirror of the structural matcher for each rung, proving (M1)–(M4) against $`N_A`$, starting with P0 (syntactic) and P3 (multisets); and a differential test against Maude, which implements matching and unification modulo associativity, commutativity and identity (not installed in the containers yet).

*Interface.* FriCAS's `patternMatch` returns one `PatternMatchResult`, a single substitution or failure, so it cannot return a complete set. The proposal is `matches : (Pattern, %) -> List Substitution` with (M1)–(M4), `patternMatch` returning its first member for compatibility, and a package that applies rules to `Symbolic` by normalised rewriting.

*First step.* A decision record that defines the matching problem and (M1)–(M4), adopts structural matching for every rung, and the theory matching of P1 and P3 first. The structural matcher for P0 is the `InputForm` matcher of route 3, so it could go upstream with its proof.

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

**FW15. Operations defined on generators.** A derivation or antiderivation given by its values on atoms and extended by the Leibniz rule. On the Graded rung, $`\iota_X`$ for a named vector $`X`$ sends a named form $`\omega`$ to a new named form $`\omega_X`$ of degree $`\lvert\omega\rvert - 1`$, with $`\omega_{XY} = -\omega_{YX}`$, and is extended as an antiderivation, $`\iota_X(\varphi\psi) = (\iota_X\varphi)\psi + (-1)^{\lvert\varphi\rvert}\varphi\,\iota_X\psi`$. Then $`\iota_X\iota_Y = -\iota_Y\iota_X`$ and $`\iota_X^2 = 0`$ hold on the whole algebra with no further relation, because the anticommutator of two odd antiderivations is an even derivation that vanishes on the generators (response §3.1). Example: $`\iota_X(F \wedge F) = 2\,F_X \wedge F`$. A wider rule, $`D(xy) = (Dx)y + x\,Dy + (Dx)(Dy)`$, the rule of a difference operator, is the quasi-derivation of Oziewicz and Vázquez Coutiño (2001); a group for it would be a variant of FW15, not yet proposed. *In FriCAS 1.4.0:* `DeRhamComplex` has `exteriorDifferential` but no interior product or Lie derivative (no operation named `interior` or `lieDerivative`; [`docs/runs/future-work-domains.input`](runs/future-work-domains.input)). The other FriCAS domains named in §3 and §4 are checked by the same script.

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

**FW19. Symbolic degrees.** EXCALC accepts `pform w=k` and computes signs such as $`(-1)^k`$. On the Graded rung this needs degrees in a polynomial ring over $`\mathbb Z`$ and signs $`(-1)^{\text{degree}}`$ in the coefficient ring, a unit $`s`$ with $`s^2 = 1`$ for each degree symbol. Open: a term whose normal form depends on the parity of $`k`$, such as $`w \wedge w`$, needs either a case split or a declared parity. Kurt Pagani notes (fricas-devel, 2026-12-15) that the exterior-calculus implementations he knows need a fixed dimension and integer degrees, while EXCALC leaves both symbolic until a value is needed; FW19 and FW20 are what that takes. *In FriCAS 1.4.0* (checked 2026-12-15, [`docs/runs/symbolic-exponents.input`](runs/symbolic-exponents.input), section `sign`): in `SymbolicExpression(Integer, [basic])`, with `s := (-1)^k`, both `zero?(s*s - 1)` and `zero?((-1)^(2*k) - 1)` are `false`, because equality is that of `Expression Integer`, which does not decide them. So the unit $`s`$ cannot be borrowed from `Expression`: it must belong to the rung's coefficient ring, or come from FW26, where $`(-1)^k`$ is a symbolic power of the unit $`-1`$.

**FW20. A dimension.** With a numeric dimension $`N`$, the Graded rung modulo all products of degree above $`N`$ still has a basis: the free algebra truncated in degree. That makes `dimension(N)` a candidate group. A symbolic dimension (EXCALC's `w=dim-1`) belongs with the dimension symbol of the package spec's wish list (W7).

**FW21. Functions with dependencies.** EXCALC's `fdomain` declares what a function depends on, so that `@` and `d` apply the chain rule. In fricas-symbolic the natural coefficient ring for this is `Expression R`, or a differential ring of the declared functions; it is the scalar side of FW17.

**FW22. Metric, frames and Hodge dual.** These depend on a dimension and a signature, so they are not rank-free. The proposal is to treat a coframe with a metric as an `eval` target (FW18) rather than a rung, and to add the Hodge dual there.

**FW23. Variational calculus.** `vardf` and `noether` act on a Lagrangian $`n`$-form built from fields with $`d`$, $`\#`$ and $`@`$. Later, after FW15–FW22.

**FW24. Indices.** Forms and tensors with symbolic indices, a summation convention and declared index symmetries are a separate extension of `Symbolic`. Its canonical forms, of tensor monomials under index symmetries and renaming of summed indices, are a known problem with known methods, but none is in FriCAS.

**FW26. Symbolic exponents.** Watt's symbolic polynomials over $`R`$ are finite sums of terms $`c\,x_1^{e_1}\cdots x_v^{e_v}`$ whose exponents $`e_i`$ are integer-valued polynomials in parameters $`n_1, \dots, n_p`$, such as $`(n^2+n)/2`$ (Watt 2006a, 2006b, 2017). The monomials form a free abelian group, and the ring is its group ring, so every element has a canonical form, the sum of its monomials with nonzero coefficients, as decision 0008 asks of a rung. Watt shows that if $`R[x]`$ is a GCD domain or a UFD, so is the ring of symbolic polynomials, and gives GCD and factorization algorithms. Evaluating the parameters at integers is a ring homomorphism into Laurent polynomials, under which a symbolic GCD maps to a common divisor and a symbolic factorization to a factorization, not always the greatest or complete one (Watt 2017, Theorems 1 and 2). Term orders do not specialize, which matters for Gröbner bases but not for a canonical form. *In FriCAS 1.4.0* (checked 2026-12-15, [`docs/runs/symbolic-exponents.input`](runs/symbolic-exponents.input)):

- `Expression Integer` decides $`x^{2n} = (x^n)^2`$ but not $`x^{n+m} = x^n x^m`$ or $`x^{n(n+1)} = (x^n)^{n+1}`$; `factor` leaves $`x^{2n}-1`$ unfactored; `normalize` of $`(x^{2n}-1)/(x^n-1)`$ gives `%e^(n*log(x))+1`.
- `SymbolicExpression(Integer, [basic])` inherits these answers, since equality is the value's: `zero?` of $`x^{n+m} - x^n x^m`$ is `false`, while `check` is `true`.
- `Symbolic(Integer, [polynomial])` has `^` with numeric exponents only; `x^n` with an atom `n` is an error.

*Needs:* atoms of two kinds, bases and parameters (FW10), so that a parameter cannot be a base; and the domain of `eval`: parameters go to integers and bases to units of $`D`$, as in Laurent polynomials. Parameters are atoms, not coefficients, so (Coef) of decision 0018 is unaffected. *First step:* a note that states Watt's definition in the terms of the ladder, a rung over the polynomial rung with exponents in $`\mathrm{Int}(\mathbb Z^p)`$, the integer-valued polynomials in $`n_1, \dots, n_p`$, and the Lean model, `AddMonoidAlgebra R G` with $`G`$ the exponent group.

**FW27. Assumptions on parameters.** Kurt Pagani asks (fricas-devel, "[ANN] fricas-symbolic 0.1.0", 2026-12-17) whether declarations such as `[even, positive]` or `[prime, odd]` on an atom would be axioms of `Symbolic(R, A)` or a property list, and how a normaliser could use them, ideally to reduce $`(-1)^p`$ to $`1`$. They are not axiom groups. A group of spec §5.1 is a set of equations between operations that holds for every element, while "even" is a fact about one atom; as a group it would make every element even, and $`1`$ is not. Different property sets as different types would also leave $`p + q`$ without a type, since decision 0018 makes mixing two axiom lists in one expression an error and leaves direct conversions between them open. The proposal is that assumptions are facts about the parameters of FW26, given explicitly to an evaluation or a normalisation, not global properties of a symbol, so that an atom means the same in every expression. Three kinds of fact behave differently:

- *Parity, and congruences in general, need no assumption to be decided.* The binomial monomials $`\binom{n_1}{a_1}\cdots\binom{n_p}{a_p}`$ are a $`\mathbb Z`$-basis of $`\mathrm{Int}(\mathbb Z^p)`$, and their values modulo 2 are linearly independent functions on $`\mathbb Z^p`$ (take finite differences). So an exponent $`e = \sum_\alpha c_\alpha \binom{n}{\alpha}`$ is even for all integer values exactly when every $`c_\alpha`$ is even, and $`(-1)^e`$ has a canonical form: reduce the $`c_\alpha`$ modulo 2. For example $`n^2 = 2\binom n2 + n`$, so $`(-1)^{n^2} = (-1)^n`$, and $`(-1)^{2np+2n+2p^2} = 1`$, which REDUCE needed a rule for in [`docs/runs/excalc/`](runs/excalc/README.md) §3, while $`(-1)^{(n^2+n)/2} = (-1)^{\binom n2 + n}`$ stays, as it must: its values are $`1, -1, -1, 1, \dots`$. A declared congruence is a substitution: $`p`$ even is $`p = 2k`$, $`q`$ odd is $`q = 2m + 1`$, after which the same normal form gives $`(-1)^p = 1`$ and $`(-1)^q = -1`$. This is FW12's treatment of definitions as substitutions, applied to parameters, and it is the "declared parity" that FW19 leaves open for $`w \wedge w`$.
- *Order facts are inequalities.* "Positive" or $`p \ge 1`$ does not change a canonical form of signs. It matters where a value range does, for example a degree above the dimension (FW20). Deciding such facts needs a separate procedure: for linear facts in the parameters, Presburger arithmetic is decidable; for polynomial ones over the integers it is undecidable in general, by Matiyasevich's theorem.
- *Other predicates enter only through the congruences or inequalities they imply.* "Prime" has no equational consequence by itself; with $`q \neq 2`$ the user declares $`q`$ odd.

*Needs:* FW26's parameters, and an `eval` or `normalise` that takes a list of substitutions and order facts. Open: whether a result should carry the assumptions it used, as a proviso, so that a sign reduced under "$`p`$ even" cannot be used where $`p`$ is odd. *First step:* a note that states the sign normal form on $`\mathrm{Int}(\mathbb Z^p)`$ modulo 2 with its proof and a Lean statement, and a decision record on where assumptions are held.

**First step for EXCALC.** Ask Kurt Pagani which of his uses come first, and collect EXCALC application code and papers that show what users computed with it. *Started* (2026-12-17): [`docs/runs/excalc/`](runs/excalc/README.md) holds Kurt Pagani's examples as recorded runs with must-fail variants: his formulary for Maxwell's equations on $`\mathbb R^4`$ in EXCALC and in his FriCAS package `extcalc`, and two EXCALC sessions with symbolic degree and dimension behind integral inequalities. Its §4 maps the features they use to FW15–FW22 and FW26. Then take the examples of the EXCALC manual for the Graded rung, $`d`$, the inner product and the Lie derivative as an acceptance corpus, each a must-pass test in `Unittest` form with its must-fail variants. Those tests fix the requirements of FW9, FW10, FW15 and FW16 before any design is chosen.

## 6. Smaller items

- **Upstream reports**: the problems found in FriCAS itself, with evidence and status, are listed in [`docs/upstream/README.md`](upstream/README.md).
- **`make check` robustness.** The Makefile's `FRICAS ?= fricas` is overridden by FriCAS's own environment variable of the same name inside a FriCAS session or its container; renaming the Makefile variable (e.g. `FRICAS_CMD`) would remove the trap.

## 7. A possible order

Each step is a decision record and a specification change first.

1. FW8 (groups per operator) and FW10 (atoms with a degree): the vocabulary.
2. FW9, Graded rung, with FW11 and FW13: the common prerequisite of the operator calculus and of EXCALC, and the sound home of the 2017 AntiCommutative axiom.
3. FW15, $`\iota_X`$ and $`d`$ as operations defined on generators, with the EXCALC corpus of §5 as acceptance tests.
4. FW16, the Cartan rung M4a.
5. FW9, the NC and Clifford rungs; FW12; FW14 in Lean alongside.
6. FW17 and FW21, functions as coefficients (M4b).
7. FW18 and FW22, coordinate and metric targets; then FW26 with FW27, and FW19, FW20, FW23 and FW24 as uses require.

The questions of §2 are independent of this order.

## References

- Z. Oziewicz, "From Grassmann to Clifford", in J. S. R. Chisholm and A. K. Common (eds.), *Clifford Algebras and Their Applications in Mathematical Physics*, NATO ASI Series C 183, Reidel (1986) 245–255.
- C. Chevalley, *The Algebraic Theory of Spinors*, Columbia University Press (1954).
- G. S. Rinehart, "Differential forms on general commutative algebras", *Trans. Amer. Math. Soc.* 108 (1963) 195–222.
- V. G. Kac, "Lie superalgebras", *Advances in Mathematics* 26 (1977) 8–96.
- C. Reutenauer, *Free Lie Algebras*, Oxford University Press (1993).
- E. Schrüfer, *EXCALC: A Differential Geometry Package*, in the REDUCE User's Manual, §20.21.
- Z. Oziewicz, G. A. Vázquez Coutiño, "Categorical analysis", arXiv:math/0101115 (2001).
- S. M. Watt, "Algorithms for symbolic polynomials", in *Computer Algebra in Scientific Computing (CASC 2006)*, LNCS 4194, Springer (2006) 302 ff.; doi:10.1007/11870814_26. (Watt 2006a.)
- S. M. Watt, "Two families of algorithms for symbolic polynomials", in *Challenges in Symbolic Computation Software*, Dagstuhl Seminar Proceedings 06271 (2006) 1–20; doi:10.4230/DagSemProc.06271.15. (Watt 2006b.)
- S. M. Watt, "Specialization of symbolic polynomials" (2017), [author's copy](https://cs.uwaterloo.ca/~smwatt/pub/reprints/2017-cai-sympol-specialize.pdf); the venue is not yet checked. (Watt 2017.)
- F. Baader, W. Snyder, "Unification theory", in J. A. Robinson, A. Voronkov (eds.), *Handbook of Automated Reasoning*, vol. I, Elsevier (2001) 447–533.
- F. Baader, T. Nipkow, *Term Rewriting and All That*, Cambridge University Press (1998), ch. 10.
- F. Baader, K. U. Schulz, "Unification in the union of disjoint equational theories: combining decision procedures", *J. Symbolic Computation* 21 (1996) 211–243.
- F. Baader, W. Nutt, "Adding homomorphisms to commutative/monoidal theories, or: How algebra can help in equational unification", DFKI Research Report RR-90-16 (1990).
- D. Benanav, D. Kapur, P. Narendran, "Complexity of matching problems", *J. Symbolic Computation* 3 (1987) 203–216.
- M. E. Stickel, "A unification algorithm for associative-commutative functions", *J. ACM* 28(3) (1981) 423–434.
- C. Marché, "Normalized rewriting: an alternative to rewriting modulo a set of equations", *J. Symbolic Computation* 21 (1996).
- E. Contejean, "A certified AC matching algorithm", in *Rewriting Techniques and Applications (RTA 2004)*, LNCS 3091, Springer (2004) 70–84.
- M. Ayala-Rincón, M. Fernández, G. Ferreira Silva, D. Nantes-Sobrinho, "A certified algorithm for AC-unification", in *Formal Structures for Computation and Deduction (FSCD 2022)*, LIPIcs (2022) 8:1–8:21.
- C. Sternagel, R. Thiemann, "First-Order Terms", *Archive of Formal Proofs* (2018).

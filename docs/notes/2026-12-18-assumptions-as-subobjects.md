# Assumptions as subobjects

*2026-12-18. A design note, not normative. It develops [future work FW27](../future-work.md#5-excalc-as-a-source-of-requirements) along a proposal by Bill Page: an assumption such as "$`p`$ is even" or "$`q`$ is prime" is written as a kernel, `even(x)` or `prime(y)`, that denotes a monic (one-to-one) map into the set the assumption names, and assumptions are propagated into subexpressions by rewriting. The aim is to treat assumptions algebraically, in the universal sense of category theory, so that set theory and logic enter as they do in a topos: through subobjects, images, pullbacks and factorizations, not through provisos. The statements marked A1–A7 are theorems in [`lean/FricasSymbolic/Assumptions.lean`](../../lean/FricasSymbolic/Assumptions.lean).*

## 1. The question

Kurt Pagani asked (fricas-devel, "[ANN] fricas-symbolic 0.1.0", 2026-12-17) whether declarations such as `[even, positive]` or `[prime, odd]` on an atom would be axioms of `Symbolic(R, A)` or a property list, and how a normaliser could use them, ideally to reduce $`(-1)^p`$ to $`1`$.

The usual answers are logical. Maple's `assume` keeps a table of properties of symbols; other systems attach conditions to rules, or provisos to results ("$`(-1)^p = 1`$ provided $`p`$ is even"). Each adds a second layer, a logic of side conditions, beside the algebra of expressions. This note proposes instead to make the assumption part of the term, so that every fact becomes an equation, valid for all values of the variables it contains.

## 2. Assumptions are subobjects

**Charts.** Let $`P`$ be a sort of parameters, $`\mathbb Z`$ or $`\mathbb N`$. An assumption on an integer parameter is presented by a kernel $`k`$ with a domain $`P_k`$ (itself $`\mathbb Z`$ or $`\mathbb N`$) and a map

```math
f_k : P_k \rightarrowtail \mathbb Z ,
```

which must be **monic** (injective). We call $`f_k`$ the *chart* of the kernel and $`I_k = f_k(P_k)`$ its *image*. The examples, with the convention that primes are counted from 0:

| Kernel | Domain | Chart | Image |
|---|---|---|---|
| `even(x)` | $`\mathbb Z`$ | $`x \mapsto 2x`$ | $`2\mathbb Z`$ |
| `odd(x)` | $`\mathbb Z`$ | $`x \mapsto 2x + 1`$ | $`2\mathbb Z + 1`$ |
| `positive(x)` | $`\mathbb N`$ | $`x \mapsto x + 1`$ | $`\{1, 2, 3, \dots\}`$ |
| `prime(n)` | $`\mathbb N`$ | $`n \mapsto p_n`$, with $`p_0 = 2`$ | the primes |

All four charts are monic (A2), and $`p_0 = 2`$ is Mathlib's convention for `Nat.nth Nat.Prime` (A3).

**Monic is the right condition.** In category theory a *subobject* of an object $`X`$ is a class of monomorphisms into $`X`$, two monomorphisms being equivalent when they differ by an isomorphism of their domains; in sets, a subobject is a subset, and every monic is a bijection onto its image (Mac Lane and Moerdijk 1992, ch. IV, §6 and §8). So a kernel with a monic chart *presents* the subset $`I_k`$, and $`x \mapsto 2x`$ and $`x \mapsto -2x`$ present the same subset $`2\mathbb Z`$. Asking for a bijection onto $`I_k`$ adds nothing. Asking for a bijection onto the whole set that the kernel's name suggests would be too strong: composites present smaller sets, as §3 shows, and that is their use.

**The generic element.** An expression in `prime(n)`, with $`n`$ a free parameter, is a statement about the *generic* element of $`I_{\mathrm{prime}}`$: an identity that holds for the variable $`n`$ holds for every value substituted for it, that is, for every prime. There is no hypothesis "$`q`$ is prime" to carry along; the sort of $`n`$ and the chart carry it. Substitution, which is composition of maps, is the only logic used.

## 3. Facts are factorizations

**Inclusion.** For two kernels $`k`$ and $`m`$, $`I_k \subseteq I_m`$ holds exactly when the chart of $`k`$ factors through the chart of $`m`$:

```math
f_k = f_m \circ h \quad \text{for some } h : P_k \to P_m .
```

Because $`f_m`$ is monic, the factor $`h`$ is **unique** (A1). So a fact of the form "$`k`$ lands in the image of $`m`$" is not a proviso but an *equation between composite maps*, with a new kernel $`h`$ that it determines uniquely.

**Example: odd primes.** The composite `prime(positive(z))`, $`z \in \mathbb N`$, has image the odd primes, a proper subset of the primes. The fact that it lands in the odd numbers is the equation (A4)

```math
\mathrm{prime}(\mathrm{positive}(z)) = \mathrm{odd}\bigl(h(z)\bigr), \qquad h(z) = \frac{p_{z+1} - 1}{2},
```

and with $`(-1)^{\mathrm{odd}(x)} = -1`$ (A5) it gives

```math
(-1)^{\mathrm{prime}(\mathrm{positive}(z))} = (-1)^{\mathrm{odd}(h(z))} = -1 \qquad \text{for all } z \in \mathbb N
```

by rewriting alone. The condition "$`n \ge 1`$", which would be a proviso on the rule $`(-1)^{p_n} = -1`$, has become part of the term, `positive(z)`. Without it the equation is false: $`(-1)^{\mathrm{prime}(n)} = (-1)^2 = +1`$ at $`n = 0`$. The same expression can be written with a shifted parameter, `prime(positive(y - 1))` for $`y \ge 1`$, which is $`p_y`$; the sort of the argument of `positive` is what carries the bound.

**Conjunction is pullback.** Two assumptions on the same parameter meet in the intersection of their images, which is the pullback of the two charts. The intersection is presented by a composite chart: the even positive naturals are the image of $`z \mapsto 2(z + 1)`$, that is of `even` restricted to $`\mathbb N`$ composed with `positive` (A7). So "$`p`$ even and $`p > 0`$" is written `even(positive(z))`, and Kurt's `[even, positive]` is a single kernel term.

**Propagation.** When a set is closed under an operation and its chart preserves that operation, facts propagate into kernel forms by rewriting:

```math
\mathrm{even}(x) + \mathrm{even}(y) = \mathrm{even}(x + y), \qquad
\mathrm{odd}(x) + \mathrm{odd}(y) = \mathrm{even}(x + y + 1),
```

because $`x \mapsto 2x`$ is a group isomorphism $`\mathbb Z \to 2\mathbb Z`$ and the odd numbers are a coset of it. The primes are closed under no ring operation, so for `prime` what propagates is the factorizations of the kernel's composites, as in the example, not a kernel form of sums or products.

## 4. What each property of a chart gives

| Property of $`f_k`$ | Gives | Required |
|---|---|---|
| $`I_k \subseteq S`$, the set the name suggests | soundness: every equation true on $`S`$ holds for $`k(x)`$ | always |
| monic | the kernel presents the subset $`I_k`$; unique factorizations (§3); cancellation, $`k(A) = k(B)`$ identically exactly when $`A = B`$; sums over $`I_k`$ without multiplicity; an inverse on $`I_k`$ | yes |
| $`I_k = S`$ | conclusions about all of $`S`$, not only $`I_k`$ | no |
| algebraic independence (§5) | a complete zero test with $`k(x)`$ treated as an indeterminate | for opaque kernels |
| a homomorphism onto a closed set | propagation by rewriting into kernel forms (§3) | only for closed sets |

Without monicity a kernel can create identities between different arguments: $`\sigma(x) = (-1)^x`$ satisfies $`\sigma(x) = \sigma(x + 2)`$ identically, although $`x \neq x + 2`$.

## 5. Canonical forms

**Affine charts normalise away.** `even(x)` is $`2x`$, so treating it as a new indeterminate would miss $`\mathrm{even}(x) - 2x = 0`$. Kernels whose charts are polynomial in their arguments are replaced by their charts in the normal form and kept only for display.

**Signs.** By FW26, exponents are integer-valued polynomials in the parameters. The binomial monomials $`\binom{n_1}{a_1}\cdots\binom{n_p}{a_p}`$ are a $`\mathbb Z`$-basis of these, and their values modulo 2 are linearly independent functions on $`\mathbb Z^p`$ (take finite differences). Hence, writing $`\binom{n}{\alpha}`$ for $`\binom{n_1}{a_1}\cdots\binom{n_p}{a_p}`$, an exponent $`e = \sum_\alpha c_\alpha \binom{n}{\alpha}`$ with integers $`c_\alpha`$ is even for all values exactly when every $`c_\alpha`$ is even, and $`(-1)^e`$ has a canonical form: reduce the $`c_\alpha`$ modulo 2. For example $`n^2 = 2\binom n2 + n`$, so $`(-1)^{n^2} = (-1)^n`$ (A6), with no assumption at all.

**Opaque kernels.** A kernel whose chart is not polynomial, such as `prime`, is treated as a new indeterminate. That treatment is always sound. It is complete, meaning that an identity true for all values is found, only if the kernel's values satisfy no polynomial relation with the parameters or with values at other arguments. Monicity is necessary for this, not sufficient: the Fibonacci numbers $`F(n)`$ for $`n \ge 2`$ form a monic chart, but $`F(n+2) = F(n+1) + F(n)`$, so as indeterminates they give an incomplete zero test, and the relation must be added as an equation. For the primes, $`Q(n, p_n) = 0`$ for all $`n`$ with a polynomial $`Q \neq 0`$ is impossible, since the root $`p_n`$ would have to follow, for infinitely many $`n`$, one branch of an algebraic function of $`n`$, which grows like $`c\, n^r`$ with $`r`$ rational, while $`p_n \sim n \ln n`$; no polynomial relation among $`p_n, p_{n+1}, \dots`$ is known either. This is the condition that FriCAS's `Expression` relies on, that its kernels be algebraically independent, which for elementary functions is what Risch's structure theorem decides (Risch 1979).

## 6. Where logic remains

Declared facts are equations: charts (§2), factorizations (§3) and relations (§5). They are an axiom group in the sense of spec §5.1, with the kernels as operator symbols and the equations holding for all arguments. Monicity needs no axiom: it is the statement $`k(x) = k(y) \Rightarrow x = y`$, not an equation, but distinct arguments give distinct terms in a term algebra unless an equation identifies them. What the value side of `SymbolicExpression` must respect is §5's independence.

Logic re-enters in one place: *finding* a factorization, that is deciding $`I_k \subseteq I_m`$ for kernels whose relation was not declared. For affine charts this is linear algebra over $`\mathbb Z`$. For linear order facts in the parameters it is Presburger arithmetic, which is decidable (Presburger 1929). For polynomial facts it is undecidable in general, by Matiyasevich's theorem (Matiyasevich 1970). So the algebra uses the facts it is given, and a decision procedure for inclusions is an optional addition, not a layer every computation passes through.

Evaluation needs no proviso either. A value is given to the parameter $`z`$ in the chart's domain, and `prime(positive(z))` is then computed. A test "is $`s`$ in $`I_k`$?" arises only when a given integer $`s`$ must be written as $`k(z)`$, which is the inverse of the chart on its image.

## 7. Next steps

A decision record, after FW26's first step, on three points:

1. kernels with charts as operator symbols of `Symbolic`, with affine charts normalised away;
2. charts, factorizations and relations as an axiom group, with the kernels it introduces (such as $`h`$ in §3);
3. the sign normal form of §5 for powers of $`-1`$, on the exponent ring of FW26.

## References

- S. Mac Lane, I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*, Springer Universitext (1992), ch. IV: §6 factorization and images, §7 the slice category as a topos, §8 lattice and Heyting algebra objects.
- R. H. Risch, "Algebraic properties of the elementary functions of analysis", *Amer. J. Math.* 101(4) (1979) 743–759.
- M. Presburger, "Über die Vollständigkeit eines gewissen Systems der Arithmetik ganzer Zahlen, in welchem die Addition als einzige Operation hervortritt", *Comptes Rendus du I congrès de Mathématiciens des Pays Slaves*, Warszawa (1929) 92–101.
- Yu. V. Matiyasevich, "Enumerable sets are Diophantine", *Soviet Math. Doklady* 11 (1970) 354–358.
- S. M. Watt, symbolic polynomials: see [`references/bibliography.md`](../../references/bibliography.md) and FW26.

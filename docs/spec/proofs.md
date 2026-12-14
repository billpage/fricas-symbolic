# Appendix A. Proofs

*Appendix to the [specification](sexpr-spec.md) of fricas-symbolic **v0.1.0**. Section numbers refer to the specification unless they name [Realisation](realisation.md). The Lean 4 development in `lean/` proves most of these statements again; [`docs/INDEX.md`](../INDEX.md) gives the theorem names.*

## A.1 Lemma 1

**Lemma 1.** If (S) holds, then $`s =_A t`$ implies $`s \equiv t`$.

*Proof.* Take one step of the chain, $`C[l\sigma] \leftrightarrow_A C[r\sigma]`$, with both ends defined. Since $`[\![\cdot]\!]`$ is a homomorphism, $`l\sigma`$ is defined, so $`[\![l\sigma]\!] = [\![r\sigma]\!]`$ by (S); and $`[\![C[u]]\!]`$ depends only on $`[\![u]\!]`$, so both ends have the same value. The lemma follows by induction on the length of the chain. $`\square`$

## A.2 Equality on defined terms

**Remark (agreement).** If $`A`$, oriented, is a terminating and confluent rewrite system (§3.4) whose rules keep the value of a defined term, then on $`T_{\mathrm{def}}`$ the equality $`=_A`$ of §3.3 agrees with the least congruence on $`T`$ containing $`A`$.

*Proof.* Terms equal under the least congruence are joinable, $`s \to^* \mathrm{nf}_A(s) = \mathrm{nf}_A(t) \leftarrow^* t`$, and rewriting a defined term gives defined terms, so the joining chain lies in $`T_{\mathrm{def}}`$. $`\square`$

This is the case for $`A_P`$ and Assoc (Theorem 3), so their results do not depend on which of the two equalities is meant.

**Why defined terms.** Over all terms, the least congruence can identify defined terms through undefined ones. Every rule of `quotients` is sound (S), yet with steps through undefined terms they prove $`0 = 1`$ (Lean: `M5_collapse`):

```math
1 \leftarrow 0^0 \leftarrow 0^1\cdot 0^{-1} \leftarrow 0\cdot 0^{-1} \leftarrow (0\cdot 0)\cdot 0^{-1} \leftarrow 0\cdot(0\cdot 0^{-1}) \to^* 0\cdot 1 \to 0
```

Each step keeps the value where its left side is defined, but $`0^{-1}`$ is not defined. Lemma 1 relies on every term of the chain being defined.

## A.3 Normalisers

From (N1) and (N2): if $`N_A(s) = N_A(t)`$ then $`s =_A N_A(s) = N_A(t) =_A t`$ by (N1), and the converse is (N2). So $`s =_A t \iff N_A(s) = N_A(t)`$. Since $`N_A(t) =_A t`$ by (N1), (N2) gives $`N_A(N_A(t)) = N_A(t)`$.

(N3): if $`A`$ is sound and $`t`$ is defined, then $`N_A(t) =_A t`$ by (N1), so $`[\![N_A(t)]\!] = [\![t]\!]`$ by Lemma 1.

## A.4 Proposition 2

**Proposition 2.** If $`R`$ satisfies (Coef), $`A`$ is sound (S) and $`\mathcal R_A`$ terminates (T), then the leaves of $`P_A`$ satisfy (Val), every operation of $`P_A`$ preserves it, and $`\mathrm{val}: P_A \to E`$ is a $`\Sigma`$-homomorphism; with equality $`\equiv`$, $`P_A`$ is isomorphic to its image in $`E`$.

*Proof.* The leaves are the variables and the constants. A variable $`x`$ has form $`x`$ and value $`x`$. A constant $`c \in R`$ has form $`\mathrm{convert}(c)`$ and value $`c`$, and $`[\![\mathrm{convert}(c)]\!] = c`$ by (Coef); without (Coef) this case fails, because the form of $`c`$ may contain a variable that evaluates to the variable of $`E`$, not to $`c`$ (decision 0018). For an operation, $`\mathrm{nf}_A(\omega(\vec t))`$ exists by (T). It satisfies $`[\![\mathrm{nf}_A(\omega(\vec t))]\!] = [\![\omega(\vec t)]\!]`$ by Lemma 1, and the right side equals $`\omega_E(\vec v)`$ by (Val) for the arguments. Equality is the kernel of $`\mathrm{val}`$, so $`\mathrm{val}`$ is injective on the quotient. $`\square`$

## A.5 Substitution (Sub)

In both cases of (Sub) the value is $`v\sigma_E`$. In the first case each rebuilt node keeps (Val) by Proposition 2, and evaluating a term node by node agrees with substituting into its value wherever every node is defined. In the second case the form is that of $`v\sigma_E`$ itself. So (Val) holds. The value depends only on $`v`$, so $`\mathrm{eval}`$ respects $`\equiv`$: equal elements have equal images.

## A.6 Theorem 3(a): the presentation axioms

**Theorem 3(a).** $`A_P`$ (§5.3), and every union of its groups, is sound, terminating and confluent.

| Group | Sound in $`E`$ | Size $`\lvert l\rvert \to \lvert r\rvert`$ |
|---|---|---|
| Identities (Id) | yes ($`0^0=1`$ in FriCAS, run `…-162657-expr-zero-power`) | $`3\to1`$; $`0-x`$: $`3\to2`$; $`-0`$: $`2\to1`$ |
| Annihilation (Ann) | yes | $`3\to1`$ |
| Involutions (Inv) | yes where the left side is defined | $`3\to1`$, $`5\to1`$ |
| Numerals (Num) | yes (it is evaluation) | $`\geq 2 \to 1`$ |

*Proof.*

- *Soundness:* by the table.
- *Termination:* every rule strictly decreases $`\lvert t\rvert`$, and $`\lvert\cdot\rvert`$ is monotone under contexts.
- *Confluence:* all left sides are linear, so by the critical pair lemma it suffices to join the overlaps at the root. They are:
  - $`0+0`$, $`0\cdot 0`$, $`0\cdot 1`$, $`1\cdot 0`$, $`0^0`$, $`0^1`$, $`0/1`$: each rewrites to the same numeral by every applicable rule.
  - $`0-0`$: by $`x-0\to x`$ it gives $`0`$; by $`0-x\to -x`$ it gives $`-0`$, which $`-0\to 0`$ (and Num, if present) brings to $`0`$.
  - $`-(-0)`$: Inv gives $`0`$; $`-0\to 0`$ inside gives $`-0`$, then $`0`$. With Num, $`-0`$ is a numeral overlap: both give $`0`$.
  - Identities on numeral arguments, e.g. $`0+n`$: Id gives $`n`$, Num gives $`[\![0+n]\!]=n`$.
  - $`-(-n)`$ and $`1/(1/n)`$: Inv and Num agree.
  - $`1/(1/1)`$: Inv gives $`1`$, and $`x/1\to x`$ inside then outside also gives $`1`$.

  All are joinable, so by Newman's lemma the system is confluent. $`\square`$

For float numerals, soundness of Num holds up to rounding ([Realisation §3](realisation.md#3-numerals)).

## A.7 Theorem 3(b): associativity

**Theorem 3(b).** $`A_P \cup \mathrm{Assoc}`$ (§5.4), and every union of its groups, is sound, terminating and confluent.

*Soundness.* $`E`$ is a field, so (A) holds for all values, with no side condition (neither side divides); (AN) is (A) read right to left, followed by Num.

*Termination.* The rules (A) keep the size, so the size order of A.6 does not apply. Let $`r(u)`$ be the right operand of a node $`u`$, and define

```math
\mu(t) \;=\; \sum_{u \in t,\ \mathrm{head}(u) \in \{+,\cdot\}} \lvert r(u) \rvert .
```

A step $`x \circ (y \circ z) \to (x \circ y) \circ z`$ changes only the root and its right child. Before, they contribute $`\lvert y \circ z\rvert + \lvert z\rvert = \lvert y\rvert + 2\lvert z\rvert + 1`$; after, the root and its new left child contribute $`\lvert z\rvert + \lvert y\rvert`$. So $`\mu`$ falls by $`\lvert z\rvert + 1 \ge 2`$, for every instance of $`x, y, z`$. The size is unchanged, so the contributions of all enclosing nodes are unchanged, and $`\mu`$ also falls in every context. Every rule of $`A_P \cup \mathrm{Assoc}`$ therefore decreases the pair $`(\lvert t\rvert, \mu(t))`$ in the lexicographic order: the rules of $`A_P`$ and (AN) decrease $`\lvert t\rvert`$ ((AN): from 5 to 3), and (A) keeps $`\lvert t\rvert`$ and decreases $`\mu`$. Every rule is linear and non-duplicating (each variable occurs once on each side), so this order is closed under contexts and substitutions, and it is well founded. Hence $`A_P \cup \mathrm{Assoc}`$ terminates.

*Critical pairs.* All left sides stay linear, so it suffices to join the overlaps.

| Overlap | One way | Other way |
|---|---|---|
| Assoc with itself: $`x \circ (y \circ (z \circ w))`$ | root first: $`(x \circ y) \circ (z \circ w) \to ((x \circ y) \circ z) \circ w`$ | inner first: $`x \circ ((y \circ z) \circ w) \to (x \circ (y \circ z)) \circ w \to ((x \circ y) \circ z) \circ w`$ |
| with Id at the root: $`0 + (y+z)`$ | Id: $`y+z`$ | Assoc: $`(0+y)+z \to y+z`$ |
| with Id inside: $`x + (0+z)`$, $`x+(y+0)`$ | Id: $`x+z`$, $`x+y`$ | Assoc: $`(x+0)+z \to x+z`$; $`(x+y)+0 \to x+y`$ |
| the same for $`1`$ and $`\cdot`$ | | |
| with Ann: $`0 \cdot (y \cdot z)`$, $`x \cdot (0 \cdot z)`$, $`x \cdot (y \cdot 0)`$ | Ann: $`0`$ | Assoc then Ann: $`(0\cdot y)\cdot z \to 0 \cdot z \to 0`$, and likewise |
| (A) with Num at the root: $`n + (m+z)`$ | Num cannot fire at the root | (A): $`(n+m)+z \to k+z`$ with $`k = n+m`$ |
| (A) with Num inside: $`x + (n+m)`$ | Num inside: $`x+k`$ | (A): $`(x+n)+m \to x+k`$ by (AN); this pair is why (AN) is needed |
| (AN) with (A): $`w + ((x+n)+m)`$ | (AN) inside: $`w+(x+k) \to (w+x)+k`$ | (A): $`(w+(x+n))+m \to ((w+x)+n)+m \to (w+x)+k`$ |
| (AN) with itself: $`((x+p)+n)+m`$ | outer: $`(x+p)+k' \to x+k''`$ | inner: $`(x+k)+m \to x+k''`$, with $`k'' = p+n+m`$ either way |
| (AN) with Num: $`(p+n)+m`$ | Num inside: $`q+m \to k''`$ | (AN): $`p+k \to k''`$ |
| (AN) with Id: $`(x+0)+m`$, $`(x+n)+0`$ | Id: $`x+m`$, $`x+n`$ | (AN): $`x+m`$, $`x+n`$ |

The same pairs with $`\cdot`$, $`1`$ and Ann are joined in the same way. Inv rewrites unary $`-`$ and $`/`$, which Assoc never matches, so there is no overlap. All pairs are joinable, so $`A_P \cup \mathrm{Assoc}`$ is confluent (Newman's lemma), and so is every union of its groups. $`\square`$

## A.8 Proposition 4

**Proposition 4.** The term order $`\prec`$ ([Realisation §4](realisation.md#4-the-term-order)) is a strict total order on $`T`$.

*Proof.* By induction on $`\max(\lvert s\rvert, \lvert t\rvert)`$ for a comparison of $`s`$ with $`t`$. Steps 1–3 order the kinds, and within each kind use strict total orders: for numerals, the lexicographic product of value and the shape order of step 4, which separates any two distinct trees (two distinct atoms of one kind of numeral have different values). Step 4 is the lexicographic product of the orders on heads, on arities and on argument lists; heads and arguments are compared by the induction hypothesis, since they are strictly smaller. A lexicographic product of strict total orders is a strict total order: irreflexive, transitive and total. $`\square`$

Implemented as `SymbolicTermOrder` and checked exhaustively on 37 terms (all pairs and all 50,653 triples) in `symexpr.input`, test case "Ord".

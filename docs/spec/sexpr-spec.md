# Symbolic expressions in FriCAS: specification

*Specification of fricas-symbolic **v0.1.0**. It is normative: the code follows it, and a change of design is a change to it first, with a [decision record](../decisions/README.md).*

*The specification has two parts. This document gives the mathematics. [Realisation in FriCAS](realisation.md) fixes what the mathematics leaves open: partiality, numerals, the term order, the trees that store normal forms, and the display. Both parts are normative, but a first reading needs only this one. The proofs are in [Appendix A](proofs.md). The reasons for each choice, and the alternatives that were rejected, are in the [design rationale](../rationale.md). For an introduction with examples, read [ORIENTATION](../../ORIENTATION.md) first.*

*This text was reorganised on 2026-12-13 from the version tagged v0.1.0, without changing any requirement. [Appendix C](#appendix-c-provenance) maps the old section numbers, which the decision records and notes cite, to the new ones.*

## 1. Summary

1. **`Symbolic(R, A)`** is the term algebra modulo $`A`$ (§4.2). Its equality is $`=_A`$, for an admissible $`A`$ on the ladder of §5, decided by a normaliser with (N1) and (N2) and the term order of §5.6. It claims only the categories $`A`$ proves, offers conversion to `Expression` only when $`A`$ is sound for `Expression`, and applies no rewriting outside $`A`$.
2. **`SymbolicExpression(R, A)`** is a presentation of `Expression(R)` (§4.3). Its equality is equality of values, $`\equiv`$. It requires $`A`$ sound and terminating, and keeps the invariant (Val): the stored value is the value of the stored form. Semantic primitives go through the value; structural primitives read the form, by class.
3. **Axiom lists** name groups and presets (§5.1, §5.2), in their canonical spelling. `SymbolicExpression(R, [basic])` has $`A_P = \mathrm{Id}\cup\mathrm{Ann}\cup\mathrm{Inv}\cup\mathrm{Num}`$, which is sound, terminating and confluent (Theorem 3, §5.3). There is no one-argument form.
4. **Display** is decided in `coerce: % -> OutputForm`, from the form. It satisfies (Disp): the one-line display reads back as the stored form (§6).

## 2. Goals

| # | Goal |
|---|---|
| G1 | **Display as entered.** Expressions stay unevaluated and keep the form in which they were entered. What the user sees is the stored structure: any change of structure is made by an axiom, never by the display. Made precise as (Disp), §6. |
| G2 | **Same meaning as `Expression`.** Expressions may be simplified, compared, and converted to fully evaluated expressions in `Expression R`; `test(a = b)` decides equality of meaning. |
| G3 | **Purely syntactic work without an autonomous simplifier**, e.g. syntactic unification, where $`1+2 \neq 3`$. |
| G4 | **Rewrite rules act on the written structure.** |
| G5 | **Selectable automatic rewriting:** a domain is parameterised by the axioms it applies. |
| G6 | **Library algorithms give correct results** (integration, summation, limits, linear algebra). |
| G7 | **Automatic rewriting terminates and is deterministic.** |
| G8 | **Formatting is decided by `coerce: % -> OutputForm`**, not by sharing representations with `OutputForm`. |

The sources of the goals are in the [rationale](../rationale.md#2-where-the-goals-come-from).

**A specification that builds on this one.** The [specification of a FriCAS package for Oziewicz's coordinate-free operator calculus](https://github.com/billpage/oziewicz/blob/main/supplement/fricas_package_spec.md), in `billpage/oziewicz` (Page 2026), takes this specification as its foundation. Its §10.4 proposes a layer shared with fricas-symbolic: axiom groups per operator, rungs for noncommutative, graded and Clifford algebras, and targets of `eval` other than `Expression`. Its §10.3 follows the Lean work of this project. Each proposal changes this specification only through a decision record; they are tracked as FW8–FW18 in [future work §3 and §4](../future-work.md#3-noncommutative-and-graded-rungs). That document was written on 2 December 2026, at commit `73bb9b7` of this repository, before the names of [decision 0016](../decisions/0016-one-name-per-domain.md): its `SymbolicTerm(R, A)` is `Symbolic(R, A)`, `GeneralSymbolicExpression(R, A)` is `SymbolicExpression(R, A)` and `SymbolicTermFunctions2` is `SymbolicEvaluation`. The package itself was paused on 3 December 2026, with Lean as its record; its proposals for this specification stand.

G1 and G3 constrain what the *form* may do automatically, and G2 and G6 constrain what *equality* must mean. No single equality meets both. FriCAS's `Ring` and `FunctionSpace` promise that `=`, `zero?`, `numer`, `denom` and `kernels` describe one structure. With syntactic equality, a ring requires the axioms to prove distributivity, so $`(x+1)^2`$ equals $`x^2+2x+1`$ and normal forms are expanded polynomials, against G1. With semantic equality, $`1+2`$ cannot be distinguished from $`3`$, against G3. The design therefore has two constructors, each with one equality (§4).

## 3. Terms, values and axioms

### 3.1 Terms

Fix a coefficient domain $`R`$, such as `Integer`, and let $`K = \mathrm{Frac}(R)`$ be its field of fractions. The elements of $`K`$ are the **numerals**; for a floating-point $`R`$ see [Realisation §3](realisation.md#3-numerals). Let $`X`$ be the set of variables, FriCAS `Symbol`s.

**Hypothesis (Coef).** Every element of $`R`$ is a numeral: its form, FriCAS `convert(c)@InputForm`, contains no variable, and $`[\![\mathrm{convert}(c)]\!] = c`$ (§3.2). In FriCAS this means that $`R`$ is `Integer`, `Fraction Integer`, `Float` or `DoubleFloat` ([Realisation §1](realisation.md#1-constructors-and-files)). A coefficient domain whose elements contain variables, such as `Polynomial Integer` or `SymbolicExpression` itself, would let one name denote both a variable of $`X`$ and a constant of $`R`$, and (Val) would fail ([decision 0018](../decisions/0018-numeral-coefficients.md)).

The **signature** $`\Sigma`$ has the numerals as constants; $`+`$, $`-`$, $`\cdot`$, $`/`$ and `^` as binary operators; unary $`-`$; and named functions $`\Phi = \{\sin, \exp, \log, \ldots\}`$ with their arities.

The **terms** $`T = T_\Sigma(X)`$ form the term algebra (absolutely free $`\Sigma`$-algebra) over $`X`$. A term is what the user wrote, as a labelled tree: FriCAS `InputForm`. Subtraction and division are kept as operators of their own, not as $`+`$ and $`\cdot`$ with inverses, because the user writes them. The **size** $`\lvert t\rvert`$ of a term is its number of nodes, a numeral counting as one node.

### 3.2 Evaluation

Let $`E = \mathrm{EXPR}(R)`$ be FriCAS `Expression(R)`, regarded as a partial $`\Sigma`$-algebra. $`E`$ interprets every symbol of $`\Sigma`$, and every $`x \in X`$ is an element of $`E`$. Since $`T`$ is free, there is exactly one $`\Sigma`$-homomorphism extending $`x \mapsto x`$, the **evaluation**:

```math
[\![\,\cdot\,]\!] : T \rightharpoonup E, \qquad [\![\omega(t_1,\ldots,t_n)]\!] = \omega_E\big([\![t_1]\!],\ldots,[\![t_n]\!]\big).
```

$`[\![t]\!]`$ is the **value** of $`t`$. Evaluation is partial only where $`E`$ is (division by an expression equal to $`0`$). The **defined terms** are $`T_{\mathrm{def}} = \{\, t \in T : [\![t]\!] \text{ defined} \,\}`$. The kernel of evaluation is the **semantic equality**:

```math
s \equiv t \iff [\![s]\!] = [\![t]\!].
```

### 3.3 Axioms and equality modulo axioms

An **axiom set** $`A`$ is a set of equations $`l \approx r`$ with $`l, r \in T`$. It gives **steps**: $`s \leftrightarrow_A t`$ if $`s = C[l\sigma]`$ and $`t = C[r\sigma]`$, or the other way round, for an axiom $`l \approx r`$ of $`A`$, a substitution $`\sigma`$ and a context $`C`$. Since evaluation is partial, equality modulo $`A`$ is taken on the defined terms:

```math
s =_A t \iff \text{there is a chain } s = t_0 \leftrightarrow_A t_1 \leftrightarrow_A \cdots \leftrightarrow_A t_n = t \text{ with every } t_i \in T_{\mathrm{def}}.
```

This is a congruence in the sense of partial algebras (Burmeister): if $`s =_A t`$ and $`C[s]`$ is defined, then $`C[t]`$ is defined and $`C[s] =_A C[t]`$. Where every term is defined, it is the equational theory of $`A`$ (Birkhoff). The least congruence on all of $`T`$ can instead identify defined terms through undefined ones; under the group `quotients` it proves $`0 = 1`$ ([Appendix A.2](proofs.md#a2-equality-on-defined-terms)).

$`A`$ is **sound for $`E`$** if every instance of every axiom holds in $`E`$ wherever its left side is defined:

```math
\textbf{(S)}\qquad [\![l\sigma]\!] = [\![r\sigma]\!] \quad\text{for all } (l \approx r) \in A \text{ and all substitutions } \sigma \text{ with } [\![l\sigma]\!] \text{ defined}.
```

**Lemma 1 (soundness).** If (S) holds, then $`s =_A t`$ implies $`s \equiv t`$. ([Proof](proofs.md#a1-lemma-1).)

### 3.4 Rewriting

Orienting each axiom $`l \approx r`$ as $`l \to r`$ gives a rewrite system $`\mathcal R_A`$. $`\mathrm{nf}_A(t)`$ denotes a normal form of $`t`$ under $`\mathcal R_A`$. Two properties matter:

- **(T) Termination:** there is a well-founded order $`>`$, closed under contexts and substitutions, with $`l > r`$ for every rule.
- **(CR) Confluence:** all critical pairs are joinable. For a terminating system this is equivalent to confluence (the Knuth–Bendix critical pair lemma together with Newman's lemma). It then gives unique normal forms: $`s =_A t \iff \mathrm{nf}_A(s) = \mathrm{nf}_A(t)`$.

If $`\mathcal R_A`$ is terminating and confluent and its rules keep the value of a defined term, then on $`T_{\mathrm{def}}`$ the equality $`=_A`$ of §3.3 agrees with the least congruence on $`T`$ containing $`A`$ ([Appendix A.2](proofs.md#a2-equality-on-defined-terms)). This holds for $`A_P`$ and the group `associativity` (Theorem 3).

Axioms that cannot be oriented, such as commutativity, would need rewriting modulo those axioms. The ladder of §5 avoids this: it builds the normal forms of free algebras directly.

## 4. The two constructors

### 4.1 Normalisers

For an admissible axiom set $`A`$ (§5.1), a **normaliser** is a function $`N_A : T \to T`$ with

- **(N1) correct:** $`N_A(t) =_A t`$ for every defined term $`t`$;
- **(N2) canonical:** $`s =_A t \implies N_A(s) = N_A(t)`$ (identity of trees), for defined $`s, t`$.

Together, $`s =_A t \iff N_A(s) = N_A(t)`$, and $`N_A`$ is idempotent: $`N_A(N_A(t)) = N_A(t)`$. If $`A`$ is sound (S), then by Lemma 1 $`N_A`$ also preserves values where the term is defined ([Appendix A.3](proofs.md#a3-normalisers)):

- **(N3) value-preserving:** $`[\![t]\!]`$ defined $`\implies [\![N_A(t)]\!] = [\![t]\!]`$.

A normaliser need not come from a rewrite system. For the axiom sets of §5 it builds the canonical element of a known free algebra directly. (N2) then holds because canonical forms of a free algebra are unique, and no termination order or critical-pair check is involved.

### 4.2 `Symbolic(R, A)`: the term algebra modulo $`A`$

- **Carrier:** $`T/{=_A}`$, represented by normal forms $`N_A(t)`$.
- **Equality:** $`=_A`$, decided by comparing normal forms. This requires a normaliser with (N1) and (N2).
- **No rewriting outside $`A`$.** `Symbolic(R, [])` applies no rewriting at all: $`=_\emptyset`$ is identity of terms (G3).
- **Categories:** no category whose laws depend on $`A`$ ([Realisation §1](realisation.md#1-constructors-and-files) explains why). The algebraic structure of $`T/{=_A}`$ is reached through evaluation instead (the bridge, below).
- **The bridge.** $`T/{=_A}`$ is the free algebra over the symbols in the variety of $`\Sigma`$-algebras satisfying $`A`$. So for every $`\Sigma`$-algebra $`D`$ satisfying $`A`$, and every $`\varphi : X \to D`$, there is exactly one homomorphism $`\mathrm{eval}_\varphi : T/{=_A} \to D`$ extending $`\varphi`$. The evaluation of §3.2 is the case $`D = E`$. It is implemented as `eval` in `SymbolicEvaluation(R, A, D)`, which refuses a `D` without the category asserting a group's axioms: a commutative ring for `commutativity`, `linear`, `powers` and `ring`; a field for `quotients` and `field`; and `Fraction Integer` in `D` for `numerals`.
- **Read-back:** `convert : InputForm -> Symbolic(R, A)`. It is the quotient map when it adds axioms.
- **Conversion to `Expression`** is $`\mathrm{eval}`$ into $`D = E`$, and needs $`A`$ sound for $`E`$. $`A`$ may describe a different algebra, such as a graded-commutative one; then no conversion to $`E`$ is offered, and $`\mathrm{eval}`$ goes to a $`D`$ that satisfies $`A`$.

### 4.3 `SymbolicExpression(R, A)`: a presentation of `Expression`

**Carrier:**

```math
P_A = \{\, (t, v) : t \in \mathrm{NF}_A,\ v = [\![t]\!] \in E \,\},
```

where $`\mathrm{NF}_A`$ is the set of normal forms. The **form** $`t`$ is what is displayed; the **value** $`v`$ is what is meant.

**Operations:** for $`\omega \in \Sigma`$,

```math
\omega\big((t_1,v_1),\ldots,(t_n,v_n)\big) = \big(\mathrm{nf}_A(\omega(t_1,\ldots,t_n)),\ \omega_E(v_1,\ldots,v_n)\big).
```

**Equality:** $`(t,v) = (t',v') \iff v = v'`$, i.e. $`\equiv`$.

**Invariant (Val):** $`v = [\![t]\!]`$.

**Proposition 2.** If $`R`$ satisfies (Coef), $`A`$ is sound (S) and $`\mathcal R_A`$ terminates (T), then the leaves satisfy (Val), every operation preserves it, and the map $`\mathrm{val}: P_A \to E`$ is a $`\Sigma`$-homomorphism. With equality $`\equiv`$, $`P_A`$ is isomorphic to its image in $`E`$. Hence $`P_A`$ satisfies every equational law that $`E`$ satisfies, and may claim every category $`E`$ has (`Field`, `FunctionSpace`, …). ([Proof](proofs.md#a4-proposition-2).)

So, given (Coef) for $`R`$, **`SymbolicExpression` needs only (S) and (T), not (CR)**. Equality comes from the value, so different normal forms of one term would merely be different presentations of one element. Confluence is still wanted, for G7 (a deterministic display), but correctness does not depend on it.

**Primitives:**

- *Semantic* primitives (`=`, `zero?`, `numer`, `denom`, `kernels`, `differentiate`, retractions) are defined through $`\mathrm{val}`$.
- *Structural* primitives (`isPlus`, `isTimes`, `isPower`, the kernel of an operator node) read the form, for G4. The `FunctionSpace` contract only asks for a valid decomposition: $`\mathrm{isPlus}(p) = [p_1,\ldots,p_k] \Rightarrow \sum \mathrm{val}(p_i) = \mathrm{val}(p)`$. This holds because each $`p_i`$ is a subterm with value $`[\![p_i]\!]`$.
- Each node answers only the question that matches its written shape. Constants and results of library algorithms answer like their value.

**Substitution (Sub).** Let $`\sigma`$ substitute elements $`(t_i, v_i)`$ for symbols $`x_i`$, and write $`\sigma_E`$ for the substitution $`x_i \mapsto v_i`$ in $`E`$. Then

```math
\mathrm{eval}\big((t, v), \sigma\big) = \begin{cases} \big(\mathrm{nf}_A(t\sigma),\ v\sigma_E\big) & \text{if every node of } t\sigma \text{ is defined},\\ \big(\mathrm{nf}_A(\mathrm{form}(v\sigma_E)),\ v\sigma_E\big) & \text{otherwise,} \end{cases}
```

where $`t\sigma`$ replaces each $`x_i`$ by $`t_i`$ and is rebuilt node by node through the operations, and $`\mathrm{form}`$ is the conversion $`E \to P_A`$ below. If $`v\sigma_E`$ is undefined in $`E`$ (a pole), so is $`\mathrm{eval}`$, as in $`E`$. Substitution for a kernel that is not a symbol always uses the second case. In both cases (Val) holds and the value is $`v\sigma_E`$, so $`\mathrm{eval}`$ respects $`\equiv`$: equal elements have equal images ([Appendix A.5](proofs.md#a5-substitution-sub)). The written substitution alone would not: $`(x^2-1)/(x-1) \equiv x+1`$, but for $`x \mapsto 1`$ the first divides by zero.

**Conversions:**

- $`E \to P_A`$: $`v \mapsto (\mathrm{nf}_A(\mathrm{form}(v)), v)`$, where $`\mathrm{form}(v)`$ is `Expression`'s own structural `convert(v)@InputForm`, with no use of the interpreter.
- $`P_A \to E`$ is $`\mathrm{val}`$.

### 4.4 One library of normalisers, two equalities

Both constructors use the same normalisers, and differ only in their equality:

| | `Symbolic(R, A)` | `SymbolicExpression(R, A)` |
|---|---|---|
| Carrier | $`N_A(T)`$ | pairs $`(N_A(t), [\![t]\!])`$ |
| Operation $`\omega`$ | $`N_A(\omega(t_1, \ldots, t_n))`$ | form $`N_A(\omega(t_1, \ldots, t_n))`$, value $`\omega_E(v_1, \ldots, v_n)`$ |
| Equality | identity of normal forms, i.e. $`=_A`$ | equality of values, i.e. $`\equiv`$ |
| Needs | (N1), (N2) | (S) and (N1), hence (N3) and (Val) |
| Display | the normal form | the normal form of what was written |

So any sound admissible $`A`$ can serve as presentation axioms (Proposition 2). For example, `SymbolicExpression(R, [commutativity])` displays sums with sorted operands while keeping semantic equality. $`A_P`$ (§5.3) and the group `associativity` (§5.4) are normalisers of this kind.

## 5. Axiom groups: the ladder

### 5.1 Axiom groups and admissible sets

Both constructors take $`A`$ as a list of group names, `List Symbol`, with one vocabulary. In the table $`n, m`$ are numerals and $`x, y, z`$ any terms. Each rule is written in the direction the normalisers apply it.

| Group | Axioms | Requires | Rung (§5.5) |
|---|---|---|---|
| `identities` | Id: $`0+x,\ x+0,\ x-0,\ 0-x,\ -0,\ 1\cdot x,\ x \cdot 1,\ x/1,\ x^1,\ x^0`$ (§5.3) | — | |
| `annihilation` | Ann: $`0 \cdot x,\ x \cdot 0`$ | — | Ann |
| `involutions` | Inv: $`-(-x),\ 1/(1/x)`$ | — | |
| `numerals` | Num: fold operations on numerals | — | |
| `associativity` | A for $`+`$ and $`\cdot`$; with `numerals` also (AN) (§5.4) | — | P2, M2 |
| `commutativity` | C: $`x+y \to y+x,\ x\cdot y \to y\cdot x`$ | — | P1, M1; with `associativity` P3, M3 |
| `linear` | Doubles, Cancels, signed sums, scalar multiplication: $`x-y \to x+(-1)\cdot y,\ -x \to (-1)\cdot x,\ n\cdot x+m\cdot x \to (n+m)\cdot x,\ n\cdot(m\cdot x) \to (nm)\cdot x,\ n\cdot(x+y) \to n\cdot x+n\cdot y,\ 0\cdot x \to 0`$ | `commutativity`, `associativity`, `identities`, `numerals` | P4 |
| `powers` | Squares, power products: $`x^m x^n \to x^{m+n},\ (x^m)^n \to x^{mn},\ (x y)^n \to x^n y^n`$ for $`m, n \ge 0`$ | `commutativity`, `associativity`, `identities`, `numerals` | M4 |
| `quotients` | $`x/y \to x\cdot y^{-1}`$, and the rules of `powers` for all $`m, n \in \mathbb{Z}`$; Divides follows: $`x\cdot x^{-1} \to x^0 \to 1`$ | `powers` | M5 |
| `ring` | distributivity, $`x\cdot(y+z) \to x\cdot y+x\cdot z`$; division by a numeral, $`x/q \to q^{-1}\cdot x`$ for $`q \ne 0`$ | `linear`, `powers` | Ring |
| `field` | none of its own: with `ring` and `quotients` the theory is that of reduced fractions | `ring`, `quotients` | Field |

Every rule is sound wherever its left side is defined. For the rules that divide or take a negative power, that is exactly the condition needed (Lemma 1). Under `linear` alone $`x/2`$ is an atom, and under `powers` alone $`x^{-1}`$ is an atom: division by a numeral is scaling only with `ring`, and a negative exponent is a power only with `quotients`.

$`A`$ is **admissible** if every name in it is a group of this table and the groups it requires are in $`A`$ too. Moreover `ring` and `quotients` together require `field`: without it, $`(y+1)^{-1}(y+1)`$ would distribute to $`(y+1)^{-1}y + (y+1)^{-1}`$ instead of becoming $`1`$. Requirements are listed, not implied, so the list shows everything that applies; presets are the one exception (§5.2). A constructor rejects an inadmissible $`A`$ when it is instantiated, with an error naming the unknown group or the missing requirement. Both constructors implement every group. The empty list is the rungs P0/M0: no rewriting. $`A_P`$, with or without `associativity`, is admissible (Theorem 3). There is no group for anticommutativity: it is unsound for $`E`$, which is commutative.

### 5.2 Presets, spelling and redundant groups

Three names may appear in $`A`$ in place of groups:

| Preset | Groups | Rung |
|---|---|---|
| `basic` | `identities`, `annihilation`, `involutions`, `numerals` | $`A_P`$ (§5.3) |
| `polynomial` | `identities`, `numerals`, `associativity`, `commutativity`, `linear`, `powers`, `ring` | Ring |
| `rational` | the groups of `polynomial`, `quotients`, `field` | Field |

Let $`S`$ be the set of groups of $`A`$ with its presets expanded; admissibility is a property of $`S`$. The **canonical spelling** of $`S`$ is the presets whose groups are contained in $`S`$ and that are maximal among those (`rational` absorbs `polynomial`), in the order `basic`, `polynomial`, `rational`, followed by the groups of $`S`$ that none of them contains, in the order of the table of §5.1. A constructor rejects an $`A`$ that is not the canonical spelling of its set, with an error naming that spelling: FriCAS identifies a domain by its arguments as written, so two spellings would be two domains with the same terms that do not interoperate.

A group $`g \in S`$ is **redundant** if $`=_{S \setminus \{g\}}`$ and $`=_S`$ agree:

- `annihilation` is redundant when $`S`$ contains `linear`, whose rules contain $`0\cdot x \to 0`$ and, with `commutativity`, $`x \cdot 0 \to 0`$;
- `involutions` is redundant when $`S`$ contains `linear` and `quotients`, since $`-(-x) = (-1)\cdot((-1)\cdot x) = x`$ and $`1/(1/x) = (x^{-1})^{-1} = x`$.

No other group can be redundant: `identities`, `numerals`, `associativity` and `commutativity` are required by every rung above P3/M3, and `ring` and `field` each make a rung. `powers` and `quotients` alone do not make `annihilation` redundant: their rules do not rewrite $`0\cdot x`$, so $`0 \cdot x \neq_S 0`$. A redundant group is accepted, and the constructor prints a warning, once per list in a session.

### 5.3 The presentation axioms $`A_P`$ (preset `basic`)

The subscript stands for *presentation* (§4.3): these are the axioms a presentation of `Expression` may apply without changing the written form beyond recognition. Each rule removes something (an identity element, a double negation or reciprocal, a factor beside zero) or evaluates pure numerals. None reorders or regroups what was written. Commutativity and collecting like terms are sound, but fail this test.

Here $`n, m`$ denote numerals and $`x`$ a variable of the rule, and every rule is applied at the root of a newly built node.

| Group | Rules |
|---|---|
| **Identities (Id)** | $`0+x\to x,\ x+0\to x,\ x-0\to x,\ 0-x\to -x,\ -0\to 0`$; $`1\cdot x\to x,\ x\cdot 1\to x,\ x/1\to x`$; $`x^1\to x,\ x^0\to 1`$ |
| **Annihilation (Ann)** | $`0\cdot x\to 0,\ x\cdot 0\to 0`$ |
| **Involutions (Inv)** | $`-(-x)\to x,\ 1/(1/x)\to x`$ |
| **Numerals (Num)** | $`\omega(n_1,\ldots,n_k)\to[\![\omega(n_1,\ldots,n_k)]\!]`$ for $`\omega\in\{+,-,\cdot,/,\hat{}\ \text{(integer exponent)},\text{unary }-\}`$, when defined |

**Theorem 3.** (a) $`A_P`$, and every union of its groups, is sound, terminating and confluent. (b) The same holds with the group `associativity` (§5.4) added. ([Proof](proofs.md#a6-theorem-3a-the-presentation-axioms); for float numerals see [Realisation §3](realisation.md#3-numerals).)

**Consequences.**

- With $`A_P`$, `sum(x, 'x=1..10)` folds to `55`: the algorithm's arithmetic happens on numerals and on zero products.
- `1+2` becomes `3` under Num. The choice is per domain: `SymbolicExpression(R, [identities])` keeps `1+2`, serving G1 and G3, and `SymbolicExpression(R, [basic])` uses $`A_P`$.
- No rule in $`A_P`$ reorders or regroups what the user wrote, so G1 holds up to the removal of identities and the evaluation of pure numerals.

### 5.4 The associativity group (Assoc)

Not part of $`A_P`$: it regroups what was written, which $`A_P`$ never does. It is the axiom group `associativity`, for a user who wants chains flattened. A flattened chain is stored left-nested and displayed as `a+b+c`; the display itself never regroups (§6).

**Rules.** For $`\circ \in \{+, \cdot\}`$, applied at the root of a newly built node,

```math
\text{(A}_\circ\text{)}\qquad x \circ (y \circ z) \;\to\; (x \circ y) \circ z ,
```

```math
\text{(AN}_\circ\text{)}\qquad (x \circ n) \circ m \;\to\; x \circ k, \qquad k = [\![\, n \circ m \,]\!] ,
```

where $`n, m`$ are numerals. (AN) is the completion of (A) with Num (Knuth–Bendix): without it, $`x+(1+2)`$ has two normal forms, $`x+3`$ (Num inside first) and $`(x+1)+2`$ ((A) at the root first), which are equal under the axioms. The group `associativity` consists of (A) and, when Num is also present, (AN).

Only $`+`$ and $`\cdot`$ are associative. $`-`$, $`/`$ and `^` get no rule, so $`a+(b-c)`$ and $`a\cdot(b/c)`$ keep their grouping.

Numerals next to each other in a chain are folded, whatever the grouping: $`1+(2+x) \to 3+x`$, $`(x+1)+2 \to x+3`$. Numerals separated by another term, as in $`(1+x)+2`$, are not: joining them needs commutativity, which reorders what was written.

Theorem 3(b) covers $`A_P \cup \mathrm{Assoc}`$ ([proof](proofs.md#a7-theorem-3b-associativity)).

### 5.5 The rungs

Each admissible set has a normal form: the canonical element of the free algebra of its axioms. The sets are arranged as a ladder (a lattice) of **rungs**, separately for $`+`$ and $`\cdot`$, joined by linking axioms. How each normal form is stored as a tree, and which FriCAS domain computes it, is in [Realisation §5](realisation.md#5-normal-forms-as-trees).

**Atoms.** For a given $`A`$, an *atom* of an operator $`\circ`$ is a normal form whose head is not $`\circ`$, and not an operator that $`A`$ expresses through $`\circ`$ (below: $`-`$ through $`+`$, $`/`$ through $`\cdot`$). Numerals, symbols and applications $`f(t_1, \ldots, t_n)`$ are atoms of every operator. A power with a non-integer exponent, such as $`x^{1/2}`$, is an atom of $`\cdot`$. Under `linear`, an atom of $`\cdot`$ that is a sum is *primitive*: its coefficients, the constant included, are integers with no common factor, and its first term in $`\prec`$ order (§5.6) is positive. Its *content*, a positive rational times the sign of its first term, is not part of the atom: it is a numeral factor of the enclosing product. Without this, a sum factor is determined only up to a numeral ($`n\cdot(x+y) = n\cdot x + n\cdot y`$), and (N2) fails.

**The rungs for $`+`$.** Each rung is the free algebra of its axioms over the atoms of $`+`$:

| Rung | Axioms for $`+`$ | Normal form of a sum | Free algebra |
|---|---|---|---|
| P0 | none | binary tree as written | term algebra |
| P1 | C | binary tree, the two operands of each node in $`\prec`$ order | free commutative magma |
| P2 | A | flat list, written order | free semigroup |
| P3 | AC | flat list in $`\prec`$ order (a multiset) | free commutative semigroup |
| P4 | AC, Id ($`0`$), Num, Doubles, Cancels, with $`x-y \approx x + (-1)\,y`$ and $`-x \approx (-1)\,x`$ | a numeral $`c`$ plus a finite sum $`\sum_i c_i\, a_i`$ with distinct atoms $`a_1 \prec \cdots \prec a_k`$ and numerals $`c_i \ne 0`$ | free $`K`$-vector space on the atoms, plus constants |

P4 takes Doubles and Cancels together: with numeral coefficients a sum of coefficients can vanish, so one without the other is not closed under Num.

**The rungs for $`\cdot`$:**

| Rung | Axioms for $`\cdot`$ | Normal form of a product | Free algebra |
|---|---|---|---|
| M0–M3 | as P0–P3 | as P0–P3 | as P0–P3 |
| M4 | AC, Id ($`1`$), Num, Squares | a numeral times $`\prod_i a_i^{e_i}`$, distinct atoms in $`\prec`$ order, integers $`e_i \ge 1`$ | free commutative monoid |
| M5 | M4, Divides, with $`x/y \approx x \cdot y^{-1}`$ | the same with integers $`e_i \ne 0`$ | free abelian group |

M5 is sound where defined: $`x \cdot x^{-1} \to 1`$ holds wherever $`x \ne 0`$, which is where the left side is defined.

In P4 a numeral times a sum is scalar multiplication, so $`2(x+y) = 2x + 2y`$, and $`0 \cdot x = 0`$ without `annihilation`. Other products of sums are distributivity, the Ring rung: $`x(y+1)`$ stays a product. Scalar multiplication also acts inside a product: $`z\cdot(2x+2y)`$ and $`2\cdot z\cdot(x+y)`$ are equal under `linear`, `commutativity` and `associativity`, so the normal form moves the content of each sum factor into the coefficient of the product. This is what makes (N2) hold for P4, P4 with M4, and P4 with M5.

**Linking axioms**, which relate $`+`$ and $`\cdot`$:

| Axioms | Requires | Normal form |
|---|---|---|
| Ann: $`0 \cdot x \approx 0`$ | any rungs | as the rungs, with products containing $`0`$ replaced by $`0`$ |
| Ring: distributivity | P4 and M4 | polynomial over $`K`$ in the atoms of both |
| Field: distributivity | P4 and M5 | reduced fraction $`p/q`$, $`\gcd(p, q) = 1`$, $`q`$ normalised |

In the Ring rung, a polynomial is a P4 sum whose atoms are M4 monomials, and the atoms of the polynomial are the normal forms whose head is none of $`+, -, \cdot`$, a division by a numeral, or a power with exponent in $`\mathbb{N}`$. In the Field rung, divisions and powers with exponent in $`\mathbb{Z}`$ are not atoms either.

The Ring and Field rungs are not `Expression`. Their equality is polynomial (rational-function) identity with the functions left uninterpreted. `Expression` identifies more, e.g. $`\sqrt2^{\,2} = 2`$, $`e^{\log x} = x`$, $`\sin 0 = 0`$, so $`=_{\mathrm{Field}} \subsetneq \equiv`$.

### 5.6 The term order $`\prec`$

Rungs P1, P3, P4 and M1, M3–M5 sort atoms by a strict total order $`\prec`$ on normal forms, defined in [Realisation §4](realisation.md#4-the-term-order). Any strict total order gives canonical forms: if the operands are canonical, their sorted list is canonical. The choice of $`\prec`$ therefore affects only the display, not correctness.

**Proposition 4.** $`\prec`$ is a strict total order on $`T`$. ([Proof](proofs.md#a8-proposition-4).)

$`\prec`$ is not a reduction order and plays no part in termination: the normalisers terminate by structural recursion.

## 6. Display

The display is decided in `coerce: % -> OutputForm`, from the form (G8). Structural results from library algorithms show `Expression`'s form of their value. The display must satisfy

**(Disp)** for every element $`p`$ built by the domain's own operations, reading back the one-line display gives the stored form: $`\mathrm{parse}(\mathrm{display}_{1D}(p)) = \mathrm{form}(p)`$,

where $`\mathrm{display}_{1D}`$ is the text the interpreter prints and $`\mathrm{parse}`$ reads it back, both as defined in [Realisation §6](realisation.md#6-display). So the display may not regroup, drop or add structure. Grouping that the reading conventions would not restore (e.g. $`a\cdot(b\cdot c)`$, $`a/(b/c)`$, $`a-(b+c)`$) is shown with parentheses, and flattening, if wanted, is an axiom (§5.4). The 2-D display is checked by eye against the same requirement.

---

## Appendix B. Notation

| Symbol | Meaning | Defined |
|---|---|---|
| $`R`$, $`K = \mathrm{Frac}(R)`$ | coefficient domain; its field of fractions, whose elements are the numerals | §3.1 |
| $`X`$ | the variables (FriCAS `Symbol`s) | §3.1 |
| $`\Sigma`$, $`\Phi`$ | the signature; its named functions | §3.1 |
| $`T = T_\Sigma(X)`$ | the terms: labelled trees, FriCAS `InputForm` | §3.1 |
| $`\lvert t\rvert`$ | size: number of nodes, a numeral counting as one node | §3.1 |
| $`E = \mathrm{EXPR}(R)`$ | FriCAS `Expression(R)`, a partial $`\Sigma`$-algebra | §3.2 |
| $`[\![\,\cdot\,]\!] : T \rightharpoonup E`$ | evaluation | §3.2 |
| $`T_{\mathrm{def}}`$ | the defined terms | §3.2 |
| $`\equiv`$ | semantic equality, same value | §3.2 |
| $`A`$ | an axiom set: equations $`l \approx r`$ with $`l, r \in T`$ | §3.3 |
| $`=_A`$ | equality by steps of $`A`$ between defined terms | §3.3 |
| (S) | soundness for $`E`$ | §3.3 |
| $`\mathcal R_A`$, $`\mathrm{nf}_A(t)`$ | the rewrite system of oriented axioms; a normal form under it | §3.4 |
| (T), (CR) | termination, confluence | §3.4 |
| $`N_A`$; (N1), (N2), (N3) | a normaliser; correct, canonical, value-preserving | §4.1 |
| $`P_A`$, $`\mathrm{val}`$; (Val), (Sub) | the carrier of `SymbolicExpression`; its value map; the invariant; substitution | §4.3 |
| $`A_P`$ | the presentation axioms, preset `basic` | §5.3 |
| P0–P4, M0–M5 | the rungs for $`+`$ and $`\cdot`$ | §5.5 |
| $`\prec`$ | the term order | §5.6 |
| (Disp) | the display reads back as the stored form | §6 |

## Appendix C. Provenance

**Where each part was decided.** The [decision records](../decisions/README.md) give the context, the options and the reasons, and the [rationale](../rationale.md) tells the story in order.

| Section | Decisions |
|---|---|
| §2, two constructors | [0001](../decisions/0001-two-constructors.md) |
| §3.3, equality on defined terms | [0014](../decisions/0014-equality-on-defined-terms.md) |
| §4.1, §5.5, §5.6, normalisers, rungs and term order | [0008](../decisions/0008-ladder-of-normalisers.md), [0015](../decisions/0015-primitive-sum-atoms.md) |
| §4.2, the bridge | [0011](../decisions/0011-bridge-by-evaluation.md) |
| §4.3, (Sub) | [0017](../decisions/0017-eval-is-a-function-of-the-element.md) |
| §5.1, groups and their rules | [0009](../decisions/0009-symbolic-term-groups.md), [0013](../decisions/0013-group-rules.md) |
| §5.2, presets, spelling, redundancy; the names of the constructors | [0016](../decisions/0016-one-name-per-domain.md) |
| §5.3, $`A_P`$ | [0002](../decisions/0002-presentation-axioms.md), [0012](../decisions/0012-minus-zero.md) |
| §5.4, associativity | [0005](../decisions/0005-associativity-group.md) |
| §6, (Disp) | [0004](../decisions/0004-display-shows-structure.md) |
| Realisation §3, float numerals | [0010](../decisions/0010-float-numerals.md) |

**Old labels.** Decision records, notes and plans written before 2026-12-13 call `SymbolicExpression(R, A)` *design (I)* and `Symbolic(R, A)` *design (II)*: the labels of the two options compared in the design review of 2026-11-25, both of which became constructors.

**Old section numbers.** The same documents, and comments in `lean/`, cite the sections of the specification as it was at the tag v0.1.0. They map as follows:

| Old | New |
|---|---|
| §0 Notation | definitions at first use; Appendix B |
| §1 Goals | §2; sources in the [rationale](../rationale.md#2-where-the-goals-come-from) |
| §2.1, §2.2 | §3.1, §3.2 |
| §2.3 | §3.3; proof of Lemma 1 in Appendix A.1, remark in A.2 |
| §2.4 | §3.4; rewriting modulo AC in the [rationale](../rationale.md#5-why-a-ladder-of-free-algebras) |
| §2.5 Partiality | [Realisation §2](realisation.md#2-partiality); the collapse through undefined terms in A.2; meadows and wheels in the rationale |
| §3.1 | §2; the 2017 defects in the rationale |
| §3.2 | §4.2; Spad's categories in Realisation §1 |
| §3.3 | §4.3; proofs in A.4, A.5; root-collapsing rules in Realisation §5 |
| §3.4 | §4.1 (normalisers), §4.4 (the two equalities), §5.1 (groups), §5.2 (presets), §5.5 (rungs); trees and FriCAS containers in Realisation §5 |
| §3.5 | §5.6; definition in Realisation §4; proof in A.8 |
| §4.1 | §5.3; proof in A.6; float numerals in Realisation §3 |
| §4.1.1 | §5.4; proof in A.7; implementation in Realisation §5 |
| §4.2 The 2017 axioms | the [rationale](../rationale.md#5-why-a-ladder-of-free-algebras) |
| §5 Summary, (Disp) | §1 and §6; the FriCAS definitions in Realisation §6 |
| §6 Verification plan | [`docs/INDEX.md`](../INDEX.md#verification) |
| §7 Decisions for Bill | removed: all decided ([decision records](../decisions/README.md)) |
| §8 Implementation status | the [README](../../README.md); display notes in Realisation §6 |

## References

- B. Page, [*Specification: a coordinate-free operator calculus in FriCAS*](https://github.com/billpage/oziewicz/blob/main/supplement/fricas_package_spec.md), `supplement/fricas_package_spec.md` in [`billpage/oziewicz`](https://github.com/billpage/oziewicz) (2026); §10 relates it to this specification (§2).
- G. Birkhoff, "On the structure of abstract algebras", *Proc. Cambridge Phil. Soc.* 31 (1935) 433–454.
- P. Burmeister, *A Model Theoretic Oriented Approach to Partial Algebras*, Akademie-Verlag (1986).
- D. E. Knuth, P. B. Bendix, "Simple word problems in universal algebras", in *Computational Problems in Abstract Algebra*, Pergamon (1970) 263–297.
- M. H. A. Newman, "On theories with a combinatorial definition of 'equivalence'", *Ann. of Math.* 43 (1942) 223–243.
- G. Huet, "Confluent reductions: abstract properties and applications to term rewriting systems", *J. ACM* 27(4) (1980) 797–821.
- F. Baader, T. Nipkow, *Term Rewriting and All That*, Cambridge University Press (1998).

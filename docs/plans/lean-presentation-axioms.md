# Plan: Lean proofs for fricas-symbolic

*2026-11-26. Planning document and hand-off for a separate conversation. Status (evening): Bill's decisions recorded (§8). Part 1 is done (§3.5): L1–L10 are proved, and the mirrored normaliser agrees with FriCAS on 9,800 random terms. Theorem 3 holds for every axiom set the package offers, now that decision 0012 adds $`-0\to 0`$ to Id; L10 is the regression for the rule set before it. Part 2 is done (§4.1): Prop. 4, the term order is a strict total order, float numerals included. R4 and E2 are proved (§5.5): Ring terms are equal under the axioms exactly when they are the same polynomial, and `eval` is the universal map. The mirror of the Spad Ring normaliser agrees with FriCAS on 2,700 random terms, and its two theorems are proved (§5.5): its read-back is correct and canonical, so with R4 the mirror decides the theory `Ring`. E1 is proved (§6.1): every axiom group of decision 0009 is sound for partial evaluation. R1–R3 and R6 are proved for the flat rungs P3, M3, P4, M4 and M5 (§5.6); for M5 they hold for steps between defined terms, and over all terms the rules prove $`0 = 1`$; decision 0014 takes $`=_A`$ on defined terms (§8, question 6). Revised the same day for the design as it now stands: the ladder of normalisers (decisions 0008, 0009), float numerals (0010) and the bridge (0011). The file name is kept for the links to it.*

## 1. What Lean can do here

The package rests on four kinds of claim. Each kind gets its own Lean route:

| Claim | Where | Lean route | Part |
|---|---|---|---|
| The presentation axioms $`A_P`$, with Assoc and (AN), are sound, terminating and confluent | Theorem 3, §4.1.1 | a rewriting system: `Step` from the spec, `nf` mirroring the Spad code; L1–L9 | 1 |
| The term order $`\prec`$ is a strict total order | Prop. 4, §3.5 | structural induction on trees | 2 |
| Each rung's normaliser is correct and canonical, (N1) and (N2) | §3.4, decision 0008 | $`T/{=_A}`$ is isomorphic to a free algebra that Mathlib has: `Multiset`, `Finsupp`, `MvPolynomial`, `FractionRing` | 3 |
| Every group is sound for `Expression`, and `eval` is well defined for any $`D`$ satisfying $`A`$ | (S), Lemma 1; decision 0011 | each axiom holds in $`D`$; the universal property (`MvPolynomial.aeval`) | 4 |

What Lean cannot settle, and stays with the FriCAS tests: (Disp), which depends on FriCAS's formatter and parser; and float numerals, which are sound only up to rounding (decision 0010). Lean works with exact numerals in $`\mathbb{Q}`$.

The reason for parts 1 and 3 is the same: on 2026-11-26 a hand proof of confluence for Assoc missed the critical pair $`x + (1+2)`$. Num inside gives $`x+3`$, while Assoc at the root gives the normal form $`(x+1)+2`$. The completion rule (AN) was added only after Bill asked about it. Machine checking catches that kind of omission.

## 2. Read first

- `AGENTS.md`, `CONTRIBUTING.md`: delivery on `claude/<topic>` branches, specification first.
- Spec §2 (framework: terms, evaluation, soundness), §3.2–3.5 (the two designs, the ladder, the term order), §4.1 and §4.1.1 (Theorem 3, Assoc, (AN), the measure $`\mu`$).
- Decisions 0002, 0005 (part 1); 0008, 0009 (part 3); 0010 (why floats are out of scope); 0011 (part 4).
- Skill `lean` (the STRIX container, `run_lean`, `lean_build`, the pins, "Recorded results").
- Code, in `src/algebra/gsexpr.spad`:
  - the smart constructors `+`, `-` (unary and binary), `*`, `/`, `^` of `GeneralSymbolicExpression`, after the comment "Presentation axioms". For $`A \subseteq A_P \cup \{\text{associativity}\}`$ only their Id, Ann, Inv, Num and Assoc clauses fire;
  - `SymbolicTermOrder` (the term order);
  - "Linear combinations and power products" (P4, M4, M5) and "Polynomials and reduced fractions" (Ring, Field);
  - `InputFormEvaluation`, and `SymbolicTermFunctions2` in `symterm.spad` (the bridge).

## 3. Part 1: the presentation axioms as a rewriting system

This is the plan of the first version, unchanged in substance. It applies to `GeneralSymbolicExpression(R, A)` with $`A \subseteq \{\text{identities}, \text{annihilation}, \text{involutions}, \text{numerals}\}`$, with or without `associativity`.

### 3.1 Syntax

Done in `lean/FricasSymbolic/Term.lean`:

```lean
inductive Term where
  | num : ℚ → Term          -- numerals: constants of Frac(R), here R = ℤ
  | var : String → Term
  | add : Term → Term → Term
  | sub : Term → Term → Term
  | neg : Term → Term
  | mul : Term → Term → Term
  | div : Term → Term → Term
  | pow : Term → ℤ → Term   -- integer exponents only, as the rules use
```

`size` and `mu` ($`\lvert t\rvert`$ and $`\mu(t)`$ of §4.1.1) are defined there. Named functions and rational exponents are left out: no rule of $`A_P`$ or Assoc looks inside them.

A Lean `num q` with `q < 0` stands for the FriCAS form `(- n)` of a negative numeral (decision 0010). The theorems are about terms, not about their `InputForm` encoding.

### 3.2 Semantics: partial, as in the spec

Mathlib's division is total ($`x/0 = 0`$), but `Expression` raises an error, and condition (S) is stated for partial evaluation. So (done in `Eval.lean`):

```lean
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
def eval (ρ : String → K) : Term → Option K
-- div: none if the denominator evaluates to 0
-- pow with a negative exponent: none if the base is 0; 0 ^ 0 = 1 (as in FriCAS)
```

The hypotheses are what FriCAS provides for `Expression R` (§8, decision 4). `Expression R` is itself such a `K`, with each variable sent to itself, so the theorems for all such `K` and $`\rho`$ include the statement about `Expression R`.

Soundness is *refinement*: if the left side is defined, the right side is defined with the same value. The right side may be defined where the left side is not; for example, Ann turns $`0 \cdot (1/0)`$ into $`0`$.

### 3.3 The normaliser

Done in `Normalize.lean`. A structure of flags `Ax := {id ann inv num assoc an : Bool}` stands for $`A`$. The flag `an` (default `true`) exists only for L7, which needs a normaliser without (AN). Smart constructors `sAdd A a b`, `sSub`, `sNeg`, `sMul`, `sDiv`, `sPow` follow the Spad clauses in the same order, and `nf` builds bottom-up, as the domain does:

```lean
def nf (A : Ax) : Term → Term
  | .add a b => sAdd A (nf A a) (nf A b)
  | …
```

`sAdd` and `sMul` recurse under Assoc: `sAdd x (add y₁ y₂) = sAdd (sAdd x y₁) y₂`. The outer call's second argument is the result of no recursive call, so `termination_by (y.size, x.size)` (lexicographic) covers (A). Write the (AN) clause as `sAdd x₁ (.num (n + m))`. That is what the Spad clause `first kids x + (second kids x + y)` computes, because Num fires first on two numerals.

Points where the Lean functions cannot copy the Spad code literally:

- **Error checks.** Each Spad constructor first computes `value x ∘ value y` in `Expression R`, which raises an error on a zero denominator. The Lean constructors are total and skip this check. The theorems therefore cover more terms than the domain can build (for example $`0 \cdot (1/0)`$), which makes L5 stronger.
- **Undefined folds.** Num must not fold $`n/0`$ or $`0^{e}`$ with $`e<0`$. Mathlib's `ℚ` gives `1/0 = 0`, but FriCAS raises an error; leave those nodes unfolded.
- **Numeral tests.** Since decision 0010, `numeral?` recognises a leaf by the form of a numeral, and `lit?(x, n)` compares its value with $`n`$. In Lean both are `.num q`.

**Differential test** (`CrossCheck.lean`, `lean/crosscheck/crosscheck.spad`). Lean and a Spad package generate the same pseudo-random terms from the same linear congruential generator, normalise them, and return a checksum of the printed forms. Denominators and bases of negative powers are drawn from terms with nonzero values, so FriCAS raises no division error. On 2026-11-26 the checksums agreed for 13 axiom sets × 400 terms of depth 4 (seed 20261126) and 6 sets × 300 terms of depth 6 (seed 7): the sets with Num at commit `2e4c87d` (run `20261126-184801-crosscheck-fricas`), the others and the depth-6 runs at `1e4744b`, after the fix to the Spad helper described below (the Lean code is the same at both commits). The sets were every single group, $`\emptyset`$ (which shows that the two generators agree), and the combinations Id+Num, Id+Ann+Inv, $`A_P`$, $`A_P`$+Assoc, Num+Assoc, Id+Assoc and Ann+Num+Assoc. Further runs: `20261126-184901-crosscheck-fricas-2`, `…-184750-crosscheck-lean` and `…-184902-crosscheck-lean-2`. (An earlier mismatch came from Lisp's pretty-printer, which breaks long forms across lines; the Spad side now joins them.)

### 3.4 Theorems

| No. | Statement | Spec |
|---|---|---|
| L1 | Each smart constructor refines evaluation: `eval ρ (.add a b) = some v → eval ρ (sAdd A a b) = some v`, and likewise | (S), Lemma 1 |
| L2 | `eval ρ t = some v → eval ρ (nf A t) = some v` | (Val), Prop. 2 |
| L3 | `nf` is total: it terminates, by structural recursion plus the measure for Assoc | (T) |
| L4 | With `Step A` the root rules closed under contexts and `IsNF A t` meaning "no `Step` from `t`": `IsNF A (nf A t)` | |
| L5 | `Step A s t → nf A s = nf A t`, hence `EqvGen (Step A) s t → nf A s = nf A t` | (CR), Theorem 3 |
| L6 | `IsNF A t → nf A t = t`, hence `nf A (nf A t) = nf A t` | idempotence |
| L7 | Regression: without (AN), L5 fails; the witness is the step `x + (1+2) → (x+1)+2` (by (A)), whose two sides get `x+3` and `(x+1)+2` | §4.1.1 |
| L8 | `Relation.ReflTransGen (Step A) t (nf A t)`: the normaliser only takes steps of the axioms | |
| L9 | `Step A` is well founded (its converse is `WellFounded`), by the measure $`(\lvert t\rvert, \mu(t))`$ | (T), §4.1.1 |
| L10 | With Id as before decision 0012 (without $`-0\to 0`$) and without Num, `0 - 0` steps to the distinct normal forms `0` (by $`x-0\to x`$) and `-0` (by $`0-x\to -x`$), so $`=_A`$ does not determine `nf` | Theorem 3, decision 0012 |

**L10 is a counterexample to spec Theorem 3** as stated ("$`A_P`$ and every union of its groups is … confluent"). The proof joins the overlap $`0-0`$ through Num ($`-0 \to 0`$), which a union without Num does not have. FriCAS agrees: in `GeneralSymbolicExpression(Integer, [identities])`, `0 - 0` has form `0` and `-0` has form `(- 0)`, with or without Ann and Inv (run `20261126-184235-id-zero-minus-zero`). The other root overlaps of $`A_P`$ do not need Num. **Resolved by decision 0012 (Bill, 2026-11-26, option (a)):** Id contains $`-0\to 0`$. In Lean, `Root` gains `id_neg_zero` and `sNeg` the matching clause. A flag `Ax.negzero` (always `true` in the package, like `an`) lets L10 state the old rule set, so L10 is now a regression test like L7. L5 is proved under the hypotheses `A.id → A.num ∨ A.negzero` and `A.an`. Both hold for every `A` the package offers (`eqA_iff_nf_eq'`), and L10 and L7 show that neither can be dropped.

L4, L5 and L8 together give the Church–Rosser property: if $`s =_A t`$ then $`s \to^* \mathrm{nf}(s) = \mathrm{nf}(t) \;{}^*\!\!\leftarrow t`$, with $`\mathrm{nf}(s)`$ a normal form. So $`\mathrm{nf}`$ chooses exactly one normal form per $`=_A`$ class. Without L8, nothing ties $`\mathrm{nf}(t)`$ to $`t`$: L2 relates their values, not their classes. Termination of the rewriting relation is L9; L3 only says that one strategy, bottom-up, ends. This route avoids formalising Newman's lemma and critical pairs in general.

**`Step` must come from the spec, not from the code.** Define the root rules from the axiom lists of spec §4.1 and §4.1.1, each with its side conditions, and not by unfolding the smart constructors. Otherwise L5 is true by construction and proves nothing about the code. In particular, (AN) is $`(x\circ n)\circ m \to x \circ k`$ with $`k`$ the folded numeral. Num on $`n/m`$ and on $`n^{e}`$ with $`e<0`$ has the side condition that the numeral denominator or base is not $`0`$.

State every theorem for all `A : Ax`, or at least for the combinations the package offers: subsets of {Id, Ann, Inv, Num}, with and without Assoc.

### 3.5 Recorded results

Commit `3f47236` on `claude/lean-part1`, Lean 4.36.0 and Mathlib v4.36.0, 2026-11-26. `lean_build` status `ok` (log `20261126-185346-build-fricas-symbolic`). `#print axioms` of every theorem below lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261126-185354-axioms-part1`, file `lean/Axioms.lean`). No CI builds Lean (§8).

| No. | Lean | What it says |
|---|---|---|
| L1 | `sAdd_refines`, `sSub_refines`, `sNeg_refines`, `sMul_refines`, `sDiv_refines`, `sPow_refines` | for every `A`, every field `K` of characteristic 0 and every assignment ρ: if the node as written has value $`v`$, the node the constructor builds has value $`v`$ |
| L2 | `nf_refines` | the same for `nf`, by induction on the term: (Val) |
| L3 | the definitions of `sAdd`, `sMul` and `nf` | Lean accepts them only with a termination proof: `termination_by (y.size, x.size)` for `sAdd` and `sMul`, structural recursion for `nf` |
| L7 | `L7_without_AN`, `L7_with_AN` | with (AN) switched off, the (A) step `x+(1+2) → (x+1)+2` joins terms whose normal forms are `x+3` and `(x+1)+2`; with (AN) both are `x+3` |
| L10 | `L10_id_without_num`, `L10_not_confluent`, `L10_with_negzero` | for `A = {Id}` without $`-0\to 0`$: `0-0` steps to `0` and to `-0`, both normal forms, so some $`s =_A t`$ have $`\mathrm{nf}(s) \ne \mathrm{nf}(t)`$; with the rule (decision 0012), both normalise to `0` |

**Termination, normal forms and confluence** (`Confluence.lean`). Commit `ffee161` on `claude/lean-confluence` (after merging decision 0012), `lean_build` status `ok` (log `20261126-223605-build-fricas-symbolic`); `#print axioms` of every theorem below and above lists only `propext`, `Classical.choice` and `Quot.sound` (runs `20261126-204522-axioms-part1-confluence` and `20261126-223634-part1-0012-axioms-crosscheck`).

**Differential test after decision 0012.** At `ffee161`, with `gsexpr.spad` containing the new clause, the checksums agree for 14 axiom sets (the 13 above and Id+Inv), each at depth 4 (400 terms, seed 20261126) and depth 6 (300 terms, seed 7): 9,800 terms (runs `20261126-223637-crosscheck-fricas-0012` and `20261126-223634-part1-0012-axioms-crosscheck`). The sets with Id and without Num changed checksum from the earlier runs on both sides, as the new rule predicts.

| No. | Lean | What it says |
|---|---|---|
| L9 | `L9_terminating` | for every `A`, `Step A` is well founded: every step lowers $`(\lvert t\rvert, \mu(t))`$ lexicographically (`step_decreases`) |
| L4 | `L4_nf_isNF` | for every `A`, `nf A t` is a normal form; each smart constructor maps normal forms to normal forms |
| L6 | `L6_nf_of_isNF`, `nf_nf` | for every `A`, `nf` fixes normal forms, hence is idempotent |
| L8 | `L8_steps_to_nf` | for every `A`, $`t \to^* \mathrm{nf}(t)`$: each clause of each smart constructor is a sequence of rule applications |
| — | `sAdd_assoc`, `sMul_assoc`, `sAdd_an`, `sMul_an` | with associativity and (AN), the smart constructors for $`+`$ and $`\cdot`$ are associative on normal forms, and satisfy (AN) on them |
| L5 | `L5_step`, `L5_eqA`, `eqA_iff_nf_eq`, `eqA_iff_nf_eq'` | if Id comes with Num or with $`-0\to 0`$, and (AN) is on: $`s =_A t \iff \mathrm{nf}(s) = \mathrm{nf}(t)`$. `eqA_iff_nf_eq'` states it for every `A` the package offers, with no hypothesis |
| — | `church_rosser`, `unique_nf` | under the same hypotheses: $`s =_A t`$ implies a common reduct, and two normal forms equal under $`A`$ are the same term |

**In words.** `EqA A` is the equivalence relation generated by the rules of spec §4.1 and §4.1.1 applied anywhere in a term: the equational theory $`=_A`$ of §2.3, with Num's side conditions. `nf A` is the function that `GeneralSymbolicExpression(R, A)` computes when it builds a term bottom-up (§3.3, with the differential test). So `eqA_iff_nf_eq'` says that for every union of the groups Id, Ann, Inv, Num and Assoc, the domain's normal form decides $`=_A`$. With L9 (termination) and L1 (soundness) this is Theorem 3 as amended by decision 0012. Without the amendment, L10 shows the theorem is false for Id without Num.

**How the proof goes.** L5's root cases reduce to identities between smart constructors on normal forms (`L5_root`). All are local except associativity. `sAdd_assoc` follows the clauses of `sAdd A Y Z`, by well-founded recursion on $`(\lvert Z\rvert, \lvert Y\rvert)`$. Its two key lemmas are `sAdd_an`, which is (AN) on normal forms by induction on the left operand, and `sAdd_add_right`, which says $`W + (Z_1+Z_2) = (W+Z_1)+Z_2`$ for a normal form $`Z_1+Z_2`$. The (AN) case of the recursion is exactly the critical pair $`x+(1+2)`$ of 2026-11-26: it needs `sAdd_an`, which needs (AN). `sMul_assoc` is the same, with three more cases for annihilation and the identity.

## 4. Part 2: the term order

`SymbolicTermOrder` compares `InputForm` trees (spec §3.5): numerals by kind (exact, then float) and value, with ties by shape; symbols, strings and other atoms by their own orders; compound terms by head, arity and arguments, recursively. Model the trees as

```lean
inductive Tree where
  | int : ℤ → Tree
  | sym : String → Tree
  | str : String → Tree
  | node : Tree → List Tree → Tree     -- head and arguments
```

with numeral recognition `numeral? : Tree → Option (Bool × ℚ)` as in `numeralForm` (integers, `(/ m n)`, float literals `(float m e b)`, and their negations `(- n)`). Prove:

| No. | Statement | Spec |
|---|---|---|
| O1 | `lt` is irreflexive and transitive | Prop. 4 |
| O2 | `lt` is total on distinct trees: `s ≠ t → lt s t ∨ lt t s` | Prop. 4 |

`Tree` is a nested inductive type (a `List Tree` inside), so the recursion goes through a mutual or `List`-aware definition. Mathlib's `List.Lex` gives the argument comparison. The proof in the spec is by induction on $`\max(\lvert s\rvert, \lvert t\rvert)`$.

### 4.1 Recorded results (2026-11-26)

Branch `claude/lean-order`, commit `d31fe49`, Lean 4.36.0 and Mathlib v4.36.0. `lean_build` status `ok` (log `20261126-233138-build-fricas-symbolic`). `#print axioms` of every theorem below lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261126-233148-axioms-part2`).

**The mirror** (`Order.lean`). `Tree` models `InputForm` trees: integer atoms, float atoms, symbols, strings, other atoms, and compound forms `(head arg₁ … argₙ)`. `numeralForm`, `kind`, `lt` (`smaller?`), `structural` (`structural?`) and `ltList` (its argument loop) follow the Spad code clause by clause. Float numerals are included (Bill, 2026-11-26): a float atom by its exact value, a float literal `(float m e b)` or `(($elt DoubleFloat float) m e b)` by its tree. Checked against FriCAS, or stated as assumptions:

- `Symbol`'s `smaller?` and `String`'s `<` are the order of Lean's `String` (by character code): checked on symbols `X, a, ab, b, float, sin, x, x1, y` and strings `"", "B", "a", "ab", "b"` (runs `20261126-232443-order-probe`, `…-232458-order-probe-2`).
- Two distinct float atoms have distinct values: integral doubles convert to integer atoms, and `0.0` and `-0.0` both to the integer `0` (checked), so the gap a signed zero could open does not arise.
- Other atoms compare by `unparse`, so they are modelled by that string. This assumes `unparse` is injective on them (assumption; no such atoms occur in the package's forms).

**Differential test** (`Order.lean`, `Check`; `lean/crosscheck/ordercheck.spad`). Both sides generate the same pseudo-random trees: numerals of every form, quotients with zero denominators, float literals with bases 0–3, compound trees with numeral and compound heads. Each side compares all ordered pairs. For seeds 20261126, 7 and 42, 60 trees at depths 3 and 4, the count of `true` results and the checksum agree: 21,600 comparisons (runs `20261126-232647-ordercheck-fricas`, `…-232630-ordercheck-lean`, and `…-233122-part2-axioms-crosscheck` after the last change to `lt`).

| No. | Lean (`OrderProofs.lean`) | What it says |
|---|---|---|
| O1 | `O1_irrefl`, `O1_trans` | `lt t t = false`; `lt a b` and `lt b c` give `lt a c`, for all trees |
| O2 | `O2_total` | `a ≠ b` gives `lt a b` or `lt b a` |
| — | `isStrictTotalOrder` | Mathlib's `IsStrictTotalOrder Tree (lt · · = true)` |

**In words.** Prop. 4 holds for `SymbolicTermOrder` as written, on every tree of the model, float numerals included: the order is a strict total order. The proof (`good_depth`) is by strong induction on depth. If `lt` is a strict total order on the trees of depth $`< d`$, then the argument loop is a strict order on lists of them, total on distinct lists of the same length. `structural` is then a strict order, total unless both trees are atoms. And `lt` is a strict total order on the trees of depth $`< d+1`$, being lexicographic in kind, then value, string or nothing, then `structural`. The one place `structural` cannot separate two trees, two distinct atoms, never arises: two numeral atoms of the same kind and value are the same atom.

## 5. Part 3: the rungs are free algebras

The ladder's normalisers are not rewriting systems (decision 0008). They compute the canonical element of a free algebra directly. So the statement to prove is an isomorphism, not confluence: $`T/{=_A} \cong F_A`$ for a known free algebra $`F_A`$. (N1) and (N2) then follow.

### 5.1 Set-up

Work over an abstract type of atoms `σ` with `[DecidableEq σ] [LinearOrder σ]`. The atoms are the normal forms whose head is not an arithmetic operator (spec §3.4, "Atoms"). Terms over `σ`:

```lean
inductive ATerm (σ : Type) where
  | num : ℚ → ATerm σ
  | atom : σ → ATerm σ
  | add | sub | mul | div : ATerm σ → ATerm σ → ATerm σ
  | neg : ATerm σ → ATerm σ
  | pow : ATerm σ → ℤ → ATerm σ
```

For a rung $`A`$, define `Step A` from the axioms of spec §3.4 (as in part 1: from the spec, with side conditions), `Equiv A := EqvGen (Step A)`, an interpretation `φ_A : ATerm σ → F_A` (partial where division by zero arises), and a read-back `rb_A : F_A → ATerm σ`.

The flat version, with atoms opaque, is exact for the Ring and Field rungs. There every non-arithmetic subterm is an atom, and the atoms are compared by identity of their (already normal) forms. The rungs without distributivity, P1–P4 and M1–M5, have products of sums as atoms of $`+`$ and sums as atoms of $`\cdot`$. For them the flat version proves one operator at a time, and the nested version (§5.4) is later work.

### 5.2 Theorems

| No. | Rung | $`F_A`$ in Mathlib | Statement |
|---|---|---|---|
| R1 | P3 (AC for $`+`$) | `Multiset σ` (with `Multiset.sort` for the read-back) | `Equiv A s t ↔ φ s = φ t` for sums of atoms |
| R2 | P4 (`linear`) | `σ →₀ ℚ`, plus a constant | the same, for linear combinations; numeral coefficients fold |
| R3 | M4, M5 (`powers`, `quotients`) | `σ →₀ ℕ`, `σ →₀ ℤ` (`Multiplicative`), with a coefficient in `ℚ` | the same, for power products |
| R4 | Ring (`ring`) | `MvPolynomial σ ℚ` | `Equiv Ring s t ↔ φ s = φ t`: the free commutative $`\mathbb{Q}`$-algebra on σ |
| R5 | Field (`field`) | `FractionRing (MvPolynomial σ ℚ)` | the same where `φ` is defined (no division by the zero polynomial) |
| R6 | each | | `Equiv A t (rb (φ t))`; with R1–R5 this gives (N1) and (N2) for `N := rb ∘ φ` |

Each "↔" has an easy and a hard half:
- **"→"** says that every axiom holds in $`F_A`$; it is a short induction on `EqvGen`.
- **"←"** says that the axioms reach every equation of $`F_A`$. It follows from R6: $`s =_A \mathrm{rb}(\varphi s) = \mathrm{rb}(\varphi t) =_A t`$.

R6 is the work: it shows by induction on the term that the axioms bring every term to the read-back of its value.

R4 is the flagship and the right place to start part 3. Mathlib does most of it (`MvPolynomial.aeval`, `MvPolynomial.induction_on`), and it is the classical theorem that the free commutative $`\mathbb{Q}`$-algebra is the polynomial ring. R1–R3 are warm-ups on one operator. R5 needs care with partiality: $`x/x = 1`$ holds where $`x \ne 0`$, and $`1/(x-x)`$ is undefined.

### 5.3 Tying the theorems to the code

R1–R6 prove that the *mathematical* normaliser $`\mathrm{rb} \circ \varphi`$ is correct and canonical. The Spad normalisers compute it incrementally, node by node, and build trees in particular shapes: the constant last, the first negative term as a unary minus, numerator over denominator, integer-scaled fractions. Two ways to tie them together, to be chosen (§8):

1. **Differential testing.** Write `rb` to produce exactly the Spad trees: terms in $`\prec`$ order, with the conventions of spec §3.4, "Trees of P4, M4 and M5". Then `#eval` it on random terms and compare with `run_fricas` on the same terms (skill `lean`, "Verification across systems"). Cheap to run; needs $`\prec`$ in Lean (part 2) and care with the conventions.
2. **Mirror the code.** Define the incremental smart constructors as in part 1, and prove that they agree with $`\mathrm{rb} \circ \varphi`$. Stronger, and much more work for P4–Field.

**Decided (Bill, 2026-11-26): mirror the code (option 2).** The differential test of part 1 (§3.3) stays as a cheap check that the mirror is faithful, and extends to the rungs.

### 5.4 Later

- **Nested atoms**, for P1–P4 and M1–M5: atoms of one operator that contain the other, e.g. $`x \cdot (y+1)`$ as an atom of $`+`$ under `linear` without `ring`. The canonical forms are then nested multisets and finite supports, which Mathlib does not have as one type. With `linear` a numeral distributes over a sum, so a sum factor is determined only up to a numeral; the Spad normaliser does not fix that numeral, and (N2) fails (§5.8).
- **Operator applications** as atoms whose arguments are normal forms, e.g. $`\sin(x + x) = \sin(2x)`$ under `linear`.
- **The admissibility amendment** of decision 0009: with `ring` and `quotients` but without `field`, the incremental normaliser gives $`(y+1)^{-1}(y+1)`$ and $`1`$ for equal terms. Stating this needs the mirrored normaliser of §5.3, option 2.

### 5.5 R4 and E2: recorded results (2026-11-27)

Branch `claude/lean-ring` (on top of `claude/lean-order`), `Ring.lean`. `lean_build` status `ok` at `b9a5203` (log `20261127-140417-build-fricas-symbolic`); `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261127-140440-axioms-r4-e2`).

**Terms and axioms.** `RTerm σ` has numerals, atoms, $`+`$, $`-`$ (binary and unary), $`\cdot`$, powers with exponent in $`\mathbb{N}`$, and division by a numeral (`divn`). These are exactly the operations the Spad Ring rung reads as polynomial operations (`toF`; anything else is an atom). `Step` is the standard presentation of commutative $`\mathbb{Q}`$-algebras: associativity, commutativity and identities of $`+`$ and $`\cdot`$; $`-x + x \to 0`$; $`x - y \to x + (-y)`$; $`0\cdot x \to 0`$; distributivity; numeral folding of $`+`$ and $`\cdot`$; $`x^0 \to 1`$, $`x^{n+1} \to x^n\cdot x`$; $`x/q \to x\cdot q^{-1}`$ for a numeral $`q \ne 0`$. Each rule is a law of the groups that `ring` requires (§3.4 of the spec names them only by group, so this list is the Lean reading of "the axioms of the rung `ring`").

| No. | Lean | What it says |
|---|---|---|
| R4 | `R4_equiv_iff` | for terms without division by the numeral $`0`$ (`Defined`): $`s =_{\mathrm{Ring}} t \iff \varphi(s) = \varphi(t)`$ in `MvPolynomial σ ℚ` |
| — | `phi_equiv` | "→" alone, for all terms: every axiom holds in the polynomial ring |
| — | `psi_phi` | $`\psi(\varphi(t)) = [t]`$, where $`\psi = `$ `aeval (atom ·)` maps into the terms modulo the axioms |
| E2 | `E2_eval_eq_aeval` | for every `[CommRing D] [Algebra ℚ D]` and `f : σ → D`: evaluating a term in `D` equals `aeval f (φ t)` |
| E2 | `E2_eval_respects` | evaluation respects $`=_{\mathrm{Ring}}`$, so `eval` is well defined on the quotient |
| E2 | `E2_unique` | `aeval f` is the only $`\mathbb{Q}`$-algebra map from `MvPolynomial σ ℚ` to `D` extending `f` |

**How the proof goes.** The terms modulo the axioms form a commutative ring `Q σ`: each ring law is one axiom, or two composed. With numerals, `Q σ` is a $`\mathbb{Q}`$-algebra, since `num_add` and `num_mul` make $`q \mapsto [q]`$ a ring map. The universal property of `MvPolynomial` gives $`\psi`$, and $`\psi(\varphi(t)) = [t]`$ by induction on $`t`$. So $`\varphi(s) = \varphi(t)`$ gives $`[s] = [t]`$. No read-back is needed for R4 itself. The restriction to `Defined` terms is necessary: $`x/0`$ and $`0`$ have the same image under Mathlib's total division, but no axiom relates them.

**In words.** Two Ring terms are equal under the Ring axioms exactly when they are the same polynomial over $`\mathbb{Q}`$ in their atoms: $`\mathbb{Q}[\sigma]`$ is the free commutative $`\mathbb{Q}`$-algebra. And for any commutative ring `D` containing $`\mathbb{Q}`$, evaluation of terms is well defined modulo the axioms and is the unique algebra map extending the values of the atoms. That is decision 0011's `eval` for the rung `ring`, with exactly the categories `SymbolicTermFunctions2` checks.

**The mirror** (§5.3, option 2; `RingMirror.lean`, 2026-11-27). The Spad constructors of the rung `ring` are `fromF ∘ op ∘ toF`, and `RingMirror.lean` follows that code on the trees of part 2 (`Order.Tree`, the `InputForm` of a node). The pieces mirrored are:
- `ratoms`, `toF` (with `intExp` and `rpow`), and `fromF` for the constant denominators of this rung, which is `linOf`: `toLin`, `linBuild`, `mergeT`, and monomials from `prodBuild`, `mergeF`, `facNode` and `mulChain`;
- the clauses of `+`, `-`, `*`, `/` and `^` in front of the Ring clause: numeral folding, the identities, annihilation and involutions;
- the leaves `numNode` and `intNode`.

The polynomial arithmetic is naive (lists of terms), because `linBuild` merges equal monomials and drops zero coefficients, as in the Spad code.

**Differential test** (`RingMirror.Check`; `lean/crosscheck/ringcheck.spad`). The same pseudo-random terms are built on both sides: symbols, numerals, $`+`$, $`-`$, $`\cdot`$, division by a numeral, division by a nonzero term (an atom of the rung), and powers with exponents $`-1`$ to $`3`$ (negative exponents are atoms). For $`A_1`$ = `[commutativity, associativity, identities, numerals, linear, powers, ring]` and $`A_2 = A_1`$ + `[annihilation, involutions]`, seeds 20261126, 7 and 42, 300 terms of depth 3 and 150 of depth 4, the checksums of the printed forms agree: 2,700 terms (runs `20261127-141927-ringcheck-fricas`, `…-141928-ringmirror-crosscheck`). The spec's examples agree too: $`x(x+1)`$ gives `x+x^2`, $`(x+1)(x-1)`$ gives `x^2-1`, $`y-2x+1`$ gives `(-(2*x))+y+1` (run `…-141846-ringcheck-probe`). An earlier mismatch came from Lisp's printer, which labels a subtree that occurs twice (`#1=(/ y z)` … `#1#`); the Spad helper now prints forms itself.

**Read-back: recorded results** (`RingReadback.lean`, 2026-11-27). Merged to `main` as `6c6d70b` (PR #25, from commit `49d2efa` on `claude/lean-ring-readback`), Lean 4.36.0 and Mathlib v4.36.0. `lean_build` status `ok` at `6c6d70b` (log `20261127-151546-build-fricas-symbolic`; at `49d2efa`, log `20261127-150004-build-fricas-symbolic`); `#print axioms` of each theorem below lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261127-150021-ringreadback-axioms`).

A tree is read as a polynomial by `rd : Tree → MvPolynomial Tree ℚ`, clause by clause as `toF`, with the variable $`X_t`$ at an atom $`t`$. An *atom of the rung* (`IsAtom`) is a tree that reads back as its own variable. A polynomial `p` over the atom list `al` is *well formed* (`WF`) when the trees of `al` are atoms of the rung, its indices are in range and its exponents are positive, as `toF` produces them. A *normal form* (`NF`) is `fromP al p` for a well-formed `p`.

| Lean | What it says |
|---|---|
| `rd_fromP` | **read-back is correct**: `rd (fromP al p)` is the polynomial of `p`, the index $`i`$ read as `al[i]`; no hypotheses |
| `rd_rAdd`, `rd_rSub`, `rd_rNeg`, `rd_rMul`, `rd_rDiv`, `rd_rPow` | each constructor is the polynomial operation: `rd (rAdd x y) = rd x + rd y`, and so on (`rDiv` by a numeral, `rPow` with exponent in $`\mathbb{N}`$); no hypotheses |
| `fromP_canonical` | **read-back is canonical**: for well-formed `p` over `al` and `p'` over `al'`, the same polynomial gives the same tree |
| `NF_canonical` | two normal forms with the same `rd` are the same tree |
| `rd_nfR`, `NF_nfR` | the normaliser `nfR : RTerm String → Tree`, built from the constructors with symbols as atoms, gives a normal form whose `rd` is `rename sym (φ t)` |
| `nfR_eq_iff` | **(N1) and (N2) for the mirror**: for defined terms, `nfR A s = nfR A t` $`\iff`$ $`s =_{\mathrm{Ring}} t`$, for every choice of the optional groups `annihilation`, `involutions` |

**How the proofs go.** Correctness is bookkeeping: the merge functions keep the sum over equal keys, the sorts are permutations, and the shapes `linBuild` prints ($`-t`$, $`a + t`$, $`a - t`$, the constant last) read back to the signed sum. Canonicity has two levels. A monomial's factor list depends only on its exponent vector: `mergeF` leaves one entry per base, holding the sum of its exponents, so two monomials with the same vector give permutations of the same list, and sorting by part 2's order turns those into the same list. Over atoms of the rung, the key `mulChain 1` of a factor list reads back as the monomial $`X^n`$, so equal keys mean equal monomials. Then the entries that survive `mergeT` are exactly the pairs (factor list of $`n`$, coefficient of $`X^n`$) with nonzero coefficient, and a list sorted strictly by key is determined by its entries. The constant is the coefficient of $`X^0`$. Finally, normal forms are closed under the constructors: the atoms `ratoms` collects from a normal form are atoms of the rung, and `toF` of an operand is well formed. So `nfR` gives normal forms, and with R4 and the injectivity of `rename sym`, equal trees correspond exactly to equal polynomials and to $`=_{\mathrm{Ring}}`$.

**What it covers.** The theorems are about the Lean mirror; the mirror agrees with the Spad code on the differential test above (2,700 terms). `nfR` is the bottom-up use of the constructors on terms of the Ring fragment (symbols, numerals, $`+`$, $`-`$, $`\cdot`$, powers with exponent in $`\mathbb{N}`$, division by a numeral). Atoms other than symbols, such as $`x/y`$ or $`x^{-1}`$, enter the canonicity theorem only through `IsAtom`. Sanity check: `nfR` of $`(x+1)(x-1)`$ and of $`x^2-1`$ both print `(- (^ x 2) 1)` (run `20261127-150029-nfR-sanity`).

### 5.6 R1–R3 and R6, flat rungs: results (2026-11-28)

`Flat.lean`, merged to `main` as `7546da4` (PR #29, from commit `b612842` on `claude/lean-flat-rungs`), Lean 4.36.0 and Mathlib v4.36.0. `lean_build` status `ok` at `7546da4` (log `20261128-162229-build-fricas-symbolic`; at `b612842`, log `20261128-153730-build-fricas-symbolic`); `#print axioms` of each theorem below lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261128-153749-axioms-flat`). While STRIX was unreachable the proofs were developed with a local build in the session's workspace, with the same pins.

**Set-up.** The rules are the spec's own: part 1's `Root` and decision 0013's `Ladder`, at any position (`GStep`). The atoms are the variables. A rung's terms are a fragment of `Term`, given by where its value `φ` is defined, and `FEquiv A G D` is equality by steps of the rung's rules between terms of the fragment. For each rung the groups are the minimal admissible set (decision 0009): `annihilation` and `involutions` are not included, because `annihilation` changes the free algebra of M4 and M5 ($`0\cdot x = 0`$).

| Lean | Rung | Free algebra | What it says |
|---|---|---|---|
| `R1`, `R6_R1` | P3 (`b = true`), M3 (`b = false`) | `Multiset String` | two sums (products) of atoms are equal under `associativity` and `commutativity` exactly when they have the same multiset of atoms; every one equals the comb of its sorted atoms |
| `R2`, `R6_R2` | P4 | `ℚ × (String →₀ ℚ)` | two linear terms are equal exactly when they have the same constant and coefficients; every one equals the read-back: the atoms in order with their coefficients, then the constant |
| `R3_powers`, `R6_powers` | M4 | `ℚ × Multiplicative (String →₀ ℕ)` | two power products are equal exactly when they have the same coefficient and exponents; every one equals coefficient times the atoms in order with their powers |
| `R3_quotients`, `R6_quotients` | M5 | `ℚ × Multiplicative (String →₀ ℤ)` | the same for defined quotients, with exponents in ℤ, by steps between defined terms |
| `M5_collapse` | M5 | | must fail for steps through undefined terms: $`0 =_A 1`$ |
| `M5_zero_ne_one` | M5 | | between defined terms, $`0`$ and $`1`$ stay apart |

**How the proofs go.**
- **R1** is a direct argument on the list of atoms: associativity turns any chain into the right comb of its atoms, and a swap of neighbours (associativity, commutativity, associativity) generates every permutation.
- **R2 and R3 follow R4.** "→": the rules hold in the free algebra. For P4 this goes through the polynomial ring: the linear combinations embed there injectively. For M4 and M5 the free algebra is itself a model; for M5 the rule $`x^m x^n \to x^{m+n}`$ needs its left side defined, which is exactly where it holds. "←": the fragment modulo the rules is a $`\mathbb{Q}`$-module (P4) or a commutative monoid (M4, M5, where each atom is a unit with inverse $`a^{-1}`$), and the map from the free algebra (a linear map, a monoid hom) reads every term back to its class.
- **One step needed care.** Under P4 a product $`s\cdot t`$ is linear only while one factor is constant. Every step keeps the value, so a path from a constant $`s`$ to its numeral passes only through constants, and the context $`\cdot t`$ stays in the fragment along it (`LinEq.lift_val`).
- **R6** gives each rung's read-back, built from sorted atom lists; with the theorems, $`\mathrm{rb}\circ\varphi`$ is a correct and canonical normaliser on each fragment.

**What it covers.** These are the flat rungs: the atoms are variables, and each theorem is about one rung's own terms. A term of P4 that contains a product of two atoms, or of M4 that contains a sum, is outside the fragment; those are the nested atoms of §5.4. The rungs are also not yet tied to the Spad normalisers (the mirror of §5.3, option 2), as the Ring rung is.

**The M5 collapse.** Every rule of `quotients` is sound where its left side is defined (E1), yet with steps through undefined terms the rules prove $`0 = 1`$:

```math
1 \leftarrow 0^0 \leftarrow 0^1\cdot 0^{-1} \leftarrow 0\cdot 0^{-1} \leftarrow (0\cdot 0)\cdot 0^{-1} \leftarrow 0\cdot(0\cdot 0^{-1}) \to^* 0\cdot 1 \to 0
```

The last part uses the first inside a product. The term $`0^{-1}`$ is undefined, and the steps through it are what make the difference. So for M5, and for `field` (R5), the theorem is about steps between defined terms, as `FEquiv` takes it. This contradicted spec Lemma 1 as then stated; decision [0014](../decisions/0014-equality-on-defined-terms.md) now defines $`=_A`$ this way (§8, question 6).

### 5.7 R5, the rung `field`: results (2026-11-28)

`Field.lean`, branch `claude/lean-field-bridge`, commit `4943527`, Lean 4.36.0 and Mathlib v4.36.0. `lean_build` status `ok` (log `20261128-165013-build-fricas-symbolic`); `#print axioms` of each theorem below lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261128-165031-axioms-field-bridge`).

**Set-up.** The rung has every group: part 1's `identities`, `numerals`, `associativity`, and all of `Ladder`. The atoms are the variables. The free algebra is `FF := FractionRing (MvPolynomial String ℚ)`, the field $`\mathbb{Q}(x, y, \ldots)`$. A term is in the fragment when its value in `FF`, with each variable sent to itself, is defined (part 1's `eval`), and `FieldEq` is equality by steps of the rules between defined terms: the $`=_A`$ of spec §2.3 (decision 0014).

| Lean | What it says |
|---|---|
| `FieldEq.val` | "→": steps between defined terms keep the value; this is E1 read in `FF` |
| `psi_phiF` | the map $`\psi : \mathrm{FF} \to`$ (defined terms modulo the rules) sends the value of every defined term to its class |
| `R5` | two defined terms are equal under the rules exactly when they denote the same rational function |
| `R6_field` | every defined term equals a read-back of its value, so $`\mathrm{rb}\circ\varphi`$ is correct and canonical on defined terms |
| `R5_div_self` | example: $`x/x = 1`$ |
| `R5_undefined` | must fail: $`1/(x-x)`$ is not in the fragment |
| `R5_zero_ne_one` | must fail: $`0 \ne 1`$ between defined terms (over all terms the rules of `quotients` alone prove $`0 = 1`$, `M5_collapse`) |

**How the proof goes.** The defined terms modulo the rules form a commutative ring: each ring law is a rule, or a short chain of rules, between defined terms (for example $`-a + a \to (-1)\cdot a + a \leftarrow (-1)\cdot a + 1\cdot a \to 0\cdot a \to 0`$). The numerals make it a $`\mathbb{Q}`$-algebra, so `aeval` maps the polynomial ring into it. A nonzero polynomial maps to a unit: its class has a representative $`t`$ with nonzero value, and $`t\cdot t^{-1} \leftarrow t^1\cdot t^{-1} \to t^0 \to 1`$ by steps between defined terms. So the map extends to the fraction field (`IsLocalization.lift`), and by induction on terms it sends the value of $`t`$ to the class of $`t`$; the cases $`a/b`$ and $`a^{-k}`$ use the uniqueness of inverses. Equal values then give equal classes.

**What it covers.** The atoms are variables, as for the flat rungs; for the rung `field` this is no restriction on the arithmetic, since every arithmetic operation is read into `FF`. The read-back is chosen (numerator over denominator), not computed: the Spad normaliser's own read-back for this rung, and its agreement with FriCAS, are the mirror of §5.3, still to do.

### 5.8 Nested atoms: (N2) fails in the Spad normaliser (2026-11-28)

`Nested.lean`, same commit and records as §5.7. With `linear`, a numeral distributes over a sum, $`n\cdot(x+y) \to n\cdot x+n\cdot y`$, so a sum that is a factor of a product is determined only up to a numeral. The Spad normaliser keeps the numeral inside the sum factor, so terms equal under the rules get different normal forms (run `20261128-164853-nested-atoms-n2`, `main` at `80ae3e0`; `(s = t)@Boolean` is `false` in each row):

| Groups | $`s`$ | normal form | $`t`$ | normal form |
|---|---|---|---|---|
| P4 + M4 | `(2*x+2*y)*z` | `z*(2*x+2*y)` | `2*((x+y)*z)` | `2*z*(x+y)` |
| P4 + M4 | `(-x-y)*z` | `z*(-x-y)` | `-((x+y)*z)` | `-z*(x+y)` |
| P4 + M4 | `(2*x+2*y)^2` | `(2*x+2*y)^2` | `4*(x+y)^2` | `4*(x+y)^2` |
| P4 | `(2*x+2*y)*z` | `z*(2*x+2*y)` | `2*((x+y)*z)` | `2*z*(x+y)` |
| P4 + M5 | `(2*x+2*y)^(-1)` | `1/(2*x+2*y)` | `(1/2)*(x+y)^(-1)` | `1/2/(x+y)` |

Here P4 + M4 is `[identities, numerals, associativity, commutativity, linear, powers]`, P4 drops `powers`, and P4 + M5 adds `quotients`; all three are admissible. `N2_counterexample` proves the two normal forms of the first row equal under the rules, by steps between defined terms: $`(2\cdot z)\cdot(x+y) \leftarrow 2\cdot(z\cdot(x+y)) \to 2\cdot((x+y)\cdot z) \to (2\cdot(x+y))\cdot z \to (2x+2y)\cdot z \to z\cdot(2x+2y)`$. So (N2) fails for these sets, and the nested version of R2 and R3 cannot be proved for the current code. A canonical form has to fix the numeral of each sum factor, for example by moving the content of the sum, with the sign of its first term, into the product's coefficient: $`z\cdot(2x+2y) \mapsto 2\cdot z\cdot(x+y)`$. That changes what the constructors display (G1), so it is a design decision (§8, question 7).

**Second failure, found when reproducing the first (2026-11-29).** A product with a negative numeral coefficient has two trees: `(-1)*x` is stored with a leading negative numeral and `-x` as a unary minus, and they are equal under `linear`. It has no sum factor, so it is not covered by the rule above. **Decision [0015](../decisions/0015-primitive-sum-atoms.md) (accepted and implemented, 2026-11-29):** the sum factor is primitive (positive content, first term positive), and a product with a negative coefficient $`c`$ is the negation of the product with $`\lvert c\rvert`$. The implementation passes the five rows above, the two extra cases `(-1)*x = -x` and `(2*x+2*y)^2 = 4*(x+y)^2`, a property test of 24 axiom-instance identities (400 random trials each) in P4 + M4 and P4 + M5, and the existing suites. The Lean nested normal form should mirror the sign rule as well as the content.

**Lean, P4 + M4 (2026-11-29).** `Nested.lean`, branch `claude/lean-nested-p4m4`, commit `7dcd2b6`, Lean 4.36.0 and Mathlib v4.36.0. `lean_build` status `ok` (log `20261129-141157-build-fricas-symbolic`); `#print axioms` of each theorem below lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261129-141210-axioms-nested-p4m4`). FriCAS on `main` at `a34d40d` gives each of the five pairs above, and `(-1)*x` against `-x`, the same normal form (run `20261129-135759-nested-atoms-n2-after-0015`).

The structure of decision 0015 is `V := Multiset Atom →₀ ℚ`: linear combinations of monomials, a monomial a multiset of atoms, an atom a variable or a term standing for a primitive sum, a division or a negative power (`Atom := String ⊕ Term`). `Nv : Term → V` computes it: a numeral scales; otherwise each factor contributes its monomial, `mono v`, which is `v` itself if `v` has one monomial, and otherwise the content of `v` times the atom of its primitive part. The only choice is `prim v`, one representative of each class $`\{c\,v : c \ne 0\}`$; the Spad code's (integer coefficients with no common factor, first term positive) is one such choice.

| Lean | What it says |
|---|---|
| `mono_smul` | scaling commutes with taking the monomial of a factor: `mono (c • v) = (c·k, m)` where `mono v = (k, m)`; for a primitive sum this is `prim (c • v) = prim v` |
| `mulV_assoc`, `mulV_comm`, `powV_add`, `powV_pow`, `powV_mul` | the product and powers on `V` satisfy the rules of `commutativity`, `associativity` and `powers` |
| `Nv_step` | "→": every rule of P4 + M4 keeps `Nv` |
| `psi_Nv` | "←": the defined terms modulo the rules form a $`\mathbb{Q}`$-vector space with a commutative monoid multiplication (no distributivity); the map $`\psi`$ from `V`, sending a monomial to the product of its atoms' classes, sends `Nv t` to the class of `t` |
| `R_P4M4` | **R2 and R3 for P4 + M4 with nested atoms**: two defined terms are equal under the rules, by steps between defined terms, exactly when `Nv` gives them the same value |
| `R6_P4M4` | every defined term equals the read-back of its normal form: (N1) and (N2) for $`\mathrm{rb}\circ\mathrm{Nv}`$ |
| `Nv_0015` | example: `z·(2x+2y)` and `2·z·(x+y)` have the same normal form |

**Lean, P4 + M5 (2026-11-29).** `NestedQuo.lean`, branch `claude/lean-nested-p4m5`, commit `c789e28`. `lean_build` status `ok` (log `20261129-153540-build-fricas-symbolic`); `#print axioms` of each theorem below lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261129-153554-axioms-nested-p4m5`).

With `quotients` a monomial has integer exponents, `Atom →₀ ℤ`, and a division is a product with a power $`-1`$. One thing is new: an exponent can come back to $`1`$, so a sum atom alone, $`P^1`$, must be stored as the sum it stands for. FriCAS does this: `(x+y)^2*(x+y)^(-1)` and `((x+y)^(-1))^(-1)` give `x+y` (run `20261129-152020-p4m5-cancellation-probe`). In Lean, `toValue c m` builds the value of $`c\cdot m`$ and unwraps $`P^1`$, reading the sum back from the atom's term with a parser `U`, a left inverse of the read-back (`U_rb`). The invariant `Inv` says every sum atom stands for a primitive sum of at least two monomials, and no monomial is $`P^1`$.

Definedness enters the proof as well as the statement: over all terms the rules prove $`0 = 1`$ (`M5_collapse`), so `Nv` keeps only steps between defined terms. The order of the proof is therefore reversed. "←" comes first (`psi_Nv`): the defined terms modulo the rules form a $`\mathbb{Q}`$-vector space with a commutative monoid multiplication; $`\psi`$ sends a monomial to the product of the classes of $`x^e`$ over its atoms, and the class of $`t^{-1}`$ is the inverse of the class of $`t`$ where the value of $`t`$ is not zero. It gives `Nv_ne_zero`: a defined term with a nonzero value has a nonzero normal form. That is what "→" (`Nv_step`) needs for $`x^m x^n \to x^{m+n}`$ with a negative exponent.

| Lean | What it says |
|---|---|
| `U_rb` | the parser reads every value back from its read-back |
| `toValue_mono`, `mono_toValue` | a nonzero value is the value of its monomial, and the monomial of $`c\cdot m`$ is $`(c, m)`$ |
| `mulV_assoc`, `powV_add`, `powV_pow`, `powV_mul` | the product and integer powers on values satisfy the rules; `powV_add` needs a nonzero base or nonnegative exponents |
| `psi_Nv` | "←": $`\psi`$ sends `Nv t` to the class of every defined term `t` |
| `Nv_ne_zero` | a defined term with a nonzero value has a nonzero normal form |
| `Nv_step` | "→": every rule whose left side is defined keeps `Nv` |
| `R_P4M5` | **R2 and R3 for P4 + M5 with nested atoms**: two defined terms are equal under the rules, by steps between defined terms, exactly when `Nv` gives them the same value |
| `R6_P4M5` | every defined term equals the read-back of its normal form |
| `unwrap_example` | $`(x+y)^2\cdot(x+y)^{-1} = x+y`$, the reason for unwrapping |
| `zero_ne_one_P4M5` | must fail: $`0 \ne 1`$ between defined terms |

**Lean, P4 (2026-12-01).** `NestedLin.lean`, branch `claude/lean-nested-p4`, commit `33c1aa1`. `lean_build` status `ok` (log `20261201-111459-build-fricas-symbolic`); `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261201-111512-axioms-nested-p4`). Without `powers`, the values and the product are those of P4 + M4 (`Nested.mulV`), and a power is an atom, except $`x^0 \to 1`$, $`x^1 \to x`$ and a numeral to a power. `R_P4`: two defined terms are equal under the rules of `[identities, numerals, associativity, commutativity, linear]`, by steps between defined terms, exactly when `Nv` gives them the same value; `R6_P4` for the read-back; `P4_mul_self_ne_sq` (must fail): $`x\cdot x \ne x^2`$. FriCAS agrees: `x*x` and `x^2` differ, `(x+x)^2` and `(2*x)^2` agree, `(x^2)^3` and `x^6` differ (run `20261201-111437-p4-powers-atoms-probe`, `main` at `6466ecb`).

What is left of nested atoms: the rungs without `linear` (P1–P3 with M1–M5), operator applications as atoms, and the mirror of the Spad trees, which would show that the Spad normaliser computes `Nv` (its sign rule, `-(z*(x+y))`, is the tree for the coefficient $`-1`$).

### 5.9 The mirror of the nested rungs (2026-12-01)

**The mirror** (`NestedMirror.lean`, branch `claude/lean-nested-mirror`, commit `9c7b3e4`; made total in `c05c12b`). The constructors `+`, `-`, `*`, `/`, `^` of `GeneralSymbolicExpression(Integer, A)` for `A` within `identities`, `numerals`, `associativity`, `commutativity`, `linear`, `powers`, `quotients`, followed clause by clause on the trees of part 2, with the helpers they call: `lfac`, `linBuild`, `mergeT`, `pfac`, `prodBuild`, `mergeF`, `mulNormal`, `scaled`, `primSum`, `snorm`, `coefMono`, `acNormal`, `chain`. A node's head is read off its form (a numeral is a leaf); the `value` field is not mirrored. The Spad code is mutually recursive (`linBuild` calls `*` without `powers`) and has no evident termination measure, so the functions return `Option Tree` and are defined with `partial_fixpoint`: `none` would mean the Spad code does not terminate, which the differential test never meets. Lean then gives each function its equation and a partial-correctness principle (`pfac.partial_correctness`): a property holds of every result that is `some`. Loops that recurse become helpers (`pfacChain`, `termTrees`, `mulOps`), and the pure parts of `linBuild` and `primSum` are `sumOf` and `contentOf`. Total versions on the generated terms, with the same checksums: `lean_build` log `20261201-121233-build-fricas-symbolic`, run `20261201-121238-nestedmirror-pf-crosscheck`.

**Differential test.** `NestedMirror.Check` runs the generator of `lean/crosscheck/ringcheck.spad` (which works for any `A`). For P4, P4 + M4 and P4 + M5, seeds 20261126, 7 and 42, 300 terms of depth 3 and 150 of depth 4, all 18 checksums of the printed forms agree: 4,050 terms (FriCAS run `20261201-114347-nestedcheck-fricas` at `main` `67cce9c`; Lean run `20261201-114527-nestedmirror-crosscheck`, `lean_build` log `20261201-114517-build-fricas-symbolic`). The decision-0015 examples give `(* (* 2 z) (+ x y))` for both `(2x+2y)·z` and `2·((x+y)·z)`, and `(- (* z (+ x y)))` for `(-x-y)·z`.

**What it covers.** The mirror agrees with the Spad code on these terms; it is not yet proved to compute the normal forms `Nv` of §5.8. Tying the two together is the remaining work, in four steps:

1. A total mirror, so that the functions can be reasoned about. Done: `partial_fixpoint`, above. The theorems of steps 3 and 4 are then partial correctness: *if* the code returns, its result is right.
2. The normal-form trees, `NFtree`, and their reading as values, $`\alpha`$: sorted, merged, sum factors primitive with the sign of the first term positive (decision 0015). The theorems of §5.8 use an arbitrary representative `prim` of each class of nonzero multiples; they need to be stated for any such choice, so that the Spad choice (integer coefficients with no common factor, first term positive) can be plugged in.
3. Each constructor computes the operation on values: $`\alpha(x \oplus y) = \alpha(x) \oplus \alpha(y)`$ for normal-form trees, so $`\alpha(\mathrm{nf}\,t) = \mathrm{Nv}\,t`$. This is where the list algorithms (`mergeT`, `mergeF`, sorting by the term order of part 2) are shown to implement finitely supported functions, and `primSum` the content of decision 0015.
4. Canonicity: $`\alpha`$ is injective on normal-form trees. With R2/R3 of §5.8 this gives (N1) and (N2) for the code: $`\mathrm{nf}\,s = \mathrm{nf}\,t \iff s =_A t`$.

Steps 3 and 4 are the bulk; they are the nested analogue of the Ring rung's read-back theorems (§5.5), with recursion through sum atoms.

**Steps 2 and 3 for P4 + M4: recorded results (2026-12-01).** `NestedSound.lean`, commit `14b1643` on `claude/lean-nested-mirror`, Lean 4.36.0 and Mathlib v4.36.0; `lean_build` status `ok` (log `20261201-123052-build-fricas-symbolic`); `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261201-123109-axioms-nested-sound`).

The reading of a tree is taken in the classes $`Q`$ of §5.8 rather than in $`V`$: `rdQ : Tree → Q` reads a numeral as its value, `+`, `-`, `*` and a power with an integer exponent $`k \ge 1`$ as the operations of $`Q`$, and an atom (a symbol, a quotient, a power with $`k < 1`$) as the class of the term it stands for. Division and these powers are well defined on classes because the rules keep values (`NEq.lift_val`). The reading follows the code: a node is taken apart exactly where `lfac` and `pfac` take it apart. With it, step 3 needs no invariant on the trees: each list algorithm keeps the sum or product (`mergeT`, `mergeF` and sorting through the generic lemmas of §5.5), and a content $`0`$ comes only from a sum whose coefficients are all $`0`$.

| Lean | What it says |
|---|---|
| `sound4` | for each of the 14 functions of the mirror's mutual block, whenever it returns, its result has the right class: `pfac t` is a numeral times factors with natural exponents whose product is `rdQ t`; `lfac t` a constant plus terms summing to `rdQ t`; `linBuild c0 ts` reads as $`c_0 + \sum c\,m`$; `primSum t` is content times a tree whose product is `rdQ t`; `nMul x y` reads as `rdQ x * rdQ y`; and so on. Proved with `pfac.mutual_partial_correctness` |
| `nf_sound` | `nf`, the constructors applied bottom-up (now in `NestedMirror`), is sound: for a defined term $`t`$, if `nf t` returns a tree, the tree reads as the class of $`t`$ |
| `nf_eq_imp` | two defined terms with the same normal form are equal under the rules: the "→" half of $`\mathrm{nf}\,s = \mathrm{nf}\,t \iff s =_A t`$ |

**Step 4 for P4 + M4: recorded results (2026-12-01).** `NestedCanon.lean` and `NestedClosure.lean`, commit `8315e8a` on `claude/lean-nested-canon`, Lean 4.36.0 and Mathlib v4.36.0; `lean_build` status `ok` (log `20261201-164347-build-fricas-symbolic`); `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261201-164420-axioms-nested-canon`).

The soundness of step 3 is now proved for any reading of trees in a commutative monoid that is a $`\mathbb{Q}`$-vector space with $`(c\,x)\,y = c\,(x\,y)`$, given values for the atoms. Two readings are used: the classes $`Q`$ (step 3) and the values $`V`$ of §5.8, with `mulV`, `powV`, and the atoms valued as `Nv` values them. In $`V`$, `nf t` reads as $`\mathrm{Nv}(t)`$, so the proof of step 4 splits in two:

1. **Normal forms are told apart by their values.** `NF n k t` describes the trees the mirror produces: a numeral, or a sum `sumT c0 L` of a constant and terms $`c\,m`$. Each monomial $`m`$ is a product of bases with positive exponents, and $`L`$ is strictly sorted by the order of §5.4 on monomials. A base is an atom or a primitive sum; $`n`$ bounds how deeply bases nest. By induction on $`n`$ (`canon_level`): a base contributes a single atom to $`V`$, and two normal forms (bases) with the same value (atom) are the same tree. The atoms of quotients and powers are told apart because `rb` is injective (`rb_inj`). Two primitive sums with the same primitive part are proportional. Their contents are both $`1`$, and the content is homogeneous (`contentOf_smul`, through the rational gcd `rg`), so the factor is $`1`$.
2. **The mirror produces normal forms.** On normal forms the functions return what one expects: `lfac` gives the terms of a sum (`lfac_sumT`), `pfac` gives the factors of a product (`pfac_prodBuild`), `primSum` gives the content and the primitive part (`primSum_sumT`), and `linBuild` gives a sum in normal form (`linBuild_nf`). Hence each constructor maps normal forms to normal forms, and so does `nf` (`nf_ok`). These are evaluations of the `partial_fixpoint` equations on known trees, not the mutual induction principle.

| Lean | What it says |
|---|---|
| `nf_soundV` | for a defined term $`t`$, if `nf t` returns a tree, the tree reads as $`\mathrm{Nv}(t)`$ in $`V`$ |
| `NF_inj` | two normal forms with the same value in $`V`$ are the same tree |
| `nf_ok` | `nf` returns normal forms |
| `nf_eq_iff` | for defined $`s, t`$ whose normal forms the mirror returns: the normal forms are equal exactly when $`s =_A t`$ |

So the Spad normaliser of P4 + M4, as mirrored, decides $`=_A`$ on defined terms: partial correctness, since `partial_fixpoint` cannot show that it returns; the differential test shows that it does on the generated terms.

Still to do: steps 2–4 for P4 and P4 + M5. P4 reads powers as atoms and builds products with `mulOps` and `acNormal`; P4 + M5 needs inverses and tracks whether factors with negative exponents are defined.

## 6. Part 4: soundness and the bridge

These theorems are short once the definitions of parts 1 and 3 exist, and they carry the most weight for users.

| No. | Statement | Spec |
|---|---|---|
| E1 | For every group of decision 0009, each axiom instance refines partial evaluation in any field $`K`$ of characteristic 0 | (S), Lemma 1: every group is sound for `Expression` |
| E2 | For `D` with `[CommRing D] [Algebra ℚ D]` and `φ : σ → D`, evaluation of terms in `D` respects `Equiv Ring`, and equals `MvPolynomial.aeval φ ∘ φ_Ring` | decision 0011: `eval` is well defined, and is the unique homomorphism |
| E3 | The same for every admissible $`A`$, given what `SymbolicTermFunctions2` checks: a commutative ring for `commutativity`, `linear`, `powers` and `ring`; a field for `quotients` and `field` (with partial evaluation); `Algebra ℚ D` for `numerals` | decision 0011: the category checks are sufficient. Weaker structures would do for some groups, e.g. a $`\mathbb{Q}`$-module for `linear` alone; the checks could then be relaxed |
| E4 | Without commutativity, evaluation into any ring (with `Algebra ℚ D` if numerals occur) respects the theory of `[associativity, identities]`; matrices are an instance | the matrix example of the tests |

E1 is part 1's L1 extended to the ladder's groups. E2 is the universal property of `MvPolynomial`. It is the precise form of decision 0011's statement that `SymbolicTerm(R, A)` is free in the variety of $`A`$.

### 6.1 E1: recorded results (2026-11-27)

Branch `claude/lean-e1`, `Groups.lean`, commit `32e28aa`, Lean 4.36.0 and Mathlib v4.36.0. `lean_build` status `ok` (log `20261127-152212-build-fricas-symbolic`); `#print axioms` of each theorem below lists only `propext`, `Classical.choice` and `Quot.sound` (run `20261127-152218-axioms-e1`).

**The axioms of the groups.** Part 1's `Root` lists the rules of `identities`, `annihilation`, `involutions`, `numerals` and `associativity` (with (AN)). Spec §3.4 names the axioms of the other groups without listing them, so `Ladder` gives the Lean reading, from the spec's tables and checked against the clauses of `gsexpr.spad` that each group enables ($`n, m`$ numerals):

| Group | Rules (oriented as the normaliser applies them) |
|---|---|
| `commutativity` | $`x+y \to y+x`$, $`x\cdot y \to y\cdot x`$ |
| `linear` | $`x-y \to x+(-1)\cdot y`$, $`-x \to (-1)\cdot x`$, $`n\cdot x+m\cdot x \to (n+m)\cdot x`$, $`n\cdot(m\cdot x) \to (nm)\cdot x`$, $`n\cdot(x+y) \to n\cdot x+n\cdot y`$, $`0\cdot x \to 0`$. Division is not linear: $`x/2`$ is an atom |
| `powers` | $`x^m x^n \to x^{m+n}`$, $`(x^m)^n \to x^{mn}`$, $`(xy)^n \to x^n y^n`$, for $`m, n \ge 0`$ |
| `quotients` | $`x/y \to x\cdot y^{-1}`$, and the three power rules for all $`m, n \in \mathbb{Z}`$; Divides follows: $`x\cdot x^{-1} = x^1 x^{-1} \to x^0 \to 1`$ |
| `ring` | $`x\cdot(y+z) \to x\cdot y+x\cdot z`$; $`x/q \to q^{-1}\cdot x`$ for a numeral $`q \ne 0`$ |
| `field` | no rule of its own: with `ring` and `quotients` it is the theory of reduced fractions, and it lets those two groups be used together (decision 0009, amended) |

| Lean | What it says |
|---|---|
| `E1_root` | every instance of every rule of part 1's groups refines evaluation: where the left side has a value in a field of characteristic 0, the right side has the same value |
| `E1_ladder` | the same for every rule of `Ladder` |
| `E1_step`, `E1_steps` | the same for one step, and for any number of steps, of any union of the groups, at any position (`GStep`): Lemma 1 in its oriented form, and (N3) for any normaliser whose result is reached by such steps |
| `quo_add_reversed_unsound` | must fail: read right to left, `quo_add` turns the defined $`0^0`$ into the undefined $`0^1\cdot 0^{-1}`$, so the orientation matters |
| `anticommutative_unsound` | must fail: the 2017 AntiCommutative axiom $`x\cdot y \to -(y\cdot x)`$ is unsound, which is why it has no group |

**Side conditions.** Only rules that divide or take a negative power need care, and there "the left side is defined" is exactly the condition needed. For example, $`x^m x^n \to x^{m+n}`$ with $`x = 0`$ is defined only for $`m, n \ge 0`$, where $`0^{m+n} = 0^m 0^n`$ ($`0^0 = 1`$, as in FriCAS). $`(x^m)^n \to x^{mn}`$ with $`x = 0`$ and $`m > 0`$ needs $`n \ge 0`$ on the left, since $`0^m = 0`$. No rule needs $`x \ne 0`$ as an extra hypothesis.

**In the spec.** Decision [0013](../decisions/0013-group-rules.md) (Bill, 2026-11-27) put this table into spec §3.4, so the spec, the Spad code and `Ladder` list the same rules. FriCAS agrees with each reading (run `20261127-153137-group-rules-probe`).

### 6.2 E3 and E4: recorded results (2026-11-28)

`Bridge.lean`, same commit and records as §5.7.

**Evaluation as FriCAS does it.** `InputFormEvaluation(D)` evaluates a term in any `D : Ring`. An integer numeral always has a value; a fractional numeral needs `D has Algebra(Fraction Integer)`. Division and negative powers need `D has Field` and fail on $`0`$. Any other case stops with an error. `Interp D` records the two choices as partial maps (numerals, inverses), and `evalG` is the evaluation, with `none` where FriCAS stops. The four combinations are `Interp.ofRing`, `ofAlgebra`, `ofField` and `ofFieldAlgebra`.

| Lean | What it says |
|---|---|
| `root_refines` | every rule of part 1's groups (`identities`, `annihilation`, `involutions`, `numerals`, `associativity` with (AN)) refines evaluation in any ring, for any of the four interpretations, given fractional numerals when `numerals` is used |
| `ladder_refines` | every rule of the ladder refines evaluation in a ring without inverses; `x·y → y·x` and $`(xy)^n \to x^n y^n`$ need commutativity, the rules of `linear` and `ring` do not |
| `E3_commRing` | **E3** for a commutative ring that is not a field: every step of any groups refines evaluation |
| `E3_field` | **E3** for a field: every step refines evaluation, for every admissible set (every ladder group but `commutativity` requires `numerals`); with numerals the field has characteristic 0 and this is E1 read in $`D`$ (`evalG_eq_eval`) |
| `respects` | if every step refines evaluation, terms equal by steps between terms with values in $`D`$ have the same value: `eval` is well defined on the classes |
| `E4` | **E4**: without commutativity, evaluation into any ring respects the rules of part 1's groups |
| `E4_linear_ring` | the rules of `linear` and `ring` hold in any ring too |
| `E4_matrices` | must fail: $`x\cdot y \to y\cdot x`$ does not hold for $`2\times 2`$ matrices over $`\mathbb{Q}`$ |

**In words.** Given the categories `SymbolicTermFunctions2` checks (a commutative ring for `commutativity`, `linear`, `powers`, `ring`; a field for `quotients`, `field`; `Fraction Integer` in $`D`$ for `numerals`), evaluating a normal form in $`D`$ gives the value of the term it came from, wherever that term has a value in $`D`$, and FriCAS's errors are exactly the undefined cases. Weaker categories would do for some groups (`linear` and `ring` hold in any ring); the code keeps the checks of decision 0011, as decided in §8. E3 is about refinement and well-definedness; that `eval` is the unique homomorphism from the free algebra (E2 for the rung `ring`) is stated for the other rungs only through R1–R5.

## 7. Repository layout and environment

One Lean project per repository, in `lean/`, pinned to Lean v4.36.0 and Mathlib v4.36.0 (skill `lean`, "Pins"):

```
lean/
├── README.md               what is proved, how to build
├── lean-toolchain          leanprover/lean4:v4.36.0
├── lakefile.toml           Mathlib rev v4.36.0; library FricasSymbolic
├── lake-manifest.json      exact commits (Mathlib fc4f59e5); never `lake update`
├── FricasSymbolic.lean     imports the modules below
└── FricasSymbolic/
    ├── Term.lean           part 1: syntax, size, μ                     (done)
    ├── Eval.lean           part 1: partial evaluation                  (done)
    ├── Normalize.lean      part 1: Ax, smart constructors, nf          (done)
    ├── Form.lean           part 1: forms as FriCAS prints them         (done)
    ├── CrossCheck.lean     part 1: differential test with crosscheck/  (done)
    ├── Soundness.lean      part 1: L1, L2                              (done)
    ├── Rewriting.lean      part 1: Root, Step, IsNF, EqA from the spec (done)
    ├── Regressions.lean    part 1: L7, L10                             (done)
    ├── Confluence.lean     part 1: L4–L6, L8, L9; Theorem 3          (done)
    ├── Order.lean          part 2: Tree, numeralForm, lt; differential test  (done)
    ├── OrderProofs.lean    part 2: O1, O2                              (done)
    ├── ATerm.lean          part 3: terms over atoms, Step and Equiv per rung
    ├── Rungs.lean          part 3: R1–R6
    └── Bridge.lean         part 4: E1–E4
lean/Axioms.lean            #print axioms of the cited theorems (outside the library)
lean/crosscheck/            the Spad side of the differential test
```

The Lean container runs on STRIX, and the repository is registered there. Checked on 2026-11-26:

- `run_lean` in the scratch project: status `ok`, `Lean.versionString = "4.36.0"`. The definitions of `Term.lean` with an `#eval` of the (A) step $`x+(y+z) \to (x+y)+z`$ gave sizes 5 and 5 and $`\mu`$ 4 and 2: a fall of $`\lvert z\rvert + 1`$, as spec §4.1.1 says (run `20261126-153033-term-scaffold`).
- `lean_build` of `claude/lean-ap` at `1c5a348`: status `ok`. `lake exe cache get` unpacked the Mathlib cache, and nothing of Mathlib was compiled. The only warnings are Mathlib's harmless "consider adding `module`" (log `20261126-153104-build-fricas-symbolic`).

Work cycle: edit, commit, push a `claude/<topic>` branch, `lean_build("fricas-symbolic", ref)`, read the messages; `run_lean(project="fricas-symbolic")` to probe goals between builds. A Claude Code session in the cloud cannot reach STRIX; it can install Lean in the workspace instead (skill `lean`).

## 8. Decisions (Bill, 2026-11-26)

1. **Order of the parts:** part 1, then part 2, then R4 and E2 (Ring and the bridge), then the rest.
2. **Tying part 3 to the code:** mirror the Spad normalisers in Lean (§5.3, option 2), keeping the differential test as a check.
3. **CI:** none for Lean. Results are recorded `lean_build` runs on STRIX (skill `lean`, "Recorded results").
4. **Generality:** the hypotheses of the soundness theorems are limited to what FriCAS provides, explicitly (the categories the code checks) or implicitly (the categories of the domains it uses). Each FriCAS category is matched by the Mathlib class with the same meaning, with nothing weaker (no semirings or modules where FriCAS asks for a ring) and nothing stronger (no orderings, no `ℚ` only):

   | FriCAS | Mathlib | Used in |
   |---|---|---|
   | `Expression R` with `R : GcdDomain` and `CharacteristicZero` (so a `Field` with `CharacteristicZero`), and `=` from `SetCategory` | `[Field K] [CharZero K] [DecidableEq K]` | part 1 (L1, L2); E1 |
   | `D : Ring` (`SymbolicTermFunctions2`, `InputFormEvaluation`) | `[Ring D]` | E4 |
   | `D has CommutativeRing` (for `commutativity`, `linear`, `powers`, `ring`) | `[CommRing D]` | E2, E3 |
   | `D has Field` (for `quotients`, `field`); partial evaluation needs `=` | `[Field D] [DecidableEq D]` | E3 |
   | `D has Algebra(Fraction Integer)` (for `numerals`) | `[Algebra ℚ D]` | E2–E4 |

   E3's remark that weaker structures would do for some groups stays a remark: the theorems use the categories FriCAS checks.

**Decided after the first round:**

5. **Theorem 3 and Id without Num** (L10). **Decided (Bill, 2026-11-26): option (a), decision [0012](../decisions/0012-minus-zero.md).** The three ways to repair the spec were:
   - (a) add $`-0 \to 0`$ to Id. It is sound, shrinks the term, and is what Knuth–Bendix completion adds; the Spad change is one clause in unary `-`;
   - (b) make Id require Num (`SymbolicAxiomGroups.requires`). This removes `[identities]` alone, which the tests use for G1 and G3;
   - (c) weaken Theorem 3 to unions in which Id comes with Num, and document the two normal forms of `0 - 0` otherwise.

   (a) keeps every combination the package offers, and it is the smallest change to the presentation.

6. **Lemma 1 and partial evaluation** (`M5_collapse`, §5.6). **Decided (Bill, 2026-11-28): option (a), decision [0014](../decisions/0014-equality-on-defined-terms.md).** Spec Lemma 1 says that (S) implies $`s =_A t \Rightarrow s \equiv t`$ for defined terms. For `quotients` (S) holds (E1), $`0`$ and $`1`$ are defined, and yet $`0 =_A 1`$, where $`=_A`$ is the least congruence on all terms. The proof's first step fails: $`\equiv`$ is not a congruence on terms that may be undefined. Lemma 1 does hold where part 1 applies ($`A_P`$ with Assoc), because there $`=_A`$ is joinability by normal forms and `nf` refines evaluation (L2). Possible repairs:
   - (a) define $`=_A`$ for a partial $`E`$ as the congruence generated by steps between defined terms, as `FEquiv` does in Lean. Lemma 1 then holds (each such step keeps the value by (S)), and R3 for M5 and R5 are stated for it;
   - (b) keep $`=_A`$ over all terms and give the rules of `quotients` and `field` side conditions that make each instance defined on both sides, e.g. $`x^m x^n \to x^{m+n}`$ only for $`x \ne 0`$. Such side conditions are semantic, and the normaliser could not check them on a symbolic $`x`$;
   - (c) restrict Lemma 1 to the groups without division and negative powers, and state the others separately.

   (a) matches how FriCAS works: a term with an undefined subterm is never built. Under `quotients`, `0^(-1)`, `1/0` and `(x-x)^(-1)` stop with "division by zero" in both `GeneralSymbolicExpression` and `SymbolicTerm` (runs `20261128-153759-quotients-zero-inverse` and `20261128-154945-quotients-symbolic-zero2`, `main` at `744b4fd`). Spec §2.3 now defines $`=_A`$ this way, and the new §2.5 explains why.

7. **Nested atoms and (N2)** (§5.8, `N2_counterexample`). For P4, P4 + M4 and P4 + M5 the Spad normaliser gives different normal forms to terms equal under the rules, such as `z*(2*x+2*y)` and `2*z*(x+y)`. **Resolved by decision [0015](../decisions/0015-primitive-sum-atoms.md) (Bill, 2026-11-29), option 1, implemented in `gsexpr.spad`** (move the content and sign of each sum factor into the product's coefficient, and store a product with a negative coefficient as the negation of the positive one). Option 2 (restate the rungs) would give up that equality is $`=_A`$ on these rungs (the free algebra, decision 0011), or `linear` without `ring`; the record gives the reasons. In Lean, `R_P4`, `R_P4M4` and `R_P4M5` prove the structure of decision 0015 is the free algebra of P4, P4 + M4 and P4 + M5 (§5.8); the mirror of the Spad trees is still to do.

## 9. Done when

For each part, separately:

- `lean_build` returns status `ok` (no errors, no `sorry`), and `#print axioms` of each cited theorem lists at most `propext`, `Classical.choice` and `Quot.sound` (skill `lean`, "Recorded results");
- spec §6 (V5) and `docs/INDEX.md` show the claims as "proved in Lean", with the theorem names, the commit and the build log: Theorem 3 and its §4.1.1 extension (part 1), Prop. 4 (part 2), (N1) and (N2) per rung (part 3), (S) per group and the bridge (part 4);
- each part arrives in its own pull request from a `claude/lean-<part>` branch.

## References

- G. Birkhoff, "On the structure of abstract algebras", *Proc. Cambridge Phil. Soc.* 31 (1935) 433–454: free algebras of a variety.
- F. Baader, T. Nipkow, *Term Rewriting and All That*, Cambridge University Press (1998): normal forms and confluence (ch. 2), critical pairs (ch. 6).
- The Mathlib Community, "The Lean mathematical library", *CPP 2020*, 367–381.

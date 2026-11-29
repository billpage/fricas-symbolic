import FricasSymbolic.Field

/-!
# Nested atoms: P4 + M4

Plan §5.4 and §5.8; decision 0015. In the rungs without distributivity, a sum can be a factor
of a product and a product a term of a sum. With `linear`, a numeral still distributes over a
sum, `n·(x+y) → n·x + n·y`, so a sum factor is determined only up to a numeral:
`(2x + 2y)·z` and `2·((x+y)·z)` are equal under the rules.

`N2_counterexample` (2026-11-28) proves the normal forms that the Spad normaliser then gave
for these two terms, `z*(2*x+2*y)` and `2*z*(x+y)`, equal under the rules of
`[identities, numerals, associativity, commutativity, linear, powers]` (run
`20261128-164853-nested-atoms-n2`). Decision 0015 fixed the normaliser: a sum factor is
primitive and its content joins the product's coefficient. The theorem stays as a regression
theorem for the old normal forms.

`R_P4M4` (below) proves that the structure decision 0015 describes is the free algebra of
P4 + M4: two defined terms are equal under the rules exactly when they have the same normal
form `Nv`.
-/

namespace FricasSymbolic.Nested

open Term Flat _root_.FricasSymbolic.Field

/-- The rung P4 + M4: `identities`, `numerals`, `associativity` of part 1. -/
def nA : Ax := { id := true, num := true, assoc := true }

/-- Its ladder groups: `commutativity`, `linear`, `powers`. -/
def nG (g : Group) : Prop := g = .commutativity ∨ g = .linear ∨ g = .powers

/-- Equality by steps of P4 + M4 between defined terms. -/
abbrev NEq := FEquiv nA nG DF

/-- **Regression (before decision 0015)**: `z*(2*x+2*y)` and `2*z*(x+y)`, the normal forms
FriCAS gave for `(2*x+2*y)*z` and `2*((x+y)*z)` before decision 0015, are equal under the rules:
`(2·z)·(x+y) ← 2·(z·(x+y)) → 2·((x+y)·z) → (2·(x+y))·z → (2x+2y)·z → z·(2x+2y)`. -/
theorem N2_counterexample :
    NEq (.mul (.var "z") (.add (.mul (.num 2) (.var "x")) (.mul (.num 2) (.var "y"))))
      (.mul (.mul (.num 2) (.var "z")) (.add (.var "x") (.var "y"))) := by
  have c : ∀ {l r : Term}, Ladder .commutativity l r → GStep nA nG l r :=
    fun h => GStep.ladder (Or.inl rfl) h
  have li : ∀ {l r : Term}, Ladder .linear l r → GStep nA nG l r :=
    fun h => GStep.ladder (Or.inr (Or.inl rfl)) h
  have as : ∀ {l r : Term}, Root nA l r → GStep nA nG l r := fun h => GStep.root h
  let x : Term := .var "x"; let y : Term := .var "y"; let z : Term := .var "z"
  have hx : DF x := DF_var "x"
  have hy : DF y := DF_var "y"
  have hz : DF z := DF_var "z"
  have s1 : NEq (.mul (.num 2) (.mul z (.add x y))) (.mul (.mul (.num 2) z) (.add x y)) :=
    FEquiv.step (as (Root.assoc_mul _ _ _ rfl)) (by dft) (by dft)
  have s2 : NEq (.mul (.num 2) (.mul z (.add x y))) (.mul (.num 2) (.mul (.add x y) z)) :=
    FEquiv.step (GStep.mul_r _ (c (Ladder.comm_mul _ _))) (by dft) (by dft)
  have s3 : NEq (.mul (.num 2) (.mul (.add x y) z)) (.mul (.mul (.num 2) (.add x y)) z) :=
    FEquiv.step (as (Root.assoc_mul _ _ _ rfl)) (by dft) (by dft)
  have s4 : NEq (.mul (.mul (.num 2) (.add x y)) z)
      (.mul (.add (.mul (.num 2) x) (.mul (.num 2) y)) z) :=
    FEquiv.step (GStep.mul_l _ (li (Ladder.lin_distrib _ _ _))) (by dft) (by dft)
  have s5 : NEq (.mul (.add (.mul (.num 2) x) (.mul (.num 2) y)) z)
      (.mul z (.add (.mul (.num 2) x) (.mul (.num 2) y))) :=
    FEquiv.step (c (Ladder.comm_mul _ _)) (by dft) (by dft)
  exact (s5.symm.trans (s4.symm.trans (s3.symm.trans s2.symm))).trans s1


/-! ## The free algebra of P4 + M4 (decision 0015)

After decision 0015 the normal form of P4 + M4 is: a linear combination over `ℚ` of
monomials; a monomial is a multiset of atoms; an atom is a variable, or a term standing for
a primitive sum, a division, or a negative power. A sum that is a factor of a product is
stored as `k · s` with `s` primitive, and `k` joins the product's coefficient.

`V := Multiset Atom →₀ ℚ` is that structure, with the atoms `Atom := String ⊕ Term`: an atom
`inr τ` carries the term `τ` it stands for. `Nv : Term → V` computes it. Only one choice is
made: `prim v`, a representative of `v` up to a nonzero numeral, picked once for each class
of `{c • v | c ≠ 0}`. The Spad code picks integer coefficients with no common factor and the
first term positive, which is one such representative.

`R_P4M4`: two defined terms are equal under the rules of P4 + M4, by steps between defined
terms, exactly when `Nv` gives them the same value. So this structure is the free algebra
of the rung, and (N1), (N2) hold for any normaliser that computes it.

"→" (`Nv_step`): `Nv` is built from operations on `V` that satisfy every rule. The key fact
is that `mono`, the monomial a nonconstant value contributes as a factor, commutes with
scaling: `mono (c • v) = (c · k, m)` where `mono v = (k, m)`. For a primitive sum this is
`prim (c • v) = prim v`.

"←": the defined terms modulo the rules form a `ℚ`-vector space with a commutative monoid
multiplication (no distributivity). `ψ : V → Q` sends a monomial to the product of the
classes of its atoms, and `ψ (Nv t)` is the class of `t`, by induction on `t`.
-/

section Free

open scoped Classical

/-- Atoms of products: a variable, or a term standing for a primitive sum, a division or a
negative power. -/
abbrev Atom := String ⊕ Term

/-- Linear combinations of monomials; a monomial is a multiset of atoms. -/
abbrev V := Multiset Atom →₀ ℚ

/-- The term an atom stands for. -/
def atomT : Atom → Term
  | .inl a => .var a
  | .inr τ => τ

/-- A term for a monomial. -/
noncomputable def monoT (m : Multiset Atom) : Term := (m.toList.map atomT).foldr .mul (.num 1)

/-- A term for a value: the sum of its monomials with their coefficients. -/
noncomputable def rb (v : V) : Term :=
  (v.support.toList.map (fun m => Term.mul (.num (v m)) (monoT m))).foldr .add (.num 0)

/-- A constant. -/
noncomputable def cst (c : ℚ) : V := Finsupp.single 0 c

/-- A value with no atoms. -/
def IsConst (v : V) : Prop := v.support ⊆ {0}

theorem isConst_cst (c : ℚ) : IsConst (cst c) := Finsupp.support_single_subset

theorem eq_cst {v : V} (h : IsConst v) : v = cst (v 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp [cst]
  · have : m ∉ v.support := fun hm' => hm (Finset.mem_singleton.1 (h hm'))
    rw [Finsupp.notMem_support_iff.1 this]; simp [cst, Ne.symm hm]

@[simp] theorem cst_apply_zero (c : ℚ) : cst c 0 = c := by simp [cst]
theorem cst_zero : cst 0 = 0 := by simp [cst]
theorem cst_add (a b : ℚ) : cst a + cst b = cst (a + b) := by simp [cst]
theorem cst_neg (a : ℚ) : -cst a = cst (-a) := by simp [cst]
theorem cst_sub (a b : ℚ) : cst a - cst b = cst (a - b) := by simp [cst]
theorem smul_cst (a b : ℚ) : a • cst b = cst (a * b) := by simp [cst]
theorem cst_inj {a b : ℚ} (h : cst a = cst b) : a = b := by
  simpa using congrArg (· 0) h

theorem isConst_smul {c : ℚ} {v : V} (h : IsConst v) : IsConst (c • v) :=
  (Finsupp.support_smul).trans h

/-! ### Primitive representatives -/

/-- Values up to a nonzero numeral. -/
def orbitSetoid : Setoid V where
  r u v := ∃ c : ℚ, c ≠ 0 ∧ u = c • v
  iseqv := by
    refine ⟨fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩, ?_, ?_⟩
    · rintro u v ⟨c, hc, rfl⟩
      exact ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    · rintro u v w ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
      exact ⟨c * d, mul_ne_zero hc hd, by rw [smul_smul]⟩

/-- The chosen representative of `v` up to a nonzero numeral. -/
noncomputable def prim (v : V) : V := (Quotient.mk orbitSetoid v).out

theorem prim_rel (v : V) : ∃ c : ℚ, c ≠ 0 ∧ prim v = c • v :=
  Quotient.mk_out (s := orbitSetoid) v

theorem prim_smul {c : ℚ} (hc : c ≠ 0) (v : V) : prim (c • v) = prim v :=
  congrArg Quotient.out (Quotient.sound (s := orbitSetoid) ⟨c, hc, rfl⟩)

/-- The content: `v = content v • prim v`. -/
noncomputable def content (v : V) : ℚ := (Classical.choose (prim_rel v))⁻¹

theorem content_ne (v : V) : content v ≠ 0 :=
  inv_ne_zero (Classical.choose_spec (prim_rel v)).1

theorem content_spec (v : V) : v = content v • prim v := by
  have hc := (Classical.choose_spec (prim_rel v)).1
  have h := (Classical.choose_spec (prim_rel v)).2
  unfold content
  set c := Classical.choose (prim_rel v)
  calc v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • prim v := by rw [← h]

theorem prim_support (v : V) : (prim v).support = v.support := by
  obtain ⟨c, hc, h⟩ := prim_rel v
  rw [h, Finsupp.support_smul_eq hc]

theorem content_smul {c : ℚ} (hc : c ≠ 0) {v : V} (hv : v ≠ 0) :
    content (c • v) = c * content v := by
  have hp : prim v ≠ 0 := by
    intro h0; apply hv; rw [content_spec v, h0, smul_zero]
  have e1 := content_spec (c • v)
  rw [prim_smul hc] at e1
  have e2 : c • v = (c * content v) • prim v := by
    conv_lhs => rw [content_spec v]
    rw [smul_smul]
  exact smul_left_injective ℚ hp (e1.symm.trans e2)

/-! ### The monomial of a factor -/

/-- The coefficient and monomial that a nonconstant value contributes as a factor: itself,
if it has one monomial; otherwise its content and the atom of its primitive part. -/
noncomputable def mono (v : V) : ℚ × Multiset Atom :=
  if h : ∃ m, v.support = {m} then (v h.choose, h.choose)
  else (content v, {Sum.inr (rb (prim v))})

theorem mono_single {m : Multiset Atom} {c : ℚ} (hc : c ≠ 0) :
    mono (Finsupp.single m c) = (c, m) := by
  have h : ∃ m', (Finsupp.single m c).support = {m'} := ⟨m, Finsupp.support_single _ hc⟩
  have hm : h.choose = m := by
    have := h.choose_spec.symm.trans (Finsupp.support_single _ hc)
    exact Finset.singleton_inj.1 this
  simp only [mono, dite_eq_left h, hm, Finsupp.single_eq_same]

theorem nonconst_single {m : Multiset Atom} {c : ℚ} (hm : m ≠ 0) (hc : c ≠ 0) :
    ¬ IsConst (Finsupp.single m c) := by
  intro h
  have : m ∈ (Finsupp.single m c).support := by simp [hc]
  exact hm (Finset.mem_singleton.1 (h this))

theorem mono_ne {v : V} (hv : ¬ IsConst v) : (mono v).1 ≠ 0 ∧ (mono v).2 ≠ 0 := by
  unfold mono
  split_ifs with h
  · refine ⟨(Finsupp.support_eq_singleton.1 h.choose_spec).1, ?_⟩
    intro h0; apply hv; intro x hx
    have hx' : x ∈ ({h.choose} : Finset (Multiset Atom)) := by rw [← h.choose_spec]; exact hx
    rw [Finset.mem_singleton] at hx'
    rw [Finset.mem_singleton, hx']; simpa using h0
  · exact ⟨content_ne v, Multiset.singleton_ne_zero _⟩

theorem ne_zero_of_nonconst {v : V} (hv : ¬ IsConst v) : v ≠ 0 := by
  rintro rfl; exact hv (by simp [IsConst])

theorem mono_smul {c : ℚ} (hc : c ≠ 0) {v : V} (hv : ¬ IsConst v) :
    mono (c • v) = (c * (mono v).1, (mono v).2) := by
  have hs : (c • v).support = v.support := Finsupp.support_smul_eq hc
  unfold mono
  by_cases h : ∃ m, v.support = {m}
  · have h' : ∃ m, (c • v).support = {m} := by rw [hs]; exact h
    have e : h'.choose = h.choose := by
      have a : ({h'.choose} : Finset (Multiset Atom)) = {h.choose} :=
        h'.choose_spec.symm.trans (hs.trans h.choose_spec)
      exact Finset.singleton_inj.1 a
    rw [dite_eq_left h', dite_eq_left h, e]; simp
  · have h' : ¬ ∃ m, (c • v).support = {m} := by rw [hs]; exact h
    rw [dite_eq_right h', dite_eq_right h, content_smul hc (ne_zero_of_nonconst hv), prim_smul hc]

theorem nonconst_smul {c : ℚ} (hc : c ≠ 0) {v : V} (hv : ¬ IsConst v) : ¬ IsConst (c • v) := by
  unfold IsConst; rw [Finsupp.support_smul_eq hc]; exact hv

/-! ### Product and powers on `V` -/

/-- The product: a constant scales; otherwise the monomials of the two factors multiply. -/
noncomputable def mulV (u v : V) : V :=
  if IsConst u then u 0 • v
  else if IsConst v then v 0 • u
  else Finsupp.single ((mono u).2 + (mono v).2) ((mono u).1 * (mono v).1)

/-- Powers with exponent in `ℕ`. -/
noncomputable def powV (v : V) (n : ℕ) : V :=
  if n = 0 then cst 1 else if n = 1 then v
  else if IsConst v then cst (v 0 ^ n)
  else Finsupp.single (n • (mono v).2) ((mono v).1 ^ n)

theorem mulV_cst_left (c : ℚ) (v : V) : mulV (cst c) v = c • v := by
  simp [mulV, isConst_cst]

theorem mulV_cst_right (u : V) (c : ℚ) : mulV u (cst c) = c • u := by
  unfold mulV
  by_cases hu : IsConst u
  · simp only [hu, ite_true]
    conv_rhs => rw [eq_cst hu]
    rw [smul_cst, smul_cst, mul_comm]
  · simp [hu, isConst_cst]

theorem mulV_nonconst {u v : V} (hu : ¬ IsConst u) (hv : ¬ IsConst v) :
    mulV u v = Finsupp.single ((mono u).2 + (mono v).2) ((mono u).1 * (mono v).1) := by
  simp [mulV, hu, hv]

theorem mulV_nonconst' {u v : V} (hu : ¬ IsConst u) (hv : ¬ IsConst v) :
    ¬ IsConst (mulV u v) ∧
      mono (mulV u v) = ((mono u).1 * (mono v).1, (mono u).2 + (mono v).2) := by
  rw [mulV_nonconst hu hv]
  have h1 := mono_ne hu; have h2 := mono_ne hv
  refine ⟨nonconst_single ?_ (mul_ne_zero h1.1 h2.1), mono_single (mul_ne_zero h1.1 h2.1)⟩
  intro h0; exact h1.2 (add_eq_zero.1 h0).1

theorem mulV_comm (u v : V) : mulV u v = mulV v u := by
  by_cases hu : IsConst u
  · rw [eq_cst hu, mulV_cst_left, mulV_cst_right]
  · by_cases hv : IsConst v
    · rw [eq_cst hv, mulV_cst_left, mulV_cst_right]
    · rw [mulV_nonconst hu hv, mulV_nonconst hv hu, add_comm, mul_comm]

theorem mulV_zero_left (v : V) : mulV 0 v = 0 := by
  have := mulV_cst_left 0 v; rwa [cst_zero, zero_smul] at this

theorem mulV_smul_left (a : ℚ) (u v : V) : mulV (a • u) v = a • mulV u v := by
  by_cases ha : a = 0
  · subst ha; rw [zero_smul, zero_smul, mulV_zero_left]
  by_cases hu : IsConst u
  · rw [eq_cst hu, smul_cst, mulV_cst_left, mulV_cst_left, smul_smul]
  by_cases hv : IsConst v
  · rw [eq_cst hv, mulV_cst_right, mulV_cst_right, smul_comm]
  rw [mulV_nonconst (nonconst_smul ha hu) hv, mulV_nonconst hu hv, mono_smul ha hu]
  simp [Finsupp.smul_single, mul_assoc]

theorem mulV_smul_right (a : ℚ) (u v : V) : mulV u (a • v) = a • mulV u v := by
  rw [mulV_comm, mulV_smul_left, mulV_comm]

theorem mulV_assoc (u v w : V) : mulV (mulV u v) w = mulV u (mulV v w) := by
  by_cases hu : IsConst u
  · rw [eq_cst hu, mulV_cst_left, mulV_cst_left, mulV_smul_left]
  by_cases hv : IsConst v
  · rw [eq_cst hv, mulV_cst_right, mulV_cst_left, mulV_smul_left, mulV_smul_right]
  by_cases hw : IsConst w
  · rw [eq_cst hw, mulV_cst_right, mulV_cst_right, mulV_smul_right]
  obtain ⟨huv, e1⟩ := mulV_nonconst' hu hv
  obtain ⟨hvw, e2⟩ := mulV_nonconst' hv hw
  rw [mulV_nonconst huv hw, mulV_nonconst hu hvw, e1, e2]
  simp [add_assoc, mul_assoc]

theorem powV_zero (v : V) : powV v 0 = cst 1 := by simp [powV]
theorem powV_one (v : V) : powV v 1 = v := by simp [powV]

theorem powV_cst (c : ℚ) (k : ℕ) : powV (cst c) k = cst (c ^ k) := by
  unfold powV
  split_ifs with h0 h1
  · subst h0; simp
  · subst h1; simp
  · simp
  · exact absurd (isConst_cst c) ‹_›

/-- A positive power of a nonconstant value is nonconstant, with the powered monomial. -/
theorem powV_nonconst {v : V} (hv : ¬ IsConst v) {k : ℕ} (hk : k ≠ 0) :
    ¬ IsConst (powV v k) ∧ mono (powV v k) = ((mono v).1 ^ k, k • (mono v).2) := by
  have h := mono_ne hv
  by_cases h1 : k = 1
  · subst h1; simp [powV_one, hv]
  have e : powV v k = Finsupp.single (k • (mono v).2) ((mono v).1 ^ k) := by
    simp [powV, hk, h1, hv]
  rw [e]
  refine ⟨nonconst_single ?_ (pow_ne_zero _ h.1), mono_single (pow_ne_zero _ h.1)⟩
  intro h0; exact h.2 ((smul_eq_zero.1 h0).resolve_left hk)

theorem powV_eq {v : V} (hv : ¬ IsConst v) {k : ℕ} (hk : 2 ≤ k) :
    powV v k = Finsupp.single (k • (mono v).2) ((mono v).1 ^ k) := by
  simp [powV, show k ≠ 0 by omega, show k ≠ 1 by omega, hv]

theorem powV_add (v : V) (j k : ℕ) : mulV (powV v j) (powV v k) = powV v (j + k) := by
  by_cases hv : IsConst v
  · rw [eq_cst hv, powV_cst, powV_cst, powV_cst, mulV_cst_left, smul_cst, pow_add]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [powV_zero, mulV_cst_left, one_smul, zero_add]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [powV_zero, mulV_cst_right, one_smul, add_zero]
  obtain ⟨n1, e1⟩ := powV_nonconst hv (k := j) (by omega)
  obtain ⟨n2, e2⟩ := powV_nonconst hv (k := k) (by omega)
  rw [mulV_nonconst n1 n2, e1, e2, powV_eq hv (by omega), add_smul, pow_add]

theorem powV_pow (v : V) (j k : ℕ) : powV (powV v j) k = powV v (j * k) := by
  by_cases hv : IsConst v
  · rw [eq_cst hv, powV_cst, powV_cst, powV_cst, pow_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [powV_zero, powV_cst, one_pow, zero_mul, powV_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [powV_zero, mul_zero, powV_zero]
  by_cases hk1 : k = 1
  · subst hk1; rw [powV_one, mul_one]
  obtain ⟨n1, e1⟩ := powV_nonconst hv (k := j) (by omega)
  rw [powV_eq n1 (by omega), e1, powV_eq hv (Nat.le_trans (by omega) (Nat.le_mul_of_pos_left k hj)),
    ← pow_mul, smul_smul, mul_comm k j]

theorem powV_smul (a : ℚ) (v : V) (k : ℕ) : powV (a • v) k = a ^ k • powV v k := by
  rcases k with _ | _ | k
  · simp [powV_zero]
  · simp [powV_one]
  have hk : 2 ≤ k + 1 + 1 := by omega
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, ← cst_zero, powV_cst, zero_pow (by omega), zero_smul, cst_zero]
  by_cases hv : IsConst v
  · rw [eq_cst hv, smul_cst, powV_cst, powV_cst, smul_cst, mul_pow]
  rw [powV_eq (nonconst_smul ha hv) hk, powV_eq hv hk, mono_smul ha hv]
  simp [Finsupp.smul_single, mul_pow]

theorem powV_mul (u v : V) (k : ℕ) : powV (mulV u v) k = mulV (powV u k) (powV v k) := by
  by_cases hu : IsConst u
  · rw [eq_cst hu, mulV_cst_left, powV_cst, mulV_cst_left, powV_smul]
  by_cases hv : IsConst v
  · rw [eq_cst hv, mulV_cst_right, powV_cst, mulV_cst_right, powV_smul]
  rcases k with _ | _ | k
  · rw [powV_zero, powV_zero, powV_zero, mulV_cst_left, one_smul]
  · simp [powV_one]
  have hk : 2 ≤ k + 1 + 1 := by omega
  obtain ⟨huv, e⟩ := mulV_nonconst' hu hv
  obtain ⟨n1, e1⟩ := powV_nonconst hu (k := k + 1 + 1) (by omega)
  obtain ⟨n2, e2⟩ := powV_nonconst hv (k := k + 1 + 1) (by omega)
  rw [powV_eq huv hk, e, mulV_nonconst n1 n2, e1, e2, smul_add, mul_pow]

/-! ### The normal form -/

/-- The normal form of P4 + M4 (decision 0015). -/
noncomputable def Nv : Term → V
  | .num q => cst q
  | .var a => Finsupp.single {Sum.inl a} 1
  | .add a b => Nv a + Nv b
  | .sub a b => Nv a - Nv b
  | .neg a => -Nv a
  | .mul a b => mulV (Nv a) (Nv b)
  | .div a b =>
      if Nv b = cst 1 then Nv a
      else if IsConst (Nv a) ∧ IsConst (Nv b) ∧ Nv b 0 ≠ 0 then cst (Nv a 0 / Nv b 0)
      else Finsupp.single {Sum.inr (.div (rb (Nv a)) (rb (Nv b)))} 1
  | .pow a n =>
      if 0 ≤ n then powV (Nv a) n.toNat
      else if IsConst (Nv a) ∧ Nv a 0 ≠ 0 then cst (Nv a 0 ^ n)
      else Finsupp.single {Sum.inr (.pow (rb (Nv a)) n)} 1

/-- "→": every rule of P4 + M4 keeps `Nv`. -/
theorem Nv_step {s t : Term} (h : GStep nA nG s t) : Nv s = Nv t := by
  induction h with
  | root h =>
    cases h with
    | id_add_l x => simp [Nv, cst_zero]
    | id_add_r x => simp [Nv, cst_zero]
    | id_sub_r x => simp [Nv, cst_zero]
    | id_sub_l x => simp [Nv, cst_zero]
    | id_neg_zero => simp [Nv, cst_zero]
    | id_mul_l x => simp [Nv, mulV_cst_left]
    | id_mul_r x => simp [Nv, mulV_cst_right]
    | id_div x => simp [Nv]
    | id_pow1 x => simp [Nv, powV_one]
    | id_pow0 x => simp [Nv, powV_zero]
    | ann_l x h => exact absurd h (by decide)
    | ann_r x h => exact absurd h (by decide)
    | inv_neg x h => exact absurd h (by decide)
    | inv_div x h => exact absurd h (by decide)
    | num_add p q => simp [Nv, cst_add]
    | num_sub p q => simp [Nv, cst_sub]
    | num_mul p q => simp [Nv, mulV_cst_left, smul_cst]
    | num_neg p => simp [Nv, cst_neg]
    | num_div p q _ hq =>
      simp only [Nv]
      by_cases h1 : q = 1
      · subst h1; simp
      · have : cst q ≠ cst 1 := fun e => h1 (cst_inj e)
        simp [this, isConst_cst, hq]
    | num_pow p n _ hpn =>
      simp only [Nv]
      by_cases hn : 0 ≤ n
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        simp [powV_cst]
      · have hp : p ≠ 0 := fun h0 => hpn ⟨h0, by omega⟩
        simp [hn, isConst_cst, hp]
    | assoc_add x y z => simp [Nv, add_assoc]
    | assoc_mul x y z => simp [Nv, mulV_assoc]
    | an_add x n m => simp [Nv, add_assoc, cst_add]
    | an_mul x n m => simp [Nv, mulV_cst_right, smul_smul, mul_comm]
  | ladder hg h =>
    cases h with
    | comm_add x y => simp [Nv, add_comm]
    | comm_mul x y => simp [Nv, mulV_comm]
    | lin_sub x y => simp [Nv, mulV_cst_left, sub_eq_add_neg]
    | lin_neg x => simp [Nv, mulV_cst_left]
    | lin_collect x n m => simp [Nv, mulV_cst_left, add_smul]
    | lin_scale x n m => simp [Nv, mulV_cst_left, smul_smul]
    | lin_distrib x y n => simp [Nv, mulV_cst_left, smul_add]
    | lin_zero x => simp [Nv, cst_zero, mulV_zero_left]
    | pow_add x m n hm hn =>
      simp only [Nv, ite_eq_left hm, ite_eq_left hn, ite_eq_left (add_nonneg hm hn), powV_add,
        Int.toNat_add hm hn]
    | pow_pow x m n hm hn =>
      simp only [Nv, ite_eq_left hm, ite_eq_left hn, ite_eq_left (Int.mul_nonneg hm hn), powV_pow,
        Int.toNat_mul hm hn]
    | pow_mul x y n hn => simp only [Nv, ite_eq_left hn, powV_mul]
    | quo_div x y => exact absurd hg (by simp [nG])
    | quo_add x m n => exact absurd hg (by simp [nG])
    | quo_pow x m n => exact absurd hg (by simp [nG])
    | quo_mul x y n => exact absurd hg (by simp [nG])
    | ring_distrib x y z => exact absurd hg (by simp [nG])
    | ring_divn x q _ => exact absurd hg (by simp [nG])
  | add_l b _ ih => simp [Nv, ih]
  | add_r a _ ih => simp [Nv, ih]
  | sub_l b _ ih => simp [Nv, ih]
  | sub_r a _ ih => simp [Nv, ih]
  | neg _ ih => simp [Nv, ih]
  | mul_l b _ ih => simp [Nv, ih]
  | mul_r a _ ih => simp [Nv, ih]
  | div_l b _ ih => simp only [Nv, ih]
  | div_r a _ ih => simp only [Nv, ih]
  | pow n _ ih => simp only [Nv, ih]

/-! ### The defined terms modulo the rules -/

theorem phiF_nstep {s t : Term} (h : GStep nA nG s t) (hs : DF s) : phiF t = phiF s := by
  obtain ⟨v, hv⟩ := hs
  rw [hv]; exact E1_step h FF ρF v hv

theorem NEq.val {s t : Term} (h : NEq s t) : phiF s = phiF t :=
  FEquiv.invariant phiF (fun _ _ h hs _ => (phiF_nstep h hs).symm) h

/-- Lifting through a context whose definedness depends only on the value of the hole. -/
theorem NEq.lift_val (f : Term → Term)
    (hf : ∀ a a', GStep nA nG a a' → GStep nA nG (f a) (f a'))
    (hval : ∀ x y, phiF x = phiF y → phiF (f x) = phiF (f y)) {s t : Term}
    (h : NEq s t) : DF (f s) → NEq (f s) (f t) := by
  induction h with
  | rel x y hxy =>
    intro hx
    obtain ⟨hst, hxD, hyD⟩ := hxy
    have hy : DF (f y) := by
      obtain ⟨v, hv⟩ := hx
      exact ⟨v, (hval y x (phiF_nstep hst hxD)).trans hv⟩
    exact FEquiv.step (hf _ _ hst) hx hy
  | refl => intro _; exact FEquiv.refl _
  | symm x y hxy ih =>
    intro hy
    have hx : DF (f x) := by
      obtain ⟨v, hv⟩ := hy
      exact ⟨v, (hval x y (NEq.val hxy)).trans hv⟩
    exact (ih hx).symm
  | trans x y z hxy hyz ih1 ih2 =>
    intro hx
    have hy : DF (f y) := by
      obtain ⟨v, hv⟩ := hx
      exact ⟨v, (hval y x (NEq.val hxy).symm).trans hv⟩
    exact (ih1 hx).trans (ih2 hy)

/-- The defined terms. -/
def NT := {t : Term // DF t}

instance NT.setoid : Setoid NT where
  r s t := NEq s.1 t.1
  iseqv := ⟨fun t => FEquiv.refl t.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The defined terms modulo the rules of P4 + M4. -/
def Q := Quotient NT.setoid

/-- The class of a defined term. -/
def mkQ (t : Term) (h : DF t) : Q := Quotient.mk _ ⟨t, h⟩

theorem mkQ_congr {s t : Term} {hs : DF s} {ht : DF t} (h : s = t) : mkQ s hs = mkQ t ht := by
  subst h; rfl

theorem stQ {s t : Term} (h : GStep nA nG s t) (hs : DF s) (ht : DF t) : mkQ s hs = mkQ t ht :=
  Quotient.sound (FEquiv.step h hs ht)

theorem Q.ind {p : Q → Prop} (h : ∀ t ht, p (mkQ t ht)) (x : Q) : p x :=
  Quotient.ind (fun t => h t.1 t.2) x

theorem rtQ {l r : Term} (h : Root nA l r) : GStep nA nG l r := GStep.root h
theorem cmQ {l r : Term} (h : Ladder .commutativity l r) : GStep nA nG l r :=
  GStep.ladder (Or.inl rfl) h
theorem lnQ {l r : Term} (h : Ladder .linear l r) : GStep nA nG l r :=
  GStep.ladder (Or.inr (Or.inl rfl)) h
theorem pwQ {l r : Term} (h : Ladder .powers l r) : GStep nA nG l r :=
  GStep.ladder (Or.inr (Or.inr rfl)) h

/-- A binary operation of terms that keeps the fragment, on classes. -/
def liftQ₂ (op : Term → Term → Term) (hop : ∀ {a b}, DF a → DF b → DF (op a b))
    (hl : ∀ {a a'} b, GStep nA nG a a' → GStep nA nG (op a b) (op a' b))
    (hr : ∀ a {b b'}, GStep nA nG b b' → GStep nA nG (op a b) (op a b')) : Q → Q → Q :=
  Quotient.map₂ (fun s t => ⟨op s.1 t.1, hop s.2 t.2⟩)
    (fun _ a' ha b _ hb =>
      (FEquiv.lift (fun x => op x b.1) (fun _ _ h => hl _ h) (fun _ hx => hop hx b.2) ha).trans
      (FEquiv.lift (fun x => op a'.1 x) (fun _ _ h => hr _ h) (fun _ hx => hop a'.2 hx) hb))

theorem DF_smul (c : ℚ) {a : Term} (ha : DF a) : DF (.mul (.num c) a) :=
  DF_mul_iff.2 ⟨DF_num c, ha⟩

instance : Add Q :=
  ⟨liftQ₂ .add (fun ha hb => DF_add_iff.2 ⟨ha, hb⟩) (fun b h => GStep.add_l b h)
    (fun a _ _ h => GStep.add_r a h)⟩
instance : Mul Q :=
  ⟨liftQ₂ .mul (fun ha hb => DF_mul_iff.2 ⟨ha, hb⟩) (fun b h => GStep.mul_l b h)
    (fun a _ _ h => GStep.mul_r a h)⟩
instance : Neg Q :=
  ⟨Quotient.map (fun s => ⟨.neg s.1, DF_neg_iff.2 s.2⟩)
    (fun _ _ h => FEquiv.lift (fun x => .neg x) (fun _ _ h => GStep.neg h)
      (fun _ hx => DF_neg_iff.2 hx) h)⟩
instance : SMul ℚ Q :=
  ⟨fun c => Quotient.map (fun s => ⟨.mul (.num c) s.1, DF_smul c s.2⟩)
    (fun _ _ h => FEquiv.lift (fun x => .mul (.num c) x) (fun _ _ h => GStep.mul_r _ h)
      (fun _ hx => DF_smul c hx) h)⟩
instance : Zero Q := ⟨mkQ (.num 0) (DF_num 0)⟩
instance : One Q := ⟨mkQ (.num 1) (DF_num 1)⟩

@[simp] theorem mkQ_add (a b : Term) (ha : DF a) (hb : DF b) :
    mkQ a ha + mkQ b hb = mkQ (.add a b) (DF_add_iff.2 ⟨ha, hb⟩) := rfl
@[simp] theorem mkQ_mul (a b : Term) (ha : DF a) (hb : DF b) :
    mkQ a ha * mkQ b hb = mkQ (.mul a b) (DF_mul_iff.2 ⟨ha, hb⟩) := rfl
@[simp] theorem mkQ_neg (a : Term) (ha : DF a) : -mkQ a ha = mkQ (.neg a) (DF_neg_iff.2 ha) :=
  rfl
@[simp] theorem mkQ_smul (c : ℚ) (a : Term) (ha : DF a) :
    c • mkQ a ha = mkQ (.mul (.num c) a) (DF_smul c ha) := rfl
theorem zeroQ_def : (0 : Q) = mkQ (.num 0) (DF_num 0) := rfl
theorem oneQ_def : (1 : Q) = mkQ (.num 1) (DF_num 1) := rfl

instance : AddCommGroup Q where
  add_assoc a b c := by
    induction a using Q.ind; induction b using Q.ind; induction c using Q.ind
    simp only [mkQ_add]; exact (stQ (rtQ (Root.assoc_add _ _ _ rfl)) (by dft) (by dft)).symm
  zero_add a := by
    induction a using Q.ind
    rw [zeroQ_def, mkQ_add]; exact stQ (rtQ (Root.id_add_l _ rfl)) (by dft) (by dft)
  add_zero a := by
    induction a using Q.ind
    rw [zeroQ_def, mkQ_add]; exact stQ (rtQ (Root.id_add_r _ rfl)) (by dft) (by dft)
  add_comm a b := by
    induction a using Q.ind; induction b using Q.ind
    simp only [mkQ_add]; exact stQ (cmQ (Ladder.comm_add _ _)) (by dft) (by dft)
  neg_add_cancel a := by
    induction a using Q.ind with | h a ha => ?_
    rw [mkQ_neg, mkQ_add, zeroQ_def]
    have e1 := stQ (s := .add (.neg a) a) (t := .add (.mul (.num (-1)) a) a)
      (GStep.add_l _ (lnQ (Ladder.lin_neg _))) (by dft) (by dft)
    have e2 := stQ (s := .add (.mul (.num (-1)) a) (.mul (.num 1) a))
      (t := .add (.mul (.num (-1)) a) a) (GStep.add_r _ (rtQ (Root.id_mul_l _ rfl))) (by dft)
      (by dft)
    have e3 := stQ (s := .add (.mul (.num (-1)) a) (.mul (.num 1) a))
      (t := .mul (.num (-1 + 1)) a) (lnQ (Ladder.lin_collect _ _ _)) (by dft) (by dft)
    have e4 := stQ (s := .mul (.num 0) a) (t := .num 0) (lnQ (Ladder.lin_zero _)) (by dft)
      (by dft)
    exact e1.trans (e2.symm.trans (e3.trans ((mkQ_congr
      (by norm_num : Term.mul (.num (-1 + 1)) a = .mul (.num 0) a)).trans e4)))
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℚ Q where
  one_smul a := by
    induction a using Q.ind
    rw [mkQ_smul]; exact stQ (rtQ (Root.id_mul_l _ rfl)) (by dft) (by dft)
  mul_smul c d a := by
    induction a using Q.ind
    simp only [mkQ_smul]; exact (stQ (lnQ (Ladder.lin_scale _ _ _)) (by dft) (by dft)).symm
  smul_zero c := by
    rw [zeroQ_def, mkQ_smul]
    exact (stQ (rtQ (Root.num_mul c 0 rfl)) (by dft) (by dft)).trans (mkQ_congr (by simp))
  smul_add c a b := by
    induction a using Q.ind; induction b using Q.ind
    simp only [mkQ_smul, mkQ_add]; exact stQ (lnQ (Ladder.lin_distrib _ _ _)) (by dft) (by dft)
  add_smul c d a := by
    induction a using Q.ind
    simp only [mkQ_smul, mkQ_add]
    exact (stQ (lnQ (Ladder.lin_collect _ _ _)) (by dft) (by dft)).symm
  zero_smul a := by
    induction a using Q.ind
    rw [mkQ_smul, zeroQ_def]; exact stQ (lnQ (Ladder.lin_zero _)) (by dft) (by dft)

instance : CommMonoid Q where
  mul_assoc a b c := by
    induction a using Q.ind; induction b using Q.ind; induction c using Q.ind
    simp only [mkQ_mul]; exact (stQ (rtQ (Root.assoc_mul _ _ _ rfl)) (by dft) (by dft)).symm
  one_mul a := by
    induction a using Q.ind
    rw [oneQ_def, mkQ_mul]; exact stQ (rtQ (Root.id_mul_l _ rfl)) (by dft) (by dft)
  mul_one a := by
    induction a using Q.ind
    rw [oneQ_def, mkQ_mul]; exact stQ (rtQ (Root.id_mul_r _ rfl)) (by dft) (by dft)
  mul_comm a b := by
    induction a using Q.ind; induction b using Q.ind
    simp only [mkQ_mul]; exact stQ (cmQ (Ladder.comm_mul _ _)) (by dft) (by dft)

/-- A numeral factor is scalar multiplication. -/
theorem smul_mulQ (c : ℚ) (x y : Q) : (c • x) * y = c • (x * y) := by
  induction x using Q.ind; induction y using Q.ind
  simp only [mkQ_smul, mkQ_mul]
  exact (stQ (rtQ (Root.assoc_mul _ _ _ rfl)) (by dft) (by dft)).symm

theorem mul_smulQ (c : ℚ) (x y : Q) : x * (c • y) = c • (x * y) := by
  rw [mul_comm, smul_mulQ, mul_comm]

theorem smul_powQ (c : ℚ) (x : Q) (k : ℕ) : (c • x) ^ k = c ^ k • x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, smul_mulQ, mul_smulQ, pow_succ, pow_succ, smul_smul]

theorem numQ (q : ℚ) : mkQ (.num q) (DF_num q) = q • (1 : Q) := by
  rw [oneQ_def, mkQ_smul]
  have e := stQ (s := .mul (.num q) (.num 1)) (t := .num (q * 1)) (rtQ (Root.num_mul q 1 rfl))
    (by dft) (by dft)
  rw [e]; exact mkQ_congr (by simp)

theorem subQ (a b : Term) (ha : DF a) (hb : DF b) :
    mkQ (.sub a b) (DF_sub_iff.2 ⟨ha, hb⟩) = mkQ a ha - mkQ b hb := by
  rw [sub_eq_add_neg, mkQ_neg, mkQ_add]
  exact (stQ (lnQ (Ladder.lin_sub _ _)) (by dft) (by dft)).trans
    (stQ (GStep.add_r _ (lnQ (Ladder.lin_neg _))) (by dft) (by dft)).symm

/-- `[t]^k = [t^k]`. -/
theorem mkQ_pow_nat (t : Term) (ht : DF t) (k : ℕ) :
    mkQ t ht ^ k = mkQ (.pow t k) (DF_pow_nat ht k) := by
  induction k with
  | zero =>
    rw [pow_zero, oneQ_def]
    exact (stQ (rtQ (Root.id_pow0 _ rfl)) (DF_pow_nat ht 0) (DF_num 1)).symm
  | succ k ih =>
    rw [pow_succ, ih, mkQ_mul]
    obtain ⟨x, hx⟩ := ht
    have hm : DF (.mul (.pow t k) (.pow t 1)) :=
      DF_mul_iff.2 ⟨DF_pow_nat ⟨x, hx⟩ k, DF_pow hx (by omega)⟩
    have e1 := stQ (t := .mul (.pow t k) t) (GStep.mul_r _ (rtQ (Root.id_pow1 _ rfl))) hm
      (DF_mul_iff.2 ⟨DF_pow_nat ⟨x, hx⟩ k, ⟨x, hx⟩⟩)
    have e2 := stQ (t := .pow t ((k : ℤ) + 1)) (pwQ (Ladder.pow_add _ _ _ (by omega) (by omega)))
      hm (DF_pow hx (by omega))
    exact e1.symm.trans (e2.trans (mkQ_congr (by push_cast; rfl)))

/-- The class of a term, `0` if it is undefined. -/
noncomputable def cls (t : Term) : Q := if h : DF t then mkQ t h else 0

theorem cls_eq {t : Term} (h : DF t) : cls t = mkQ t h := dite_eq_left h

/-! ### `ψ`: from `V` to the classes -/

/-- The class of an atom. -/
noncomputable def atomC (a : Atom) : Q := cls (atomT a)

/-- The class of a monomial: the product of the classes of its atoms. -/
noncomputable def monoC (m : Multiset Atom) : Q := (m.map atomC).prod

/-- `ψ`: a monomial goes to the product of its atoms. -/
noncomputable def psiN : V →ₗ[ℚ] Q := Finsupp.linearCombination ℚ monoC

theorem psiN_single (m : Multiset Atom) (c : ℚ) : psiN (Finsupp.single m c) = c • monoC m := by
  unfold psiN; exact Finsupp.linearCombination_single _ _ _

/-- Every atom of the value is a defined term. -/
def Good (v : V) : Prop := ∀ m ∈ v.support, ∀ a ∈ m, DF (atomT a)

theorem good_of_support {u v : V} (h : u.support ⊆ v.support) (hv : Good v) : Good u :=
  fun m hm => hv m (h hm)

theorem good_cst (c : ℚ) : Good (cst c) := by
  intro m hm a ha
  have := isConst_cst c hm
  rw [Finset.mem_singleton] at this; subst this; simp at ha

theorem good_add {u v : V} (hu : Good u) (hv : Good v) : Good (u + v) := by
  intro m hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
  · exact hu m h
  · exact hv m h

theorem good_neg {v : V} (hv : Good v) : Good (-v) := by
  intro m hm; rw [Finsupp.support_neg] at hm; exact hv m hm

theorem good_sub {u v : V} (hu : Good u) (hv : Good v) : Good (u - v) := by
  rw [sub_eq_add_neg]; exact good_add hu (good_neg hv)

theorem good_smul (c : ℚ) {v : V} (hv : Good v) : Good (c • v) :=
  good_of_support Finsupp.support_smul hv

theorem good_single {m : Multiset Atom} {c : ℚ} (h : ∀ a ∈ m, DF (atomT a)) :
    Good (Finsupp.single m c) := by
  intro m' hm'
  have := Finsupp.support_single_subset hm'
  rw [Finset.mem_singleton] at this; subst this; exact h

/-- The term of a monomial is defined, with the class of the monomial. -/
theorem monoT_cls (m : Multiset Atom) (h : ∀ a ∈ m, DF (atomT a)) :
    DF (monoT m) ∧ cls (monoT m) = monoC m := by
  have key : ∀ l : List Atom, (∀ a ∈ l, DF (atomT a)) →
      DF ((l.map atomT).foldr .mul (.num 1)) ∧
        cls ((l.map atomT).foldr .mul (.num 1)) = (l.map atomC).prod := by
    intro l
    induction l with
    | nil => intro _; exact ⟨DF_num 1, by simp [cls_eq (DF_num 1), oneQ_def]⟩
    | cons a l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      have ha := hl a List.mem_cons_self
      refine ⟨DF_mul_iff.2 ⟨ha, h1⟩, ?_⟩
      simp only [List.map_cons, List.foldr_cons, List.prod_cons]
      rw [cls_eq (DF_mul_iff.2 ⟨ha, h1⟩), ← h2, cls_eq h1, atomC, cls_eq ha, mkQ_mul]
  obtain ⟨h1, h2⟩ := key m.toList (fun a ha => h a (Multiset.mem_toList.1 ha))
  refine ⟨h1, h2.trans ?_⟩
  rw [monoC]
  conv_rhs => rw [← Multiset.coe_toList m]
  rw [Multiset.map_coe, Multiset.prod_coe]

/-- The read-back is defined, with class `ψ v`. -/
theorem rb_cls {v : V} (hv : Good v) : DF (rb v) ∧ cls (rb v) = psiN v := by
  have key : ∀ l : List (Multiset Atom), (∀ m ∈ l, ∀ a ∈ m, DF (atomT a)) →
      DF ((l.map (fun m => Term.mul (.num (v m)) (monoT m))).foldr .add (.num 0)) ∧
        cls ((l.map (fun m => Term.mul (.num (v m)) (monoT m))).foldr .add (.num 0)) =
          (l.map (fun m => v m • monoC m)).sum := by
    intro l
    induction l with
    | nil => intro _; exact ⟨DF_num 0, by simp [cls_eq (DF_num 0), zeroQ_def]⟩
    | cons m l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := ih (fun m' hm' => hl m' (List.mem_cons_of_mem _ hm'))
      obtain ⟨hm1, hm2⟩ := monoT_cls m (hl m List.mem_cons_self)
      have hs : DF (Term.mul (.num (v m)) (monoT m)) := DF_smul _ hm1
      refine ⟨DF_add_iff.2 ⟨hs, h1⟩, ?_⟩
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [cls_eq (DF_add_iff.2 ⟨hs, h1⟩), ← h2, cls_eq h1, ← hm2, cls_eq hm1, mkQ_smul, mkQ_add]
  obtain ⟨h1, h2⟩ := key v.support.toList (fun m hm => hv m (Finset.mem_toList.1 hm))
  refine ⟨h1, h2.trans ?_⟩
  unfold psiN; rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_map_toList]

theorem good_prim {v : V} (hv : Good v) : Good (prim v) :=
  good_of_support (prim_support v).le hv

/-- The atoms of the monomial of a factor are defined. -/
theorem good_mono {v : V} (hg : Good v) : ∀ a ∈ (mono v).2, DF (atomT a) := by
  unfold mono
  split_ifs with h
  · exact hg _ (Finsupp.mem_support_iff.2 (Finsupp.support_eq_singleton.1 h.choose_spec).1)
  · intro a ha
    rw [Multiset.mem_singleton] at ha; subst ha
    exact (rb_cls (good_prim hg)).1

/-- `ψ` of a nonconstant value is its coefficient times its monomial. -/
theorem psi_mono {v : V} (hg : Good v) :
    psiN v = (mono v).1 • monoC (mono v).2 := by
  unfold mono
  split_ifs with h
  · have hs := h.choose_spec
    have hv' : v = Finsupp.single h.choose (v h.choose) :=
      (Finsupp.support_eq_singleton.1 hs).2
    conv_lhs => rw [hv']
    rw [psiN_single]
  · simp only [monoC, Multiset.map_singleton, Multiset.prod_singleton, atomC, atomT]
    obtain ⟨h1, h2⟩ := rb_cls (good_prim hg)
    rw [h2, ← map_smul, ← content_spec]

theorem psi_cst (c : ℚ) : psiN (cst c) = c • (1 : Q) := by
  rw [cst, psiN_single]; simp [monoC]

theorem good_mulV {u v : V} (hu : Good u) (hv : Good v) : Good (mulV u v) := by
  unfold mulV
  split_ifs with h1 h2
  · exact good_smul _ hv
  · exact good_smul _ hu
  · refine good_single fun a ha => ?_
    rcases Multiset.mem_add.1 ha with ha | ha
    · exact good_mono hu a ha
    · exact good_mono hv a ha

theorem psi_mulV {u v : V} (hu : Good u) (hv : Good v) : psiN (mulV u v) = psiN u * psiN v := by
  by_cases h1 : IsConst u
  · rw [eq_cst h1, mulV_cst_left, map_smul, psi_cst, smul_mulQ, one_mul]
  by_cases h2 : IsConst v
  · rw [eq_cst h2, mulV_cst_right, map_smul, psi_cst, mul_smulQ, mul_one]
  rw [mulV_nonconst h1 h2, psiN_single,
    psi_mono hu, psi_mono hv, smul_mulQ, mul_smulQ, smul_smul, monoC, monoC, monoC,
    Multiset.map_add, Multiset.prod_add]

theorem good_powV {v : V} (hv : Good v) (k : ℕ) : Good (powV v k) := by
  unfold powV
  split_ifs with h0 h1 h2
  · exact good_cst _
  · exact hv
  · exact good_cst _
  · refine good_single fun a ha => good_mono hv a (Multiset.mem_of_mem_nsmul ha)

theorem psi_powV {v : V} (hv : Good v) (k : ℕ) : psiN (powV v k) = psiN v ^ k := by
  rcases k with _ | _ | k
  · rw [powV_zero, psi_cst, one_smul, pow_zero]
  · rw [powV_one, pow_one]
  have hk : 2 ≤ k + 1 + 1 := by omega
  by_cases h : IsConst v
  · rw [eq_cst h, powV_cst, psi_cst, psi_cst, smul_powQ, one_pow]
  rw [powV_eq h hk, psiN_single, psi_mono hv, smul_powQ,
    monoC, monoC, Multiset.map_nsmul, Multiset.prod_nsmul]

/-! ### `ψ (Nv t)` is the class of `t` -/

theorem DF_div_val {a b b' : Term} (hb : phiF b = phiF b') (h : DF (.div a b)) :
    DF (.div a b') := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, ?_⟩
  show (Term.div a b').eval ρF = some v
  have : (Term.div a b').eval ρF = (Term.div a b).eval ρF := by
    simp only [Term.eval]; rw [show Term.eval ρF b' = Term.eval ρF b from hb.symm]
  rw [this]; exact hv

theorem phiF_div_l {a a' b : Term} (h : phiF a = phiF a') : phiF (.div a b) = phiF (.div a' b) := by
  show (Term.div a b).eval ρF = (Term.div a' b).eval ρF
  simp only [Term.eval]; rw [show Term.eval ρF a = Term.eval ρF a' from h]

theorem phiF_div_r {a b b' : Term} (h : phiF b = phiF b') : phiF (.div a b) = phiF (.div a b') := by
  show (Term.div a b).eval ρF = (Term.div a b').eval ρF
  simp only [Term.eval]; rw [show Term.eval ρF b = Term.eval ρF b' from h]

theorem phiF_pow_c {a a' : Term} {n : ℤ} (h : phiF a = phiF a') :
    phiF (.pow a n) = phiF (.pow a' n) := by
  show (Term.pow a n).eval ρF = (Term.pow a' n).eval ρF
  simp only [Term.eval]; rw [show Term.eval ρF a = Term.eval ρF a' from h]

theorem DF_of_val {s t : Term} (h : phiF s = phiF t) (hs : DF s) : DF t := by
  obtain ⟨v, hv⟩ := hs; exact ⟨v, h.symm.trans hv⟩

/-- From classes to `NEq`. -/
theorem neq_of_cls {s t : Term} (hs : DF s) (ht : DF t) (h : cls s = cls t) : NEq s t := by
  rw [cls_eq hs, cls_eq ht] at h; exact Quotient.exact h

/-- The main induction: `Nv t` has defined atoms, and `ψ (Nv t)` is the class of `t`. -/
theorem psi_Nv (t : Term) : DF t → Good (Nv t) ∧ psiN (Nv t) = cls t := by
  induction t with
  | num q =>
    intro h
    refine ⟨good_cst q, ?_⟩
    rw [Nv, psi_cst, cls_eq h, ← numQ]
  | var a =>
    intro h
    refine ⟨good_single (by intro x hx; rw [Multiset.mem_singleton] at hx; subst hx; exact h), ?_⟩
    simp [Nv, psiN_single, monoC, atomC, atomT]
  | add a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := DF_add_iff.1 h
    obtain ⟨g1, e1⟩ := iha ha; obtain ⟨g2, e2⟩ := ihb hb
    refine ⟨good_add g1 g2, ?_⟩
    rw [Nv, map_add, e1, e2, cls_eq ha, cls_eq hb, cls_eq h, mkQ_add]
  | sub a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := DF_sub_iff.1 h
    obtain ⟨g1, e1⟩ := iha ha; obtain ⟨g2, e2⟩ := ihb hb
    refine ⟨good_sub g1 g2, ?_⟩
    rw [Nv, map_sub, e1, e2, cls_eq ha, cls_eq hb, cls_eq h, subQ]
  | neg a iha =>
    intro h
    have ha := DF_neg_iff.1 h
    obtain ⟨g1, e1⟩ := iha ha
    refine ⟨good_neg g1, ?_⟩
    rw [Nv, map_neg, e1, cls_eq ha, cls_eq h, mkQ_neg]
  | mul a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := DF_mul_iff.1 h
    obtain ⟨g1, e1⟩ := iha ha; obtain ⟨g2, e2⟩ := ihb hb
    refine ⟨good_mulV g1 g2, ?_⟩
    rw [Nv, psi_mulV g1 g2, e1, e2, cls_eq ha, cls_eq hb, cls_eq h, mkQ_mul]
  | div a b iha ihb =>
    intro h
    obtain ⟨v, hv⟩ := h
    obtain ⟨x, y, hx, hy, hy0, rfl⟩ := phiF_div.1 hv
    have ha : DF a := ⟨x, hx⟩; have hb : DF b := ⟨y, hy⟩
    obtain ⟨g1, e1⟩ := iha ha; obtain ⟨g2, e2⟩ := ihb hb
    obtain ⟨d1, c1⟩ := rb_cls g1; obtain ⟨d2, c2⟩ := rb_cls g2
    -- `a` and `b` are equal to their read-backs
    have ea : NEq a (rb (Nv a)) := neq_of_cls ha d1 (by rw [c1, e1])
    have eb : NEq b (rb (Nv b)) := neq_of_cls hb d2 (by rw [c2, e2])
    have hd : DF (Term.div a b) := ⟨_, hv⟩
    -- `a/b = rb a / rb b`, by steps between defined terms
    have eab : NEq (.div a b) (.div (rb (Nv a)) (rb (Nv b))) := by
      have s1 := NEq.lift_val (fun z => Term.div z b) (fun _ _ h => GStep.div_l b h)
        (fun _ _ h => phiF_div_l h) ea hd
      have hd1 : DF (Term.div (rb (Nv a)) b) := DF_of_val (phiF_div_l (NEq.val ea)) hd
      have s2 := NEq.lift_val (fun z => Term.div (rb (Nv a)) z) (fun _ _ h => GStep.div_r _ h)
        (fun _ _ h => phiF_div_r h) eb hd1
      exact s1.trans s2
    have hd2 : DF (Term.div (rb (Nv a)) (rb (Nv b))) :=
      DF_of_val (NEq.val eab) hd
    simp only [Nv]
    by_cases h1 : Nv b = cst 1
    · rw [ite_eq_left h1]
      refine ⟨g1, ?_⟩
      -- `b = 1`, so `a/b = a/1 → a`
      have eb1 : NEq b (.num 1) := neq_of_cls hb (DF_num 1) (by
        rw [← e2, h1, psi_cst, cls_eq (DF_num 1), numQ])
      have s := NEq.lift_val (fun z => Term.div a z) (fun _ _ h => GStep.div_r _ h)
        (fun _ _ h => phiF_div_r h) eb1 hd
      have hd3 : DF (Term.div a (.num 1)) := DF_of_val (NEq.val s) hd
      rw [e1, cls_eq ha, cls_eq hd]
      exact (Quotient.sound (s.trans (FEquiv.step (rtQ (Root.id_div _ rfl)) hd3 ha))).symm
    rw [ite_eq_right h1]
    by_cases h2 : IsConst (Nv a) ∧ IsConst (Nv b) ∧ Nv b 0 ≠ 0
    · rw [ite_eq_left h2]
      refine ⟨good_cst _, ?_⟩
      obtain ⟨k1, k2, k3⟩ := h2
      have ea' : NEq a (.num (Nv a 0)) := neq_of_cls ha (DF_num _) (by
        rw [← e1, eq_cst k1, psi_cst, cls_eq (DF_num _), numQ]; simp)
      have eb' : NEq b (.num (Nv b 0)) := neq_of_cls hb (DF_num _) (by
        rw [← e2, eq_cst k2, psi_cst, cls_eq (DF_num _), numQ]; simp)
      have s1 := NEq.lift_val (fun z => Term.div z b) (fun _ _ h => GStep.div_l b h)
        (fun _ _ h => phiF_div_l h) ea' hd
      have hd1 : DF (Term.div (.num (Nv a 0)) b) := DF_of_val (phiF_div_l (NEq.val ea')) hd
      have s2 := NEq.lift_val (fun z => Term.div (.num (Nv a 0)) z) (fun _ _ h => GStep.div_r _ h)
        (fun _ _ h => phiF_div_r h) eb' hd1
      have hd3 := DF_of_val (NEq.val s2) hd1
      have s3 := FEquiv.step (rtQ (Root.num_div _ _ rfl k3)) hd3 (DF_num _)
      rw [psi_cst, ← numQ, ← cls_eq (DF_num _), cls_eq hd, cls_eq (DF_num _)]
      exact (Quotient.sound (s1.trans (s2.trans s3))).symm
    · rw [ite_eq_right h2]
      have hgood : ∀ z ∈ ({Sum.inr (Term.div (rb (Nv a)) (rb (Nv b)))} : Multiset Atom),
          DF (atomT z) := by
        intro z hz; rw [Multiset.mem_singleton] at hz; subst hz; exact hd2
      refine ⟨good_single hgood, ?_⟩
      rw [psiN_single, one_smul, monoC, Multiset.map_singleton,
        Multiset.prod_singleton, atomC, atomT, cls_eq hd2, cls_eq hd]
      exact (Quotient.sound eab).symm
  | pow a n iha =>
    intro h
    obtain ⟨v, hv⟩ := h
    obtain ⟨x, hx, hxn, rfl⟩ := phiF_pow.1 hv
    have ha : DF a := ⟨x, hx⟩
    have hd : DF (Term.pow a n) := ⟨_, hv⟩
    obtain ⟨g1, e1⟩ := iha ha
    simp only [Nv]
    by_cases hn : 0 ≤ n
    · rw [ite_eq_left hn]
      refine ⟨good_powV g1 _, ?_⟩
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [psi_powV g1, e1, cls_eq ha, mkQ_pow_nat, cls_eq hd]
      rfl
    rw [ite_eq_right hn]
    obtain ⟨d1, c1⟩ := rb_cls g1
    have ea : NEq a (rb (Nv a)) := neq_of_cls ha d1 (by rw [c1, e1])
    by_cases h2 : IsConst (Nv a) ∧ Nv a 0 ≠ 0
    · rw [ite_eq_left h2]
      refine ⟨good_cst _, ?_⟩
      have ea' : NEq a (.num (Nv a 0)) := neq_of_cls ha (DF_num _) (by
        rw [← e1, eq_cst h2.1, psi_cst, cls_eq (DF_num _), numQ]; simp)
      have s1 := NEq.lift_val (fun z => Term.pow z n) (fun _ _ h => GStep.pow n h)
        (fun _ _ h => phiF_pow_c h) ea' hd
      have hd1 := DF_of_val (NEq.val s1) hd
      have s2 := FEquiv.step (rtQ (Root.num_pow _ n rfl (fun hc => h2.2 hc.1))) hd1 (DF_num _)
      rw [psi_cst, ← numQ, cls_eq hd]
      exact (Quotient.sound (s1.trans s2)).symm
    · rw [ite_eq_right h2]
      have s1 := NEq.lift_val (fun z => Term.pow z n) (fun _ _ h => GStep.pow n h)
        (fun _ _ h => phiF_pow_c h) ea hd
      have hd1 := DF_of_val (NEq.val s1) hd
      have hgood : ∀ z ∈ ({Sum.inr (Term.pow (rb (Nv a)) n)} : Multiset Atom),
          DF (atomT z) := by
        intro z hz; rw [Multiset.mem_singleton] at hz; subst hz; exact hd1
      refine ⟨good_single hgood, ?_⟩
      rw [psiN_single, one_smul, monoC, Multiset.map_singleton,
        Multiset.prod_singleton, atomC, atomT, cls_eq hd1, cls_eq hd]
      exact (Quotient.sound s1).symm

/-- **R2 and R3 for P4 + M4, nested atoms**: two defined terms are equal under the rules of
`[identities, numerals, associativity, commutativity, linear, powers]`, by steps between
defined terms, exactly when they have the same normal form of decision 0015. -/
theorem R_P4M4 {s t : Term} (hs : DF s) (ht : DF t) : NEq s t ↔ Nv s = Nv t := by
  refine ⟨fun h => FEquiv.invariant Nv (fun _ _ h _ _ => Nv_step h) h, fun h => ?_⟩
  apply neq_of_cls hs ht
  rw [← (psi_Nv s hs).2, ← (psi_Nv t ht).2, h]

/-- (N1) and (N2) for the read-back: every defined term equals the read-back of its normal
form, so `rb ∘ Nv` is a correct and canonical normaliser on defined terms. -/
theorem R6_P4M4 {t : Term} (ht : DF t) : NEq t (rb (Nv t)) := by
  obtain ⟨g, e⟩ := psi_Nv t ht
  obtain ⟨d, c⟩ := rb_cls g
  exact neq_of_cls ht d (by rw [c, e])

/-- Decision 0015 in this structure: `z·(2x+2y)` and `2·z·(x+y)` have the same normal form. -/
theorem Nv_0015 :
    Nv (.mul (.var "z") (.add (.mul (.num 2) (.var "x")) (.mul (.num 2) (.var "y")))) =
      Nv (.mul (.mul (.num 2) (.var "z")) (.add (.var "x") (.var "y"))) := by
  have hx : DF (.var "x") := DF_var "x"
  have hy : DF (.var "y") := DF_var "y"
  have hz : DF (.var "z") := DF_var "z"
  exact (R_P4M4 (by dft) (by dft)).1 N2_counterexample

end Free

end FricasSymbolic.Nested

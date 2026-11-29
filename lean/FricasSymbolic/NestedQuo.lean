import FricasSymbolic.Nested

/-!
# Nested atoms: P4 + M5

Plan §5.8; decision 0015. The rung `[identities, numerals, associativity, commutativity,
linear, powers, quotients]` adds to P4 + M4 the rules of `quotients`: `x/y → x·y^(-1)` and
the power rules over `ℤ`. Exponents are integers, so a monomial is a finitely supported
function `Atom →₀ ℤ`, and a division is a product with a negative power.

One thing is new against P4 + M4: an exponent can come back to `1`. `(x+y)^2·(x+y)^(-1)` and
`((x+y)^(-1))^(-1)` equal `x+y` under the rules, so a monomial that is a sum atom alone,
`P^1`, must be stored as the sum it stands for (FriCAS does this; run
`20261129-152020-p4m5-cancellation-probe`). `toValue` does it: it reads the sum back from the
atom's term with the parser `U`, a left inverse of the read-back `rb`.

The values of the rung's free algebra: `V := (Atom →₀ ℤ) →₀ ℚ`, with the invariants that
every sum atom stands for a primitive sum of at least two monomials (`PA`), and that no
monomial is a sum atom alone (`NoP1`). `R_P4M5`: two defined terms are equal under the rules,
by steps between defined terms, exactly when `Nv` gives them the same value.

Definedness now matters inside the proof as well as in the statement. Over all terms the
rules prove `0 = 1` (`Flat.M5_collapse`), so `Nv` keeps only the steps between defined terms:
`0^1·0^(-1) → 0^0` is not one. "←" comes first (`psi_Nv`), and gives "→" what it needs: a
defined term with a nonzero value has a nonzero normal form.
-/

namespace FricasSymbolic.NestedQuo

open Term Flat _root_.FricasSymbolic.Field

open scoped Classical

/-- The rung P4 + M5: `identities`, `numerals`, `associativity` of part 1. -/
def qA : Ax := { id := true, num := true, assoc := true }

/-- Its ladder groups: `commutativity`, `linear`, `powers`, `quotients`. -/
def qG (g : Group) : Prop :=
  g = .commutativity ∨ g = .linear ∨ g = .powers ∨ g = .quotients

/-- Equality by steps of P4 + M5 between defined terms. -/
abbrev QEq := FEquiv qA qG DF

/-! ## Values -/

/-- Atoms: a variable, or a term standing for a primitive sum. -/
abbrev Atom := String ⊕ Term

/-- Monomials: integer exponents on finitely many atoms. -/
abbrev Mon := Atom →₀ ℤ

/-- Values: linear combinations of monomials. -/
abbrev V := Mon →₀ ℚ

def atomT : Atom → Term
  | .inl a => .var a
  | .inr τ => τ

/-- The atom a term stands for, reading `atomT` back. -/
def atomOf : Term → Atom
  | .var s => .inl s
  | τ => .inr τ

theorem atomOf_atomT {a : Atom} (h : ∀ τ, a = .inr τ → ∀ s, τ ≠ .var s) :
    atomOf (atomT a) = a := by
  cases a with
  | inl s => rfl
  | inr τ =>
    cases τ <;> simp [atomT, atomOf]
    exact h _ rfl _ rfl

/-- A term for a monomial: the product of the powers of its atoms. -/
noncomputable def monoT (m : Mon) : Term :=
  (m.support.toList.map (fun a => Term.pow (atomT a) (m a))).foldr .mul (.num 1)

/-- A term for a value. -/
noncomputable def rb (v : V) : Term :=
  (v.support.toList.map (fun m => Term.mul (.num (v m)) (monoT m))).foldr .add (.num 0)

/-- Reading a monomial back from its term. -/
noncomputable def parseMono : Term → Mon
  | .mul (.pow t e) rest => Finsupp.single (atomOf t) e + parseMono rest
  | _ => 0

/-- Reading a value back from its term. -/
noncomputable def U : Term → V
  | .add (.mul (.num c) mt) rest => Finsupp.single (parseMono mt) c + U rest
  | _ => 0

/-- Every sum atom stands for a term that is not a variable. -/
def Parse (v : V) : Prop := ∀ m ∈ v.support, ∀ a ∈ m.support, ∀ τ, a = .inr τ → ∀ s, τ ≠ .var s

theorem parseMono_monoT (m : Mon) (h : ∀ a ∈ m.support, ∀ τ, a = .inr τ → ∀ s, τ ≠ .var s) :
    parseMono (monoT m) = m := by
  have key : ∀ l : List Atom, (∀ a ∈ l, ∀ τ, a = .inr τ → ∀ s, τ ≠ .var s) →
      parseMono ((l.map (fun a => Term.pow (atomT a) (m a))).foldr .mul (.num 1)) =
        (l.map (fun a => Finsupp.single a (m a))).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons, List.sum_cons, parseMono]
      rw [atomOf_atomT (hl a List.mem_cons_self), ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
  rw [monoT, key _ (fun a ha => h a (Finset.mem_toList.1 ha)), Finset.sum_map_toList]
  exact Finsupp.sum_single m

theorem U_rb (v : V) (h : Parse v) : U (rb v) = v := by
  have key : ∀ l : List Mon, (∀ m ∈ l, m ∈ v.support) →
      U ((l.map (fun m => Term.mul (.num (v m)) (monoT m))).foldr .add (.num 0)) =
        (l.map (fun m => Finsupp.single m (v m))).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons m l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons, List.sum_cons, U]
      rw [parseMono_monoT m (h m (hl m List.mem_cons_self)),
        ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
  rw [rb, key _ (fun m hm => Finset.mem_toList.1 hm), Finset.sum_map_toList]
  exact Finsupp.sum_single v

/-- The read-back of a nonzero value is a sum, not a variable. -/
theorem rb_ne_var {v : V} (hv : v ≠ 0) (s : String) : rb v ≠ .var s := by
  unfold rb
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hv
  have hne : v.support.toList ≠ [] := by
    intro h0
    have : m ∈ v.support := Finsupp.mem_support_iff.2 (by simpa using hm)
    rw [← Finset.mem_toList, h0] at this; simp at this
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
  rw [hl]; simp

/-! ### Constants, contents and primitive parts -/

noncomputable def cst (c : ℚ) : V := Finsupp.single 0 c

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
theorem cst_inj {a b : ℚ} (h : cst a = cst b) : a = b := by simpa using congrArg (· 0) h
theorem cst_eq_zero {a : ℚ} : cst a = 0 ↔ a = 0 := by simp [cst]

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

theorem prim_ne_zero {v : V} (hv : v ≠ 0) : prim v ≠ 0 := by
  intro h0; apply hv; rw [content_spec v, h0, smul_zero]

theorem content_smul {c : ℚ} (hc : c ≠ 0) {v : V} (hv : v ≠ 0) :
    content (c • v) = c * content v := by
  have e1 := content_spec (c • v)
  rw [prim_smul hc] at e1
  have e2 : c • v = (c * content v) • prim v := by
    conv_lhs => rw [content_spec v]
    rw [smul_smul]
  exact smul_left_injective ℚ (prim_ne_zero hv) (e1.symm.trans e2)

theorem prim_prim (v : V) : prim (prim v) = prim v := by
  obtain ⟨c, hc, h⟩ := prim_rel v
  rw [h, prim_smul hc]; exact h

theorem content_prim {v : V} (hv : v ≠ 0) : content (prim v) = 1 := by
  have e := content_spec (prim v)
  rw [prim_prim] at e
  exact (smul_left_injective ℚ (prim_ne_zero hv) (e.symm.trans (one_smul ℚ _).symm))

/-! ### The invariants -/

/-- A sum: a value with at least two monomials. -/
def IsSum (v : V) : Prop := v ≠ 0 ∧ ¬ ∃ m, v.support = {m}

/-- The sum atom alone, `P^1`. -/
def IsP1 (m : Mon) : Prop := ∃ τ, m = Finsupp.single (.inr τ) 1

/-- A proper sum atom: it stands for the read-back of a primitive sum whose own sum atoms are
proper and which has no monomial `P^1`. -/
inductive PA : Term → Prop
  | mk (w : V)
      (hpa : ∀ m ∈ w.support, ∀ a ∈ m.support, ∀ τ, a = .inr τ → PA τ)
      (hn : ∀ m ∈ w.support, ¬ IsP1 m) (hs : IsSum w) : PA (rb (prim w))

/-- The sum atoms of a monomial are proper. -/
def PAm (m : Mon) : Prop := ∀ a ∈ m.support, ∀ τ, a = .inr τ → PA τ

/-- The invariant of normal forms. -/
def Inv (v : V) : Prop := (∀ m ∈ v.support, PAm m) ∧ ∀ m ∈ v.support, ¬ IsP1 m

theorem PA.not_var {τ : Term} (h : PA τ) (s : String) : τ ≠ .var s := by
  cases h with
  | mk w _ _ hs => exact rb_ne_var (prim_ne_zero hs.1) s

theorem Inv.parse {v : V} (h : Inv v) : Parse v :=
  fun m hm a ha τ e s => (h.1 m hm a ha τ e).not_var s

theorem PA.cases {τ : Term} (h : PA τ) :
    ∃ w, Inv w ∧ IsSum w ∧ τ = rb (prim w) := by
  cases h with
  | mk w hpa hn hs => exact ⟨w, ⟨fun m hm => hpa m hm, hn⟩, hs, rfl⟩

theorem inv_of_support {u v : V} (h : u.support ⊆ v.support) (hv : Inv v) : Inv u :=
  ⟨fun m hm => hv.1 m (h hm), fun m hm => hv.2 m (h hm)⟩

theorem inv_prim {v : V} (h : Inv v) : Inv (prim v) := inv_of_support (prim_support v).le h

theorem inv_cst (c : ℚ) : Inv (cst c) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  all_goals have := isConst_cst c hm; rw [Finset.mem_singleton] at this; subst this
  · intro a ha; simp at ha
  · rintro ⟨τ, h⟩; exact (Finsupp.single_ne_zero.2 one_ne_zero) h.symm

theorem inv_add {u v : V} (hu : Inv u) (hv : Inv v) : Inv (u + v) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  all_goals rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
  · exact hu.1 m h
  · exact hv.1 m h
  · exact hu.2 m h
  · exact hv.2 m h

theorem inv_neg {v : V} (hv : Inv v) : Inv (-v) := inv_of_support (by rw [Finsupp.support_neg]) hv

theorem inv_sub {u v : V} (hu : Inv u) (hv : Inv v) : Inv (u - v) := by
  rw [sub_eq_add_neg]; exact inv_add hu (inv_neg hv)

theorem inv_smul (c : ℚ) {v : V} (hv : Inv v) : Inv (c • v) :=
  inv_of_support Finsupp.support_smul hv

theorem inv_single {m : Mon} {c : ℚ} (hm : PAm m) (hp : ¬ IsP1 m) :
    Inv (Finsupp.single m c) := by
  refine ⟨fun m' hm' => ?_, fun m' hm' => ?_⟩
  all_goals have := Finsupp.support_single_subset hm'; rw [Finset.mem_singleton] at this
  all_goals subst this
  · exact hm
  · exact hp

/-! ### From monomials to values -/

/-- The value of `c · m`: a sum atom alone is replaced by the sum it stands for. -/
noncomputable def toValue (c : ℚ) (m : Mon) : V :=
  if h : IsP1 m then c • U h.choose else Finsupp.single m c

theorem toValue_P1 (c : ℚ) (τ : Term) :
    toValue c (Finsupp.single (.inr τ) 1) = c • U τ := by
  have h : IsP1 (Finsupp.single (.inr τ) 1 : Mon) := ⟨τ, rfl⟩
  have e : h.choose = τ := by
    have := h.choose_spec
    exact Sum.inr_injective ((Finsupp.single_left_inj one_ne_zero).1 this).symm
  unfold toValue; rw [dite_eq_left h, e]

theorem toValue_not_P1 {m : Mon} (h : ¬ IsP1 m) (c : ℚ) : toValue c m = Finsupp.single m c := by
  unfold toValue; rw [dite_eq_right h]

theorem toValue_smul (a c : ℚ) (m : Mon) : toValue (a * c) m = a • toValue c m := by
  unfold toValue
  split_ifs
  · rw [smul_smul]
  · rw [Finsupp.smul_single, smul_eq_mul]

theorem toValue_zero_mon (c : ℚ) : toValue c 0 = cst c := by
  rw [toValue_not_P1, cst]
  rintro ⟨τ, h⟩; exact (Finsupp.single_ne_zero.2 one_ne_zero) h.symm

/-- The sum a proper atom stands for. -/
theorem U_of_PA {τ : Term} (h : PA τ) :
    ∃ w, Inv w ∧ IsSum w ∧ τ = rb (prim w) ∧ U τ = prim w := by
  obtain ⟨w, hw, hs, rfl⟩ := h.cases
  exact ⟨w, hw, hs, rfl, U_rb _ (inv_prim hw).parse⟩

theorem inv_toValue {c : ℚ} {m : Mon} (hm : PAm m) : Inv (toValue c m) := by
  by_cases h : IsP1 m
  · obtain ⟨τ, rfl⟩ := h
    rw [toValue_P1]
    obtain ⟨w, hw, -, -, e⟩ := U_of_PA (hm _ (by simp) τ rfl)
    rw [e]; exact inv_smul c (inv_prim hw)
  · rw [toValue_not_P1 h]; exact inv_single hm h

theorem toValue_ne_zero {c : ℚ} (hc : c ≠ 0) {m : Mon} (hm : PAm m) : toValue c m ≠ 0 := by
  by_cases h : IsP1 m
  · obtain ⟨τ, rfl⟩ := h
    rw [toValue_P1]
    obtain ⟨w, -, hs, -, e⟩ := U_of_PA (hm _ (by simp) τ rfl)
    rw [e]; exact smul_ne_zero hc (prim_ne_zero hs.1)
  · rw [toValue_not_P1 h]; exact Finsupp.single_ne_zero.2 hc

/-! ### The monomial of a nonzero value -/

/-- The coefficient and monomial of a value as a factor: a constant `c` is `(c, 0)`; a value
with one monomial is itself; a sum is its content and the atom of its primitive part. -/
noncomputable def mono (v : V) : ℚ × Mon :=
  if h : ∃ m, v.support = {m} then (v h.choose, h.choose)
  else (content v, Finsupp.single (.inr (rb (prim v))) 1)

theorem mono_single {m : Mon} {c : ℚ} (hc : c ≠ 0) : mono (Finsupp.single m c) = (c, m) := by
  have h : ∃ m', (Finsupp.single m c).support = {m'} := ⟨m, Finsupp.support_single _ hc⟩
  have hm : h.choose = m :=
    Finset.singleton_inj.1 (h.choose_spec.symm.trans (Finsupp.support_single _ hc))
  rw [mono, dite_eq_left h]
  simp only [hm, Finsupp.single_eq_same]

theorem mono_sum {v : V} (hs : IsSum v) :
    mono v = (content v, Finsupp.single (.inr (rb (prim v))) 1) := by
  unfold mono; rw [dite_eq_right hs.2]

theorem mono_smul {c : ℚ} (hc : c ≠ 0) {v : V} (hv : v ≠ 0) :
    mono (c • v) = (c * (mono v).1, (mono v).2) := by
  have hs : (c • v).support = v.support := Finsupp.support_smul_eq hc
  unfold mono
  by_cases h : ∃ m, v.support = {m}
  · have h' : ∃ m, (c • v).support = {m} := by rw [hs]; exact h
    have e : h'.choose = h.choose := by
      have a : ({h'.choose} : Finset Mon) = {h.choose} :=
        h'.choose_spec.symm.trans (hs.trans h.choose_spec)
      exact Finset.singleton_inj.1 a
    rw [dite_eq_left h', dite_eq_left h, e]; simp
  · have h' : ¬ ∃ m, (c • v).support = {m} := by rw [hs]; exact h
    rw [dite_eq_right h', dite_eq_right h, content_smul hc hv, prim_smul hc]

theorem mono_fst_ne {v : V} (_hv : v ≠ 0) : (mono v).1 ≠ 0 := by
  unfold mono
  split_ifs with h
  · exact (Finsupp.support_eq_singleton.1 h.choose_spec).1
  · exact content_ne v

theorem PAm_mono {v : V} (hv : Inv v) (h0 : v ≠ 0) : PAm (mono v).2 := by
  unfold mono
  split_ifs with h
  · exact hv.1 _ (Finsupp.mem_support_iff.2 (Finsupp.support_eq_singleton.1 h.choose_spec).1)
  · intro a ha τ e
    have : a = .inr (rb (prim v)) := by simpa using Finsupp.support_single_subset ha
    rw [this] at e; cases e
    exact PA.mk v hv.1 hv.2 ⟨h0, h⟩

/-- Every nonzero value is the value of its monomial. -/
theorem toValue_mono {v : V} (hv : Inv v) (h0 : v ≠ 0) : toValue (mono v).1 (mono v).2 = v := by
  by_cases h : ∃ m, v.support = {m}
  · have hs := h.choose_spec
    have e : v = Finsupp.single h.choose (v h.choose) := (Finsupp.support_eq_singleton.1 hs).2
    have hp : ¬ IsP1 h.choose :=
      hv.2 _ (Finsupp.mem_support_iff.2 (Finsupp.support_eq_singleton.1 hs).1)
    unfold mono; rw [dite_eq_left h, toValue_not_P1 hp]; exact e.symm
  · rw [mono_sum ⟨h0, h⟩, toValue_P1, U_rb _ (inv_prim hv).parse, ← content_spec]

/-- The monomial of `c · m` is `(c, m)`. -/
theorem mono_toValue {c : ℚ} (hc : c ≠ 0) {m : Mon} (hm : PAm m) :
    mono (toValue c m) = (c, m) := by
  by_cases h : IsP1 m
  · obtain ⟨τ, rfl⟩ := h
    rw [toValue_P1]
    obtain ⟨w, hw, hs, eτ, e⟩ := U_of_PA (hm _ (by simp) τ rfl)
    rw [e]
    have hps : IsSum (prim w) := ⟨prim_ne_zero hs.1, by rw [prim_support]; exact hs.2⟩
    rw [mono_smul hc (prim_ne_zero hs.1), mono_sum hps, content_prim hs.1, mul_one, prim_prim,
      ← eτ]
  · rw [toValue_not_P1 h, mono_single hc]

/-! ### Product and powers -/

/-- The product: zero if a factor is zero, otherwise the product of the monomials. -/
noncomputable def mulV (u v : V) : V :=
  if u = 0 ∨ v = 0 then 0 else toValue ((mono u).1 * (mono v).1) ((mono u).2 + (mono v).2)

/-- Integer powers; `0^n` is the numeral `0^n` of `ℚ`. -/
noncomputable def powV (v : V) (n : ℤ) : V :=
  if v = 0 then cst ((0 : ℚ) ^ n) else toValue ((mono v).1 ^ n) (n • (mono v).2)

theorem mulV_eq {u v : V} (h : ¬ (u = 0 ∨ v = 0)) :
    mulV u v = toValue ((mono u).1 * (mono v).1) ((mono u).2 + (mono v).2) := by
  rw [mulV]; exact ite_eq_right h

theorem powV_eq {v : V} (h : v ≠ 0) (n : ℤ) :
    powV v n = toValue ((mono v).1 ^ n) (n • (mono v).2) := by
  rw [powV]; exact ite_eq_right h

theorem powV_zero_base (n : ℤ) : powV 0 n = cst ((0 : ℚ) ^ n) := by
  rw [powV]; exact ite_eq_left rfl

theorem PAm_add {m m' : Mon} (h : PAm m) (h' : PAm m') : PAm (m + m') := by
  intro a ha
  rcases Finset.mem_union.1 (Finsupp.support_add ha) with ha | ha
  · exact h a ha
  · exact h' a ha

theorem PAm_smul (n : ℤ) {m : Mon} (h : PAm m) : PAm (n • m) :=
  fun a ha => h a (Finsupp.support_smul ha)

theorem PAm_zero : PAm 0 := by intro a ha; simp at ha

theorem inv_mulV {u v : V} (hu : Inv u) (hv : Inv v) : Inv (mulV u v) := by
  by_cases h : u = 0 ∨ v = 0
  · rw [mulV, ite_eq_left h]; have := inv_cst 0; rwa [cst_zero] at this
  · rw [mulV_eq h]
    have h' := not_or.1 h
    exact inv_toValue (PAm_add (PAm_mono hu h'.1) (PAm_mono hv h'.2))

theorem inv_powV {v : V} (hv : Inv v) (n : ℤ) : Inv (powV v n) := by
  by_cases h : v = 0
  · subst h; rw [powV_zero_base]; exact inv_cst _
  · rw [powV_eq h]; exact inv_toValue (PAm_smul n (PAm_mono hv h))

theorem mulV_ne_zero {u v : V} (hu : Inv u) (hv : Inv v) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    mulV u v ≠ 0 ∧ mono (mulV u v) = ((mono u).1 * (mono v).1, (mono u).2 + (mono v).2) := by
  have hc := mul_ne_zero (mono_fst_ne hu0) (mono_fst_ne hv0)
  have hm := PAm_add (PAm_mono hu hu0) (PAm_mono hv hv0)
  rw [mulV_eq (by tauto)]; exact ⟨toValue_ne_zero hc hm, mono_toValue hc hm⟩

theorem powV_ne_zero {v : V} (hv : Inv v) (h0 : v ≠ 0) (n : ℤ) :
    powV v n ≠ 0 ∧ mono (powV v n) = ((mono v).1 ^ n, n • (mono v).2) := by
  have hc := zpow_ne_zero n (mono_fst_ne h0)
  have hm := PAm_smul n (PAm_mono hv h0)
  rw [powV_eq h0]; exact ⟨toValue_ne_zero hc hm, mono_toValue hc hm⟩

theorem mulV_zero_left (v : V) : mulV 0 v = 0 := by simp [mulV]
theorem mulV_zero_right (u : V) : mulV u 0 = 0 := by simp [mulV]

theorem mulV_comm (u v : V) : mulV u v = mulV v u := by
  by_cases h : u = 0 ∨ v = 0
  · rcases h with h | h <;> subst h <;> simp [mulV]
  · rw [mulV_eq h, mulV_eq (by tauto), mul_comm, add_comm]

theorem mono_cst {c : ℚ} (hc : c ≠ 0) : mono (cst c) = (c, 0) := mono_single hc

theorem mulV_cst_left (c : ℚ) {v : V} (hv : Inv v) : mulV (cst c) v = c • v := by
  by_cases hc : c = 0
  · subst hc; rw [cst_zero, mulV_zero_left, zero_smul]
  by_cases h0 : v = 0
  · subst h0; rw [mulV_zero_right, smul_zero]
  rw [mulV_eq (by rw [cst_eq_zero]; tauto), mono_cst hc, zero_add, toValue_smul,
    toValue_mono hv h0]

theorem mulV_cst_right (c : ℚ) {u : V} (hu : Inv u) : mulV u (cst c) = c • u := by
  rw [mulV_comm, mulV_cst_left c hu]

theorem mulV_assoc {u v w : V} (hu : Inv u) (hv : Inv v) (hw : Inv w) :
    mulV (mulV u v) w = mulV u (mulV v w) := by
  by_cases hu0 : u = 0
  · subst hu0; simp [mulV_zero_left]
  by_cases hv0 : v = 0
  · subst hv0; simp [mulV_zero_left, mulV_zero_right]
  by_cases hw0 : w = 0
  · subst hw0; simp [mulV_zero_right]
  obtain ⟨n1, e1⟩ := mulV_ne_zero hu hv hu0 hv0
  obtain ⟨n2, e2⟩ := mulV_ne_zero hv hw hv0 hw0
  rw [mulV_eq (by tauto : ¬ (mulV u v = 0 ∨ w = 0)), e1,
    mulV_eq (by tauto : ¬ (u = 0 ∨ mulV v w = 0)), e2, mul_assoc, add_assoc]

theorem powV_zero_exp {v : V} (_hv : Inv v) : powV v 0 = cst 1 := by
  by_cases h : v = 0
  · subst h; rw [powV_zero_base, zpow_zero]
  · rw [powV_eq h, zpow_zero, zero_smul, toValue_zero_mon]

theorem powV_one {v : V} (hv : Inv v) : powV v 1 = v := by
  by_cases h : v = 0
  · subst h; rw [powV_zero_base, zpow_one, cst_zero]
  · rw [powV_eq h, zpow_one, one_smul, toValue_mono hv h]

theorem powV_cst (c : ℚ) (n : ℤ) : powV (cst c) n = cst (c ^ n) := by
  by_cases hc : c = 0
  · subst hc; rw [cst_zero, powV_zero_base]
  rw [powV_eq (by rw [Ne, cst_eq_zero]; exact hc), mono_cst hc, smul_zero, toValue_zero_mon]

theorem powV_add {v : V} (hv : Inv v) {m n : ℤ} (h : v ≠ 0 ∨ (0 ≤ m ∧ 0 ≤ n)) :
    mulV (powV v m) (powV v n) = powV v (m + n) := by
  by_cases h0 : v = 0
  · subst h0
    obtain ⟨hm, hn⟩ := h.resolve_left (not_not.2 rfl)
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [powV_zero_base, powV_zero_base, powV_zero_base, mulV_cst_left _ (inv_cst _), smul_cst,
      ← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
  obtain ⟨n1, e1⟩ := powV_ne_zero hv h0 m
  obtain ⟨n2, e2⟩ := powV_ne_zero hv h0 n
  rw [mulV_eq (by tauto), e1, e2, powV_eq h0, zpow_add₀ (mono_fst_ne h0), add_smul]

theorem powV_pow {v : V} (hv : Inv v) (m n : ℤ) : powV (powV v m) n = powV v (m * n) := by
  by_cases h0 : v = 0
  · subst h0
    rw [powV_zero_base, powV_cst, powV_zero_base, ← zpow_mul]
  obtain ⟨n1, e1⟩ := powV_ne_zero hv h0 m
  rw [powV_eq n1, e1, powV_eq h0, ← zpow_mul, smul_smul, mul_comm n m]

theorem powV_smul {a : ℚ} {v : V} (hv : Inv v) (n : ℤ) : powV (a • v) n = a ^ n • powV v n := by
  by_cases h0 : v = 0
  · subst h0
    rw [smul_zero, powV_zero_base, smul_cst]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [zero_zpow n hn, mul_zero]
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, powV_zero_base]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [zpow_zero, one_smul, powV_zero_exp hv]
    · rw [zero_zpow n hn, cst_zero, zero_smul]
  rw [powV_eq (smul_ne_zero ha h0), powV_eq h0, mono_smul ha h0, mul_zpow, toValue_smul]

theorem powV_mul {u v : V} (hu : Inv u) (hv : Inv v) (n : ℤ) :
    powV (mulV u v) n = mulV (powV u n) (powV v n) := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [mulV_zero_left, powV_zero_base, mulV_cst_left _ (inv_powV hv n)]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [zpow_zero, one_smul, powV_zero_exp hv]
    · rw [zero_zpow n hn, zero_smul, cst_zero]
  by_cases hv0 : v = 0
  · subst hv0
    rw [mulV_zero_right, powV_zero_base, mulV_cst_right _ (inv_powV hu n)]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [zpow_zero, one_smul, powV_zero_exp hu]
    · rw [zero_zpow n hn, zero_smul, cst_zero]
  obtain ⟨n0, e0⟩ := mulV_ne_zero hu hv hu0 hv0
  obtain ⟨n1, e1⟩ := powV_ne_zero hu hu0 n
  obtain ⟨n2, e2⟩ := powV_ne_zero hv hv0 n
  rw [powV_eq n0, e0, mulV_eq (by tauto), e1, e2, mul_zpow, smul_add]


/-! ## The normal form -/

/-- The normal form of P4 + M5 (decision 0015). A division is a product with a power `-1`. -/
noncomputable def Nv : Term → V
  | .num q => cst q
  | .var a => Finsupp.single (Finsupp.single (.inl a) 1) 1
  | .add a b => Nv a + Nv b
  | .sub a b => Nv a - Nv b
  | .neg a => -Nv a
  | .mul a b => mulV (Nv a) (Nv b)
  | .div a b => mulV (Nv a) (powV (Nv b) (-1))
  | .pow a n => powV (Nv a) n

theorem inv_Nv (t : Term) : Inv (Nv t) := by
  induction t with
  | num q => exact inv_cst q
  | var a =>
    refine inv_single ?_ ?_
    · intro x hx τ e
      have : x = .inl a := by simpa using Finsupp.support_single_subset hx
      rw [this] at e; cases e
    · rintro ⟨τ, h⟩
      have := congrArg (fun m : Mon => m (.inl a)) h
      simp at this
  | add a b iha ihb => exact inv_add iha ihb
  | sub a b iha ihb => exact inv_sub iha ihb
  | neg a iha => exact inv_neg iha
  | mul a b iha ihb => exact inv_mulV iha ihb
  | div a b iha ihb => exact inv_mulV iha (inv_powV ihb _)
  | pow a n iha => exact inv_powV iha n

/-! ## The defined terms modulo the rules -/

theorem phiF_qstep {s t : Term} (h : GStep qA qG s t) (hs : DF s) : phiF t = phiF s := by
  obtain ⟨v, hv⟩ := hs
  rw [hv]; exact E1_step h FF ρF v hv

theorem QEq.val {s t : Term} (h : QEq s t) : phiF s = phiF t :=
  FEquiv.invariant phiF (fun _ _ h hs _ => (phiF_qstep h hs).symm) h

/-- Lifting through a context whose definedness depends only on the value of the hole. -/
theorem QEq.lift_val (f : Term → Term)
    (hf : ∀ a a', GStep qA qG a a' → GStep qA qG (f a) (f a'))
    (hval : ∀ x y, phiF x = phiF y → phiF (f x) = phiF (f y)) {s t : Term}
    (h : QEq s t) : DF (f s) → QEq (f s) (f t) := by
  induction h with
  | rel x y hxy =>
    intro hx
    obtain ⟨hst, hxD, hyD⟩ := hxy
    have hy : DF (f y) := by
      obtain ⟨v, hv⟩ := hx
      exact ⟨v, (hval y x (phiF_qstep hst hxD)).trans hv⟩
    exact FEquiv.step (hf _ _ hst) hx hy
  | refl => intro _; exact FEquiv.refl _
  | symm x y hxy ih =>
    intro hy
    have hx : DF (f x) := by
      obtain ⟨v, hv⟩ := hy
      exact ⟨v, (hval x y (QEq.val hxy)).trans hv⟩
    exact (ih hx).symm
  | trans x y z hxy hyz ih1 ih2 =>
    intro hx
    have hy : DF (f y) := by
      obtain ⟨v, hv⟩ := hx
      exact ⟨v, (hval y x (QEq.val hxy).symm).trans hv⟩
    exact (ih1 hx).trans (ih2 hy)

/-- The defined terms. -/
def NT := {t : Term // DF t}

instance NT.setoid : Setoid NT where
  r s t := QEq s.1 t.1
  iseqv := ⟨fun t => FEquiv.refl t.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The defined terms modulo the rules of P4 + M4. -/
def Q := Quotient NT.setoid

/-- The class of a defined term. -/
def mkQ (t : Term) (h : DF t) : Q := Quotient.mk _ ⟨t, h⟩

theorem mkQ_congr {s t : Term} {hs : DF s} {ht : DF t} (h : s = t) : mkQ s hs = mkQ t ht := by
  subst h; rfl

theorem stQ {s t : Term} (h : GStep qA qG s t) (hs : DF s) (ht : DF t) : mkQ s hs = mkQ t ht :=
  Quotient.sound (FEquiv.step h hs ht)

theorem Q.ind {p : Q → Prop} (h : ∀ t ht, p (mkQ t ht)) (x : Q) : p x :=
  Quotient.ind (fun t => h t.1 t.2) x

theorem rtQ {l r : Term} (h : Root qA l r) : GStep qA qG l r := GStep.root h
theorem cmQ {l r : Term} (h : Ladder .commutativity l r) : GStep qA qG l r :=
  GStep.ladder (Or.inl rfl) h
theorem lnQ {l r : Term} (h : Ladder .linear l r) : GStep qA qG l r :=
  GStep.ladder (Or.inr (Or.inl rfl)) h
theorem pwQ {l r : Term} (h : Ladder .powers l r) : GStep qA qG l r :=
  GStep.ladder (Or.inr (Or.inr (Or.inl rfl))) h
theorem quQ {l r : Term} (h : Ladder .quotients l r) : GStep qA qG l r :=
  GStep.ladder (Or.inr (Or.inr (Or.inr rfl))) h

/-- A binary operation of terms that keeps the fragment, on classes. -/
def liftQ₂ (op : Term → Term → Term) (hop : ∀ {a b}, DF a → DF b → DF (op a b))
    (hl : ∀ {a a'} b, GStep qA qG a a' → GStep qA qG (op a b) (op a' b))
    (hr : ∀ a {b b'}, GStep qA qG b b' → GStep qA qG (op a b) (op a b')) : Q → Q → Q :=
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

/-- From classes to `QEq`. -/
theorem neq_of_cls {s t : Term} (hs : DF s) (ht : DF t) (h : cls s = cls t) : QEq s t := by
  rw [cls_eq hs, cls_eq ht] at h; exact Quotient.exact h


theorem zero_mulQ (x : Q) : 0 * x = 0 := by
  induction x using Q.ind
  rw [zeroQ_def, mkQ_mul]; exact stQ (lnQ (Ladder.lin_zero _)) (by dft) (by dft)

theorem mul_zeroQ (x : Q) : x * 0 = 0 := by rw [mul_comm, zero_mulQ]

theorem DF_qstep {s t : Term} (h : GStep qA qG s t) (hs : DF s) : DF t :=
  DF_of_val (phiF_qstep h hs).symm hs

theorem DF_of_pow {a : Term} {n : ℤ} (h : DF (.pow a n)) : DF a := by
  obtain ⟨v, hv⟩ := h; obtain ⟨x, hx, -⟩ := phiF_pow.1 hv; exact ⟨x, hx⟩

/-- `[t] · [t^(-1)] = 1` where the value of `t` is not zero. -/
theorem mkQ_mul_inv {t : Term} {x : FF} (hx : phiF t = some x) (h0 : x ≠ 0) :
    mkQ t ⟨x, hx⟩ * mkQ (.pow t (-1)) (DF_pow hx (by tauto)) = 1 := by
  rw [mkQ_mul, oneQ_def]
  have h1 : DF (.pow t 1) := DF_pow hx (by omega)
  have hm : DF (.mul (.pow t 1) (.pow t (-1))) := DF_mul_iff.2 ⟨h1, DF_pow hx (by tauto)⟩
  have e1 := stQ (t := .mul t (.pow t (-1))) (GStep.mul_l _ (rtQ (Root.id_pow1 _ rfl))) hm
    (DF_mul_iff.2 ⟨⟨x, hx⟩, DF_pow hx (by tauto)⟩)
  have e2 := stQ (t := .pow t (1 + -1)) (quQ (Ladder.quo_add _ _ _)) hm (DF_pow hx (by omega))
  have e3 := stQ (s := .pow t 0) (t := .num 1) (rtQ (Root.id_pow0 _ rfl)) (DF_pow hx (by omega))
    (DF_num 1)
  exact e1.symm.trans (e2.trans ((mkQ_congr (by norm_num)).trans e3))

/-! ### The value of a class -/

noncomputable def valT (t : NT) : FF := Classical.choose t.2

theorem valT_spec (t : NT) : phiF t.1 = some (valT t) := Classical.choose_spec t.2

noncomputable def val : Q → FF :=
  Quotient.lift valT (fun s t (h : QEq s.1 t.1) => by
    have := (valT_spec s).symm.trans ((QEq.val h).trans (valT_spec t))
    exact Option.some_injective _ this)

theorem val_mk {t : Term} {x : FF} (ht : DF t) (hx : phiF t = some x) : val (mkQ t ht) = x :=
  Option.some_injective _ ((valT_spec ⟨t, ht⟩).symm.trans hx)

theorem val_mul (a b : Q) : val (a * b) = val a * val b := by
  induction a using Q.ind with | h a ha => ?_
  induction b using Q.ind with | h b hb => ?_
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  rw [mkQ_mul, val_mk _ hx, val_mk _ hy, val_mk _ (phiF_mul.2 ⟨x, y, hx, hy, rfl⟩)]

theorem val_one : val 1 = 1 := by rw [oneQ_def, val_mk _ (phiF_num 1)]; simp

theorem val_smul (c : ℚ) (a : Q) : val (c • a) = c * val a := by
  induction a using Q.ind with | h a ha => ?_
  obtain ⟨x, hx⟩ := ha
  rw [mkQ_smul, val_mk _ hx, val_mk _ (phiF_mul.2 ⟨_, x, phiF_num c, hx, rfl⟩)]

/-- The value as a monoid map. -/
noncomputable def valHom : Q →* FF where
  toFun := val
  map_one' := val_one
  map_mul' := val_mul

/-! ### `ψ`: from values to classes -/

/-- The class of `x^e` for an atom `x`. -/
noncomputable def fpow (a : Atom) (e : ℤ) : Q := cls (.pow (atomT a) e)

/-- The class of a monomial: the product of the classes of the powers of its atoms. -/
noncomputable def psiMono (m : Mon) : Q := m.prod fpow

noncomputable def psiN : V →ₗ[ℚ] Q := Finsupp.linearCombination ℚ psiMono

theorem psiN_single (m : Mon) (c : ℚ) : psiN (Finsupp.single m c) = c • psiMono m := by
  unfold psiN; exact Finsupp.linearCombination_single _ _ _

theorem psi_cst (c : ℚ) : psiN (cst c) = c • (1 : Q) := by
  rw [cst, psiN_single, psiMono, Finsupp.prod_zero_index]

/-- Every power of an atom in the monomial is defined. -/
def GNm (m : Mon) : Prop := ∀ a ∈ m.support, DF (.pow (atomT a) (m a))

def GN (v : V) : Prop := ∀ m ∈ v.support, GNm m

theorem GN_of_support {u v : V} (h : u.support ⊆ v.support) (hv : GN v) : GN u :=
  fun m hm => hv m (h hm)

theorem GN_cst (c : ℚ) : GN (cst c) := by
  intro m hm a ha
  have := isConst_cst c hm; rw [Finset.mem_singleton] at this; subst this; simp at ha

theorem GN_add {u v : V} (hu : GN u) (hv : GN v) : GN (u + v) := by
  intro m hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
  · exact hu m h
  · exact hv m h

theorem GN_neg {v : V} (hv : GN v) : GN (-v) := by
  intro m hm; rw [Finsupp.support_neg] at hm; exact hv m hm

theorem GN_sub {u v : V} (hu : GN u) (hv : GN v) : GN (u - v) := by
  rw [sub_eq_add_neg]; exact GN_add hu (GN_neg hv)

theorem GN_smul (c : ℚ) {v : V} (hv : GN v) : GN (c • v) := GN_of_support Finsupp.support_smul hv

theorem GN_single {m : Mon} {c : ℚ} (h : GNm m) : GN (Finsupp.single m c) := by
  intro m' hm'
  have := Finsupp.support_single_subset hm'
  rw [Finset.mem_singleton] at this; subst this; exact h

theorem GNm_atom {m : Mon} (h : GNm m) {a : Atom} (ha : a ∈ m.support) : DF (atomT a) :=
  DF_of_pow (h a ha)

theorem fpow_zero {a : Atom} (h : DF (atomT a)) : fpow a 0 = 1 := by
  have hd : DF (.pow (atomT a) 0) := by obtain ⟨y, hy⟩ := h; exact DF_pow hy (by omega)
  rw [fpow, cls_eq hd, oneQ_def]
  exact stQ (rtQ (Root.id_pow0 _ rfl)) _ _

theorem fpow_one {a : Atom} (h : DF (atomT a)) : fpow a 1 = cls (atomT a) := by
  have hd : DF (.pow (atomT a) 1) := by obtain ⟨y, hy⟩ := h; exact DF_pow hy (by omega)
  rw [fpow, cls_eq hd, cls_eq h]
  exact stQ (rtQ (Root.id_pow1 _ rfl)) _ _

/-- `ψ` of a monomial, over any set of atoms containing its support. -/
theorem psiMono_eq {m : Mon} {S : Finset Atom} (hS : m.support ⊆ S)
    (hd : ∀ a ∈ S, DF (atomT a)) : psiMono m = ∏ a ∈ S, fpow a (m a) := by
  rw [psiMono, Finsupp.prod]
  refine Finset.prod_subset hS (fun a ha hna => ?_)
  rw [Finsupp.notMem_support_iff.1 hna, fpow_zero (hd a ha)]

theorem fpow_add {a : Atom} {e e' : ℤ} (h1 : DF (.pow (atomT a) e)) (h2 : DF (.pow (atomT a) e')) :
    fpow a (e + e') = fpow a e * fpow a e' := by
  have hm : DF (.mul (.pow (atomT a) e) (.pow (atomT a) e')) := DF_mul_iff.2 ⟨h1, h2⟩
  have h3 := DF_qstep (quQ (Ladder.quo_add _ _ _)) hm
  rw [fpow, fpow, fpow, cls_eq h1, cls_eq h2, cls_eq h3, mkQ_mul]
  exact (stQ (quQ (Ladder.quo_add _ _ _)) hm h3).symm

theorem DF_pow_zero_of {a : Atom} (h : DF (atomT a)) : DF (.pow (atomT a) 0) := DF_pow_nat h 0

theorem GNm_add {m m' : Mon} (h : GNm m) (h' : GNm m') : GNm (m + m') := by
  intro a ha
  have hd : DF (atomT a) := by
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with ha | ha
    · exact GNm_atom h ha
    · exact GNm_atom h' ha
  have d1 : DF (.pow (atomT a) (m a)) := by
    by_cases hm : a ∈ m.support
    · exact h a hm
    · rw [Finsupp.notMem_support_iff.1 hm]; exact DF_pow_zero_of hd
  have d2 : DF (.pow (atomT a) (m' a)) := by
    by_cases hm : a ∈ m'.support
    · exact h' a hm
    · rw [Finsupp.notMem_support_iff.1 hm]; exact DF_pow_zero_of hd
  have := DF_qstep (quQ (Ladder.quo_add _ _ _)) (DF_mul_iff.2 ⟨d1, d2⟩)
  simpa using this

theorem psiMono_add {m m' : Mon} (h : GNm m) (h' : GNm m') :
    psiMono (m + m') = psiMono m * psiMono m' := by
  set S := m.support ∪ m'.support
  have hd : ∀ a ∈ S, DF (atomT a) := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact GNm_atom h ha
    · exact GNm_atom h' ha
  rw [psiMono_eq Finsupp.support_add hd, psiMono_eq Finset.subset_union_left hd,
    psiMono_eq Finset.subset_union_right hd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun a ha => ?_)
  have d : ∀ {k : Mon}, GNm k → DF (.pow (atomT a) (k a)) := by
    intro k hk
    by_cases hm : a ∈ k.support
    · exact hk a hm
    · rw [Finsupp.notMem_support_iff.1 hm]; exact DF_pow_zero_of (hd a ha)
  rw [Finsupp.add_apply, fpow_add (d h) (d h')]

theorem fpow_mul_nat {a : Atom} {e : ℤ} (h : DF (.pow (atomT a) e)) (k : ℕ) :
    fpow a (e * k) = fpow a e ^ k := by
  have h2 := DF_qstep (quQ (Ladder.quo_pow _ _ _)) (DF_pow_nat h k)
  rw [fpow, fpow, cls_eq h, cls_eq h2, mkQ_pow_nat]
  exact (stQ (quQ (Ladder.quo_pow _ _ _)) _ _).symm

theorem GNm_nsmul {m : Mon} (h : GNm m) (k : ℕ) : GNm ((k : ℤ) • m) := by
  intro a ha
  have hm : a ∈ m.support := Finsupp.support_smul ha
  have := DF_qstep (quQ (Ladder.quo_pow _ _ _)) (DF_pow_nat (h a hm) k)
  simpa [mul_comm] using this

theorem psiMono_nsmul {m : Mon} (h : GNm m) (k : ℕ) : psiMono ((k : ℤ) • m) = psiMono m ^ k := by
  have hd : ∀ a ∈ m.support, DF (atomT a) := fun a ha => GNm_atom h ha
  rw [psiMono_eq Finsupp.support_smul hd, psiMono_eq (subset_refl _) hd, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun a ha => ?_)
  rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, fpow_mul_nat (h a ha)]

/-- Atoms with nonzero values can take any exponent. -/
def NZm (m : Mon) : Prop := ∀ a ∈ m.support, ∃ y, phiF (atomT a) = some y ∧ y ≠ 0

theorem GNm_of_NZm {m : Mon} (h : NZm m) (m' : Mon) (hs : m'.support ⊆ m.support) : GNm m' := by
  intro a ha
  obtain ⟨y, hy, hy0⟩ := h a (hs ha)
  exact DF_pow hy (by tauto)

theorem psiMono_neg {m : Mon} (h : NZm m) : psiMono m * psiMono (-m) = 1 := by
  rw [← psiMono_add (GNm_of_NZm h m (subset_refl _))
      (GNm_of_NZm h (-m) (by rw [Finsupp.support_neg])), add_neg_cancel, psiMono,
    Finsupp.prod_zero_index]

/-! ### Read-back and classes -/

theorem monoT_cls (m : Mon) (h : GNm m) : DF (monoT m) ∧ cls (monoT m) = psiMono m := by
  have key : ∀ l : List Atom, (∀ a ∈ l, DF (.pow (atomT a) (m a))) →
      DF ((l.map (fun a => Term.pow (atomT a) (m a))).foldr .mul (.num 1)) ∧
        cls ((l.map (fun a => Term.pow (atomT a) (m a))).foldr .mul (.num 1)) =
          (l.map (fun a => fpow a (m a))).prod := by
    intro l
    induction l with
    | nil => intro _; exact ⟨DF_num 1, by simp [cls_eq (DF_num 1), oneQ_def]⟩
    | cons a l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      have ha := hl a List.mem_cons_self
      refine ⟨DF_mul_iff.2 ⟨ha, h1⟩, ?_⟩
      simp only [List.map_cons, List.foldr_cons, List.prod_cons]
      rw [cls_eq (DF_mul_iff.2 ⟨ha, h1⟩), ← h2, cls_eq h1, fpow, cls_eq ha, mkQ_mul]
  obtain ⟨h1, h2⟩ := key m.support.toList (fun a ha => h a (Finset.mem_toList.1 ha))
  refine ⟨h1, h2.trans ?_⟩
  rw [psiMono, Finsupp.prod, Finset.prod_map_toList]

theorem rb_cls {v : V} (hv : GN v) : DF (rb v) ∧ cls (rb v) = psiN v := by
  have key : ∀ l : List Mon, (∀ m ∈ l, GNm m) →
      DF ((l.map (fun m => Term.mul (.num (v m)) (monoT m))).foldr .add (.num 0)) ∧
        cls ((l.map (fun m => Term.mul (.num (v m)) (monoT m))).foldr .add (.num 0)) =
          (l.map (fun m => v m • psiMono m)).sum := by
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

/-- A defined read-back has defined powers of atoms. -/
theorem GN_of_DF_rb {v : V} (h : DF (rb v)) : GN v := by
  have key : ∀ l : List Mon,
      DF ((l.map (fun m => Term.mul (.num (v m)) (monoT m))).foldr .add (.num 0)) →
        ∀ m ∈ l, DF (monoT m) := by
    intro l
    induction l with
    | nil => intro _ m hm; simp at hm
    | cons m l ih =>
      intro hl m' hm'
      simp only [List.map_cons, List.foldr_cons] at hl
      obtain ⟨h1, h2⟩ := DF_add_iff.1 hl
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact (DF_mul_iff.1 h1).2
      · exact ih h2 m' hm'
  have keym : ∀ (m : Mon) (l : List Atom),
      DF ((l.map (fun a => Term.pow (atomT a) (m a))).foldr .mul (.num 1)) →
        ∀ a ∈ l, DF (.pow (atomT a) (m a)) := by
    intro m l
    induction l with
    | nil => intro _ a ha; simp at ha
    | cons a l ih =>
      intro hl a' ha'
      simp only [List.map_cons, List.foldr_cons] at hl
      obtain ⟨h1, h2⟩ := DF_mul_iff.1 hl
      rcases List.mem_cons.1 ha' with rfl | ha'
      · exact h1
      · exact ih h2 a' ha'
  intro m hm a ha
  have hmt := key _ h m (Finset.mem_toList.2 hm)
  exact keym m _ hmt a (Finset.mem_toList.2 ha)

theorem GN_prim {v : V} (h : GN v) : GN (prim v) := GN_of_support (prim_support v).le h

/-- `ψ` of `c · m`, unwrapping a sum atom alone. -/
theorem psi_toValue {c : ℚ} {m : Mon} (hm : GNm m) (hp : PAm m) :
    GN (toValue c m) ∧ psiN (toValue c m) = c • psiMono m := by
  by_cases h : IsP1 m
  · obtain ⟨τ, rfl⟩ := h
    rw [toValue_P1]
    obtain ⟨w, -, -, eτ, e⟩ := U_of_PA (hp _ (by simp) τ rfl)
    have hτ : DF τ := GNm_atom hm (a := .inr τ) (by simp)
    have gw : GN (prim w) := by rw [eτ] at hτ; exact GN_of_DF_rb hτ
    rw [e]
    refine ⟨GN_smul c gw, ?_⟩
    rw [map_smul, psiMono, Finsupp.prod_single_index (fpow_zero (a := .inr τ) hτ),
      fpow_one (a := .inr τ) hτ, atomT]
    obtain ⟨-, c2⟩ := rb_cls gw
    rw [eτ, c2]
  · rw [toValue_not_P1 h]; exact ⟨GN_single hm, psiN_single m c⟩

/-- `ψ` of a nonzero value is its coefficient times its monomial. -/
theorem psi_mono {v : V} (hv : Inv v) (hg : GN v) (h0 : v ≠ 0) :
    GNm (mono v).2 ∧ psiN v = (mono v).1 • psiMono (mono v).2 := by
  have e := toValue_mono hv h0
  by_cases h : ∃ m, v.support = {m}
  · have hs := h.choose_spec
    have hm : h.choose ∈ v.support :=
      Finsupp.mem_support_iff.2 (Finsupp.support_eq_singleton.1 hs).1
    have gm : GNm (mono v).2 := by unfold mono; rw [dite_eq_left h]; exact hg _ hm
    refine ⟨gm, ?_⟩
    conv_lhs => rw [← e]
    exact (psi_toValue gm (PAm_mono hv h0)).2
  · have hs : IsSum v := ⟨h0, h⟩
    rw [mono_sum hs]
    obtain ⟨d, c⟩ := rb_cls (GN_prim hg)
    have gm : GNm (Finsupp.single (Sum.inr (rb (prim v))) 1 : Mon) := by
      intro a ha
      have : a = .inr (rb (prim v)) := by simpa using Finsupp.support_single_subset ha
      subst this; simpa [atomT] using DF_pow_nat d 1
    refine ⟨gm, ?_⟩
    rw [psiMono, Finsupp.prod_single_index (fpow_zero (a := .inr (rb (prim v))) d),
      fpow_one (a := .inr (rb (prim v))) d, atomT, c, ← map_smul,
      ← content_spec]

theorem GNm_mono {v : V} (hv : Inv v) (hg : GN v) (h0 : v ≠ 0) : GNm (mono v).2 :=
  (psi_mono hv hg h0).1

/-! ### Products and powers in `ψ` -/

theorem psi_mulV {u v : V} (hu : Inv u) (hv : Inv v) (gu : GN u) (gv : GN v) :
    GN (mulV u v) ∧ psiN (mulV u v) = psiN u * psiN v := by
  by_cases hu0 : u = 0
  · subst hu0; rw [mulV_zero_left, map_zero, zero_mulQ]; exact ⟨fun m hm => by simp at hm, rfl⟩
  by_cases hv0 : v = 0
  · subst hv0; rw [mulV_zero_right, map_zero, mul_zeroQ]; exact ⟨fun m hm => by simp at hm, rfl⟩
  obtain ⟨g1, e1⟩ := psi_mono hu gu hu0
  obtain ⟨g2, e2⟩ := psi_mono hv gv hv0
  rw [mulV_eq (by tauto)]
  obtain ⟨g3, e3⟩ := psi_toValue (c := (mono u).1 * (mono v).1) (GNm_add g1 g2)
    (PAm_add (PAm_mono hu hu0) (PAm_mono hv hv0))
  refine ⟨g3, ?_⟩
  rw [e3, psiMono_add g1 g2, e1, e2, smul_mulQ, mul_smulQ, smul_smul]

theorem zero_powQ {k : ℕ} (hk : k ≠ 0) : (0 : Q) ^ k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ, mul_zeroQ]

theorem psi_powV_nat {v : V} (hv : Inv v) (gv : GN v) (k : ℕ) :
    GN (powV v k) ∧ psiN (powV v k) = psiN v ^ k := by
  by_cases h0 : v = 0
  · subst h0
    rw [powV_zero_base, map_zero]
    refine ⟨GN_cst _, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [psi_cst]
    · rw [zpow_natCast, zero_pow hk.ne', cst_zero, map_zero, zero_powQ hk.ne']
  obtain ⟨g1, e1⟩ := psi_mono hv gv h0
  rw [powV_eq h0]
  obtain ⟨g3, e3⟩ := psi_toValue (c := (mono v).1 ^ (k : ℤ)) (GNm_nsmul g1 k)
    (PAm_smul _ (PAm_mono hv h0))
  refine ⟨g3, ?_⟩
  rw [e3, psiMono_nsmul g1, e1, smul_powQ, zpow_natCast]

/-- The atoms of a factor with a nonzero value have nonzero values. -/
theorem NZm_mono {v : V} (hv : Inv v) (gv : GN v) (h0 : v ≠ 0) {a : Term} {x : FF}
    (ha : DF a) (hx : phiF a = some x) (hx0 : x ≠ 0) (e : psiN v = cls a) : NZm (mono v).2 := by
  obtain ⟨g1, e1⟩ := psi_mono hv gv h0
  intro b hb
  have hval : val (psiN v) = x := by rw [e, cls_eq ha, val_mk _ hx]
  rw [e1, val_smul, psiMono, Finsupp.prod] at hval
  have hmap : val (∏ c ∈ (mono v).2.support, fpow c ((mono v).2 c)) =
      ∏ c ∈ (mono v).2.support, val (fpow c ((mono v).2 c)) := map_prod valHom _ _
  rw [hmap] at hval
  have hprod : (∏ c ∈ (mono v).2.support, val (fpow c ((mono v).2 c))) ≠ 0 := by
    intro hz; apply hx0; rw [← hval, hz, mul_zero]
  have hb0 := Finset.prod_ne_zero_iff.1 hprod b hb
  obtain ⟨z, hz⟩ := g1 b hb
  obtain ⟨y, hy, -, rfl⟩ := phiF_pow.1 hz
  refine ⟨y, hy, fun hy0 => hb0 ?_⟩
  rw [fpow, cls_eq ⟨_, hz⟩, val_mk _ hz, hy0, zero_zpow _ (Finsupp.mem_support_iff.1 hb)]

/-- Negative powers: `ψ (v^n) = [a^n]` where `ψ v = [a]` and the value of `a` is not zero. -/
theorem psi_powV_neg {v : V} (hv : Inv v) (gv : GN v) {a : Term} {x : FF}
    (hx : phiF a = some x) (hx0 : x ≠ 0) (e : psiN v = cls a) {n : ℤ} (hn : n < 0) :
    GN (powV v n) ∧ psiN (powV v n) = cls (.pow a n) := by
  have ha : DF a := ⟨x, hx⟩
  have h0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero, cls_eq ha, zeroQ_def] at e
    have := QEq.val (Quotient.exact e.symm)
    rw [phiF_num, hx] at this
    exact hx0 (by simpa using this)
  obtain ⟨g1, e1⟩ := psi_mono hv gv h0
  have nz := NZm_mono hv gv h0 ha hx hx0 e
  set c := (mono v).1
  set m := (mono v).2
  have hc : c ≠ 0 := mono_fst_ne h0
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
  have gn : GNm (n • m) := GNm_of_NZm nz _ Finsupp.support_smul
  rw [powV_eq h0]
  obtain ⟨g3, e3⟩ := psi_toValue (c := c ^ n) gn (PAm_smul _ (PAm_mono hv h0))
  refine ⟨g3, e3.trans ?_⟩
  -- the inverse of `[a]`
  set y : Q := c⁻¹ • psiMono (-m)
  have hy : cls a * y = 1 := by
    rw [← e, e1, smul_mulQ, mul_smulQ, smul_smul, mul_inv_cancel₀ hc, one_smul, psiMono_neg nz]
  have hi := mkQ_mul_inv hx hx0
  rw [← cls_eq ha] at hi
  have hinv : cls (.pow a (-1)) = y := by
    rw [cls_eq (DF_pow hx (by tauto))]
    exact (left_inv_eq_right_inv (by rw [mul_comm]; exact hi) hy)
  -- `a^n ← (a^(-1))^k`
  have hd1 : DF (.pow a (-1)) := DF_pow hx (by tauto)
  have hdn : DF (.pow a n) := DF_pow hx (by tauto)
  have s := stQ (quQ (Ladder.quo_pow a (-1) k)) (DF_pow_nat hd1 k)
    (DF_qstep (quQ (Ladder.quo_pow a (-1) k)) (DF_pow_nat hd1 k))
  rw [← mkQ_pow_nat _ hd1] at s
  have e4 : cls (.pow a n) = cls (.pow a (-1)) ^ k := by
    rw [cls_eq hdn, cls_eq hd1, s]
    exact mkQ_congr (by rw [hk]; ring_nf)
  rw [e4, hinv, smul_powQ, ← psiMono_nsmul (GNm_of_NZm nz _ (by rw [Finsupp.support_neg])), hk]
  congr 1
  · rw [zpow_neg, zpow_natCast, inv_pow]
  · rw [neg_smul, smul_neg]

/-! ### `ψ (Nv t)` is the class of `t` -/

/-- The main induction: `Nv t` has defined powers of atoms, and `ψ (Nv t)` is the class of
`t`. -/
theorem psi_Nv (t : Term) : DF t → GN (Nv t) ∧ psiN (Nv t) = cls t := by
  induction t with
  | num q =>
    intro h
    refine ⟨GN_cst q, ?_⟩
    rw [Nv, psi_cst, cls_eq h, ← numQ]
  | var a =>
    intro h
    have gm : GNm (Finsupp.single (Sum.inl a) 1 : Mon) := by
      intro b hb
      have : b = .inl a := by simpa using Finsupp.support_single_subset hb
      subst this; simpa [atomT] using DF_pow_nat h 1
    refine ⟨GN_single gm, ?_⟩
    rw [Nv, psiN_single, one_smul, psiMono,
      Finsupp.prod_single_index (fpow_zero (a := Sum.inl a) h), fpow_one (a := Sum.inl a) h]
    rfl
  | add a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := DF_add_iff.1 h
    obtain ⟨g1, e1⟩ := iha ha; obtain ⟨g2, e2⟩ := ihb hb
    refine ⟨GN_add g1 g2, ?_⟩
    rw [Nv, map_add, e1, e2, cls_eq ha, cls_eq hb, cls_eq h, mkQ_add]
  | sub a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := DF_sub_iff.1 h
    obtain ⟨g1, e1⟩ := iha ha; obtain ⟨g2, e2⟩ := ihb hb
    refine ⟨GN_sub g1 g2, ?_⟩
    rw [Nv, map_sub, e1, e2, cls_eq ha, cls_eq hb, cls_eq h, subQ]
  | neg a iha =>
    intro h
    have ha := DF_neg_iff.1 h
    obtain ⟨g1, e1⟩ := iha ha
    refine ⟨GN_neg g1, ?_⟩
    rw [Nv, map_neg, e1, cls_eq ha, cls_eq h, mkQ_neg]
  | mul a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := DF_mul_iff.1 h
    obtain ⟨g1, e1⟩ := iha ha; obtain ⟨g2, e2⟩ := ihb hb
    obtain ⟨g3, e3⟩ := psi_mulV (inv_Nv a) (inv_Nv b) g1 g2
    refine ⟨g3, ?_⟩
    rw [Nv, e3, e1, e2, cls_eq ha, cls_eq hb, cls_eq h, mkQ_mul]
  | div a b iha ihb =>
    intro h
    obtain ⟨v, hv⟩ := h
    obtain ⟨x, y, hx, hy, hy0, rfl⟩ := phiF_div.1 hv
    have ha : DF a := ⟨x, hx⟩; have hb : DF b := ⟨y, hy⟩
    obtain ⟨g1, e1⟩ := iha ha; obtain ⟨g2, e2⟩ := ihb hb
    obtain ⟨g3, e3⟩ := psi_powV_neg (inv_Nv b) g2 hy hy0 e2 (n := -1) (by norm_num)
    obtain ⟨g4, e4⟩ := psi_mulV (inv_Nv a) (inv_powV (inv_Nv b) (-1)) g1 g3
    refine ⟨g4, ?_⟩
    have hd : DF (Term.div a b) := ⟨_, hv⟩
    have hp : DF (Term.pow b (-1)) := DF_pow hy (by tauto)
    rw [Nv, e4, e1, e3, cls_eq ha, cls_eq hp, cls_eq hd, mkQ_mul]
    exact (stQ (quQ (Ladder.quo_div _ _)) _ _).symm
  | pow a n iha =>
    intro h
    obtain ⟨v, hv⟩ := h
    obtain ⟨x, hx, hxn, rfl⟩ := phiF_pow.1 hv
    have ha : DF a := ⟨x, hx⟩
    have hd : DF (Term.pow a n) := ⟨_, hv⟩
    obtain ⟨g1, e1⟩ := iha ha
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      obtain ⟨g3, e3⟩ := psi_powV_nat (inv_Nv a) g1 k
      refine ⟨g3, ?_⟩
      rw [Nv, e3, e1, cls_eq ha, mkQ_pow_nat, cls_eq hd]
    · have hx0 : x ≠ 0 := fun h0 => hxn ⟨h0, hn⟩
      exact psi_powV_neg (inv_Nv a) g1 hx hx0 e1 hn

/-- A defined term with a nonzero value has a nonzero normal form. -/
theorem Nv_ne_zero {t : Term} {x : FF} (hx : phiF t = some x) (hx0 : x ≠ 0) : Nv t ≠ 0 := by
  intro h
  have e := (psi_Nv t ⟨x, hx⟩).2
  rw [h, map_zero, cls_eq ⟨x, hx⟩, zeroQ_def] at e
  have := QEq.val (Quotient.exact e.symm)
  rw [phiF_num, hx] at this
  exact hx0 (by simpa using this)


/-! ## "→": steps between defined terms keep the normal form -/

theorem nz_of_neg_pow {x : Term} {m : ℤ} (h : DF (.pow x m)) (hm : m < 0) : Nv x ≠ 0 := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨y, hy, hyn, -⟩ := phiF_pow.1 hv
  exact Nv_ne_zero hy (fun h0 => hyn ⟨h0, hm⟩)

theorem mulV_cst_left_Nv (c : ℚ) (t : Term) : mulV (cst c) (Nv t) = c • Nv t :=
  mulV_cst_left c (inv_Nv t)
theorem mulV_cst_right_Nv (c : ℚ) (t : Term) : mulV (Nv t) (cst c) = c • Nv t :=
  mulV_cst_right c (inv_Nv t)
theorem powV_one_Nv (t : Term) : powV (Nv t) 1 = Nv t := powV_one (inv_Nv t)
theorem powV_zero_Nv (t : Term) : powV (Nv t) 0 = cst 1 := powV_zero_exp (inv_Nv t)

/-- Every rule of P4 + M5 whose left side is defined keeps `Nv`. -/
theorem Nv_step {s t : Term} (h : GStep qA qG s t) (hs : DF s) : Nv s = Nv t := by
  induction h with
  | root h =>
    cases h with
    | id_add_l x => simp [Nv, cst_zero]
    | id_add_r x => simp [Nv, cst_zero]
    | id_sub_r x => simp [Nv, cst_zero]
    | id_sub_l x => simp [Nv, cst_zero]
    | id_neg_zero => simp [Nv, cst_zero]
    | id_mul_l x => simp [Nv, mulV_cst_left_Nv]
    | id_mul_r x => simp [Nv, mulV_cst_right_Nv]
    | id_div x => simp [Nv, powV_cst, mulV_cst_right_Nv]
    | id_pow1 x => simp [Nv, powV_one_Nv]
    | id_pow0 x => simp [Nv, powV_zero_Nv]
    | ann_l x h => exact absurd h (by decide)
    | ann_r x h => exact absurd h (by decide)
    | inv_neg x h => exact absurd h (by decide)
    | inv_div x h => exact absurd h (by decide)
    | num_add p q => simp [Nv, cst_add]
    | num_sub p q => simp [Nv, cst_sub]
    | num_mul p q => simp [Nv, mulV_cst_left p (inv_cst q), smul_cst]
    | num_neg p => simp [Nv, cst_neg]
    | num_div p q _ hq =>
      simp [Nv, powV_cst, mulV_cst_left p (inv_cst _), smul_cst, div_eq_mul_inv]
    | num_pow p n => simp [Nv, powV_cst]
    | assoc_add x y z => simp [Nv, add_assoc]
    | assoc_mul x y z => simp [Nv, mulV_assoc (inv_Nv x) (inv_Nv y) (inv_Nv z)]
    | an_add x n m => simp [Nv, add_assoc, cst_add]
    | an_mul x n m =>
      simp only [Nv]
      rw [mulV_cst_right _ (inv_Nv x), mulV_cst_right _ (inv_smul _ (inv_Nv x)),
        mulV_cst_right _ (inv_Nv x), smul_smul, mul_comm]
  | ladder hg h =>
    cases h with
    | comm_add x y => simp [Nv, add_comm]
    | comm_mul x y => simp [Nv, mulV_comm]
    | lin_sub x y => simp [Nv, mulV_cst_left _ (inv_Nv y), sub_eq_add_neg]
    | lin_neg x => simp [Nv, mulV_cst_left _ (inv_Nv x)]
    | lin_collect x n m => simp [Nv, mulV_cst_left _ (inv_Nv x), add_smul]
    | lin_scale x n m =>
      simp only [Nv]
      rw [mulV_cst_left _ (inv_Nv x), mulV_cst_left _ (inv_smul _ (inv_Nv x)),
        mulV_cst_left _ (inv_Nv x), smul_smul]
    | lin_distrib x y n =>
      simp only [Nv]
      rw [mulV_cst_left _ (inv_add (inv_Nv x) (inv_Nv y)), mulV_cst_left _ (inv_Nv x),
        mulV_cst_left _ (inv_Nv y), smul_add]
    | lin_zero x => simp [Nv, cst_zero, mulV_zero_left]
    | pow_add x m n hm hn => exact powV_add (inv_Nv x) (Or.inr ⟨hm, hn⟩)
    | pow_pow x m n hm hn => exact powV_pow (inv_Nv x) m n
    | pow_mul x y n hn => exact powV_mul (inv_Nv x) (inv_Nv y) n
    | quo_div x y => rfl
    | quo_add x m n =>
      obtain ⟨h1, h2⟩ := DF_mul_iff.1 hs
      refine powV_add (inv_Nv x) ?_
      by_cases hm : m < 0
      · exact Or.inl (nz_of_neg_pow h1 hm)
      by_cases hn : n < 0
      · exact Or.inl (nz_of_neg_pow h2 hn)
      exact Or.inr ⟨by omega, by omega⟩
    | quo_pow x m n => exact powV_pow (inv_Nv x) m n
    | quo_mul x y n => exact powV_mul (inv_Nv x) (inv_Nv y) n
    | ring_distrib x y z => exact absurd hg (by simp [qG])
    | ring_divn x q _ => exact absurd hg (by simp [qG])
  | add_l b _ ih => simp [Nv, ih (DF_add_iff.1 hs).1]
  | add_r a _ ih => simp [Nv, ih (DF_add_iff.1 hs).2]
  | sub_l b _ ih => simp [Nv, ih (DF_sub_iff.1 hs).1]
  | sub_r a _ ih => simp [Nv, ih (DF_sub_iff.1 hs).2]
  | neg _ ih => simp [Nv, ih (DF_neg_iff.1 hs)]
  | mul_l b _ ih => simp [Nv, ih (DF_mul_iff.1 hs).1]
  | mul_r a _ ih => simp [Nv, ih (DF_mul_iff.1 hs).2]
  | div_l b _ ih =>
    obtain ⟨v, hv⟩ := hs
    obtain ⟨x, y, hx, -, -, -⟩ := phiF_div.1 hv
    simp only [Nv, ih ⟨x, hx⟩]
  | div_r a _ ih =>
    obtain ⟨v, hv⟩ := hs
    obtain ⟨x, y, -, hy, -, -⟩ := phiF_div.1 hv
    simp only [Nv, ih ⟨y, hy⟩]
  | pow n _ ih => simp only [Nv, ih (DF_of_pow hs)]

/-- **R2 and R3 for P4 + M5, nested atoms**: two defined terms are equal under the rules of
`[identities, numerals, associativity, commutativity, linear, powers, quotients]`, by steps
between defined terms, exactly when they have the same normal form of decision 0015. -/
theorem R_P4M5 {s t : Term} (hs : DF s) (ht : DF t) : QEq s t ↔ Nv s = Nv t := by
  refine ⟨fun h => FEquiv.invariant Nv (fun _ _ h hs _ => Nv_step h hs) h, fun h => ?_⟩
  apply neq_of_cls hs ht
  rw [← (psi_Nv s hs).2, ← (psi_Nv t ht).2, h]

/-- (N1) and (N2) for the read-back: every defined term equals the read-back of its normal
form. -/
theorem R6_P4M5 {t : Term} (ht : DF t) : QEq t (rb (Nv t)) := by
  obtain ⟨g, e⟩ := psi_Nv t ht
  obtain ⟨d, c⟩ := rb_cls g
  exact neq_of_cls ht d (by rw [c, e])

/-! ### Examples and must-fail tests -/

/-- Why `toValue` unwraps: `(x+y)^2·(x+y)^(-1) = x+y` under the rules. -/
theorem unwrap_example :
    QEq (.mul (.pow (.add (.var "x") (.var "y")) 2) (.pow (.add (.var "x") (.var "y")) (-1)))
      (.add (.var "x") (.var "y")) := by
  have hxy : DF (.add (.var "x") (.var "y")) := DF_add_iff.2 ⟨DF_var _, DF_var _⟩
  obtain ⟨v, hv⟩ := hxy
  have hv0 : v ≠ 0 := by
    obtain ⟨a, b, ha, hb, rfl⟩ := phiF_add.1 hv
    rw [phiF_var] at ha hb; cases ha; cases hb
    intro h0
    have hp : (MvPolynomial.X "x" + MvPolynomial.X "y" : MvPolynomial String ℚ) = 0 :=
      IsFractionRing.injective (MvPolynomial String ℚ) FF (by rw [map_add, map_zero]; exact h0)
    have := congrArg (MvPolynomial.eval (fun s => if s = "x" then (1 : ℚ) else 0)) hp
    simp at this
  have d2 : DF (.pow (.add (.var "x") (.var "y")) 2) := DF_pow hv (by omega)
  have dm : DF (.pow (.add (.var "x") (.var "y")) (-1)) := DF_pow hv (by tauto)
  have dl : DF (.mul (.pow (.add (.var "x") (.var "y")) 2)
      (.pow (.add (.var "x") (.var "y")) (-1))) := DF_mul_iff.2 ⟨d2, dm⟩
  have d1 : DF (.pow (.add (.var "x") (.var "y")) (2 + -1)) := DF_pow hv (by omega)
  have s1 := FEquiv.step (A := qA) (G := qG) (quQ (Ladder.quo_add _ _ _)) dl d1
  have e : Term.pow (.add (.var "x") (.var "y")) (2 + -1) =
      Term.pow (.add (.var "x") (.var "y")) 1 := by norm_num
  rw [e] at s1 d1
  exact s1.trans (FEquiv.step (rtQ (Root.id_pow1 _ rfl)) d1 ⟨v, hv⟩)

/-- Between defined terms `0 ≠ 1` (over all terms the rules prove `0 = 1`,
`Flat.M5_collapse`). -/
theorem zero_ne_one_P4M5 : ¬ QEq (.num 0) (.num 1) := by
  intro h
  have := QEq.val h
  simp at this

end FricasSymbolic.NestedQuo

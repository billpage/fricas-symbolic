import FricasSymbolic.NestedSound

/-!
# The mirror of P4 + M4 is canonical

Plan §5.9, step 4, for the rung P4 + M4. `NestedSound` reads trees generically; here the
reading is taken in the values `V` of §5.8, where the normal form `Nv` of `Nested` lives.

* `W` is `V` with `mulV` as multiplication and `powV` as powers; `atomsV` gives the atoms the
  values `Nv` gives them. Then `rdV (nf t) = Nv t` for every defined term (`nf_soundV`).
* Two defined terms equal under the rules have the same `Nv` (`R_P4M4`), so their normal forms
  have the same reading (`nf_rdV_eq`).
-/

namespace FricasSymbolic.NestedCanon

set_option linter.unusedSectionVars false

open FricasSymbolic.Order Tree
open FricasSymbolic.NestedMirror
open FricasSymbolic.Nested
open FricasSymbolic.Field
open FricasSymbolic.NestedSound
open FricasSymbolic.RingMirror (isNum numNode intNode arith intExp sortLt facNode mulChain
  isNum_numNode val_numNode isNum_node2 numeralForm_node2)

/-! ## `V` as a reading -/

/-- `V` with the product `mulV`. -/
def W := V

noncomputable instance : AddCommGroup W := inferInstanceAs (AddCommGroup V)
noncomputable instance : Module ℚ W := inferInstanceAs (Module ℚ V)

noncomputable instance : CommMonoid W where
  mul := mulV
  one := cst 1
  mul_assoc := mulV_assoc
  one_mul v := (mulV_cst_left 1 (v : V)).trans (one_smul ℚ (v : V))
  mul_one v := (mulV_cst_right (v : V) 1).trans (one_smul ℚ (v : V))
  mul_comm := mulV_comm
  npow n v := powV v n
  npow_zero v := powV_zero v
  npow_succ n v :=
    ((congrArg (mulV (powV (v : V) n)) (powV_one (v : V))).symm.trans (powV_add (v : V) n 1)).symm

instance : SmulMul W := ⟨mulV_smul_left⟩

theorem W_mul (u v : W) : u * v = mulV u v := rfl
theorem W_one : (1 : W) = cst 1 := rfl
theorem W_pow (v : W) (k : ℕ) : v ^ k = powV v k := rfl
theorem W_smul_one (q : ℚ) : q • (1 : W) = cst q := by rw [W_one]; exact smul_cst q 1 |>.trans (by simp)

open Classical in
/-- The clause of `Nv` for `a / b`, on values. -/
noncomputable def divV (u w : V) : V :=
  if w = cst 1 then u
  else if IsConst u ∧ IsConst w ∧ w 0 ≠ 0 then cst (u 0 / w 0)
  else Finsupp.single {Sum.inr (.div (rb u) (rb w))} 1

open Classical in
/-- The clause of `Nv` for `a ^ n`, on values. -/
noncomputable def zpowV (n : ℤ) (u : V) : V :=
  if 0 ≤ n then powV u n.toNat
  else if IsConst u ∧ u 0 ≠ 0 then cst (u 0 ^ n)
  else Finsupp.single {Sum.inr (.pow (rb u) n)} 1

theorem Nv_div (a b : Term) : Nv (.div a b) = divV (Nv a) (Nv b) := by
  simp only [Nv, divV]

theorem Nv_pow (a : Term) (n : ℤ) : Nv (.pow a n) = zpowV n (Nv a) := by
  simp only [Nv, zpowV]

/-- The atoms as values, as `Nv` gives them. -/
noncomputable def atomsV : Atoms W := ⟨fun s => Finsupp.single {Sum.inl s} 1, divV, zpowV⟩

/-- A tree read as a value. -/
noncomputable abbrev rdV : Tree → W := rd atomsV

theorem rdV_num {t : Tree} (h : isNum t = true) : rdV t = cst (Tree.val t) := by
  rw [rdV, rd_num h, W_smul_one]

theorem rdV_numNode (q : ℚ) : rdV (numNode q) = cst q := by
  rw [rdV, rd_numNode, W_smul_one]

/-- A term whose value is the constant `v` has the value `v` in the field. -/
theorem phiF_of_Nv {a : Term} (ha : DF a) {v : ℚ} (h : Nv a = cst v) : phiF a = some (v : FF) :=
  phiF_of_num ha (by rw [← (psi_Nv a ha).2, h, psi_cst])

/-! ## The normal form computes `Nv` -/

theorem nf_soundV (t : Term) : DF t → ∀ r, NestedMirror.nf A4 t = some r → rdV r = Nv t := by
  induction t with
  | num q =>
    intro _ r e; simp only [NestedMirror.nf, Option.some.injEq] at e; subst e
    rw [rdV_numNode, Nv]
  | var s =>
    intro _ r e; simp only [NestedMirror.nf, Option.some.injEq] at e; subst e
    rw [rdV, rd, ite_false' (show isNum (sym s) = false from rfl)]; rfl
  | add a b iha ihb =>
    intro h r e
    obtain ⟨ha, hb⟩ := DF_add_iff.1 h
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    rw [show rdV r = rdV x + rdV y from nAdd_sound e, iha ha x ex, ihb hb y ey, Nv]; rfl
  | sub a b iha ihb =>
    intro h r e
    obtain ⟨ha, hb⟩ := DF_sub_iff.1 h
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    rw [show rdV r = rdV x - rdV y from nSub_sound e, iha ha x ex, ihb hb y ey, Nv]; rfl
  | neg a iha =>
    intro h r e
    have ha := DF_neg_iff.1 h
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, e⟩ := e
    rw [show rdV r = - rdV x from nNeg_sound e, iha ha x ex, Nv]; rfl
  | mul a b iha ihb =>
    intro h r e
    obtain ⟨ha, hb⟩ := DF_mul_iff.1 h
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    rw [show rdV r = rdV x * rdV y from nMul_sound e, iha ha x ex, ihb hb y ey, Nv]; rfl
  | div a b iha ihb =>
    intro h r e
    obtain ⟨v, hv⟩ := h
    obtain ⟨p, q, hp, hq, hq0, rfl⟩ := phiF_div.1 hv
    have ha : DF a := ⟨p, hp⟩
    have hb : DF b := ⟨q, hq⟩
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, y, ey, e⟩ := e
    have bx := iha ha x ex
    have byy := ihb hb y ey
    rw [Nv_div, ← bx, ← byy]
    unfold nDiv at e
    by_cases hxy : (A4.num && isNum x && isNum y) = true
    · simp only [hxy, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.num = true from rfl, Bool.true_and, Bool.and_eq_true] at hxy
      rw [rdV_num hxy.1] at bx ⊢; rw [rdV_num hxy.2] at byy ⊢
      have hy0 : Tree.val y ≠ 0 := by
        intro h0
        have := phiF_of_Nv hb byy.symm
        rw [hq, h0] at this
        simp only [Option.some.injEq, Rat.cast_zero] at this
        exact hq0 this
      rw [rdV_numNode, divV]
      unfold nv
      by_cases h1 : cst (Tree.val y) = cst 1
      · rw [ite_eq_left h1, cst_inj h1, div_one]
      · rw [ite_eq_right h1, ite_eq_left ⟨isConst_cst _, isConst_cst _, by simpa [cst] using hy0⟩]
        simp [cst]; rfl
    rw [ite_eq_right hxy] at e
    simp only [show A4.quor = false from rfl, Bool.false_eq_true, ↓reduceIte] at e
    by_cases hy1 : (A4.id && lit y 1) = true
    · simp only [hy1, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.id = true from rfl, Bool.true_and] at hy1
      unfold divV; exact (ite_eq_left ((lit_one (R := atomsV) hy1).trans W_one)).symm
    rw [ite_eq_right hy1, Option.some.injEq] at e; subst e
    have hn : isNum (arith "/" [x, y]) = false := by
      simp only [show A4.num = true from rfl, Bool.true_and, Bool.and_eq_true, not_and] at hxy
      cases x <;> cases y <;> simp_all [arith, isNum, numeralForm]
    rw [arith] at hn ⊢
    rw [rdV, rd, ite_false' hn]; rfl
  | pow a n iha =>
    intro h r e
    obtain ⟨v, hv⟩ := h
    obtain ⟨p, hp, hpn, rfl⟩ := phiF_pow.1 hv
    have ha : DF a := ⟨p, hp⟩
    simp only [NestedMirror.nf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, e⟩ := e
    have bx := iha ha x ex
    rw [Nv_pow, ← bx]
    unfold nPow at e
    by_cases hx : (A4.num && isNum x) = true
    · simp only [hx, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.num = true from rfl, Bool.true_and] at hx
      rw [rdV_num hx] at bx ⊢
      have hpv := phiF_of_Nv ha bx.symm
      rw [hp, Option.some.injEq] at hpv
      subst hpv
      rw [rdV_numNode, zpowV, nv]
      by_cases hn0 : 0 ≤ n
      · rw [ite_eq_left hn0, powV_cst, ← zpow_natCast, Int.toNat_of_nonneg hn0]
      · have hv0 : Tree.val x ≠ 0 := by
          intro h0; apply hpn; exact ⟨by simp [h0], by omega⟩
        rw [ite_eq_right hn0, ite_eq_left ⟨isConst_cst _, by simpa [cst] using hv0⟩]
        simp [cst]; rfl
    rw [ite_eq_right hx] at e
    by_cases h1 : (A4.id && decide (n = 1)) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.id = true from rfl, Bool.true_and, decide_eq_true_eq] at h1
      subst h1
      unfold zpowV; rw [ite_eq_left (by norm_num)]; exact (powV_one _).symm
    rw [ite_eq_right h1] at e
    by_cases h0 : (A4.id && decide (n = 0)) = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at e; subst e
      simp only [show A4.id = true from rfl, Bool.true_and, decide_eq_true_eq] at h0
      subst h0
      rw [rdV_numNode]; unfold zpowV; rw [ite_eq_left le_rfl]; exact (powV_zero _).symm
    rw [ite_eq_right h0] at e
    simp only [show A4.id = true from rfl, Bool.true_and, decide_eq_true_eq] at h1 h0
    by_cases hp1 : 1 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      simp only [show A4.powr = true from rfl, Bool.true_and, hp1, decide_true, Bool.true_or,
        ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨c, e1, r0, e2, e3⟩ := e
      obtain ⟨L, a1, b1⟩ := pfac_sound (R := atomsV) e1
      have b2 := mulNormal_sound (R := atomsV) e2 (L.map fun x => (x.1, x.2 * k))
        (by rw [a1]; have := castL_map_mul L k (by omega); simpa using this)
      rw [rdV, snorm_sound e3, b2, ← fprod_pow, zpow_natCast, ← NestedSound.smul_pow', ← b1]
      unfold zpowV
      rw [ite_eq_left (by omega), Int.toNat_natCast]
      rfl
    · simp only [show A4.powr = true from rfl, show A4.quor = false from rfl, hp1, decide_false,
        Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at e
      subst e
      rw [rdV, arith, rd, ite_false' (isNum_node2 (h := "^") (by decide) _ _)]
      simp [intExp_intNode, hp1, atomsV]; rfl

/-- Defined terms equal under the rules have normal forms with the same reading. -/
theorem nf_rdV_eq {s t : Term} (hs : DF s) (ht : DF t) (h : NEq s t) {r1 r2 : Tree}
    (h1 : NestedMirror.nf A4 s = some r1) (h2 : NestedMirror.nf A4 t = some r2) :
    rdV r1 = rdV r2 := by
  rw [nf_soundV s hs r1 h1, nf_soundV t ht r2 h2]
  exact (R_P4M4 hs ht).1 h

end FricasSymbolic.NestedCanon

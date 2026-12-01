import FricasSymbolic.NestedSound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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

/-! ## The content of a list of rationals

`contentOf` is, up to the sign of the first term, the rational gcd `rg` of the coefficients:
every coefficient is an integer multiple of it (`rg_dvd`), and it is an integer multiple of
any common divisor (`dvd_rg`). Hence it is homogeneous (`rg_smul`), and so is `contentOf`
(`contentOf_smul`). -/

/-- The common denominator. -/
def dOf (qs : List ℚ) : ℕ := qs.foldl (fun d q => Nat.lcm d q.den) 1

/-- The gcd of the numerators over the common denominator. -/
def gOf (qs : List ℚ) : ℕ :=
  qs.foldl (fun g q => Nat.gcd g (q.num * ((dOf qs / q.den : ℕ) : ℤ)).natAbs) 0

/-- The rational gcd. -/
def rg (qs : List ℚ) : ℚ := (gOf qs : ℚ) / dOf qs

/-- The coefficients `contentOf` looks at. -/
def qsOf (c0 : ℚ) (ts : List (Tree × ℚ)) : List ℚ :=
  ts.map (·.2) ++ (if c0 ≠ 0 then [c0] else [])

theorem contentOf_eq (c0 : ℚ) (ts : List (Tree × ℚ)) :
    contentOf c0 ts = if (ts.headD (int 0, 1)).2 < 0 then - rg (qsOf c0 ts) else rg (qsOf c0 ts) :=
  rfl

theorem dOf_pos (qs : List ℚ) : 0 < dOf qs := foldl_lcm_pos qs 1 one_pos

theorem den_dvd_dOf {qs : List ℚ} {q : ℚ} (h : q ∈ qs) : q.den ∣ dOf qs :=
  (foldl_lcm_dvd qs 1).2 q h

/-- The integer `q · d`. -/
theorem num_mul_eq {qs : List ℚ} {q : ℚ} (h : q ∈ qs) :
    ((q.num * ((dOf qs / q.den : ℕ) : ℤ) : ℤ) : ℚ) = q * dOf qs := by
  obtain ⟨m, hm⟩ := den_dvd_dOf h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [hm, Nat.mul_div_cancel_left _ q.den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num]; ring

theorem foldl_gcd_dvd {α : Type*} (f : α → ℕ) (l : List α) (g0 : ℕ) :
    l.foldl (fun g x => Nat.gcd g (f x)) g0 ∣ g0 ∧
      ∀ x ∈ l, l.foldl (fun g x => Nat.gcd g (f x)) g0 ∣ f x := by
  induction l generalizing g0 with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.gcd g0 (f x))
    refine ⟨h1.trans (Nat.gcd_dvd_left _ _), fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1.trans (Nat.gcd_dvd_right _ _)
    · exact h2 y hy

/-- Every coefficient is an integer multiple of `rg`. -/
theorem rg_dvd {qs : List ℚ} {q : ℚ} (h : q ∈ qs) : ∃ z : ℤ, q = z * rg qs := by
  have hg : gOf qs ∣ (q.num * ((dOf qs / q.den : ℕ) : ℤ)).natAbs :=
    (foldl_gcd_dvd (fun q : ℚ => (q.num * ((dOf qs / q.den : ℕ) : ℤ)).natAbs) qs 0).2 q h
  obtain ⟨w, hw⟩ := Int.natAbs_dvd_natAbs.1 (by rw [Int.natAbs_natCast]; exact hg :
    (gOf qs : ℤ).natAbs ∣ (q.num * ((dOf qs / q.den : ℕ) : ℤ)).natAbs)
  refine ⟨w, ?_⟩
  have hd : (dOf qs : ℚ) ≠ 0 := by exact_mod_cast (dOf_pos qs).ne'
  have e := num_mul_eq h
  rw [hw] at e
  push_cast at e
  rw [rg]; field_simp; linear_combination e.symm

/-- `rg` is an integer multiple of every common divisor. -/
theorem dvd_rg {qs : List ℚ} {r : ℚ} (h : ∀ q ∈ qs, ∃ z : ℤ, q = z * r) :
    ∃ z : ℤ, rg qs = z * r := by
  have hd : (dOf qs : ℚ) ≠ 0 := by exact_mod_cast (dOf_pos qs).ne'
  suffices ∀ (l : List ℚ) (g0 : ℕ), (∀ q ∈ l, q ∈ qs) → (∃ z : ℤ, (g0 : ℚ) / dOf qs = z * r) →
      ∃ z : ℤ, ((l.foldl (fun g q => Nat.gcd g (q.num * ((dOf qs / q.den : ℕ) : ℤ)).natAbs)
        g0 : ℕ) : ℚ) / dOf qs = z * r from
    this qs 0 (fun _ h => h) ⟨0, by simp⟩
  intro l
  induction l with
  | nil => intro g0 _ h; simpa using h
  | cons q l ih =>
    intro g0 hl ⟨z0, hz0⟩
    apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hq := hl q (List.mem_cons_self ..)
    obtain ⟨zq, hzq⟩ := h q hq
    set a := q.num * ((dOf qs / q.den : ℕ) : ℤ)
    have ha : (a : ℚ) = q * dOf qs := num_mul_eq hq
    have e := Nat.gcd_eq_gcd_ab g0 a.natAbs
    have habs : ((a.natAbs : ℤ) : ℚ) = (a.sign : ℚ) * a := by
      rw [Int.natCast_natAbs, ← Int.sign_mul_self_eq_abs]; push_cast; ring
    refine ⟨z0 * g0.gcdA a.natAbs + a.sign * zq * g0.gcdB a.natAbs, ?_⟩
    have e' : ((Nat.gcd g0 a.natAbs : ℕ) : ℚ) = (g0 : ℚ) * g0.gcdA a.natAbs
        + ((a.natAbs : ℤ) : ℚ) * g0.gcdB a.natAbs := by exact_mod_cast e
    rw [e', habs, ha, add_div]
    have : (g0 : ℚ) = z0 * r * dOf qs := by field_simp at hz0; linear_combination hz0
    rw [this, hzq]; push_cast; field_simp

theorem rg_nonneg (qs : List ℚ) : 0 ≤ rg qs := by unfold rg; positivity

theorem rg_eq_zero {qs : List ℚ} (h : rg qs = 0) : ∀ q ∈ qs, q = 0 := by
  intro q hq
  obtain ⟨z, hz⟩ := rg_dvd hq
  rw [hz, h, mul_zero]

theorem rg_ne_zero {qs : List ℚ} {q : ℚ} (hq : q ∈ qs) (h0 : q ≠ 0) : rg qs ≠ 0 :=
  fun h => h0 (rg_eq_zero h q hq)

/-- `rg` is homogeneous. -/
theorem rg_smul (k : ℚ) (hk : k ≠ 0) (qs : List ℚ) : rg (qs.map (k * ·)) = |k| * rg qs := by
  by_cases hz : ∀ q ∈ qs, q = 0
  · have h1 : ∀ q ∈ qs.map (k * ·), q = 0 := by
      intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq; simp [hz x hx]
    have e1 : rg (qs.map (k * ·)) = 0 := by
      obtain ⟨z, hz'⟩ := dvd_rg (qs := qs.map (k * ·)) (r := 0) (fun q hq => ⟨0, by simp [h1 q hq]⟩)
      simpa using hz'
    have e2 : rg qs = 0 := by
      obtain ⟨z, hz'⟩ := dvd_rg (qs := qs) (r := 0) (fun q hq => ⟨0, by simp [hz q hq]⟩)
      simpa using hz'
    rw [e1, e2, mul_zero]
  push Not at hz
  obtain ⟨q0, hq0, hq00⟩ := hz
  have hp : 0 < rg qs := lt_of_le_of_ne (rg_nonneg _) (rg_ne_zero hq0 hq00).symm
  have hkq : k * q0 ∈ qs.map (k * ·) := List.mem_map_of_mem hq0
  have hp' : 0 < rg (qs.map (k * ·)) :=
    lt_of_le_of_ne (rg_nonneg _) (rg_ne_zero hkq (mul_ne_zero hk hq00)).symm
  have hka : 0 < |k| := abs_pos.2 hk
  -- `|k| · rg qs` divides `k · qs`
  obtain ⟨z1, h1⟩ := dvd_rg (qs := qs.map (k * ·)) (r := |k| * rg qs) (by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨z, hz⟩ := rg_dvd hx
    refine ⟨z * Int.sign (k.num), ?_⟩
    rw [hz]
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · rw [abs_of_neg hneg, Int.sign_eq_neg_one_of_neg (Rat.num_neg.2 hneg)]; push_cast; ring
    · rw [abs_of_pos hpos, Int.sign_eq_one_of_pos (Rat.num_pos.2 hpos)]; push_cast; ring)
  -- `rg (k · qs) / |k|` divides `qs`
  obtain ⟨z2, h2⟩ := dvd_rg (qs := qs) (r := rg (qs.map (k * ·)) / |k|) (by
    intro q hq
    obtain ⟨z, hz⟩ := rg_dvd (List.mem_map_of_mem (f := (k * ·)) hq)
    refine ⟨z * Int.sign (k.num), ?_⟩
    have hk' : q = (k * q) / k := by field_simp
    rw [hk', hz]
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · rw [abs_of_neg hneg, Int.sign_eq_neg_one_of_neg (Rat.num_neg.2 hneg)]; push_cast
      field_simp
    · rw [abs_of_pos hpos, Int.sign_eq_one_of_pos (Rat.num_pos.2 hpos)]; push_cast
      field_simp)
  -- so `z1 * z2 = 1` with both positive
  have hz1 : (0 : ℚ) < z1 := by
    have hm := mul_pos hka hp
    by_contra hneg
    have : (z1 : ℚ) * (|k| * rg qs) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hm.le
    linarith
  have hz12 : (z1 : ℚ) * z2 = 1 := by
    have e : rg qs = z2 * ((z1 * (|k| * rg qs)) / |k|) := by rw [← h1]; exact h2
    field_simp at e
    linear_combination -e
  have hz1' : z1 = 1 := by
    have h1z : (1 : ℤ) ≤ z1 := by exact_mod_cast (show (0:ℚ) < z1 from hz1)
    have hz12' : z1 * z2 = 1 := by exact_mod_cast hz12
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hz12' with h | h
    · exact h
    · omega
  rw [h1, hz1']; simp

theorem qsOf_smul (k : ℚ) (hk : k ≠ 0) (c0 : ℚ) (ts : List (Tree × ℚ)) :
    qsOf (k * c0) (ts.map fun x => (x.1, k * x.2)) = (qsOf c0 ts).map (k * ·) := by
  unfold qsOf
  by_cases h0 : c0 = 0 <;> simp [h0, hk, List.map_map, Function.comp_def]

/-- `contentOf` is homogeneous, for a nonempty sum whose first coefficient is not `0`. -/
theorem contentOf_smul (k : ℚ) (hk : k ≠ 0) (c0 : ℚ) (m : Tree) (c : ℚ) (hc : c ≠ 0)
    (ts : List (Tree × ℚ)) :
    contentOf (k * c0) (((m, c) :: ts).map fun x => (x.1, k * x.2))
      = k * contentOf c0 ((m, c) :: ts) := by
  rw [contentOf_eq, contentOf_eq, qsOf_smul k hk, rg_smul k hk]
  simp only [List.map_cons, List.headD_cons]
  rcases lt_or_gt_of_ne hk with hk' | hk' <;>
  [rw [abs_of_neg hk']; rw [abs_of_pos hk']] <;>
  by_cases h2 : c < 0 <;> by_cases h1 : k * c < 0 <;> simp only [h1, h2, ↓reduceIte] <;>
  first | ring1 | (exfalso; rcases lt_or_gt_of_ne hc with hc' | hc' <;> nlinarith)

/-- Two primitive coefficient lists that are multiples of each other are equal. -/
theorem prim_unique {k c0 c : ℚ} {m : Tree} {ts : List (Tree × ℚ)} (hc : c ≠ 0)
    (h1 : contentOf c0 ((m, c) :: ts) = 1)
    (h2 : contentOf (k * c0) (((m, c) :: ts).map fun x => (x.1, k * x.2)) = 1) : k = 1 := by
  by_cases hk : k = 0
  · subst hk
    have hz : rg (qsOf (0 * c0) (((m, c) :: ts).map fun x => (x.1, 0 * x.2))) = 0 := by
      obtain ⟨z, hz⟩ := dvd_rg (r := 0) (qs := qsOf (0 * c0) (((m, c) :: ts).map
        fun x => (x.1, 0 * x.2))) (fun q hq => ⟨0, by
          simp only [qsOf, zero_mul, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil,
            List.map_map, List.mem_map] at hq
          obtain ⟨_, _, rfl⟩ := hq; simp⟩)
      simpa using hz
    rw [contentOf_eq, hz] at h2; simp at h2
  rw [contentOf_smul k hk c0 m c hc ts, h1, mul_one] at h2; exact h2

/-! ## `rb` is injective on values whose atoms are not variables -/

/-- An atom that `rb` can be read back from: not a variable in disguise. -/
def PA : Atom → Prop
  | .inl _ => True
  | .inr τ => ∀ a, τ ≠ .var a

/-- Every atom of every monomial is `PA`. -/
def PG (v : V) : Prop := ∀ m ∈ v.support, ∀ a ∈ m, PA a

theorem pg_of_support {u v : V} (h : u.support ⊆ v.support) (hv : PG v) : PG u :=
  fun m hm => hv m (h hm)

theorem pg_cst (c : ℚ) : PG (cst c) := by
  intro m hm a ha
  have := isConst_cst c hm
  rw [Finset.mem_singleton] at this; subst this; simp at ha

theorem pg_zero : PG 0 := by intro m hm; simp at hm

theorem pg_add {u v : V} (hu : PG u) (hv : PG v) : PG (u + v) := by
  intro m hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
  · exact hu m h
  · exact hv m h

theorem pg_neg {v : V} (hv : PG v) : PG (-v) := by
  intro m hm; rw [Finsupp.support_neg] at hm; exact hv m hm

theorem pg_sub {u v : V} (hu : PG u) (hv : PG v) : PG (u - v) := by
  rw [sub_eq_add_neg]; exact pg_add hu (pg_neg hv)

theorem pg_smul (c : ℚ) {v : V} (hv : PG v) : PG (c • v) :=
  pg_of_support Finsupp.support_smul hv

theorem pg_single {m : Multiset Atom} {c : ℚ} (h : ∀ a ∈ m, PA a) : PG (Finsupp.single m c) := by
  intro m' hm'
  have := Finsupp.support_single_subset hm'
  rw [Finset.mem_singleton] at this; subst this; exact h

/-- `rb` of a value is a sum, never a variable. -/
theorem rb_ne_var (v : V) (a : String) : rb v ≠ .var a := by
  unfold rb
  cases (v.support.toList.map fun m => Term.mul (.num (v m)) (monoT m)) <;> simp

theorem pg_mono {v : V} (hv : PG v) : ∀ a ∈ (mono v).2, PA a := by
  unfold mono
  split_ifs with h
  · exact hv _ (Finsupp.mem_support_iff.2 (Finsupp.support_eq_singleton.1 h.choose_spec).1)
  · intro a ha
    rw [Multiset.mem_singleton] at ha; subst ha
    exact rb_ne_var _

theorem pg_mulV {u v : V} (hu : PG u) (hv : PG v) : PG (mulV u v) := by
  unfold mulV
  split_ifs with h1 h2
  · exact pg_smul _ hv
  · exact pg_smul _ hu
  · refine pg_single fun a ha => ?_
    rcases Multiset.mem_add.1 ha with ha | ha
    · exact pg_mono hu a ha
    · exact pg_mono hv a ha

theorem pg_powV {v : V} (hv : PG v) (k : ℕ) : PG (powV v k) := by
  unfold powV
  split_ifs with h0 h1 h2
  · exact pg_cst _
  · exact hv
  · exact pg_cst _
  · exact pg_single fun a ha => pg_mono hv a (Multiset.mem_of_mem_nsmul ha)

theorem pg_divV {u w : V} (hu : PG u) : PG (divV u w) := by
  unfold divV
  split_ifs
  · exact hu
  · exact pg_cst _
  · exact pg_single (by intro a ha; rw [Multiset.mem_singleton] at ha; subst ha; intro b; simp)

theorem pg_zpowV {u : V} (hu : PG u) (n : ℤ) : PG (zpowV n u) := by
  unfold zpowV
  split_ifs
  · exact pg_powV hu _
  · exact pg_cst _
  · exact pg_single (by intro a ha; rw [Multiset.mem_singleton] at ha; subst ha; intro b; simp)

theorem foldr_mul_inj : ∀ {l1 l2 : List Term},
    l1.foldr Term.mul (Term.num 1) = l2.foldr Term.mul (Term.num 1) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.foldr_cons, Term.mul.injEq] at h
    rw [h.1, foldr_mul_inj h.2]

theorem foldr_add_inj : ∀ {l1 l2 : List Term},
    l1.foldr Term.add (Term.num 0) = l2.foldr Term.add (Term.num 0) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.foldr_cons, Term.add.injEq] at h
    rw [h.1, foldr_add_inj h.2]

theorem atomT_inj {a b : Atom} (ha : PA a) (hb : PA b) (h : atomT a = atomT b) : a = b := by
  rcases a with a | τ <;> rcases b with b | σ <;> simp only [atomT] at h
  · rw [Term.var.injEq] at h; rw [h]
  · exact absurd h.symm (hb a)
  · exact absurd h (ha b)
  · rw [h]

theorem map_inj_on {α β : Type*} (f : α → β) (P : α → Prop)
    (hf : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ {l1 l2 : List α}, (∀ a ∈ l1, P a) → (∀ a ∈ l2, P a) → l1.map f = l2.map f → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l1, b :: l2, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b (h1 a (by simp)) (h2 b (by simp)) h.1,
      map_inj_on f P hf (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h.2]

theorem monoT_inj {m1 m2 : Multiset Atom} (h1 : ∀ a ∈ m1, PA a) (h2 : ∀ a ∈ m2, PA a)
    (h : monoT m1 = monoT m2) : m1 = m2 := by
  unfold monoT at h
  have e := map_inj_on atomT PA (fun a b ha hb => atomT_inj ha hb)
    (fun a ha => h1 a (Multiset.mem_toList.1 ha)) (fun a ha => h2 a (Multiset.mem_toList.1 ha))
    (foldr_mul_inj h)
  rw [← Multiset.coe_toList m1, ← Multiset.coe_toList m2, e]

/-- `rb` is injective on values whose atoms are `PA`. -/
theorem rb_inj {u v : V} (hu : PG u) (hv : PG v) (h : rb u = rb v) : u = v := by
  unfold rb at h
  have e := foldr_add_inj h
  have key : ∀ (l1 l2 : List (Multiset Atom)), (∀ m ∈ l1, m ∈ u.support) →
      (∀ m ∈ l2, m ∈ v.support) →
      l1.map (fun m => Term.mul (.num (u m)) (monoT m))
        = l2.map (fun m => Term.mul (.num (v m)) (monoT m)) →
      l1 = l2 ∧ ∀ m ∈ l1, u m = v m := by
    intro l1
    induction l1 with
    | nil => intro l2 _ _ h; cases l2 <;> simp_all
    | cons m l1 ih =>
      intro l2 h1 h2 h
      cases l2 with
      | nil => simp at h
      | cons m' l2 =>
        simp only [List.map_cons, List.cons.injEq, Term.mul.injEq, Term.num.injEq] at h
        have hm : m = m' := monoT_inj (hu m (h1 m (by simp))) (hv m' (h2 m' (by simp))) h.1.2
        subst hm
        obtain ⟨r1, r2⟩ := ih l2 (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h.2
        refine ⟨by rw [r1], ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h.1.1
        · exact r2 x hx
  obtain ⟨l, hl⟩ := key _ _ (fun m hm => Finset.mem_toList.1 hm) (fun m hm => Finset.mem_toList.1 hm) e
  have hs : u.support = v.support := by
    ext m; rw [← Finset.mem_toList, ← Finset.mem_toList, l]
  ext m
  by_cases hm : m ∈ u.support
  · exact hl m (Finset.mem_toList.2 hm)
  · have hm' : m ∉ v.support := hs ▸ hm
    rw [Finsupp.notMem_support_iff.1 hm, Finsupp.notMem_support_iff.1 hm']

/-! ## Normal-form trees

A normal form is a numeral or a sum `sumT c0 L`: a constant and terms `c·m`, where each
monomial `m` is given by its factors `M` (bases with positive exponents, `monoTree M`). The
bases are atoms (symbols, quotients, powers with a negative exponent) or primitive sums.
`NF n k t` says that `t` is a normal form (`k = false`) or a base (`k = true`) whose bases are
built in at most `n` levels; the level makes the canonicity proof an induction on `n`. -/

theorem pg_rdV (t : Tree) : PG (rdV t) := by
  induction t using rd.induct with
  | case1 t h => rw [rdV_num h]; exact pg_cst _
  | case2 s h => rw [rdV, rd, ite_false' (by simpa using h)]; exact pg_single (by simp [PA])
  | case3 a h iha => rw [rdV, rd, ite_false' (by simpa using h)]; exact iha
  | case4 a b tail h iha ihb => rw [rdV, rd, ite_false' (by simpa using h)]; exact pg_add iha ihb
  | case5 a b h iha ihb => rw [rdV, rd, ite_false' (by simpa using h)]; exact pg_sub iha ihb
  | case6 a tail ht h iha =>
    rw [rdV, rd, ite_false' (by simpa using h)]
    · exact pg_neg iha
    · exact ht
  | case7 a b h iha ihb => rw [rdV, rd, ite_false' (by simpa using h)]; exact pg_mulV iha ihb
  | case8 a b h iha ihb => rw [rdV, rd, ite_false' (by simpa using h)]; exact pg_divV iha
  | case9 b e k he hk h ihb =>
    rw [rdV, rd, ite_false' (by simpa using h)]; simp only [he, hk, ↓reduceIte]
    exact pg_powV ihb _
  | case10 b e k he hk h ihb =>
    rw [rdV, rd, ite_false' (by simpa using h)]; simp only [he, hk, ↓reduceIte]
    exact pg_zpowV ihb _
  | case11 b e he h => rw [rdV, rd, ite_false' (by simpa using h)]; simp only [he]; exact pg_zero
  | case12 t h h1 h2 h3 h4 h5 h6 h7 h8 =>
    rw [rdV, rd, ite_false' (by simpa using h)]
    all_goals first | exact pg_zero | simp_all

/-- The tree of a monomial: its factors, sorted. -/
noncomputable def monoTree (M : List (Tree × ℕ)) : Tree := prodBuild 1 (castL M)

/-- The tree of a term `c·m` of a sum, without its sign. -/
noncomputable def termT (M : List (Tree × ℕ)) (c : ℚ) : Tree := prodBuild |c| (castL M)

/-- The tree of a sum: `sumOf` of its terms. -/
noncomputable def sumT (c0 : ℚ) (L : List (List (Tree × ℕ) × ℚ)) : Tree :=
  sumOf c0 (L.map fun p => (termT p.1 p.2, p.2))

/-- The terms of a sum as `lfac` returns them. -/
noncomputable def keysL (L : List (List (Tree × ℕ) × ℚ)) : List (Tree × ℚ) :=
  L.map fun p => (monoTree p.1, p.2)

/-- The factors of a monomial: not empty, distinct bases, positive exponents, and not a single
sum (which would be a sum, not a monomial). -/
def MonoOK (M : List (Tree × ℕ)) : Prop :=
  M ≠ [] ∧ (M.map (·.1)).Nodup ∧ (∀ f ∈ M, f.2 ≠ 0) ∧ ∀ b, M = [(b, 1)] → isSum b = false

/-- The terms of a sum: monomials strictly increasing, coefficients not `0`. -/
def SumOK (L : List (List (Tree × ℕ) × ℚ)) : Prop :=
  (L.map fun p => monoTree p.1).Pairwise (fun a b => lt a b = true) ∧
    ∀ p ∈ L, p.2 ≠ 0 ∧ MonoOK p.1

/-- Normal forms (`false`) and bases (`true`), with bases built in at most `n` levels. -/
inductive NF : ℕ → Bool → Tree → Prop
  | num (n : ℕ) (q : ℚ) : NF n false (numNode q)
  | sym (n : ℕ) (s : String) : NF n true (sym s)
  | div {n : ℕ} {x y : Tree} : NF n false x → NF n false y → ¬ (isNum x = true ∧ isNum y = true) →
      lit y 1 = false → NF (n + 1) true (arith "/" [x, y])
  | pow {n : ℕ} {x : Tree} {e : ℤ} : NF n false x → isNum x = false → e < 0 →
      NF (n + 1) true (arith "^" [x, intNode e])
  | sum {n : ℕ} (c0 : ℚ) (L : List (List (Tree × ℕ) × ℚ)) : SumOK L →
      (∀ p ∈ L, ∀ f ∈ p.1, NF n true f.1) → L ≠ [] → NF (n + 1) false (sumT c0 L)
  | psum {n : ℕ} (c0 : ℚ) (L : List (List (Tree × ℕ) × ℚ)) : SumOK L →
      (∀ p ∈ L, ∀ f ∈ p.1, NF n true f.1) → 2 ≤ L.length + (if c0 = 0 then 0 else 1) →
      contentOf c0 (keysL L) = 1 → NF (n + 1) true (sumT c0 L)

theorem NF.mono {n k t} (h : NF n k t) : NF (n + 1) k t := by
  induction h with
  | num n q => exact .num _ q
  | sym n s => exact .sym _ s
  | div _ _ h1 h2 ih1 ih2 => exact .div ih1 ih2 h1 h2
  | pow _ h1 h2 ih => exact .pow ih h1 h2
  | sum c0 L h1 _ h3 ih => exact .sum c0 L h1 ih h3
  | psum c0 L h1 _ h3 h4 ih => exact .psum c0 L h1 ih h3 h4

theorem NF.le {n m k t} (h : NF n k t) (hm : n ≤ m) : NF m k t := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.mono

/-! ### Reading sums and monomials -/

theorem sortLt_eq_of_perm {l1 l2 : List Tree} (h : l1.Perm l2) : sortLt l1 = sortLt l2 := by
  rw [RingMirror.sortLt_eq, RingMirror.sortLt_eq]
  exact RingMirror.eq_of_perm_sorted
    (((RingMirror.foldr_insBy_perm id l1).trans h).trans (RingMirror.foldr_insBy_perm id l2).symm)
    (RingMirror.foldr_insBy_sorted id l1) (RingMirror.foldr_insBy_sorted id l2)

/-- `mergeN` keeps a list with distinct bases and positive exponents. -/
theorem mergeN_self {M : List (Tree × ℕ)} (hk : (M.map (·.1)).Nodup) (he : ∀ f ∈ M, f.2 ≠ 0) :
    RingMirror.mergeN M = M := by
  have key : ∀ (L acc : List (Tree × ℕ)), (acc.map (·.1) ++ L.map (·.1)).Nodup →
      L.foldl (fun acc x => RingMirror.mins id x acc) acc = acc ++ L := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      intro acc h
      have hx : x.1 ∉ acc.map (·.1) := by
        intro hm; rw [List.nodup_append] at h
        exact h.2.2 _ hm _ (by simp) rfl
      have hm : RingMirror.mins id x acc = acc ++ [x] := by
        clear h ih
        induction acc with
        | nil => rfl
        | cons y acc ih2 =>
          simp only [List.map_cons, List.mem_cons, not_or] at hx
          simp only [RingMirror.mins, id, Ne.symm hx.1, ↓reduceIte, List.cons_append,
            ih2 hx.2]
      simp only [List.foldl_cons, hm]
      rw [ih _ (by simpa using h)]; simp
  unfold RingMirror.mergeN
  rw [key M [] (by simpa using hk), List.nil_append, List.filter_eq_self]
  intro x hx; simpa using he x hx

/-- `prodBuild` depends only on the factors, not their order. -/
theorem prodBuild_perm (c : ℚ) {M1 M2 : List (Tree × ℕ)} (h : M1.Perm M2)
    (hk : (M1.map (·.1)).Nodup) (he : ∀ f ∈ M1, f.2 ≠ 0) :
    prodBuild c (castL M1) = prodBuild c (castL M2) := by
  have hk2 : (M2.map (·.1)).Nodup := (h.map _).nodup_iff.1 hk
  have he2 : ∀ f ∈ M2, f.2 ≠ 0 := fun f hf => he f (h.symm.subset hf)
  unfold prodBuild
  simp only [mergeF_castL, mergeN_self hk he, mergeN_self hk2 he2]
  have hp : ∀ (q : Tree × ℤ → Bool), ((castL M1).filter q).Perm ((castL M2).filter q) :=
    fun q => (h.map _).filter q
  rw [sortLt_eq_of_perm ((hp _).map _), sortLt_eq_of_perm ((hp _).map _)]

theorem rdV_prodBuild (c : ℚ) (M : List (Tree × ℕ)) :
    rdV (prodBuild c (castL M)) = c • fprod atomsV M := rd_prodBuild c M

theorem rdV_sumT (c0 : ℚ) (L : List (List (Tree × ℕ) × ℚ)) :
    rdV (sumT c0 L) = c0 • (1 : W) + (L.map fun p => p.2 • fprod atomsV p.1).sum := by
  unfold sumT
  rw [rdV, rd_sumOf]
  congr 1
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, sv, termT]
  rw [← rdV, rdV_prodBuild]
  split_ifs with h
  · rw [abs_of_pos h]
  · rw [abs_of_nonpos (le_of_not_gt h), neg_smul, neg_neg]

/-! ### Monomials as values -/

/-- The reading as an element of `V`. -/
noncomputable def rv (t : Tree) : V := rdV t

/-- A product of factors as an element of `V`. -/
noncomputable def fpV (M : List (Tree × ℕ)) : V := (show W from fprod atomsV M)

/-- The coefficient and the atom a base contributes to a monomial. -/
noncomputable def kap (b : Tree) : ℚ := (mono (rv b)).1
noncomputable def bet (b : Tree) : Multiset Atom := (mono (rv b)).2

/-- The atoms of a monomial, and its coefficient. -/
noncomputable def muM (M : List (Tree × ℕ)) : Multiset Atom := (M.map fun f => f.2 • bet f.1).sum
noncomputable def kapM (M : List (Tree × ℕ)) : ℚ := (M.map fun f => kap f.1 ^ f.2).prod

/-- What canonicity needs of a base: its value is not constant, it contributes one atom, and
an atom (not a sum) is that atom. -/
def BaseOK (b : Tree) : Prop :=
  ¬ IsConst (rv b) ∧ (∃ a, bet b = {a} ∧ PA a) ∧
    (isSum b = false → rv b = Finsupp.single (bet b) (kap b))

theorem fpV_cons (b : Tree) (e : ℕ) (M : List (Tree × ℕ)) :
    fpV ((b, e) :: M) = mulV (powV (rv b) e) (fpV M) := by
  show (fprod atomsV ((b, e) :: M) : W) = _
  simp only [fprod, List.map_cons, List.prod_cons]; rfl

theorem fpV_nil : fpV [] = cst 1 := by
  show (fprod atomsV [] : W) = _
  simp only [fprod, List.map_nil, List.prod_nil]; rfl

theorem fpV_mono {M : List (Tree × ℕ)} (hM : M ≠ []) (he : ∀ f ∈ M, f.2 ≠ 0)
    (hb : ∀ f ∈ M, BaseOK f.1) : ¬ IsConst (fpV M) ∧ mono (fpV M) = (kapM M, muM M) := by
  induction M with
  | nil => exact absurd rfl hM
  | cons f M ih =>
    obtain ⟨b, e⟩ := f
    have hb0 : ¬ IsConst (rv b) := (hb (b, e) (by simp)).1
    have hp := powV_nonconst hb0 (he (b, e) (by simp))
    rw [fpV_cons]
    by_cases hM' : M = []
    · subst hM'
      rw [fpV_nil, mulV_cst_right, one_smul]
      refine ⟨hp.1, ?_⟩
      rw [hp.2]; simp [kapM, muM, kap, bet]
    obtain ⟨h1, h2⟩ := ih hM' (fun f hf => he f (by simp [hf])) (fun f hf => hb f (by simp [hf]))
    obtain ⟨n1, n2⟩ := mulV_nonconst' hp.1 h1
    refine ⟨n1, ?_⟩
    rw [n2, hp.2, h2]
    simp [kapM, muM, kap, bet]

theorem fpV_single {M : List (Tree × ℕ)} (hM : MonoOK M) (hb : ∀ f ∈ M, BaseOK f.1) :
    fpV M = Finsupp.single (muM M) (kapM M) := by
  obtain ⟨hne, _, he, hs⟩ := hM
  rcases M with _ | ⟨⟨b, e⟩, _ | ⟨f, M⟩⟩
  · exact absurd rfl hne
  · have hb' : BaseOK b := hb (b, e) (by simp)
    rw [fpV_cons, fpV_nil, mulV_cst_right, one_smul]
    by_cases he1 : e = 1
    · subst he1
      rw [powV_one, hb'.2.2 (hs b rfl)]; simp [kapM, muM]
    · have he2 : 2 ≤ e := by have := he (b, e) (by simp); omega
      rw [powV_eq hb'.1 he2]; simp [kapM, muM, kap, bet]
  · have hb' : BaseOK b := hb (b, e) (by simp)
    have hp := powV_nonconst hb'.1 (he (b, e) (by simp))
    obtain ⟨h1, h2⟩ := fpV_mono (M := f :: M) (by simp) (fun g hg => he g (by simp [hg]))
      (fun g hg => hb g (by simp [hg]))
    rw [fpV_cons, mulV_nonconst hp.1 h1, hp.2, h2]
    simp [kapM, muM, kap, bet]

theorem kapM_ne {M : List (Tree × ℕ)} (hb : ∀ f ∈ M, BaseOK f.1) : kapM M ≠ 0 := by
  unfold kapM
  induction M with
  | nil => simp
  | cons f M ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (pow_ne_zero _ (mono_ne (hb f (by simp)).1).1)
      (ih fun g hg => hb g (by simp [hg]))

theorem muM_ne {M : List (Tree × ℕ)} (hM : M ≠ []) (he : ∀ f ∈ M, f.2 ≠ 0)
    (hb : ∀ f ∈ M, BaseOK f.1) : muM M ≠ 0 := by
  rcases M with _ | ⟨⟨b, e⟩, M⟩
  · exact absurd rfl hM
  · obtain ⟨a, ha, _⟩ := (hb (b, e) (by simp)).2.1
    simp only [muM, List.map_cons, List.sum_cons, ne_eq, add_eq_zero, not_and]
    intro h; rw [ha] at h
    have := congrArg Multiset.card h
    simp only [Multiset.card_nsmul, Multiset.card_singleton, mul_one, Multiset.card_zero] at this
    exact absurd this (he (b, e) (by simp))

end FricasSymbolic.NestedCanon

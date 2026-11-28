import FricasSymbolic.Flat
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Part 3, R5: the rung `field` is the field of rational functions

Plan §5.2 and §5.7; spec §2.3 (decision 0014). The rung `field` has every group of the
ladder: part 1's `identities`, `numerals`, `associativity`, and `commutativity`, `linear`,
`powers`, `quotients`, `ring`, `field` (`field` has no rule of its own). Atoms are the
variables. A term belongs to the rung's fragment when its value in

  `FF := FractionRing (MvPolynomial String ℚ)`, the field `ℚ(x, y, …)`,

with each variable sent to itself, is defined: no division by, and no negative power of,
an expression whose value is `0`. `FieldEq` is equality by steps of the rules between
defined terms, the `=_A` of spec §2.3.

* "→" (`FieldEq.val`): every step between defined terms keeps the value. This is E1, read
  in `FF`.
* "←": the defined terms modulo the rules form a commutative ring `QF`, a `ℚ`-algebra by
  the numerals. `MvPolynomial.aeval` maps the polynomial ring into it. Every nonzero
  polynomial maps to a unit: its class has a representative `t` with nonzero value, and
  `t · t^(-1)` reduces to `1` by steps between defined terms. So the map extends to `FF`
  (`IsLocalization.lift`), and by induction on terms it sends `φ t` to the class of `t`.

`R5`: two defined terms are equal under the rules exactly when they have the same rational
function. `R6_field`: every defined term equals a read-back of its value; the read-back
here is chosen, not computed (the Spad normaliser's own read-back is the mirror of plan
§5.3, still to do). `R5_zero_ne_one`: steps through undefined terms are excluded, and
`0 ≠ 1`; over all terms the rules of `quotients` alone already prove `0 = 1`
(`Flat.M5_collapse`).
-/

namespace FricasSymbolic.Field

open Term Flat MvPolynomial

/-- The rung `field`: `identities`, `numerals`, `associativity` of part 1. -/
def fieldA : Ax := { id := true, num := true, assoc := true }

/-- The ladder's groups of the rung `field`: all of them. -/
def fieldG (_ : Group) : Prop := True

/-- The free algebra of the rung: the field of rational functions over `ℚ`. -/
abbrev FF := FractionRing (MvPolynomial String ℚ)

instance : CharZero FF := ⟨fun m n h => by
  have h' : algebraMap ℚ FF m = algebraMap ℚ FF n := by simpa [map_natCast] using h
  exact_mod_cast (algebraMap ℚ FF).injective h'⟩

noncomputable instance : DecidableEq FF := Classical.decEq _

/-- Each variable is sent to itself. -/
noncomputable def ρF (a : String) : FF := algebraMap (MvPolynomial String ℚ) FF (X a)

/-- The value of a term in `ℚ(x, y, …)`; `none` where it divides by zero. -/
noncomputable def phiF (t : Term) : Option FF := t.eval ρF

/-- The fragment: the defined terms. -/
abbrev DF (t : Term) : Prop := ∃ v, phiF t = some v

/-- Equality of defined terms under the rules of the rung `field` (spec §2.3). -/
abbrev FieldEq := FEquiv fieldA fieldG DF

/-! ### "→": steps between defined terms keep the value -/

theorem phiF_step {s t : Term} (h : GStep fieldA fieldG s t) (hs : DF s) : phiF t = phiF s := by
  obtain ⟨v, hv⟩ := hs
  rw [hv]; exact E1_step h FF ρF v hv

theorem DF_step {s t : Term} (h : GStep fieldA fieldG s t) (hs : DF s) : DF t := by
  obtain ⟨v, hv⟩ := hs; exact ⟨v, (phiF_step h ⟨v, hv⟩).trans hv⟩

theorem FieldEq.val {s t : Term} (h : FieldEq s t) : phiF s = phiF t :=
  FEquiv.invariant phiF (fun _ _ h hs _ => (phiF_step h hs).symm) h

/-! ### The fragment -/

@[simp] theorem phiF_num (q : ℚ) : phiF (.num q) = some (q : FF) := rfl
@[simp] theorem phiF_var (a : String) : phiF (.var a) = some (ρF a) := rfl

theorem phiF_add {a b : Term} {v : FF} :
    phiF (.add a b) = some v ↔ ∃ x y, phiF a = some x ∧ phiF b = some y ∧ x + y = v :=
  eval_add ρF
theorem phiF_sub {a b : Term} {v : FF} :
    phiF (.sub a b) = some v ↔ ∃ x y, phiF a = some x ∧ phiF b = some y ∧ x - y = v :=
  eval_sub ρF
theorem phiF_mul {a b : Term} {v : FF} :
    phiF (.mul a b) = some v ↔ ∃ x y, phiF a = some x ∧ phiF b = some y ∧ x * y = v :=
  eval_mul ρF
theorem phiF_neg {a : Term} {v : FF} :
    phiF (.neg a) = some v ↔ ∃ x, phiF a = some x ∧ -x = v :=
  eval_neg ρF
theorem phiF_div {a b : Term} {v : FF} :
    phiF (.div a b) = some v ↔ ∃ x y, phiF a = some x ∧ phiF b = some y ∧ y ≠ 0 ∧ x / y = v :=
  eval_div ρF
theorem phiF_pow {a : Term} {n : ℤ} {v : FF} :
    phiF (.pow a n) = some v ↔ ∃ x, phiF a = some x ∧ ¬ (x = 0 ∧ n < 0) ∧ x ^ n = v :=
  eval_pow ρF

theorem DF_num (q : ℚ) : DF (.num q) := ⟨_, rfl⟩
theorem DF_var (a : String) : DF (.var a) := ⟨_, rfl⟩

theorem DF_add_iff {a b : Term} : DF (.add a b) ↔ DF a ∧ DF b := by
  constructor
  · rintro ⟨v, hv⟩; obtain ⟨x, y, hx, hy, -⟩ := phiF_add.1 hv; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x + y, phiF_add.2 ⟨x, y, hx, hy, rfl⟩⟩
theorem DF_sub_iff {a b : Term} : DF (.sub a b) ↔ DF a ∧ DF b := by
  constructor
  · rintro ⟨v, hv⟩; obtain ⟨x, y, hx, hy, -⟩ := phiF_sub.1 hv; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x - y, phiF_sub.2 ⟨x, y, hx, hy, rfl⟩⟩
theorem DF_mul_iff {a b : Term} : DF (.mul a b) ↔ DF a ∧ DF b := by
  constructor
  · rintro ⟨v, hv⟩; obtain ⟨x, y, hx, hy, -⟩ := phiF_mul.1 hv; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x * y, phiF_mul.2 ⟨x, y, hx, hy, rfl⟩⟩
theorem DF_neg_iff {a : Term} : DF (.neg a) ↔ DF a := by
  constructor
  · rintro ⟨v, hv⟩; obtain ⟨x, hx, -⟩ := phiF_neg.1 hv; exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩; exact ⟨-x, phiF_neg.2 ⟨x, hx, rfl⟩⟩

theorem DF_pow {a : Term} {x : FF} (ha : phiF a = some x) {n : ℤ} (h : ¬ (x = 0 ∧ n < 0)) :
    DF (.pow a n) := ⟨x ^ n, phiF_pow.2 ⟨x, ha, h, rfl⟩⟩

theorem DF_pow_nat {a : Term} (ha : DF a) (k : ℕ) : DF (.pow a k) := by
  obtain ⟨x, hx⟩ := ha; exact DF_pow hx (by omega)

theorem DF_div {a b : Term} {y : FF} (ha : DF a) (hb : phiF b = some y) (hy : y ≠ 0) :
    DF (.div a b) := by
  obtain ⟨x, hx⟩ := ha; exact ⟨x / y, phiF_div.2 ⟨x, y, hx, hb, hy, rfl⟩⟩

/-- Proves the definedness side conditions of sums, differences, products and negatives. -/
macro "dft" : tactic =>
  `(tactic| simp_all [DF_add_iff, DF_sub_iff, DF_mul_iff, DF_neg_iff, DF_num, DF_var])

/-! ### "←": the defined terms modulo the rules -/

/-- The terms of the fragment. -/
def FT := {t : Term // DF t}

instance FT.setoid : Setoid FT where
  r s t := FieldEq s.1 t.1
  iseqv := ⟨fun t => FEquiv.refl t.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The defined terms modulo the rules of the rung `field`. -/
def QF := Quotient FT.setoid

/-- The class of a defined term. -/
def mk (t : Term) (h : DF t) : QF := Quotient.mk _ ⟨t, h⟩

theorem mk_congr {s t : Term} {hs : DF s} {ht : DF t} (h : s = t) : mk s hs = mk t ht := by
  subst h; rfl

/-- One step of the rules between defined terms. -/
theorem st {s t : Term} (h : GStep fieldA fieldG s t) (hs : DF s) (ht : DF t) :
    mk s hs = mk t ht :=
  Quotient.sound (FEquiv.step h hs ht)

theorem QF.ind {p : QF → Prop} (h : ∀ t ht, p (mk t ht)) (x : QF) : p x :=
  Quotient.ind (fun t => h t.1 t.2) x

theorem rt {l r : Term} (h : Root fieldA l r) : GStep fieldA fieldG l r := GStep.root h
theorem ld {g : Group} {l r : Term} (h : Ladder g l r) : GStep fieldA fieldG l r :=
  GStep.ladder trivial h

/-- A binary operation of terms that keeps the fragment, on classes. -/
def lift₂ (op : Term → Term → Term) (hop : ∀ {a b}, DF a → DF b → DF (op a b))
    (hl : ∀ {a a'} b, GStep fieldA fieldG a a' → GStep fieldA fieldG (op a b) (op a' b))
    (hr : ∀ a {b b'}, GStep fieldA fieldG b b' → GStep fieldA fieldG (op a b) (op a b')) :
    QF → QF → QF :=
  Quotient.map₂ (fun s t => ⟨op s.1 t.1, hop s.2 t.2⟩)
    (fun _ a' ha b _ hb =>
      (FEquiv.lift (fun x => op x b.1) (fun _ _ h => hl _ h) (fun _ hx => hop hx b.2) ha).trans
      (FEquiv.lift (fun x => op a'.1 x) (fun _ _ h => hr _ h) (fun _ hx => hop a'.2 hx) hb))

instance : Add QF :=
  ⟨lift₂ .add (fun ha hb => DF_add_iff.2 ⟨ha, hb⟩) (fun b h => GStep.add_l b h)
    (fun a _ _ h => GStep.add_r a h)⟩
instance : Sub QF :=
  ⟨lift₂ .sub (fun ha hb => DF_sub_iff.2 ⟨ha, hb⟩) (fun b h => GStep.sub_l b h)
    (fun a _ _ h => GStep.sub_r a h)⟩
instance : Mul QF :=
  ⟨lift₂ .mul (fun ha hb => DF_mul_iff.2 ⟨ha, hb⟩) (fun b h => GStep.mul_l b h)
    (fun a _ _ h => GStep.mul_r a h)⟩
instance : Neg QF :=
  ⟨Quotient.map (fun s => ⟨.neg s.1, DF_neg_iff.2 s.2⟩)
    (fun _ _ h => FEquiv.lift (fun x => .neg x) (fun _ _ h => GStep.neg h)
      (fun _ hx => DF_neg_iff.2 hx) h)⟩
instance : Zero QF := ⟨mk (.num 0) (DF_num 0)⟩
instance : One QF := ⟨mk (.num 1) (DF_num 1)⟩

@[simp] theorem mk_add (a b : Term) (ha : DF a) (hb : DF b) :
    mk a ha + mk b hb = mk (.add a b) (DF_add_iff.2 ⟨ha, hb⟩) := rfl
@[simp] theorem mk_sub (a b : Term) (ha : DF a) (hb : DF b) :
    mk a ha - mk b hb = mk (.sub a b) (DF_sub_iff.2 ⟨ha, hb⟩) := rfl
@[simp] theorem mk_mul (a b : Term) (ha : DF a) (hb : DF b) :
    mk a ha * mk b hb = mk (.mul a b) (DF_mul_iff.2 ⟨ha, hb⟩) := rfl
@[simp] theorem mk_neg (a : Term) (ha : DF a) : - mk a ha = mk (.neg a) (DF_neg_iff.2 ha) := rfl
theorem zero_def : (0 : QF) = mk (.num 0) (DF_num 0) := rfl
theorem one_def : (1 : QF) = mk (.num 1) (DF_num 1) := rfl

instance : CommRing QF where
  add_assoc a b c := by
    induction a using QF.ind; induction b using QF.ind; induction c using QF.ind
    simp only [mk_add]; exact (st (rt (Root.assoc_add _ _ _ rfl)) (by dft) (by dft)).symm
  zero_add a := by
    induction a using QF.ind
    rw [zero_def, mk_add]; exact st (rt (Root.id_add_l _ rfl)) (by dft) (by dft)
  add_zero a := by
    induction a using QF.ind
    rw [zero_def, mk_add]; exact st (rt (Root.id_add_r _ rfl)) (by dft) (by dft)
  add_comm a b := by
    induction a using QF.ind; induction b using QF.ind
    simp only [mk_add]; exact st (ld (Ladder.comm_add _ _)) (by dft) (by dft)
  mul_assoc a b c := by
    induction a using QF.ind; induction b using QF.ind; induction c using QF.ind
    simp only [mk_mul]; exact (st (rt (Root.assoc_mul _ _ _ rfl)) (by dft) (by dft)).symm
  one_mul a := by
    induction a using QF.ind
    rw [one_def, mk_mul]; exact st (rt (Root.id_mul_l _ rfl)) (by dft) (by dft)
  mul_one a := by
    induction a using QF.ind
    rw [one_def, mk_mul]; exact st (rt (Root.id_mul_r _ rfl)) (by dft) (by dft)
  zero_mul a := by
    induction a using QF.ind
    rw [zero_def, mk_mul]; exact st (ld (Ladder.lin_zero _)) (by dft) (by dft)
  mul_zero a := by
    induction a using QF.ind
    rw [zero_def, mk_mul]
    exact (st (ld (Ladder.comm_mul _ _)) (by dft) (by dft)).trans
      (st (ld (Ladder.lin_zero _)) (by dft) (by dft))
  left_distrib a b c := by
    induction a using QF.ind; induction b using QF.ind; induction c using QF.ind
    simp only [mk_add, mk_mul]; exact st (ld (Ladder.ring_distrib _ _ _)) (by dft) (by dft)
  right_distrib a b c := by
    induction a using QF.ind with | h a ha => ?_
    induction b using QF.ind with | h b hb => ?_
    induction c using QF.ind with | h c hc => ?_
    simp only [mk_add, mk_mul]
    refine (st (ld (Ladder.comm_mul _ _)) (by dft) (by dft)).trans
      ((st (ld (Ladder.ring_distrib _ _ _)) (by dft) (by dft)).trans
      ((st (GStep.add_l _ (ld (Ladder.comm_mul _ _))) (by dft) (by dft)).trans
      (st (GStep.add_r _ (ld (Ladder.comm_mul _ _))) (by dft) (by dft))))
  mul_comm a b := by
    induction a using QF.ind; induction b using QF.ind
    simp only [mk_mul]; exact st (ld (Ladder.comm_mul _ _)) (by dft) (by dft)
  neg_add_cancel a := by
    induction a using QF.ind with | h a ha => ?_
    rw [mk_neg, mk_add, zero_def]
    -- `-a + a → (-1)·a + a`, `a ← 1·a`, `(-1)·a + 1·a → (-1+1)·a = 0·a → 0`
    have e1 := st (s := .add (.neg a) a) (t := .add (.mul (.num (-1)) a) a)
      (GStep.add_l _ (ld (Ladder.lin_neg _))) (by dft) (by dft)
    have e2 := st (s := .add (.mul (.num (-1)) a) (.mul (.num 1) a))
      (t := .add (.mul (.num (-1)) a) a) (GStep.add_r _ (rt (Root.id_mul_l _ rfl))) (by dft)
      (by dft)
    have e3 := st (s := .add (.mul (.num (-1)) a) (.mul (.num 1) a))
      (t := .mul (.num (-1 + 1)) a) (ld (Ladder.lin_collect _ _ _)) (by dft) (by dft)
    have e4 := st (s := .mul (.num 0) a) (t := .num 0) (ld (Ladder.lin_zero _)) (by dft)
      (by dft)
    exact e1.trans (e2.symm.trans (e3.trans ((mk_congr
      (by norm_num : Term.mul (.num (-1 + 1)) a = .mul (.num 0) a)).trans e4)))
  sub_eq_add_neg a b := by
    induction a using QF.ind; induction b using QF.ind
    rw [mk_sub, mk_neg, mk_add]
    exact (st (ld (Ladder.lin_sub _ _)) (by dft) (by dft)).trans
      (st (GStep.add_r _ (ld (Ladder.lin_neg _))) (by dft) (by dft)).symm
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Numerals: `q ↦ [q]` is a ring map `ℚ →+* QF`. -/
def numHom : ℚ →+* QF where
  toFun q := mk (.num q) (DF_num q)
  map_one' := rfl
  map_mul' p q := (st (rt (Root.num_mul p q rfl)) (by dft) (by dft)).symm
  map_zero' := rfl
  map_add' p q := (st (rt (Root.num_add p q rfl)) (by dft) (by dft)).symm

instance : Algebra ℚ QF := RingHom.toAlgebra numHom

@[simp] theorem algebraMap_QF (q : ℚ) : algebraMap ℚ QF q = mk (.num q) (DF_num q) := rfl

/-- `[t]^k = [t^k]`. -/
theorem mk_pow_nat (t : Term) (ht : DF t) (k : ℕ) :
    mk t ht ^ k = mk (.pow t k) (DF_pow_nat ht k) := by
  induction k with
  | zero =>
    rw [pow_zero, one_def]
    exact (st (rt (Root.id_pow0 _ rfl)) (DF_pow_nat ht 0) (DF_num 1)).symm
  | succ k ih =>
    rw [pow_succ, ih, mk_mul]
    -- `t^k · t ← t^k · t^1 → t^(k+1)`
    obtain ⟨x, hx⟩ := ht
    have hm : DF (.mul (.pow t k) (.pow t 1)) :=
      DF_mul_iff.2 ⟨DF_pow_nat ⟨x, hx⟩ k, DF_pow hx (by omega)⟩
    have e1 := st (t := .mul (.pow t k) t) (GStep.mul_r _ (rt (Root.id_pow1 _ rfl))) hm
      (DF_mul_iff.2 ⟨DF_pow_nat ⟨x, hx⟩ k, ⟨x, hx⟩⟩)
    have e2 := st (t := .pow t ((k : ℤ) + 1)) (ld (Ladder.quo_add _ _ _)) hm
      (DF_pow hx (by omega))
    exact e1.symm.trans (e2.trans (mk_congr (by push_cast; rfl)))

/-- `t · t^(-1) = 1` where the value of `t` is not zero. -/
theorem mk_mul_inv {t : Term} {x : FF} (hx : phiF t = some x) (h0 : x ≠ 0) :
    mk t ⟨x, hx⟩ * mk (.pow t (-1)) (DF_pow hx (by tauto)) = 1 := by
  rw [mk_mul, one_def]
  -- `t · t^(-1) ← t^1 · t^(-1) → t^(1 + -1) = t^0 → 1`
  have h1 : DF (.pow t 1) := DF_pow hx (by omega)
  have hm : DF (.mul (.pow t 1) (.pow t (-1))) := DF_mul_iff.2 ⟨h1, DF_pow hx (by tauto)⟩
  have e1 := st (t := .mul t (.pow t (-1))) (GStep.mul_l _ (rt (Root.id_pow1 _ rfl))) hm
    (DF_mul_iff.2 ⟨⟨x, hx⟩, DF_pow hx (by tauto)⟩)
  have e2 := st (t := .pow t (1 + -1)) (ld (Ladder.quo_add _ _ _)) hm (DF_pow hx (by omega))
  have e3 := st (s := .pow t 0) (t := .num 1) (rt (Root.id_pow0 _ rfl)) (DF_pow hx (by omega))
    (DF_num 1)
  exact e1.symm.trans (e2.trans ((mk_congr (by norm_num)).trans e3))

/-! ### The value of a class, and the map from polynomials -/

/-- The value of a defined term. -/
noncomputable def valT (t : FT) : FF := Classical.choose t.2

theorem valT_spec (t : FT) : phiF t.1 = some (valT t) := Classical.choose_spec t.2

/-- The value of a class: well defined by "→". -/
noncomputable def val : QF → FF :=
  Quotient.lift valT (fun s t (h : FieldEq s.1 t.1) => by
    have := (valT_spec s).symm.trans ((FieldEq.val h).trans (valT_spec t))
    exact Option.some_injective _ this)

theorem val_mk {t : Term} {x : FF} (ht : DF t) (hx : phiF t = some x) : val (mk t ht) = x :=
  Option.some_injective _ ((valT_spec ⟨t, ht⟩).symm.trans hx)

theorem val_add (a b : QF) : val (a + b) = val a + val b := by
  induction a using QF.ind with | h a ha => ?_
  induction b using QF.ind with | h b hb => ?_
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  rw [mk_add, val_mk _ hx, val_mk _ hy, val_mk _ (phiF_add.2 ⟨x, y, hx, hy, rfl⟩)]

theorem val_mul (a b : QF) : val (a * b) = val a * val b := by
  induction a using QF.ind with | h a ha => ?_
  induction b using QF.ind with | h b hb => ?_
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  rw [mk_mul, val_mk _ hx, val_mk _ hy, val_mk _ (phiF_mul.2 ⟨x, y, hx, hy, rfl⟩)]

/-- Numerals in `FF` are the constant polynomials. -/
theorem ratCast_FF (q : ℚ) : (q : FF) = algebraMap (MvPolynomial String ℚ) FF (C q) :=
  DFunLike.congr_fun (RingHom.ext_rat (Rat.castHom FF) ((algebraMap _ FF).comp C)) q

/-- `ψ₀`: the polynomials into the classes, `X a ↦ [a]`. -/
noncomputable def psi0 : MvPolynomial String ℚ →ₐ[ℚ] QF := aeval fun a => mk (.var a) (DF_var a)

theorem val_psi0 (p : MvPolynomial String ℚ) :
    val (psi0 p) = algebraMap (MvPolynomial String ℚ) FF p := by
  induction p using MvPolynomial.induction_on with
  | C q => rw [psi0, aeval_C, algebraMap_QF, val_mk _ (phiF_num q), ratCast_FF]
  | add p q hp hq => rw [map_add, val_add, hp, hq, map_add]
  | mul_X p a hp =>
    rw [map_mul, val_mul, hp, map_mul, psi0, aeval_X, val_mk _ (phiF_var a)]; rfl

/-- Every nonzero polynomial maps to a unit. -/
theorem psi0_unit (y : nonZeroDivisors (MvPolynomial String ℚ)) : IsUnit (psi0.toRingHom y) := by
  obtain ⟨⟨t, ht⟩, e⟩ := Quotient.exists_rep (psi0 (y : MvPolynomial String ℚ))
  change mk t ht = _ at e
  obtain ⟨x, hx⟩ := ht
  have hx0 : x ≠ 0 := by
    have h1 := val_psi0 (y : MvPolynomial String ℚ)
    rw [← e, val_mk _ hx] at h1
    rw [h1]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ FF)).2 (nonZeroDivisors.ne_zero y.2)
  show IsUnit (psi0 (y : MvPolynomial String ℚ))
  rw [← e]
  exact ⟨⟨_, _, mk_mul_inv hx hx0, by rw [mul_comm]; exact mk_mul_inv hx hx0⟩, rfl⟩

/-- `ψ`: the rational functions into the classes, extending `ψ₀`. -/
noncomputable def psi : FF →+* QF :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial String ℚ)) psi0_unit

theorem psi_alg (p : MvPolynomial String ℚ) :
    psi (algebraMap (MvPolynomial String ℚ) FF p) = psi0 p :=
  IsLocalization.lift_eq _ p

/-- `ψ` of an inverse is the class of `t^(-1)`. -/
theorem psi_inv {t : Term} {x : FF} (hx : phiF t = some x) (h0 : x ≠ 0)
    (ih : psi x = mk t ⟨x, hx⟩) : psi x⁻¹ = mk (.pow t (-1)) (DF_pow hx (by tauto)) := by
  have h1 : psi x⁻¹ * psi x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  have h2 := mk_mul_inv hx h0
  rw [← ih] at h2
  exact left_inv_eq_right_inv h1 h2

/-- `ψ (φ t) = [t]` for every defined term. -/
theorem psi_phiF (t : Term) : ∀ {v : FF} (_ : phiF t = some v) (ht : DF t), psi v = mk t ht := by
  induction t with
  | num q =>
    intro v h _; cases h
    rw [ratCast_FF, psi_alg, psi0, aeval_C, algebraMap_QF]
  | var a =>
    intro v h _; cases h
    show psi (algebraMap _ FF (X a)) = _
    rw [psi_alg, psi0, aeval_X]
  | add a b iha ihb =>
    intro v h _
    obtain ⟨x, y, hx, hy, rfl⟩ := phiF_add.1 h
    rw [map_add, iha hx ⟨x, hx⟩, ihb hy ⟨y, hy⟩, mk_add]
  | sub a b iha ihb =>
    intro v h _
    obtain ⟨x, y, hx, hy, rfl⟩ := phiF_sub.1 h
    rw [map_sub, iha hx ⟨x, hx⟩, ihb hy ⟨y, hy⟩, mk_sub]
  | neg a iha =>
    intro v h _
    obtain ⟨x, hx, rfl⟩ := phiF_neg.1 h
    rw [map_neg, iha hx ⟨x, hx⟩, mk_neg]
  | mul a b iha ihb =>
    intro v h _
    obtain ⟨x, y, hx, hy, rfl⟩ := phiF_mul.1 h
    rw [map_mul, iha hx ⟨x, hx⟩, ihb hy ⟨y, hy⟩, mk_mul]
  | div a b iha ihb =>
    intro v h _
    obtain ⟨x, y, hx, hy, hy0, rfl⟩ := phiF_div.1 h
    rw [div_eq_mul_inv, map_mul, iha hx ⟨x, hx⟩, psi_inv hy hy0 (ihb hy _), mk_mul]
    exact (st (ld (Ladder.quo_div _ _)) (DF_div ⟨x, hx⟩ hy hy0)
      (DF_mul_iff.2 ⟨⟨x, hx⟩, DF_pow hy (by tauto)⟩)).symm
  | pow a n iha =>
    intro v h _
    obtain ⟨x, hx, hxn, rfl⟩ := phiF_pow.1 h
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [zpow_natCast, map_pow, iha hx ⟨x, hx⟩, mk_pow_nat]
    · have h0 : x ≠ 0 := fun h0 => hxn ⟨h0, hn⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
      have hd1 : DF (.pow a (-1)) := DF_pow hx (by tauto)
      -- `a^n ← (a^(-1))^k`
      have e : x ^ n = (x⁻¹) ^ k := by rw [hk, zpow_neg, zpow_natCast, inv_pow]
      rw [e, map_pow, psi_inv hx h0 (iha hx _), mk_pow_nat]
      refine (st (ld (Ladder.quo_pow _ _ _)) (DF_pow_nat hd1 k) ?_).trans (mk_congr (by
        rw [hk]; ring_nf))
      exact DF_pow hx (by intro hc; exact h0 hc.1)

/-- **R5**: two defined terms are equal under the rules of the rung `field`, by steps
between defined terms, exactly when they denote the same rational function over `ℚ`. -/
theorem R5 {s t : Term} (hs : DF s) (ht : DF t) : FieldEq s t ↔ phiF s = phiF t := by
  refine ⟨FieldEq.val, fun h => ?_⟩
  obtain ⟨v, hv⟩ := hs
  obtain ⟨w, hw⟩ := ht
  have hvw : v = w := Option.some_injective _ (hv.symm.trans (h.trans hw))
  subst hvw
  have : mk s ⟨v, hv⟩ = mk t ⟨v, hw⟩ := by rw [← psi_phiF s hv, ← psi_phiF t hw]
  exact Quotient.exact this

/-! ### R6: a read-back -/

/-- Every polynomial is the value of a term. -/
theorem exists_poly_term (p : MvPolynomial String ℚ) :
    ∃ t, phiF t = some (algebraMap (MvPolynomial String ℚ) FF p) := by
  induction p using MvPolynomial.induction_on with
  | C q => exact ⟨.num q, by rw [phiF_num, ratCast_FF]⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp; obtain ⟨t, ht⟩ := hq
    exact ⟨.add s t, phiF_add.2 ⟨_, _, hs, ht, (map_add _ _ _).symm⟩⟩
  | mul_X p a hp =>
    obtain ⟨s, hs⟩ := hp
    exact ⟨.mul s (.var a), phiF_mul.2 ⟨_, _, hs, phiF_var a, (map_mul _ _ _).symm⟩⟩

/-- Every rational function is the value of a term: numerator over denominator. -/
theorem exists_term (v : FF) : ∃ t, phiF t = some v := by
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial String ℚ)) v
  obtain ⟨s, hs⟩ := exists_poly_term p
  obtain ⟨t, ht⟩ := exists_poly_term q
  have hq : algebraMap (MvPolynomial String ℚ) FF q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ FF)).2 (nonZeroDivisors.ne_zero q.2)
  refine ⟨.div s t, phiF_div.2 ⟨_, _, hs, ht, hq, ?_⟩⟩
  exact (IsFractionRing.mk'_eq_div ..).symm

/-- A read-back: a term denoting the given rational function (chosen, not computed). -/
noncomputable def rbF (v : FF) : Term := Classical.choose (exists_term v)

theorem phiF_rbF (v : FF) : phiF (rbF v) = some v := Classical.choose_spec (exists_term v)

/-- **R6 for the rung `field`**: every defined term equals the read-back of its value, so
`rbF ∘ φ` is a correct and canonical normaliser on defined terms ((N1), (N2)). -/
theorem R6_field {t : Term} {v : FF} (h : phiF t = some v) : FieldEq t (rbF v) :=
  (R5 ⟨v, h⟩ ⟨v, phiF_rbF v⟩).2 (h.trans (phiF_rbF v).symm)

/-! ### Examples and must-fail tests -/

/-- `x/x = 1` under the rung `field`, where both sides are defined. -/
theorem R5_div_self : FieldEq (.div (.var "x") (.var "x")) (.num 1) := by
  have hx0 : ρF "x" ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ FF)).2 (X_ne_zero _)
  refine (R5 (DF_div (DF_var _) (phiF_var _) hx0) (DF_num 1)).2 ?_
  rw [phiF_num, phiF_div.2 ⟨_, _, phiF_var _, phiF_var _, hx0, rfl⟩, div_self hx0]; simp

/-- `1/(x-x)` is not a term of the rung: its value would divide by zero. -/
theorem R5_undefined : ¬ DF (.div (.num 1) (.sub (.var "x") (.var "x"))) := by
  rintro ⟨v, hv⟩
  obtain ⟨_, y, _, hy, hy0, -⟩ := phiF_div.1 hv
  obtain ⟨a, b, ha, hb, rfl⟩ := phiF_sub.1 hy
  rw [phiF_var] at ha hb; cases ha; cases hb
  exact hy0 (sub_self _)

/-- Between defined terms, `0` and `1` stay apart (over all terms the rules prove `0 = 1`,
`Flat.M5_collapse`). -/
theorem R5_zero_ne_one : ¬ FieldEq (.num 0) (.num 1) := by
  intro h
  have := FieldEq.val h
  simp at this

end FricasSymbolic.Field

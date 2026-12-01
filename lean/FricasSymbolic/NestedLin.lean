import FricasSymbolic.Nested

/-!
# Nested atoms: P4

Plan §5.8; decision 0015. The rung `[identities, numerals, associativity, commutativity,
linear]` has the products of P4 + M4 (a commutative monoid, a numeral factor scales, and a sum
factor is stored as content times a primitive sum), but no rule of `powers`. So `x·x` and
`x^2` are different: a power is an atom, except `x^0 → 1`, `x^1 → x`, and a numeral to a
power (`numerals`). The values are those of `Nested.lean` (`V := Multiset Atom →₀ ℚ`), with
the product `Nested.mulV`; only the normal form `Nv` differs, in its case for powers.

`R_P4`: two defined terms are equal under the rules, by steps between defined terms, exactly
when `Nv` gives them the same value. The proof is the one of `Nested.lean` for P4 + M4, with
the classes of terms now taken modulo the smaller rule set.
-/

namespace FricasSymbolic.NestedLin

open Term Flat _root_.FricasSymbolic.Field
open FricasSymbolic.Nested (Atom V atomT monoT rb cst IsConst isConst_cst eq_cst cst_apply_zero
  cst_zero cst_add cst_neg cst_sub smul_cst cst_inj prim prim_support content_spec mono mulV
  mulV_cst_left mulV_cst_right mulV_nonconst mulV_comm mulV_assoc mulV_zero_left)

open scoped Classical

/-- The rung P4: `identities`, `numerals`, `associativity` of part 1. -/
def lA : Ax := { id := true, num := true, assoc := true }

/-- Its ladder groups: `commutativity`, `linear`. -/
def lG (g : Group) : Prop := g = .commutativity ∨ g = .linear

/-- Equality by steps of P4 between defined terms. -/
abbrev LEq := FEquiv lA lG DF

/-! ## The normal form -/

/-- The normal form of P4: as for P4 + M4, but a power other than `x^0`, `x^1` and a numeral
to a power is an atom. -/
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
      if n = 0 then cst 1 else if n = 1 then Nv a
      else if IsConst (Nv a) ∧ ¬ (Nv a 0 = 0 ∧ n < 0) then cst (Nv a 0 ^ n)
      else Finsupp.single {Sum.inr (.pow (rb (Nv a)) n)} 1

/-- "→": every rule of P4 keeps `Nv`. -/
theorem Nv_step {s t : Term} (h : GStep lA lG s t) : Nv s = Nv t := by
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
    | id_pow1 x => simp [Nv]
    | id_pow0 x => simp [Nv]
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
      by_cases h0 : n = 0
      · subst h0; simp
      by_cases h1 : n = 1
      · subst h1; simp
      simp [h0, h1, isConst_cst, hpn]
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
    | pow_add x m n hm hn => exact absurd hg (by simp [lG])
    | pow_pow x m n hm hn => exact absurd hg (by simp [lG])
    | pow_mul x y n hn => exact absurd hg (by simp [lG])
    | quo_div x y => exact absurd hg (by simp [lG])
    | quo_add x m n => exact absurd hg (by simp [lG])
    | quo_pow x m n => exact absurd hg (by simp [lG])
    | quo_mul x y n => exact absurd hg (by simp [lG])
    | ring_distrib x y z => exact absurd hg (by simp [lG])
    | ring_divn x q _ => exact absurd hg (by simp [lG])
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

/-! ## The defined terms modulo the rules -/

theorem phiF_lstep {s t : Term} (h : GStep lA lG s t) (hs : DF s) : phiF t = phiF s := by
  obtain ⟨v, hv⟩ := hs
  rw [hv]; exact E1_step h FF ρF v hv

theorem LEq.val {s t : Term} (h : LEq s t) : phiF s = phiF t :=
  FEquiv.invariant phiF (fun _ _ h hs _ => (phiF_lstep h hs).symm) h

/-- Lifting through a context whose definedness depends only on the value of the hole. -/
theorem LEq.lift_val (f : Term → Term)
    (hf : ∀ a a', GStep lA lG a a' → GStep lA lG (f a) (f a'))
    (hval : ∀ x y, phiF x = phiF y → phiF (f x) = phiF (f y)) {s t : Term}
    (h : LEq s t) : DF (f s) → LEq (f s) (f t) := by
  induction h with
  | rel x y hxy =>
    intro hx
    obtain ⟨hst, hxD, hyD⟩ := hxy
    have hy : DF (f y) := by
      obtain ⟨v, hv⟩ := hx
      exact ⟨v, (hval y x (phiF_lstep hst hxD)).trans hv⟩
    exact FEquiv.step (hf _ _ hst) hx hy
  | refl => intro _; exact FEquiv.refl _
  | symm x y hxy ih =>
    intro hy
    have hx : DF (f x) := by
      obtain ⟨v, hv⟩ := hy
      exact ⟨v, (hval x y (LEq.val hxy)).trans hv⟩
    exact (ih hx).symm
  | trans x y z hxy hyz ih1 ih2 =>
    intro hx
    have hy : DF (f y) := by
      obtain ⟨v, hv⟩ := hx
      exact ⟨v, (hval y x (LEq.val hxy).symm).trans hv⟩
    exact (ih1 hx).trans (ih2 hy)

/-- The defined terms. -/
def NT := {t : Term // DF t}

instance NT.setoid : Setoid NT where
  r s t := LEq s.1 t.1
  iseqv := ⟨fun t => FEquiv.refl t.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The defined terms modulo the rules of P4 + M4. -/
def Q := Quotient NT.setoid

/-- The class of a defined term. -/
def mkQ (t : Term) (h : DF t) : Q := Quotient.mk _ ⟨t, h⟩

theorem mkQ_congr {s t : Term} {hs : DF s} {ht : DF t} (h : s = t) : mkQ s hs = mkQ t ht := by
  subst h; rfl

theorem stQ {s t : Term} (h : GStep lA lG s t) (hs : DF s) (ht : DF t) : mkQ s hs = mkQ t ht :=
  Quotient.sound (FEquiv.step h hs ht)

theorem Q.ind {p : Q → Prop} (h : ∀ t ht, p (mkQ t ht)) (x : Q) : p x :=
  Quotient.ind (fun t => h t.1 t.2) x

theorem rtQ {l r : Term} (h : Root lA l r) : GStep lA lG l r := GStep.root h
theorem cmQ {l r : Term} (h : Ladder .commutativity l r) : GStep lA lG l r :=
  GStep.ladder (Or.inl rfl) h
theorem lnQ {l r : Term} (h : Ladder .linear l r) : GStep lA lG l r :=
  GStep.ladder (Or.inr rfl) h
/-- A binary operation of terms that keeps the fragment, on classes. -/
def liftQ₂ (op : Term → Term → Term) (hop : ∀ {a b}, DF a → DF b → DF (op a b))
    (hl : ∀ {a a'} b, GStep lA lG a a' → GStep lA lG (op a b) (op a' b))
    (hr : ∀ a {b b'}, GStep lA lG b b' → GStep lA lG (op a b) (op a b')) : Q → Q → Q :=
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

/-- From classes to `LEq`. -/
theorem neq_of_cls {s t : Term} (hs : DF s) (ht : DF t) (h : cls s = cls t) : LEq s t := by
  rw [cls_eq hs, cls_eq ht] at h; exact Quotient.exact h


/-! ### `ψ (Nv t)` is the class of `t` -/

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
    have ea : LEq a (rb (Nv a)) := neq_of_cls ha d1 (by rw [c1, e1])
    have eb : LEq b (rb (Nv b)) := neq_of_cls hb d2 (by rw [c2, e2])
    have hd : DF (Term.div a b) := ⟨_, hv⟩
    -- `a/b = rb a / rb b`, by steps between defined terms
    have eab : LEq (.div a b) (.div (rb (Nv a)) (rb (Nv b))) := by
      have s1 := LEq.lift_val (fun z => Term.div z b) (fun _ _ h => GStep.div_l b h)
        (fun _ _ h => phiF_div_l h) ea hd
      have hd1 : DF (Term.div (rb (Nv a)) b) := DF_of_val (phiF_div_l (LEq.val ea)) hd
      have s2 := LEq.lift_val (fun z => Term.div (rb (Nv a)) z) (fun _ _ h => GStep.div_r _ h)
        (fun _ _ h => phiF_div_r h) eb hd1
      exact s1.trans s2
    have hd2 : DF (Term.div (rb (Nv a)) (rb (Nv b))) :=
      DF_of_val (LEq.val eab) hd
    simp only [Nv]
    by_cases h1 : Nv b = cst 1
    · rw [ite_eq_left h1]
      refine ⟨g1, ?_⟩
      -- `b = 1`, so `a/b = a/1 → a`
      have eb1 : LEq b (.num 1) := neq_of_cls hb (DF_num 1) (by
        rw [← e2, h1, psi_cst, cls_eq (DF_num 1), numQ])
      have s := LEq.lift_val (fun z => Term.div a z) (fun _ _ h => GStep.div_r _ h)
        (fun _ _ h => phiF_div_r h) eb1 hd
      have hd3 : DF (Term.div a (.num 1)) := DF_of_val (LEq.val s) hd
      rw [e1, cls_eq ha, cls_eq hd]
      exact (Quotient.sound (s.trans (FEquiv.step (rtQ (Root.id_div _ rfl)) hd3 ha))).symm
    rw [ite_eq_right h1]
    by_cases h2 : IsConst (Nv a) ∧ IsConst (Nv b) ∧ Nv b 0 ≠ 0
    · rw [ite_eq_left h2]
      refine ⟨good_cst _, ?_⟩
      obtain ⟨k1, k2, k3⟩ := h2
      have ea' : LEq a (.num (Nv a 0)) := neq_of_cls ha (DF_num _) (by
        rw [← e1, eq_cst k1, psi_cst, cls_eq (DF_num _), numQ]; simp)
      have eb' : LEq b (.num (Nv b 0)) := neq_of_cls hb (DF_num _) (by
        rw [← e2, eq_cst k2, psi_cst, cls_eq (DF_num _), numQ]; simp)
      have s1 := LEq.lift_val (fun z => Term.div z b) (fun _ _ h => GStep.div_l b h)
        (fun _ _ h => phiF_div_l h) ea' hd
      have hd1 : DF (Term.div (.num (Nv a 0)) b) := DF_of_val (phiF_div_l (LEq.val ea')) hd
      have s2 := LEq.lift_val (fun z => Term.div (.num (Nv a 0)) z) (fun _ _ h => GStep.div_r _ h)
        (fun _ _ h => phiF_div_r h) eb' hd1
      have hd3 := DF_of_val (LEq.val s2) hd1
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
    by_cases h0 : n = 0
    · subst h0
      rw [ite_eq_left rfl]
      refine ⟨good_cst 1, ?_⟩
      rw [psi_cst, ← numQ, cls_eq hd]
      exact (stQ (rtQ (Root.id_pow0 _ rfl)) hd (DF_num 1)).symm
    by_cases h1 : n = 1
    · subst h1
      rw [ite_eq_right (by decide), ite_eq_left rfl]
      refine ⟨g1, ?_⟩
      rw [e1, cls_eq ha, cls_eq hd]
      exact (stQ (rtQ (Root.id_pow1 _ rfl)) hd ha).symm
    rw [ite_eq_right h0, ite_eq_right h1]
    obtain ⟨d1, c1⟩ := rb_cls g1
    have ea : LEq a (rb (Nv a)) := neq_of_cls ha d1 (by rw [c1, e1])
    by_cases h2 : IsConst (Nv a) ∧ ¬ (Nv a 0 = 0 ∧ n < 0)
    · rw [ite_eq_left h2]
      refine ⟨good_cst _, ?_⟩
      have ea' : LEq a (.num (Nv a 0)) := neq_of_cls ha (DF_num _) (by
        rw [← e1, eq_cst h2.1, psi_cst, cls_eq (DF_num _), numQ]; simp)
      have s1 := LEq.lift_val (fun z => Term.pow z n) (fun _ _ h => GStep.pow n h)
        (fun _ _ h => phiF_pow_c h) ea' hd
      have hd1 := DF_of_val (LEq.val s1) hd
      have s2 := FEquiv.step (rtQ (Root.num_pow _ n rfl h2.2)) hd1 (DF_num _)
      rw [psi_cst, ← numQ, cls_eq hd]
      exact (Quotient.sound (s1.trans s2)).symm
    · rw [ite_eq_right h2]
      have s1 := LEq.lift_val (fun z => Term.pow z n) (fun _ _ h => GStep.pow n h)
        (fun _ _ h => phiF_pow_c h) ea hd
      have hd1 := DF_of_val (LEq.val s1) hd
      have hgood : ∀ z ∈ ({Sum.inr (Term.pow (rb (Nv a)) n)} : Multiset Atom),
          DF (atomT z) := by
        intro z hz; rw [Multiset.mem_singleton] at hz; subst hz; exact hd1
      refine ⟨good_single hgood, ?_⟩
      rw [psiN_single, one_smul, monoC, Multiset.map_singleton,
        Multiset.prod_singleton, atomC, atomT, cls_eq hd1, cls_eq hd]
      exact (Quotient.sound s1).symm

/-- **R2 and R3 for P4, nested atoms**: two defined terms are equal under the rules of
`[identities, numerals, associativity, commutativity, linear]`, by steps between defined
terms, exactly when they have the same normal form. -/
theorem R_P4 {s t : Term} (hs : DF s) (ht : DF t) : LEq s t ↔ Nv s = Nv t := by
  refine ⟨fun h => FEquiv.invariant Nv (fun _ _ h _ _ => Nv_step h) h, fun h => ?_⟩
  apply neq_of_cls hs ht
  rw [← (psi_Nv s hs).2, ← (psi_Nv t ht).2, h]

/-- (N1) and (N2) for the read-back. -/
theorem R6_P4 {t : Term} (ht : DF t) : LEq t (rb (Nv t)) := by
  obtain ⟨g, e⟩ := psi_Nv t ht
  obtain ⟨d, c⟩ := rb_cls g
  exact neq_of_cls ht d (by rw [c, e])

/-- Must fail: without `powers`, `x·x` and `x^2` are different. -/
theorem P4_mul_self_ne_sq : ¬ LEq (.mul (.var "x") (.var "x")) (.pow (.var "x") 2) := by
  intro h
  have := (R_P4 (by dft) (DF_pow (phiF_var "x") (by omega) : DF (.pow (.var "x") 2))).1 h
  have e1 : Nv (.mul (.var "x") (.var "x")) =
      Finsupp.single ({Sum.inl "x", Sum.inl "x"} : Multiset Atom) 1 := by
    simp only [Nv]
    rw [mulV_nonconst (Nested.nonconst_single (by simp) one_ne_zero)
      (Nested.nonconst_single (by simp) one_ne_zero), Nested.mono_single one_ne_zero, one_mul]
    rfl
  have e2 : Nv (.pow (.var "x") 2) =
      Finsupp.single ({Sum.inr (.pow (rb (Finsupp.single {Sum.inl "x"} 1)) 2)} : Multiset Atom) 1 := by
    have hnc : ¬ IsConst (Finsupp.single ({Sum.inl "x"} : Multiset Atom) (1 : ℚ)) :=
      Nested.nonconst_single (by simp) one_ne_zero
    simp [Nv, hnc]
  rw [e1, e2] at this
  have := congrArg (fun v : V => v {Sum.inl "x", Sum.inl "x"}) this
  simp at this

end FricasSymbolic.NestedLin

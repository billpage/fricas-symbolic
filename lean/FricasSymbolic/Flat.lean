import FricasSymbolic.Groups
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.String.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Prod

/-!
# Part 3, flat rungs: the rules of a rung generate exactly its free algebra

Plan §5.1–5.2 and §5.6: R1–R3 and R6. A rung is a set of axiom groups; its rules are
part 1's `Root` (for `identities`, `numerals`, `associativity`) and `Ladder` (the rules of
decision 0013), applied at any position (`GStep`). In the *flat* version the atoms are the
variables, and a rung's terms are a fragment `D` of `Term`: sums of atoms, linear
combinations, power products. `FEquiv A G D` is equality by steps of the rules between
terms of the fragment. For each rung:

* `φ` maps the fragment to the free algebra;
* "→": every step inside the fragment keeps `φ` (the rules hold in the free algebra);
* "←" and R6: every term equals, by such steps, the read-back `rb (φ t)`, so terms with
  the same `φ` are equal.

| Rung | Groups | Fragment | Free algebra | Theorems |
|---|---|---|---|---|
| P3, M3 | `associativity`, `commutativity` | sums (`b = true`) or products of atoms | `Multiset String` | `R1`, `R6_R1` |
| P4 | `linear` with C, A, Id, Num | linear combinations | `ℚ × (String →₀ ℚ)` | `R2`, `R6_R2` |
| M4 | `powers` with C, A, Id, Num | power products, exponents in ℕ | `ℚ × Multiplicative (String →₀ ℕ)` | `R3_powers`, `R6_powers` |
| M5 | `quotients` with `powers`, C, A, Id, Num | defined quotients, exponents in ℤ | `ℚ × Multiplicative (String →₀ ℤ)` | `R3_quotients`, `R6_quotients` |

R1 is a direct argument on the list of atoms (combs and permutations). R2 and R3 follow R4:
the fragment modulo the rules is a ℚ-module (P4) or a commutative monoid (M4, M5, where the
atoms are units), and the map from the free algebra reads every term back to its class.

`M5_collapse`: over all terms, with steps through undefined ones, the rules of M5 prove
`0 = 1`; between defined terms they do not (`M5_zero_ne_one`). So for M5 the theorem is about
steps between defined terms, which is what `FEquiv` takes.
-/

namespace FricasSymbolic.Flat

open Term

/-- A step of the rung `(A, G)` between two terms of the fragment `D`. -/
def FStep (A : Ax) (G : Group → Prop) (D : Term → Prop) (s t : Term) : Prop :=
  GStep A G s t ∧ D s ∧ D t

/-- Equality under the rung's rules, by steps that stay in the fragment `D`. -/
def FEquiv (A : Ax) (G : Group → Prop) (D : Term → Prop) : Term → Term → Prop :=
  Relation.EqvGen (FStep A G D)

section Generic

variable {A : Ax} {G : Group → Prop} {D : Term → Prop}

theorem FEquiv.refl (t : Term) : FEquiv A G D t t := Relation.EqvGen.refl t

theorem FEquiv.symm {s t : Term} (h : FEquiv A G D s t) : FEquiv A G D t s :=
  Relation.EqvGen.symm _ _ h

theorem FEquiv.trans {s t u : Term} (h1 : FEquiv A G D s t) (h2 : FEquiv A G D t u) :
    FEquiv A G D s u :=
  Relation.EqvGen.trans _ _ _ h1 h2

theorem FEquiv.step {s t : Term} (h : GStep A G s t) (hs : D s) (ht : D t) :
    FEquiv A G D s t :=
  Relation.EqvGen.rel _ _ ⟨h, hs, ht⟩

/-- Congruence: a context that keeps the fragment lifts equality. -/
theorem FEquiv.lift (f : Term → Term) (hf : ∀ a a', GStep A G a a' → GStep A G (f a) (f a'))
    (hD : ∀ a, D a → D (f a)) {a a' : Term} (h : FEquiv A G D a a') :
    FEquiv A G D (f a) (f a') := by
  induction h with
  | rel x y hxy => exact FEquiv.step (hf x y hxy.1) (hD x hxy.2.1) (hD y hxy.2.2)
  | refl => exact FEquiv.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- "→" from one step: a quantity kept by every step in the fragment is kept by `FEquiv`. -/
theorem FEquiv.invariant {β : Type*} (f : Term → β)
    (hf : ∀ s t, GStep A G s t → D s → D t → f s = f t) {s t : Term}
    (h : FEquiv A G D s t) : f s = f t := by
  induction h with
  | rel x y hxy => exact hf x y hxy.1 hxy.2.1 hxy.2.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end Generic

/-! ## R1: P3 and M3, associativity and commutativity of one operator -/

section AC

/-- The operator: `+` for `true`, `·` for `false`. -/
def bin : Bool → Term → Term → Term
  | true => .add
  | false => .mul

/-- Sums (`b = true`) or products (`b = false`) of atoms. -/
inductive IsChain (b : Bool) : Term → Prop
  | var (a : String) : IsChain b (.var a)
  | bin {s t : Term} : IsChain b s → IsChain b t → IsChain b (bin b s t)

/-- The atoms of a chain, left to right. -/
def leaves (b : Bool) : Term → List String
  | .var a => [a]
  | .add s t => if b then leaves b s ++ leaves b t else []
  | .mul s t => if b then [] else leaves b s ++ leaves b t
  | _ => []

@[simp] theorem leaves_bin (b : Bool) (s t : Term) :
    leaves b (bin b s t) = leaves b s ++ leaves b t := by
  cases b <;> simp [bin, leaves]

/-- The rung: `associativity` and `commutativity`, nothing else. -/
def acA : Ax := { assoc := true }

/-- The ladder's groups of the rung. -/
def acG (g : Group) : Prop := g = .commutativity

theorem assoc_rule (b : Bool) (x y z : Term) :
    GStep acA acG (bin b x (bin b y z)) (bin b (bin b x y) z) := by
  cases b
  · exact GStep.root (Root.assoc_mul x y z rfl)
  · exact GStep.root (Root.assoc_add x y z rfl)

theorem comm_rule (b : Bool) (x y : Term) : GStep acA acG (bin b x y) (bin b y x) := by
  cases b
  · exact GStep.ladder (g := .commutativity) rfl (Ladder.comm_mul x y)
  · exact GStep.ladder (g := .commutativity) rfl (Ladder.comm_add x y)

theorem ctx_l (b : Bool) {a a' : Term} (c : Term) (h : GStep acA acG a a') :
    GStep acA acG (bin b a c) (bin b a' c) := by
  cases b
  · exact GStep.mul_l c h
  · exact GStep.add_l c h

theorem ctx_r (b : Bool) (c : Term) {a a' : Term} (h : GStep acA acG a a') :
    GStep acA acG (bin b c a) (bin b c a') := by
  cases b
  · exact GStep.mul_r c h
  · exact GStep.add_r c h

/-- Equality of chains under P3 (`b = true`) or M3 (`b = false`). -/
abbrev AC (b : Bool) := FEquiv acA acG (IsChain b)

theorem AC.ctx_l (b : Bool) {a a' c : Term} (h : AC b a a') (hc : IsChain b c) :
    AC b (bin b a c) (bin b a' c) :=
  FEquiv.lift (fun x => bin b x c) (fun _ _ h => Flat.ctx_l b c h)
    (fun _ ha => IsChain.bin ha hc) h

theorem AC.ctx_r (b : Bool) {a a' c : Term} (hc : IsChain b c) (h : AC b a a') :
    AC b (bin b c a) (bin b c a') :=
  FEquiv.lift (fun x => bin b c x) (fun _ _ h => Flat.ctx_r b c h)
    (fun _ ha => IsChain.bin hc ha) h

/-! ### "→": a step permutes the atoms -/

theorem step_perm (b : Bool) {s t : Term} (h : GStep acA acG s t) (hs : IsChain b s)
    (ht : IsChain b t) : (leaves b s).Perm (leaves b t) := by
  induction h with
  | root r =>
    cases r <;> simp_all [acA] <;> cases b <;> simp_all [leaves]
  | ladder hg l =>
    simp only [acG] at hg
    subst hg
    cases l <;> cases b <;> simp [leaves, List.perm_append_comm]
  | add_l c _ ih =>
    cases b
    · cases hs
    · cases hs with
      | bin h1 h2 => cases ht with
        | bin h3 h4 => simpa [leaves] using (ih h1 h3).append_right _
  | add_r c _ ih =>
    cases b
    · cases hs
    · cases hs with
      | bin h1 h2 => cases ht with
        | bin h3 h4 => simpa [leaves] using (ih h2 h4).append_left _
  | mul_l c _ ih =>
    cases b
    · cases hs with
      | bin h1 h2 => cases ht with
        | bin h3 h4 => simpa [leaves] using (ih h1 h3).append_right _
    · cases hs
  | mul_r c _ ih =>
    cases b
    · cases hs with
      | bin h1 h2 => cases ht with
        | bin h3 h4 => simpa [leaves] using (ih h2 h4).append_left _
    · cases hs
  | sub_l => cases b <;> cases hs
  | sub_r => cases b <;> cases hs
  | neg => cases b <;> cases hs
  | div_l => cases b <;> cases hs
  | div_r => cases b <;> cases hs
  | pow => cases b <;> cases hs

theorem AC.perm (b : Bool) {s t : Term} (h : AC b s t) :
    (leaves b s : Multiset String) = leaves b t :=
  FEquiv.invariant (fun t => (leaves b t : Multiset String))
    (fun _ _ h hs ht => Multiset.coe_eq_coe.2 (step_perm b h hs ht)) h

/-! ### "←" and R6: every chain equals the right comb of its atoms, in any order -/

/-- The right comb `a ∘ (c₁ ∘ (… ∘ cₙ))`. -/
def comb (b : Bool) (a : String) : List String → Term
  | [] => .var a
  | c :: l => bin b (.var a) (comb b c l)

/-- The comb of a list; the empty list gives a dummy atom (never used on chains). -/
def combL (b : Bool) : List String → Term
  | [] => .var ""
  | a :: l => comb b a l

theorem comb_chain (b : Bool) (a : String) (l : List String) : IsChain b (comb b a l) := by
  induction l generalizing a with
  | nil => exact IsChain.var a
  | cons c l ih => exact IsChain.bin (IsChain.var a) (ih c)

theorem leaves_comb (b : Bool) (a : String) (l : List String) :
    leaves b (comb b a l) = a :: l := by
  induction l generalizing a with
  | nil => cases b <;> simp [comb, leaves]
  | cons c l ih => simp [comb, leaves, ih]

theorem comb_append (b : Bool) (a : String) (l : List String) (c : String)
    (m : List String) : AC b (bin b (comb b a l) (comb b c m)) (comb b a (l ++ c :: m)) := by
  induction l generalizing a with
  | nil => exact FEquiv.refl _
  | cons d l ih =>
    have h1 : AC b (bin b (bin b (.var a) (comb b d l)) (comb b c m))
        (bin b (.var a) (bin b (comb b d l) (comb b c m))) :=
      (FEquiv.step (assoc_rule b _ _ _)
        (IsChain.bin (IsChain.var a) (IsChain.bin (comb_chain b d l) (comb_chain b c m)))
        (IsChain.bin (IsChain.bin (IsChain.var a) (comb_chain b d l))
          (comb_chain b c m))).symm
    exact h1.trans (AC.ctx_r b (IsChain.var a) (ih d))

theorem chain_comb (b : Bool) {t : Term} (ht : IsChain b t) :
    ∃ a l, leaves b t = a :: l ∧ AC b t (comb b a l) := by
  induction ht with
  | var a => exact ⟨a, [], by cases b <;> simp [leaves], FEquiv.refl _⟩
  | @bin s t hs ht ihs iht =>
    obtain ⟨a, l, hl, hs'⟩ := ihs
    obtain ⟨c, m, hm, ht'⟩ := iht
    refine ⟨a, l ++ c :: m, by simp [hl, hm], ?_⟩
    exact ((AC.ctx_l b hs' ht).trans (AC.ctx_r b (comb_chain b a l) ht')).trans
      (comb_append b a l c m)

theorem combL_cons (b : Bool) (a : String) {l : List String} (hl : l ≠ []) :
    combL b (a :: l) = bin b (.var a) (combL b l) := by
  obtain ⟨c, m, rfl⟩ := List.exists_cons_of_ne_nil hl
  rfl

theorem combL_chain (b : Bool) {l : List String} (hl : l ≠ []) : IsChain b (combL b l) := by
  obtain ⟨c, m, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact comb_chain b c m

theorem comb_perm (b : Bool) {L L' : List String} (h : L.Perm L') (hL : L ≠ []) :
    AC b (combL b L) (combL b L') := by
  induction h with
  | nil => exact absurd rfl hL
  | @cons x l1 l2 p ih =>
    by_cases h1 : l1 = []
    · subst h1
      have : l2 = [] := List.Perm.eq_nil p.symm
      subst this
      exact FEquiv.refl _
    · have h2 : l2 ≠ [] := fun h => h1 (List.Perm.eq_nil (h ▸ p))
      rw [combL_cons b x h1, combL_cons b x h2]
      exact AC.ctx_r b (IsChain.var x) (ih h1)
  | swap x y l =>
    by_cases hl : l = []
    · subst hl
      exact FEquiv.step (comm_rule b _ _) (IsChain.bin (IsChain.var y) (IsChain.var x))
        (IsChain.bin (IsChain.var x) (IsChain.var y))
    · rw [combL_cons b y (List.cons_ne_nil x l), combL_cons b x hl,
        combL_cons b x (List.cons_ne_nil y l), combL_cons b y hl]
      have hR := combL_chain b hl
      have vx := IsChain.var (b := b) x
      have vy := IsChain.var (b := b) y
      have e1 : AC b (bin b (.var y) (bin b (.var x) (combL b l)))
          (bin b (bin b (.var y) (.var x)) (combL b l)) :=
        FEquiv.step (assoc_rule b _ _ _) (IsChain.bin vy (IsChain.bin vx hR))
          (IsChain.bin (IsChain.bin vy vx) hR)
      have e2 : AC b (bin b (bin b (.var y) (.var x)) (combL b l))
          (bin b (bin b (.var x) (.var y)) (combL b l)) :=
        AC.ctx_l b (FEquiv.step (comm_rule b _ _) (IsChain.bin vy vx) (IsChain.bin vx vy)) hR
      have e3 : AC b (bin b (bin b (.var x) (.var y)) (combL b l))
          (bin b (.var x) (bin b (.var y) (combL b l))) :=
        (FEquiv.step (assoc_rule b _ _ _) (IsChain.bin vx (IsChain.bin vy hR))
          (IsChain.bin (IsChain.bin vx vy) hR)).symm
      exact (e1.trans e2).trans e3
  | trans p1 _ ih1 ih2 =>
    exact (ih1 hL).trans (ih2 (fun h => hL (List.Perm.eq_nil (h ▸ p1))))

/-- **R1** (P3 for `b = true`, M3 for `b = false`): two chains are equal under the rung's
rules exactly when they have the same multiset of atoms. -/
theorem R1 (b : Bool) {s t : Term} (hs : IsChain b s) (ht : IsChain b t) :
    AC b s t ↔ (leaves b s : Multiset String) = leaves b t := by
  refine ⟨AC.perm b, fun h => ?_⟩
  obtain ⟨a, l, hl, hs'⟩ := chain_comb b hs
  obtain ⟨c, m, hm, ht'⟩ := chain_comb b ht
  rw [hl, hm, Multiset.coe_eq_coe] at h
  exact (hs'.trans (comb_perm b h (List.cons_ne_nil a l))).trans ht'.symm

/-- The read-back of R1: the comb of the sorted atoms. -/
def rb1 (b : Bool) (M : Multiset String) : Term := combL b (M.sort (· ≤ ·))

/-- **R6 for R1**: every chain equals the read-back of its multiset of atoms. -/
theorem R6_R1 (b : Bool) {t : Term} (ht : IsChain b t) :
    AC b t (rb1 b (leaves b t)) := by
  obtain ⟨a, l, hl, ht'⟩ := chain_comb b ht
  have hp : (a :: l).Perm ((↑(a :: l) : Multiset String).sort (· ≤ ·)) :=
    (Multiset.coe_eq_coe.1 (Multiset.sort_eq _ _)).symm
  unfold rb1
  rw [hl]
  exact ht'.trans (comb_perm b hp (List.cons_ne_nil a l))

end AC

/-! ## R2: P4, `linear` -/

section Linear

open MvPolynomial

/-- The rung P4: `commutativity`, `associativity`, `identities`, `numerals`, `linear`. -/
def linA : Ax := { id := true, num := true, assoc := true }

/-- The ladder's groups of P4. -/
def linG (g : Group) : Prop := g = .commutativity ∨ g = .linear

/-- The free algebra of P4: a constant and a coefficient for each atom. -/
abbrev Lin := ℚ × (String →₀ ℚ)

/-- A linear term's value; `none` outside the fragment (a product of two non-constants,
division, powers). -/
noncomputable def phiL : Term → Option Lin
  | .num q => some (q, 0)
  | .var a => some (0, Finsupp.single a 1)
  | .add s t => (phiL s).bind fun u => (phiL t).map fun v => u + v
  | .sub s t => (phiL s).bind fun u => (phiL t).map fun v => u - v
  | .neg s => (phiL s).map fun u => -u
  | .mul s t => (phiL s).bind fun u => (phiL t).bind fun v =>
      if u.2 = 0 then some (u.1 • v) else if v.2 = 0 then some (v.1 • u) else none
  | _ => none

/-- The fragment of P4: the terms with a value. -/
abbrev DL (t : Term) : Prop := ∃ u, phiL t = some u

theorem DL_num (q : ℚ) : DL (.num q) := ⟨_, rfl⟩
theorem DL_var (a : String) : DL (.var a) := ⟨_, rfl⟩
theorem DL_add {a b : Term} (ha : DL a) (hb : DL b) : DL (.add a b) := by
  obtain ⟨u, hu⟩ := ha; obtain ⟨v, hv⟩ := hb; exact ⟨u + v, by simp [phiL, hu, hv]⟩
theorem DL_sub {a b : Term} (ha : DL a) (hb : DL b) : DL (.sub a b) := by
  obtain ⟨u, hu⟩ := ha; obtain ⟨v, hv⟩ := hb; exact ⟨u - v, by simp [phiL, hu, hv]⟩
theorem DL_neg {a : Term} (ha : DL a) : DL (.neg a) := by
  obtain ⟨u, hu⟩ := ha; exact ⟨-u, by simp [phiL, hu]⟩
theorem DL_smul (c : ℚ) {a : Term} (ha : DL a) : DL (.mul (.num c) a) := by
  obtain ⟨u, hu⟩ := ha; exact ⟨c • u, by simp [phiL, hu]⟩
theorem DL_mulr {a : Term} (c : ℚ) (ha : DL a) : DL (.mul a (.num c)) := by
  obtain ⟨u, hu⟩ := ha
  by_cases h : u.2 = 0
  · exact ⟨u.1 • ((c, 0) : Lin), by simp [phiL, hu, h]⟩
  · exact ⟨c • u, by simp [phiL, hu, h]⟩

theorem DL_of_add {a b : Term} (h : DL (.add a b)) : DL a ∧ DL b := by
  obtain ⟨w, hw⟩ := h
  simp only [phiL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
  obtain ⟨u, hu, v, hv, -⟩ := hw
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
theorem DL_of_sub {a b : Term} (h : DL (.sub a b)) : DL a ∧ DL b := by
  obtain ⟨w, hw⟩ := h
  simp only [phiL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
  obtain ⟨u, hu, v, hv, -⟩ := hw
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
theorem DL_of_neg {a : Term} (h : DL (.neg a)) : DL a := by
  obtain ⟨w, hw⟩ := h
  simp only [phiL, Option.map_eq_some_iff] at hw
  obtain ⟨u, hu, -⟩ := hw
  exact ⟨u, hu⟩
theorem DL_of_mul {a b : Term} (h : DL (.mul a b)) : DL a ∧ DL b := by
  obtain ⟨w, hw⟩ := h
  simp only [phiL, Option.bind_eq_some_iff] at hw
  obtain ⟨u, hu, v, hv, -⟩ := hw
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
theorem not_DL_div (a b : Term) : ¬ DL (.div a b) := by
  rintro ⟨w, hw⟩; simp [phiL] at hw
theorem not_DL_pow (a : Term) (n : ℤ) : ¬ DL (.pow a n) := by
  rintro ⟨w, hw⟩; simp [phiL] at hw

/-! ### "→": the rules hold in the polynomial ring, where `Lin` embeds -/

/-- The terms of the fragment as polynomials. -/
noncomputable def Φ : Term → MvPolynomial String ℚ
  | .num q => C q
  | .var a => X a
  | .add s t => Φ s + Φ t
  | .sub s t => Φ s - Φ t
  | .neg s => - Φ s
  | .mul s t => Φ s * Φ t
  | _ => 0

/-- `Lin` inside the polynomial ring: the polynomials of degree at most one. -/
noncomputable def ι (u : Lin) : MvPolynomial String ℚ :=
  C u.1 + Finsupp.linearCombination ℚ (fun a => (X a : MvPolynomial String ℚ)) u.2

theorem ι_add (u v : Lin) : ι (u + v) = ι u + ι v := by
  simp only [ι, Prod.fst_add, Prod.snd_add, map_add]; ring

theorem ι_sub (u v : Lin) : ι (u - v) = ι u - ι v := by
  simp only [ι, Prod.fst_sub, Prod.snd_sub, map_sub]; ring

theorem ι_neg (u : Lin) : ι (-u) = - ι u := by
  simp only [ι, Prod.fst_neg, Prod.snd_neg, map_neg]; ring

theorem ι_smul (c : ℚ) (u : Lin) : ι (c • u) = C c * ι u := by
  simp only [ι, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, map_mul,
    smul_eq_C_mul]; ring

theorem coeff_ι_zero (u : Lin) : (ι u).coeff 0 = u.1 := by
  simp [ι, Finsupp.linearCombination_apply, Finsupp.sum, coeff_X]

theorem coeff_ι_single (u : Lin) (a : String) : (ι u).coeff (Finsupp.single a 1) = u.2 a := by
  have h0 : (0 : String →₀ ℕ) ≠ Finsupp.single a 1 :=
    (Finsupp.single_ne_zero.2 one_ne_zero).symm
  simp [ι, Finsupp.linearCombination_apply, Finsupp.sum, coeff_X, h0, Finsupp.single_left_inj]
  intro h; exact h.symm

theorem ι_injective : Function.Injective ι := by
  intro u v h
  refine Prod.ext ?_ (Finsupp.ext fun a => ?_)
  · rw [← coeff_ι_zero u, ← coeff_ι_zero v, h]
  · rw [← coeff_ι_single u a, ← coeff_ι_single v a, h]

theorem ι_phiL {t : Term} {u : Lin} (h : phiL t = some u) : ι u = Φ t := by
  induction t generalizing u with
  | num q => simp [phiL] at h; subst h; simp [ι, Φ]
  | var a => simp [phiL] at h; subst h; simp [ι, Φ]
  | add s t ihs iht =>
    simp only [phiL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, rfl⟩ := h
    rw [ι_add, ihs h1, iht h2]; rfl
  | sub s t ihs iht =>
    simp only [phiL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, rfl⟩ := h
    rw [ι_sub, ihs h1, iht h2]; rfl
  | neg s ihs =>
    simp only [phiL, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, rfl⟩ := h
    rw [ι_neg, ihs h1]; rfl
  | mul s t ihs iht =>
    simp only [phiL, Option.bind_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, h⟩ := h
    have e1 := ihs h1
    have e2 := iht h2
    show ι u = Φ s * Φ t
    split_ifs at h with c1 c2
    · cases h
      rw [ι_smul, ← e1, ← e2]
      congr 1
      simp [ι, c1]
    · cases h
      rw [ι_smul, ← e1, ← e2, mul_comm]
      congr 1
      simp [ι, c2]
  | div => simp [phiL] at h
  | pow => simp [phiL] at h

theorem Φ_root {s t : Term} (r : Root linA s t) (hs : DL s) : Φ s = Φ t := by
  cases r <;> simp_all [linA, Φ, phiL] <;> ring

theorem Φ_ladder {g : Group} (hg : linG g) {s t : Term} (l : Ladder g s t) : Φ s = Φ t := by
  rcases hg with rfl | rfl <;> cases l <;> simp [Φ] <;> ring

theorem Φ_step {s t : Term} (h : GStep linA linG s t) (hs : DL s) (ht : DL t) : Φ s = Φ t := by
  induction h with
  | root r => exact Φ_root r hs
  | ladder hg l => exact Φ_ladder hg l
  | add_l c _ ih => simp only [Φ, ih (DL_of_add hs).1 (DL_of_add ht).1]
  | add_r c _ ih => simp only [Φ, ih (DL_of_add hs).2 (DL_of_add ht).2]
  | sub_l c _ ih => simp only [Φ, ih (DL_of_sub hs).1 (DL_of_sub ht).1]
  | sub_r c _ ih => simp only [Φ, ih (DL_of_sub hs).2 (DL_of_sub ht).2]
  | neg _ ih => simp only [Φ, ih (DL_of_neg hs) (DL_of_neg ht)]
  | mul_l c _ ih => simp only [Φ, ih (DL_of_mul hs).1 (DL_of_mul ht).1]
  | mul_r c _ ih => simp only [Φ, ih (DL_of_mul hs).2 (DL_of_mul ht).2]
  | div_l => exact absurd hs (not_DL_div _ _)
  | div_r => exact absurd hs (not_DL_div _ _)
  | pow => exact absurd hs (not_DL_pow _ _)

/-- Equality of linear terms under P4. -/
abbrev LinEq := FEquiv linA linG DL

/-- Every step inside the fragment keeps the value. -/
theorem phiL_step {s t : Term} (h : GStep linA linG s t) (hs : DL s) (ht : DL t) :
    phiL s = phiL t := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  rw [hu, hv, ι_injective ((ι_phiL hu).trans ((Φ_step h ⟨u, hu⟩ ⟨v, hv⟩).trans
    (ι_phiL hv).symm))]

theorem LinEq.val {s t : Term} (h : LinEq s t) : phiL s = phiL t :=
  FEquiv.invariant phiL (fun _ _ h hs ht => phiL_step h hs ht) h

/-- Congruence for a context that keeps the fragment only for some values: a path keeps
the value, so the context needs to keep the fragment only for terms with that value. -/
theorem LinEq.lift_val (f : Term → Term)
    (hf : ∀ a a', GStep linA linG a a' → GStep linA linG (f a) (f a')) {a a' : Term}
    (hD : ∀ x, DL x → phiL x = phiL a → DL (f x)) (h : LinEq a a') : LinEq (f a) (f a') := by
  have key : ∀ x y, LinEq x y → phiL x = phiL a → LinEq (f x) (f y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      intro hx
      have hy : phiL y = phiL a := (phiL_step hxy.1 hxy.2.1 hxy.2.2).symm.trans hx
      exact FEquiv.step (hf x y hxy.1) (hD x hxy.2.1 hx) (hD y hxy.2.2 hy)
    | refl => intro _; exact FEquiv.refl _
    | symm x y hxy ih =>
      intro hy
      exact (ih ((LinEq.val hxy).trans hy)).symm
    | trans x y z hxy _ ih1 ih2 =>
      intro hx
      exact (ih1 hx).trans (ih2 ((LinEq.val hxy).symm.trans hx))
  exact key a a' h rfl

/-! ### "←": the fragment modulo the rules is a ℚ-module -/

/-- The terms of the fragment. -/
def LT := {t : Term // DL t}

instance LT.setoid : Setoid LT where
  r s t := LinEq s.1 t.1
  iseqv := ⟨fun t => FEquiv.refl t.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The fragment modulo the rules of P4. -/
def QL := Quotient LT.setoid

/-- The class of a term of the fragment. -/
def mkL (t : Term) (h : DL t) : QL := Quotient.mk _ ⟨t, h⟩

theorem mkL_eq {s t : Term} {hs : DL s} {ht : DL t} (h : LinEq s t) : mkL s hs = mkL t ht :=
  Quotient.sound h

theorem mkL_congr {s t : Term} {hs : DL s} {ht : DL t} (h : s = t) : mkL s hs = mkL t ht := by
  subst h; rfl

theorem mkL_step {s t : Term} (h : GStep linA linG s t) (hs : DL s) (ht : DL t) :
    mkL s hs = mkL t ht :=
  mkL_eq (FEquiv.step h hs ht)

theorem root_step {s t : Term} (r : Root linA s t) : GStep linA linG s t := GStep.root r

theorem lin_step {s t : Term} (l : Ladder .linear s t) : GStep linA linG s t :=
  GStep.ladder (Or.inr rfl) l

theorem comm_step {s t : Term} (l : Ladder .commutativity s t) : GStep linA linG s t :=
  GStep.ladder (Or.inl rfl) l

theorem QL.ind {p : QL → Prop} (h : ∀ t ht, p (mkL t ht)) (x : QL) : p x :=
  Quotient.ind (fun t => h t.1 t.2) x

theorem LinEq.add {a a' b b' : Term} (ha : LinEq a a') (hb : LinEq b b') (hb0 : DL b) (ha0 : DL a') :
    LinEq (.add a b) (.add a' b') :=
  (FEquiv.lift (fun x => .add x b) (fun _ _ h => GStep.add_l b h)
    (fun _ hx => DL_add hx hb0) ha).trans
  (FEquiv.lift (fun x => .add a' x) (fun _ _ h => GStep.add_r a' h)
    (fun _ hx => DL_add ha0 hx) hb)

instance : Add QL :=
  ⟨Quotient.map₂ (fun s t => ⟨.add s.1 t.1, DL_add s.2 t.2⟩)
    (fun _ a' ha b _ hb => LinEq.add ha hb b.2 a'.2)⟩

instance : Neg QL :=
  ⟨Quotient.map (fun s => ⟨.neg s.1, DL_neg s.2⟩)
    (fun _ _ ha => FEquiv.lift (fun x => .neg x) (fun _ _ h => GStep.neg h)
      (fun _ hx => DL_neg hx) ha)⟩

instance : Zero QL := ⟨mkL (.num 0) (DL_num 0)⟩

instance : SMul ℚ QL :=
  ⟨fun c => Quotient.map (fun s => ⟨.mul (.num c) s.1, DL_smul c s.2⟩)
    (fun _ _ ha => FEquiv.lift (fun x => .mul (.num c) x) (fun _ _ h => GStep.mul_r _ h)
      (fun _ hx => DL_smul c hx) ha)⟩

@[simp] theorem mkL_add (a b : Term) (ha : DL a) (hb : DL b) :
    mkL a ha + mkL b hb = mkL (.add a b) (DL_add ha hb) := rfl
@[simp] theorem mkL_neg (a : Term) (ha : DL a) : -mkL a ha = mkL (.neg a) (DL_neg ha) := rfl
@[simp] theorem mkL_smul (c : ℚ) (a : Term) (ha : DL a) :
    c • mkL a ha = mkL (.mul (.num c) a) (DL_smul c ha) := rfl
theorem zero_def : (0 : QL) = mkL (.num 0) (DL_num 0) := rfl

/-- `x + (-1)·x = 0`, the step behind negation. -/
theorem mkL_cancel (a : Term) (ha : DL a) :
    mkL (.add (.mul (.num (-1)) a) a) (DL_add (DL_smul _ ha) ha) = 0 := by
  have h1 : mkL (.add (.mul (.num (-1)) a) a) (DL_add (DL_smul _ ha) ha)
      = mkL (.add (.mul (.num (-1)) a) (.mul (.num 1) a)) (DL_add (DL_smul _ ha) (DL_smul _ ha)) :=
    (mkL_step (GStep.add_r _ (root_step (Root.id_mul_l a rfl))) _ _).symm
  rw [h1, mkL_step (lin_step (Ladder.lin_collect a (-1) 1)) _ (DL_smul _ ha)]
  norm_num
  exact mkL_step (lin_step (Ladder.lin_zero a)) _ _

instance : AddCommGroup QL where
  add_assoc := by
    intro a b c
    induction a using QL.ind; induction b using QL.ind; induction c using QL.ind
    simp only [mkL_add]
    exact (mkL_step (root_step (Root.assoc_add _ _ _ rfl)) _ _).symm
  zero_add := by
    intro a; induction a using QL.ind
    rw [zero_def, mkL_add]; exact mkL_step (root_step (Root.id_add_l _ rfl)) _ _
  add_zero := by
    intro a; induction a using QL.ind
    rw [zero_def, mkL_add]; exact mkL_step (root_step (Root.id_add_r _ rfl)) _ _
  add_comm := by
    intro a b; induction a using QL.ind; induction b using QL.ind
    simp only [mkL_add]; exact mkL_step (comm_step (Ladder.comm_add _ _)) _ _
  neg_add_cancel := by
    intro a; induction a using QL.ind with
    | h a ha =>
      rw [mkL_neg, mkL_add, mkL_step (GStep.add_l a (lin_step (Ladder.lin_neg a))) _
        (DL_add (DL_smul _ ha) ha)]
      exact mkL_cancel a ha
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℚ QL where
  one_smul := by
    intro a; induction a using QL.ind
    rw [mkL_smul]; exact mkL_step (root_step (Root.id_mul_l _ rfl)) _ _
  mul_smul := by
    intro c d a; induction a using QL.ind
    simp only [mkL_smul]; exact (mkL_step (lin_step (Ladder.lin_scale _ _ _)) _ _).symm
  smul_zero := by
    intro c
    rw [zero_def, mkL_smul, mkL_step (root_step (Root.num_mul c 0 rfl)) _ (DL_num _), mul_zero]
  smul_add := by
    intro c a b; induction a using QL.ind; induction b using QL.ind
    simp only [mkL_smul, mkL_add]; exact mkL_step (lin_step (Ladder.lin_distrib _ _ _)) _ _
  add_smul := by
    intro c d a; induction a using QL.ind
    simp only [mkL_smul, mkL_add]; exact (mkL_step (lin_step (Ladder.lin_collect _ _ _)) _ _).symm
  zero_smul := by
    intro a; induction a using QL.ind
    rw [mkL_smul, zero_def]; exact mkL_step (lin_step (Ladder.lin_zero _)) _ _

/-- The class of `1`. -/
def oneL : QL := mkL (.num 1) (DL_num 1)

/-- The free algebra's elements in the quotient. -/
noncomputable def psiL : Lin →ₗ[ℚ] QL :=
  (LinearMap.toSpanSingleton ℚ QL oneL).coprod
    (Finsupp.linearCombination ℚ fun a => mkL (.var a) (DL_var a))

theorem psiL_const (c : ℚ) : psiL (c, 0) = mkL (.num c) (DL_num c) := by
  simp only [psiL, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, map_zero, add_zero,
    oneL, mkL_smul]
  exact (mkL_step (root_step (Root.num_mul c 1 rfl)) _ (DL_num _)).trans
    (mkL_congr (by rw [mul_one]))

theorem psiL_phiL {t : Term} {u : Lin} (h : phiL t = some u) :
    psiL u = mkL t ⟨u, h⟩ := by
  induction t generalizing u with
  | num q => simp [phiL] at h; subst h; exact psiL_const q
  | var a =>
    simp [phiL] at h; subst h
    simp [psiL, LinearMap.coprod_apply]
  | add s t ihs iht =>
    simp only [phiL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, rfl⟩ := h
    rw [map_add, ihs h1, iht h2]; rfl
  | sub s t ihs iht =>
    simp only [phiL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, rfl⟩ := h
    rw [map_sub, ihs h1, iht h2, sub_eq_add_neg]
    show mkL (.add s (.neg t)) (DL_add ⟨_, h1⟩ (DL_neg ⟨_, h2⟩)) = _
    refine (mkL_step (GStep.add_r _ (lin_step (Ladder.lin_neg t))) _ (DL_add ⟨_, h1⟩
      (DL_smul _ ⟨_, h2⟩))).trans ?_
    exact (mkL_step (lin_step (Ladder.lin_sub s t)) _ _).symm
  | neg s ihs =>
    simp only [phiL, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, rfl⟩ := h
    rw [map_neg, ihs h1]; rfl
  | mul s t ihs iht =>
    have h' := h
    simp only [phiL, Option.bind_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, h⟩ := h
    have hs : DL s := ⟨u1, h1⟩
    have ht : DL t := ⟨u2, h2⟩
    split_ifs at h with c1 c2
    · -- `s` is the constant `u1.1`
      cases h
      have hsc : LinEq s (.num u1.1) := by
        have e := (ihs h1).symm.trans (by rw [show u1 = (u1.1, 0) from Prod.ext rfl c1,
          psiL_const])
        exact Quotient.exact e
      have hmul : LinEq (.mul s t) (.mul (.num u1.1) t) :=
        LinEq.lift_val (fun x => .mul x t) (fun _ _ g => GStep.mul_l t g)
          (fun x _ hv => by
            rw [h1] at hv
            exact ⟨u1.1 • u2, by simp [phiL, hv, h2, c1]⟩) hsc
      rw [map_smul, iht h2, mkL_smul]
      exact (mkL_eq hmul).symm
    · -- `t` is the constant `u2.1`
      cases h
      have htc : LinEq t (.num u2.1) := by
        have e := (iht h2).symm.trans (by rw [show u2 = (u2.1, 0) from Prod.ext rfl c2,
          psiL_const])
        exact Quotient.exact e
      have hmul : LinEq (.mul s t) (.mul s (.num u2.1)) :=
        LinEq.lift_val (fun x => .mul s x) (fun _ _ g => GStep.mul_r s g)
          (fun x _ hv => by
            rw [h2] at hv
            exact ⟨u2.1 • u1, by simp [phiL, hv, h1, c1, c2]⟩) htc
      rw [map_smul, ihs h1, mkL_smul]
      exact (mkL_eq (hmul.trans (FEquiv.step (comm_step (Ladder.comm_mul _ _))
        (DL_mulr _ hs) (DL_smul _ hs)))).symm
  | div => simp [phiL] at h
  | pow => simp [phiL] at h

/-- **R2** (P4): two linear terms are equal under the rules of `linear` (with
`commutativity`, `associativity`, `identities`, `numerals`) exactly when they have the
same constant and the same coefficients. -/
theorem R2 {s t : Term} (hs : DL s) (ht : DL t) : LinEq s t ↔ phiL s = phiL t := by
  refine ⟨LinEq.val, fun h => ?_⟩
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  rw [hu, hv, Option.some_inj] at h
  subst h
  exact Quotient.exact ((psiL_phiL hu).symm.trans (psiL_phiL hv))

/-- The sum of a list of terms, right-nested, ending in `0`. -/
def sumT : List Term → Term
  | [] => .num 0
  | x :: l => .add x (sumT l)

/-- The read-back of R2: the atoms in order with their coefficients, then the constant. -/
def rbL (u : Lin) : Term :=
  .add (sumT ((u.2.support.sort (· ≤ ·)).map fun a => .mul (.num (u.2 a)) (.var a)))
    (.num u.1)

theorem DL_sumT (l : List String) (f : String → ℚ) :
    DL (sumT (l.map fun a => .mul (.num (f a)) (.var a))) := by
  induction l with
  | nil => exact DL_num 0
  | cons a l ih => exact DL_add (DL_smul _ (DL_var a)) ih

theorem DL_rbL (u : Lin) : DL (rbL u) := DL_add (DL_sumT _ _) (DL_num _)

theorem mkL_sumT (l : List String) (f : String → ℚ) :
    mkL (sumT (l.map fun a => .mul (.num (f a)) (.var a))) (DL_sumT l f)
      = (l.map fun a => f a • mkL (.var a) (DL_var a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show mkL (.mul (.num (f a)) (.var a)) (DL_smul _ (DL_var a))
        + mkL (sumT (l.map fun a => .mul (.num (f a)) (.var a))) (DL_sumT l f)
      = f a • mkL (.var a) (DL_var a) + (l.map fun a => f a • mkL (.var a) (DL_var a)).sum
    rw [ih]; rfl

theorem mkL_rbL (u : Lin) : mkL (rbL u) (DL_rbL u) = psiL u := by
  have e := mkL_sumT (u.2.support.sort (· ≤ ·)) u.2
  have hsum : ((u.2.support.sort (· ≤ ·)).map fun a => u.2 a • mkL (.var a) (DL_var a)).sum
      = Finsupp.linearCombination ℚ (fun a => mkL (.var a) (DL_var a)) u.2 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_map_val,
      ← Finset.sort_eq u.2.support (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]
  rw [show psiL u = psiL (u.1, 0) + psiL (0, u.2) by
    rw [← map_add]; congr 1; ext <;> simp, psiL_const]
  simp only [psiL, LinearMap.coprod_apply, map_zero, zero_add]
  rw [← hsum, ← e, add_comm, mkL_add]
  rfl

/-- **R6 for R2**: every linear term equals the read-back of its value. -/
theorem R6_R2 {t : Term} {u : Lin} (h : phiL t = some u) : LinEq t (rbL u) :=
  Quotient.exact ((psiL_phiL h).symm.trans (mkL_rbL u).symm)

end Linear

/-! ## R3, M4: `powers` -/

section Powers

/-- The rung M4: `commutativity`, `associativity`, `identities`, `numerals`, `powers`. -/
def powA : Ax := { id := true, num := true, assoc := true }

/-- The ladder's groups of M4. -/
def powG (g : Group) : Prop := g = .commutativity ∨ g = .powers

/-- The free algebra of M4: a coefficient and a power product with exponents in ℕ. -/
abbrev Pw := ℚ × Multiplicative (String →₀ ℕ)

/-- A power product's value; `none` outside the fragment (sums, division, negative
powers). -/
noncomputable def phiP : Term → Option Pw
  | .num q => some (q, 1)
  | .var a => some (1, Multiplicative.ofAdd (Finsupp.single a 1))
  | .mul s t => (phiP s).bind fun u => (phiP t).map fun v => u * v
  | .pow s n => if 0 ≤ n then (phiP s).map fun u => u ^ n.toNat else none
  | _ => none

/-- The fragment of M4. -/
abbrev DP (t : Term) : Prop := ∃ u, phiP t = some u

/-- The same value, total (used where the term is in the fragment). -/
noncomputable def ΦP : Term → Pw
  | .num q => (q, 1)
  | .var a => (1, Multiplicative.ofAdd (Finsupp.single a 1))
  | .mul s t => ΦP s * ΦP t
  | .pow s n => ΦP s ^ n.toNat
  | _ => 1

theorem phiP_eq {t : Term} {u : Pw} (h : phiP t = some u) : u = ΦP t := by
  induction t generalizing u with
  | num q => simp [phiP] at h; simp [ΦP, h]
  | var a => simp [phiP] at h; simp [ΦP, h]
  | mul s t ihs iht =>
    simp only [phiP, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, rfl⟩ := h
    simp [ΦP, ihs h1, iht h2]
  | pow s n ihs =>
    simp only [phiP] at h
    split_ifs at h with hn
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, rfl⟩ := h
    simp [ΦP, ihs h1]
  | add => simp [phiP] at h
  | sub => simp [phiP] at h
  | neg => simp [phiP] at h
  | div => simp [phiP] at h

theorem DP_of_mul {a b : Term} (h : DP (.mul a b)) : DP a ∧ DP b := by
  obtain ⟨w, hw⟩ := h
  simp only [phiP, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
  obtain ⟨u, hu, v, hv, -⟩ := hw
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

theorem DP_of_pow {a : Term} {n : ℤ} (h : DP (.pow a n)) : DP a ∧ 0 ≤ n := by
  obtain ⟨w, hw⟩ := h
  simp only [phiP] at hw
  split_ifs at hw with hn
  · simp only [Option.map_eq_some_iff] at hw
    obtain ⟨u, hu, -⟩ := hw
    exact ⟨⟨u, hu⟩, hn⟩

theorem DP_mul {a b : Term} (ha : DP a) (hb : DP b) : DP (.mul a b) := by
  obtain ⟨u, hu⟩ := ha; obtain ⟨v, hv⟩ := hb; exact ⟨u * v, by simp [phiP, hu, hv]⟩

theorem DP_pow {a : Term} (ha : DP a) {n : ℤ} (hn : 0 ≤ n) : DP (.pow a n) := by
  obtain ⟨u, hu⟩ := ha; exact ⟨u ^ n.toNat, by simp [phiP, hu, hn]⟩

theorem DP_num (q : ℚ) : DP (.num q) := ⟨_, rfl⟩
theorem DP_var (a : String) : DP (.var a) := ⟨_, rfl⟩

theorem not_DP {t : Term} (h : DP t)
    (ht : (∃ a b, t = .add a b) ∨ (∃ a b, t = .sub a b) ∨ (∃ a, t = .neg a) ∨
      (∃ a b, t = .div a b)) : False := by
  obtain ⟨w, hw⟩ := h
  rcases ht with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ <;> simp [phiP] at hw

/-! ### "→": the rules hold in `Pw` -/

theorem ΦP_root {s t : Term} (r : Root powA s t) (hs : DP s) : ΦP s = ΦP t := by
  cases r with
  | id_pow1 x => simp [ΦP]
  | id_pow0 x => simp [ΦP]; rfl
  | id_mul_l x => exact one_mul _
  | id_mul_r x => exact mul_one _
  | num_mul p q => simp [ΦP]
  | num_pow p n _ _ =>
    have hn := (DP_of_pow hs).2
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp [ΦP]
  | assoc_mul x y z => simp [ΦP, mul_assoc]
  | an_mul x n m => simp [ΦP, mul_assoc]
  | ann_l x h => exact absurd h (by decide)
  | ann_r x h => exact absurd h (by decide)
  | _ => exact (not_DP hs (by simp)).elim

theorem ΦP_ladder {g : Group} (hg : powG g) {s t : Term} (l : Ladder g s t) (hs : DP s) :
    ΦP s = ΦP t := by
  rcases hg with rfl | rfl
  · cases l <;> simp [ΦP, mul_comm]
  · cases l with
    | pow_add x m n hm hn =>
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      show ΦP x ^ (j : ℤ).toNat * ΦP x ^ (k : ℤ).toNat = ΦP x ^ ((j : ℤ) + k).toNat
      rw [← Int.natCast_add, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, pow_add]
    | pow_pow x m n hm hn =>
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      show (ΦP x ^ (j : ℤ).toNat) ^ (k : ℤ).toNat = ΦP x ^ ((j : ℤ) * k).toNat
      rw [← Int.natCast_mul, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, pow_mul]
    | pow_mul x y n hn => simp [ΦP, mul_pow]

theorem ΦP_step {s t : Term} (h : GStep powA powG s t) (hs : DP s) (ht : DP t) :
    ΦP s = ΦP t := by
  induction h with
  | root r => exact ΦP_root r hs
  | ladder hg l => exact ΦP_ladder hg l hs
  | mul_l c _ ih => simp only [ΦP, ih (DP_of_mul hs).1 (DP_of_mul ht).1]
  | mul_r c _ ih => simp only [ΦP, ih (DP_of_mul hs).2 (DP_of_mul ht).2]
  | pow n _ ih => simp only [ΦP, ih (DP_of_pow hs).1 (DP_of_pow ht).1]
  | add_l => exact (not_DP hs (by simp)).elim
  | add_r => exact (not_DP hs (by simp)).elim
  | sub_l => exact (not_DP hs (by simp)).elim
  | sub_r => exact (not_DP hs (by simp)).elim
  | neg => exact (not_DP hs (by simp)).elim
  | div_l => exact (not_DP hs (by simp)).elim
  | div_r => exact (not_DP hs (by simp)).elim

/-- Equality of power products under M4. -/
abbrev PowEq := FEquiv powA powG DP

theorem phiP_step {s t : Term} (h : GStep powA powG s t) (hs : DP s) (ht : DP t) :
    phiP s = phiP t := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  rw [hu, hv, phiP_eq hu, phiP_eq hv, ΦP_step h ⟨u, hu⟩ ⟨v, hv⟩]

theorem PowEq.val {s t : Term} (h : PowEq s t) : phiP s = phiP t :=
  FEquiv.invariant phiP (fun _ _ h hs ht => phiP_step h hs ht) h

/-! ### "←": the fragment modulo the rules is a commutative monoid -/

/-- The terms of the fragment. -/
def PT := {t : Term // DP t}

instance PT.setoid : Setoid PT where
  r s t := PowEq s.1 t.1
  iseqv := ⟨fun t => FEquiv.refl t.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The fragment modulo the rules of M4. -/
def QP := Quotient PT.setoid

/-- The class of a term of the fragment. -/
def mkP (t : Term) (h : DP t) : QP := Quotient.mk _ ⟨t, h⟩

theorem mkP_congr {s t : Term} {hs : DP s} {ht : DP t} (h : s = t) : mkP s hs = mkP t ht := by
  subst h; rfl

theorem mkP_step {s t : Term} (h : GStep powA powG s t) (hs : DP s) (ht : DP t) :
    mkP s hs = mkP t ht :=
  Quotient.sound (FEquiv.step h hs ht)

theorem QP.ind {p : QP → Prop} (h : ∀ t ht, p (mkP t ht)) (x : QP) : p x :=
  Quotient.ind (fun t => h t.1 t.2) x

instance : Mul QP :=
  ⟨Quotient.map₂ (fun s t => ⟨.mul s.1 t.1, DP_mul s.2 t.2⟩)
    (fun _ a' ha b _ hb =>
      (FEquiv.lift (fun x => .mul x b.1) (fun _ _ h => GStep.mul_l _ h)
        (fun _ hx => DP_mul hx b.2) ha).trans
      (FEquiv.lift (fun x => .mul a'.1 x) (fun _ _ h => GStep.mul_r _ h)
        (fun _ hx => DP_mul a'.2 hx) hb))⟩

instance : One QP := ⟨mkP (.num 1) (DP_num 1)⟩

@[simp] theorem mkP_mul (a b : Term) (ha : DP a) (hb : DP b) :
    mkP a ha * mkP b hb = mkP (.mul a b) (DP_mul ha hb) := rfl

theorem one_defP : (1 : QP) = mkP (.num 1) (DP_num 1) := rfl

instance : CommMonoid QP where
  mul_assoc := by
    intro a b c
    induction a using QP.ind; induction b using QP.ind; induction c using QP.ind
    simp only [mkP_mul]
    exact (mkP_step (GStep.root (Root.assoc_mul _ _ _ rfl)) _ _).symm
  one_mul := by
    intro a; induction a using QP.ind
    rw [one_defP, mkP_mul]; exact mkP_step (GStep.root (Root.id_mul_l _ rfl)) _ _
  mul_one := by
    intro a; induction a using QP.ind
    rw [one_defP, mkP_mul]; exact mkP_step (GStep.root (Root.id_mul_r _ rfl)) _ _
  mul_comm := by
    intro a b; induction a using QP.ind; induction b using QP.ind
    simp only [mkP_mul]
    exact mkP_step (GStep.ladder (Or.inl rfl) (Ladder.comm_mul _ _)) _ _

/-- Powers in the quotient are the term `pow`. -/
theorem mkP_pow (a : Term) (ha : DP a) (k : ℕ) :
    mkP a ha ^ k = mkP (.pow a k) (DP_pow ha (Int.natCast_nonneg k)) := by
  induction k with
  | zero =>
    rw [pow_zero, one_defP]
    exact (mkP_step (GStep.root (Root.id_pow0 a rfl)) _ _).symm
  | succ k ih =>
    rw [pow_succ, ih]
    have h1 : mkP a ha = mkP (.pow a 1) (DP_pow ha zero_le_one) :=
      (mkP_step (GStep.root (Root.id_pow1 a rfl)) _ _).symm
    rw [h1, mkP_mul]
    refine (mkP_step (GStep.ladder (Or.inr rfl)
      (Ladder.pow_add a k 1 (Int.natCast_nonneg k) zero_le_one)) _
      (DP_pow ha (by omega))).trans (mkP_congr ?_)
    push_cast; rfl

/-- Numerals in the quotient. -/
noncomputable def numHomP : ℚ →* QP where
  toFun q := mkP (.num q) (DP_num q)
  map_one' := rfl
  map_mul' p q := (mkP_step (GStep.root (Root.num_mul p q rfl)) _ (DP_num _)).symm

/-- Power products in the quotient. -/
noncomputable def monoHomP : Multiplicative (String →₀ ℕ) →* QP where
  toFun m := (Multiplicative.toAdd m).prod fun a k => mkP (.var a) (DP_var a) ^ k
  map_one' := by simp
  map_mul' m n := by
    simp only [toAdd_mul]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- The free algebra's elements in the quotient. -/
noncomputable def psiP : Pw →* QP := numHomP.coprod monoHomP

theorem psiP_phiP {t : Term} {u : Pw} (h : phiP t = some u) : psiP u = mkP t ⟨u, h⟩ := by
  induction t generalizing u with
  | num q =>
    simp [phiP] at h; subst h
    rw [psiP, MonoidHom.coprod_apply, map_one, mul_one]; rfl
  | var a =>
    simp [phiP] at h; subst h
    rw [psiP, MonoidHom.coprod_apply, map_one, one_mul]
    show (Multiplicative.toAdd (Multiplicative.ofAdd (Finsupp.single a 1))).prod
      (fun a k => mkP (.var a) (DP_var a) ^ k) = _
    rw [toAdd_ofAdd, Finsupp.prod_single_index (by rw [pow_zero]), pow_one]
  | mul s t ihs iht =>
    simp only [phiP, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, rfl⟩ := h
    rw [map_mul, ihs h1, iht h2]; rfl
  | pow s n ihs =>
    have h' := h
    simp only [phiP] at h
    split_ifs at h with hn
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, rfl⟩ := h
    rw [map_pow, ihs h1, mkP_pow]
    exact mkP_congr (by rw [Int.toNat_of_nonneg hn])
  | add => simp [phiP] at h
  | sub => simp [phiP] at h
  | neg => simp [phiP] at h
  | div => simp [phiP] at h

/-- **R3 for M4**: two power products are equal under the rules of `powers` (with
`commutativity`, `associativity`, `identities`, `numerals`) exactly when they have the same
coefficient and the same exponents. -/
theorem R3_powers {s t : Term} (hs : DP s) (ht : DP t) : PowEq s t ↔ phiP s = phiP t := by
  refine ⟨PowEq.val, fun h => ?_⟩
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  rw [hu, hv, Option.some_inj] at h
  subst h
  exact Quotient.exact ((psiP_phiP hu).symm.trans (psiP_phiP hv))

/-- The product of a list of terms, right-nested, ending in `1`. -/
def prodT : List Term → Term
  | [] => .num 1
  | x :: l => .mul x (prodT l)

/-- The exponents of a power product. -/
def ex (u : Pw) : String →₀ ℕ := Multiplicative.toAdd u.2

/-- The read-back of R3 for M4: the coefficient, then the atoms in order with their
exponents. -/
def rbP (u : Pw) : Term :=
  .mul (.num u.1) (prodT (((ex u).support.sort (· ≤ ·)).map fun a => .pow (.var a) (ex u a)))

theorem DP_prodT (l : List String) (f : String → ℕ) :
    DP (prodT (l.map fun a => .pow (.var a) (f a))) := by
  induction l with
  | nil => exact DP_num 1
  | cons a l ih => exact DP_mul (DP_pow (DP_var a) (Int.natCast_nonneg _)) ih

theorem DP_rbP (u : Pw) : DP (rbP u) := DP_mul (DP_num _) (DP_prodT _ _)

theorem mkP_prodT (l : List String) (f : String → ℕ) :
    mkP (prodT (l.map fun a => .pow (.var a) (f a))) (DP_prodT l f)
      = (l.map fun a => mkP (.var a) (DP_var a) ^ f a).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show mkP (.pow (.var a) (f a)) (DP_pow (DP_var a) (Int.natCast_nonneg _))
        * mkP (prodT (l.map fun a => .pow (.var a) (f a))) (DP_prodT l f)
      = mkP (.var a) (DP_var a) ^ f a * (l.map fun a => mkP (.var a) (DP_var a) ^ f a).prod
    rw [ih, mkP_pow]

theorem mkP_rbP (u : Pw) : mkP (rbP u) (DP_rbP u) = psiP u := by
  have e := mkP_prodT ((ex u).support.sort (· ≤ ·)) (ex u)
  have hprod : (((ex u).support.sort (· ≤ ·)).map
      fun a => mkP (.var a) (DP_var a) ^ (ex u a)).prod = monoHomP u.2 := by
    show _ = (ex u).prod fun a k => mkP (.var a) (DP_var a) ^ k
    rw [Finsupp.prod, ← Finset.prod_map_val, ← Finset.sort_eq (ex u).support (· ≤ ·),
      Multiset.map_coe, Multiset.prod_coe]
  show mkP (.num u.1) (DP_num _) * mkP _ (DP_prodT _ _) = psiP u
  rw [e, hprod, psiP, MonoidHom.coprod_apply]
  rfl

/-- **R6 for M4**: every power product equals the read-back of its value. -/
theorem R6_powers {t : Term} {u : Pw} (h : phiP t = some u) : PowEq t (rbP u) :=
  Quotient.exact ((psiP_phiP h).symm.trans (mkP_rbP u).symm)

end Powers

/-! ## R3, M5: `quotients` -/

section Quotients

/-- The rung M5: `commutativity`, `associativity`, `identities`, `numerals`, `powers`,
`quotients`. -/
def quoA : Ax := { id := true, num := true, assoc := true }

/-- The ladder's groups of M5. -/
def quoG (g : Group) : Prop := g = .commutativity ∨ g = .powers ∨ g = .quotients

/-- The free algebra of M5: a coefficient and a power product with exponents in ℤ. -/
abbrev Pz := ℚ × Multiplicative (String →₀ ℤ)

/-- A quotient's value; `none` outside the fragment (sums) and where it is undefined
(division by a zero coefficient, a zero coefficient to a negative power). -/
noncomputable def phiZ : Term → Option Pz
  | .num q => some (q, 1)
  | .var a => some (1, Multiplicative.ofAdd (Finsupp.single a 1))
  | .mul s t => (phiZ s).bind fun u => (phiZ t).map fun v => u * v
  | .div s t => (phiZ s).bind fun u => (phiZ t).bind fun v =>
      if v.1 = 0 then none else some (u / v)
  | .pow s n => (phiZ s).bind fun u => if u.1 = 0 ∧ n < 0 then none else some (u ^ n)
  | _ => none

/-- The fragment of M5: the defined quotients. -/
abbrev DZ (t : Term) : Prop := ∃ u, phiZ t = some u

/-- The same value, total. -/
noncomputable def ΦZ : Term → Pz
  | .num q => (q, 1)
  | .var a => (1, Multiplicative.ofAdd (Finsupp.single a 1))
  | .mul s t => ΦZ s * ΦZ t
  | .div s t => ΦZ s / ΦZ t
  | .pow s n => ΦZ s ^ n
  | _ => 1

theorem phiZ_eq {t : Term} {u : Pz} (h : phiZ t = some u) : u = ΦZ t := by
  induction t generalizing u with
  | num q => simp [phiZ] at h; simp [ΦZ, h]
  | var a => simp [phiZ] at h; simp [ΦZ, h]
  | mul s t ihs iht =>
    simp only [phiZ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, rfl⟩ := h
    simp [ΦZ, ihs h1, iht h2]
  | div s t ihs iht =>
    simp only [phiZ, Option.bind_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, h⟩ := h
    split_ifs at h
    cases h
    simp [ΦZ, ihs h1, iht h2]
  | pow s n ihs =>
    simp only [phiZ, Option.bind_eq_some_iff] at h
    obtain ⟨u1, h1, h⟩ := h
    split_ifs at h
    cases h
    simp [ΦZ, ihs h1]
  | add => simp [phiZ] at h
  | sub => simp [phiZ] at h
  | neg => simp [phiZ] at h

theorem DZ_num (q : ℚ) : DZ (.num q) := ⟨_, rfl⟩
theorem DZ_var (a : String) : DZ (.var a) := ⟨_, rfl⟩

theorem DZ_mul {a b : Term} (ha : DZ a) (hb : DZ b) : DZ (.mul a b) := by
  obtain ⟨u, hu⟩ := ha; obtain ⟨v, hv⟩ := hb; exact ⟨u * v, by simp [phiZ, hu, hv]⟩

theorem DZ_pow {a : Term} {u : Pz} (ha : phiZ a = some u) {n : ℤ} (h : ¬ (u.1 = 0 ∧ n < 0)) :
    DZ (.pow a n) :=
  ⟨u ^ n, by simp [phiZ, ha, h]⟩

theorem DZ_of_mul {a b : Term} (h : DZ (.mul a b)) : DZ a ∧ DZ b := by
  obtain ⟨w, hw⟩ := h
  simp only [phiZ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
  obtain ⟨u, hu, v, hv, -⟩ := hw
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

theorem DZ_of_div {a b : Term} (h : DZ (.div a b)) : DZ a ∧ DZ b := by
  obtain ⟨w, hw⟩ := h
  simp only [phiZ, Option.bind_eq_some_iff] at hw
  obtain ⟨u, hu, v, hv, -⟩ := hw
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

theorem DZ_of_pow {a : Term} {n : ℤ} (h : DZ (.pow a n)) :
    DZ a ∧ ¬ ((ΦZ a).1 = 0 ∧ n < 0) := by
  obtain ⟨w, hw⟩ := h
  simp only [phiZ, Option.bind_eq_some_iff] at hw
  obtain ⟨u, hu, hw⟩ := hw
  split_ifs at hw with hc
  exact ⟨⟨u, hu⟩, by rw [← phiZ_eq hu]; exact hc⟩

theorem not_DZ {t : Term} (h : DZ t)
    (ht : (∃ a b, t = .add a b) ∨ (∃ a b, t = .sub a b) ∨ (∃ a, t = .neg a)) : False := by
  obtain ⟨w, hw⟩ := h
  rcases ht with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ <;> simp [phiZ] at hw

/-! ### "→": the rules hold in `Pz` where both sides are defined -/

/-- `x^m · x^n = x^(m+n)` in `Pz`, when `x`'s coefficient is nonzero or both exponents are
natural. -/
theorem Pz_zpow_add (u : Pz) {m n : ℤ} (hm : ¬ (u.1 = 0 ∧ m < 0)) (hn : ¬ (u.1 = 0 ∧ n < 0)) :
    u ^ m * u ^ n = u ^ (m + n) := by
  refine Prod.ext ?_ ?_
  · show u.1 ^ m * u.1 ^ n = u.1 ^ (m + n)
    by_cases hz : u.1 = 0
    · have hm' : 0 ≤ m := by by_contra h'; exact hm ⟨hz, by omega⟩
      have hn' : 0 ≤ n := by by_contra h'; exact hn ⟨hz, by omega⟩
      by_cases h0 : m + n = 0
      · have : m = 0 ∧ n = 0 := by omega
        rw [this.1, this.2]; simp
      · exact (zpow_add' (Or.inr (Or.inl h0))).symm
    · exact (zpow_add₀ hz m n).symm
  · show u.2 ^ m * u.2 ^ n = u.2 ^ (m + n)
    exact (zpow_add _ _ _).symm

theorem ΦZ_root {s t : Term} (r : Root quoA s t) (hs : DZ s) : ΦZ s = ΦZ t := by
  cases r with
  | id_pow1 x => simp [ΦZ]
  | id_pow0 x => simp [ΦZ]; rfl
  | id_mul_l x => exact one_mul _
  | id_mul_r x => exact mul_one _
  | id_div x => exact div_one _
  | num_mul p q => simp [ΦZ]
  | num_div p q _ _ => simp [ΦZ]
  | num_pow p n _ _ => simp [ΦZ]
  | assoc_mul x y z => simp [ΦZ, mul_assoc]
  | an_mul x n m => simp [ΦZ, mul_assoc]
  | ann_l x h => exact absurd h (by decide)
  | ann_r x h => exact absurd h (by decide)
  | inv_div x h => exact absurd h (by decide)
  | _ => exact (not_DZ hs (by simp)).elim

theorem ΦZ_ladder {g : Group} (hg : quoG g) {s t : Term} (l : Ladder g s t) (hs : DZ s) :
    ΦZ s = ΦZ t := by
  rcases hg with rfl | rfl | rfl
  · cases l with
    | comm_mul x y => exact mul_comm _ _
    | comm_add => exact (not_DZ hs (by simp)).elim
  · cases l with
    | pow_add x m n hm hn =>
      exact Pz_zpow_add (ΦZ x) (fun h => by omega) (fun h => by omega)
    | pow_pow x m n _ _ => exact (zpow_mul _ _ _).symm
    | pow_mul x y n _ => exact mul_zpow _ _ _
  · cases l with
    | quo_div x y => show ΦZ x / ΦZ y = ΦZ x * ΦZ y ^ (-1 : ℤ); rw [zpow_neg_one, div_eq_mul_inv]
    | quo_add x m n =>
      have h1 := (DZ_of_pow (DZ_of_mul hs).1).2
      have h2 := (DZ_of_pow (DZ_of_mul hs).2).2
      exact Pz_zpow_add (ΦZ x) h1 h2
    | quo_pow x m n => exact (zpow_mul _ _ _).symm
    | quo_mul x y n => exact mul_zpow _ _ _

theorem ΦZ_step {s t : Term} (h : GStep quoA quoG s t) (hs : DZ s) (ht : DZ t) :
    ΦZ s = ΦZ t := by
  induction h with
  | root r => exact ΦZ_root r hs
  | ladder hg l => exact ΦZ_ladder hg l hs
  | mul_l c _ ih => simp only [ΦZ, ih (DZ_of_mul hs).1 (DZ_of_mul ht).1]
  | mul_r c _ ih => simp only [ΦZ, ih (DZ_of_mul hs).2 (DZ_of_mul ht).2]
  | div_l c _ ih => simp only [ΦZ, ih (DZ_of_div hs).1 (DZ_of_div ht).1]
  | div_r c _ ih => simp only [ΦZ, ih (DZ_of_div hs).2 (DZ_of_div ht).2]
  | pow n _ ih => simp only [ΦZ, ih (DZ_of_pow hs).1 (DZ_of_pow ht).1]
  | add_l => exact (not_DZ hs (by simp)).elim
  | add_r => exact (not_DZ hs (by simp)).elim
  | sub_l => exact (not_DZ hs (by simp)).elim
  | sub_r => exact (not_DZ hs (by simp)).elim
  | neg => exact (not_DZ hs (by simp)).elim

/-- Equality of defined quotients under M5. -/
abbrev QuoEq := FEquiv quoA quoG DZ

theorem phiZ_step {s t : Term} (h : GStep quoA quoG s t) (hs : DZ s) (ht : DZ t) :
    phiZ s = phiZ t := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  rw [hu, hv, phiZ_eq hu, phiZ_eq hv, ΦZ_step h ⟨u, hu⟩ ⟨v, hv⟩]

theorem QuoEq.val {s t : Term} (h : QuoEq s t) : phiZ s = phiZ t :=
  FEquiv.invariant phiZ (fun _ _ h hs ht => phiZ_step h hs ht) h

/-! ### "←": the defined quotients modulo the rules are a commutative monoid in which the
atoms are units -/

/-- The terms of the fragment. -/
def ZT := {t : Term // DZ t}

instance ZT.setoid : Setoid ZT where
  r s t := QuoEq s.1 t.1
  iseqv := ⟨fun t => FEquiv.refl t.1, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The defined quotients modulo the rules of M5. -/
def QZ := Quotient ZT.setoid

/-- The class of a defined quotient. -/
def mkZ (t : Term) (h : DZ t) : QZ := Quotient.mk _ ⟨t, h⟩

theorem mkZ_congr {s t : Term} {hs : DZ s} {ht : DZ t} (h : s = t) : mkZ s hs = mkZ t ht := by
  subst h; rfl

theorem mkZ_step {s t : Term} (h : GStep quoA quoG s t) (hs : DZ s) (ht : DZ t) :
    mkZ s hs = mkZ t ht :=
  Quotient.sound (FEquiv.step h hs ht)

theorem QZ.ind {p : QZ → Prop} (h : ∀ t ht, p (mkZ t ht)) (x : QZ) : p x :=
  Quotient.ind (fun t => h t.1 t.2) x

instance : Mul QZ :=
  ⟨Quotient.map₂ (fun s t => ⟨.mul s.1 t.1, DZ_mul s.2 t.2⟩)
    (fun _ a' ha b _ hb =>
      (FEquiv.lift (fun x => .mul x b.1) (fun _ _ h => GStep.mul_l _ h)
        (fun _ hx => DZ_mul hx b.2) ha).trans
      (FEquiv.lift (fun x => .mul a'.1 x) (fun _ _ h => GStep.mul_r _ h)
        (fun _ hx => DZ_mul a'.2 hx) hb))⟩

instance : One QZ := ⟨mkZ (.num 1) (DZ_num 1)⟩

@[simp] theorem mkZ_mul (a b : Term) (ha : DZ a) (hb : DZ b) :
    mkZ a ha * mkZ b hb = mkZ (.mul a b) (DZ_mul ha hb) := rfl

theorem one_defZ : (1 : QZ) = mkZ (.num 1) (DZ_num 1) := rfl

theorem quo_step {g : Group} (hg : quoG g) {s t : Term} (l : Ladder g s t) :
    GStep quoA quoG s t :=
  GStep.ladder hg l

instance : CommMonoid QZ where
  mul_assoc := by
    intro a b c
    induction a using QZ.ind; induction b using QZ.ind; induction c using QZ.ind
    simp only [mkZ_mul]
    exact (mkZ_step (GStep.root (Root.assoc_mul _ _ _ rfl)) _ _).symm
  one_mul := by
    intro a; induction a using QZ.ind
    rw [one_defZ, mkZ_mul]; exact mkZ_step (GStep.root (Root.id_mul_l _ rfl)) _ _
  mul_one := by
    intro a; induction a using QZ.ind
    rw [one_defZ, mkZ_mul]; exact mkZ_step (GStep.root (Root.id_mul_r _ rfl)) _ _
  mul_comm := by
    intro a b; induction a using QZ.ind; induction b using QZ.ind
    simp only [mkZ_mul]
    exact mkZ_step (quo_step (Or.inl rfl) (Ladder.comm_mul _ _)) _ _

/-- `t^m · t^n = t^(m+n)` in the quotient, where both powers are defined. -/
theorem mkZ_pow_add {a : Term} {u : Pz} (ha : phiZ a = some u) {m n : ℤ}
    (hm : ¬ (u.1 = 0 ∧ m < 0)) (hn : ¬ (u.1 = 0 ∧ n < 0)) (hmn : ¬ (u.1 = 0 ∧ m + n < 0)) :
    mkZ (.pow a m) (DZ_pow ha hm) * mkZ (.pow a n) (DZ_pow ha hn)
      = mkZ (.pow a (m + n)) (DZ_pow ha hmn) :=
  mkZ_step (quo_step (Or.inr (Or.inr rfl)) (Ladder.quo_add a m n)) _ _

/-- Natural powers in the quotient are the term `pow`. -/
theorem mkZ_pow {a : Term} {u : Pz} (ha : phiZ a = some u) (k : ℕ) :
    mkZ a ⟨u, ha⟩ ^ k = mkZ (.pow a k) (DZ_pow ha (fun h => by omega)) := by
  induction k with
  | zero =>
    rw [pow_zero, one_defZ]
    exact (mkZ_step (GStep.root (Root.id_pow0 a rfl)) _ _).symm
  | succ k ih =>
    rw [pow_succ, ih]
    have h1 : mkZ a ⟨u, ha⟩ = mkZ (.pow a 1) (DZ_pow ha (fun h => by omega)) :=
      (mkZ_step (GStep.root (Root.id_pow1 a rfl)) _ _).symm
    rw [h1, mkZ_pow_add ha (fun h => by omega) (fun h => by omega) (fun h => by omega)]
    exact mkZ_congr (by push_cast; rfl)

theorem mkZ_pow_zero {a : Term} {n : ℤ} (hn : n = 0) (h : DZ (.pow a n)) :
    mkZ (.pow a n) h = 1 := by
  subst hn; exact mkZ_step (GStep.root (Root.id_pow0 a rfl)) h (DZ_num 1)

/-- Numerals in the quotient. -/
noncomputable def numHomZ : ℚ →* QZ where
  toFun q := mkZ (.num q) (DZ_num q)
  map_one' := rfl
  map_mul' p q := (mkZ_step (GStep.root (Root.num_mul p q rfl)) _ (DZ_num _)).symm

theorem phiZ_var (a : String) :
    phiZ (.var a) = some (1, Multiplicative.ofAdd (Finsupp.single a 1)) := rfl

/-- An atom is a unit of the quotient: its inverse is `a^(-1)`. -/
noncomputable def unitVar (a : String) : QZˣ where
  val := mkZ (.var a) (DZ_var a)
  inv := mkZ (.pow (.var a) (-1)) (DZ_pow (phiZ_var a) (by simp))
  val_inv := by
    have h1 : mkZ (.var a) (DZ_var a) = mkZ (.pow (.var a) 1) (DZ_pow (phiZ_var a) (by simp)) :=
      (mkZ_step (GStep.root (Root.id_pow1 _ rfl)) _ _).symm
    rw [h1, mkZ_pow_add (phiZ_var a) (by simp) (by simp) (by simp)]
    exact mkZ_pow_zero (by norm_num) _
  inv_val := by
    rw [mul_comm]
    have h1 : mkZ (.var a) (DZ_var a) = mkZ (.pow (.var a) 1) (DZ_pow (phiZ_var a) (by simp)) :=
      (mkZ_step (GStep.root (Root.id_pow1 _ rfl)) _ _).symm
    rw [h1, mkZ_pow_add (phiZ_var a) (by simp) (by simp) (by simp)]
    exact mkZ_pow_zero (by norm_num) _

/-- Power products, with exponents in ℤ, in the units of the quotient. -/
noncomputable def unitsHomZ : Multiplicative (String →₀ ℤ) →* QZˣ where
  toFun m := (Multiplicative.toAdd m).prod fun a k => unitVar a ^ k
  map_one' := by simp
  map_mul' m n := by
    simp only [toAdd_mul]
    exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

/-- The free algebra's elements in the quotient. -/
noncomputable def psiZ : Pz →* QZ := numHomZ.coprod ((Units.coeHom QZ).comp unitsHomZ)

theorem psiZ_one_ofAdd (a : String) (k : ℤ) :
    psiZ (1, Multiplicative.ofAdd (Finsupp.single a k)) = ((unitVar a ^ k : QZˣ) : QZ) := by
  rw [psiZ, MonoidHom.coprod_apply, map_one, one_mul, MonoidHom.comp_apply, Units.coeHom_apply]
  congr 1
  show (Multiplicative.toAdd (Multiplicative.ofAdd (Finsupp.single a k))).prod
    (fun a k => unitVar a ^ k) = _
  rw [toAdd_ofAdd, Finsupp.prod_single_index (by rw [zpow_zero])]

/-- Integer powers: if `psiZ` reads `t` back to its class, it reads `t^n` back to the class
of `t^n`, wherever that power is defined. -/
theorem psiZ_pow {t : Term} {v : Pz} (hv : phiZ t = some v) (ht : psiZ v = mkZ t ⟨v, hv⟩)
    {n : ℤ} (hn : ¬ (v.1 = 0 ∧ n < 0)) : psiZ (v ^ n) = mkZ (.pow t n) (DZ_pow hv hn) := by
  rcases le_or_gt 0 n with h0 | h0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [zpow_natCast, map_pow, ht, mkZ_pow hv]
  · -- the coefficient is nonzero, so both sides are inverse to the `k`-th power
    have hc : v.1 ≠ 0 := fun h => hn ⟨h, h0⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk0 : ¬ (v.1 = 0 ∧ (k : ℤ) < 0) := fun h => hc h.1
    have hZ : psiZ (v ^ (k : ℤ)) = mkZ (.pow t k) (DZ_pow hv hk0) := by
      rw [zpow_natCast, map_pow, ht, mkZ_pow hv]
    have hX : psiZ (v ^ n) * psiZ (v ^ (k : ℤ)) = 1 := by
      rw [← map_mul, Pz_zpow_add v hn hk0, hk, neg_add_cancel, zpow_zero, map_one]
    have hY : mkZ (.pow t n) (DZ_pow hv hn) * mkZ (.pow t k) (DZ_pow hv hk0) = 1 := by
      rw [mkZ_pow_add hv hn hk0 (fun h => hc h.1)]
      exact mkZ_pow_zero (by omega) _
    rw [hZ] at hX
    calc psiZ (v ^ n) = psiZ (v ^ n) * (mkZ (.pow t k) (DZ_pow hv hk0)
          * mkZ (.pow t n) (DZ_pow hv hn)) := by rw [mul_comm (mkZ (.pow t k) _), hY, mul_one]
      _ = mkZ (.pow t n) (DZ_pow hv hn) := by rw [← mul_assoc, hX, one_mul]

theorem psiZ_phiZ {t : Term} {u : Pz} (h : phiZ t = some u) : psiZ u = mkZ t ⟨u, h⟩ := by
  induction t generalizing u with
  | num q =>
    simp [phiZ] at h; subst h
    rw [psiZ, MonoidHom.coprod_apply, map_one, mul_one]; rfl
  | var a =>
    simp [phiZ] at h; subst h
    rw [psiZ_one_ofAdd, zpow_one]; rfl
  | mul s t ihs iht =>
    simp only [phiZ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, rfl⟩ := h
    rw [map_mul, ihs h1, iht h2]; rfl
  | div s t ihs iht =>
    have h' := h
    simp only [phiZ, Option.bind_eq_some_iff] at h
    obtain ⟨u1, h1, u2, h2, h⟩ := h
    split_ifs at h with hc
    cases h
    have hp := psiZ_pow h2 (iht h2) (n := -1) (fun h => hc h.1)
    have e : psiZ (u1 / u2) = psiZ u1 * psiZ (u2 ^ (-1 : ℤ)) := by
      rw [div_eq_mul_inv, ← zpow_neg_one, map_mul]
    rw [e, ihs h1, hp, mkZ_mul]
    exact (mkZ_step (quo_step (Or.inr (Or.inr rfl)) (Ladder.quo_div s t)) _ _).symm
  | pow s n ihs =>
    simp only [phiZ, Option.bind_eq_some_iff] at h
    obtain ⟨u1, h1, h⟩ := h
    split_ifs at h with hc
    cases h
    exact psiZ_pow h1 (ihs h1) hc
  | add => simp [phiZ] at h
  | sub => simp [phiZ] at h
  | neg => simp [phiZ] at h

/-- **R3 for M5**: two defined quotients are equal under the rules of `quotients` (with
`commutativity`, `associativity`, `identities`, `numerals`, `powers`), by steps between
defined terms, exactly when they have the same coefficient and the same exponents. -/
theorem R3_quotients {s t : Term} (hs : DZ s) (ht : DZ t) : QuoEq s t ↔ phiZ s = phiZ t := by
  refine ⟨QuoEq.val, fun h => ?_⟩
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  rw [hu, hv, Option.some_inj] at h
  subst h
  exact Quotient.exact ((psiZ_phiZ hu).symm.trans (psiZ_phiZ hv))

/-- The exponents of a quotient's power product. -/
def exz (u : Pz) : String →₀ ℤ := Multiplicative.toAdd u.2

/-- The read-back of R3 for M5: the coefficient, then the atoms in order with their
exponents. -/
def rbZ (u : Pz) : Term :=
  .mul (.num u.1) (prodT (((exz u).support.sort (· ≤ ·)).map fun a => .pow (.var a) (exz u a)))

theorem DZ_prodT (l : List String) (f : String → ℤ) :
    DZ (prodT (l.map fun a => .pow (.var a) (f a))) := by
  induction l with
  | nil => exact DZ_num 1
  | cons a l ih => exact DZ_mul (DZ_pow (phiZ_var a) (by simp)) ih

theorem DZ_rbZ (u : Pz) : DZ (rbZ u) := DZ_mul (DZ_num _) (DZ_prodT _ _)

theorem mkZ_var_pow (a : String) (k : ℤ) :
    mkZ (.pow (.var a) k) (DZ_pow (phiZ_var a) (by simp)) = ((unitVar a ^ k : QZˣ) : QZ) := by
  rw [← psiZ_one_ofAdd]
  have hp := psiZ_pow (phiZ_var a) (by rw [psiZ_one_ofAdd, zpow_one]; rfl) (n := k) (by simp)
  rw [← hp]
  congr 1
  refine Prod.ext (by simp) ?_
  show (Multiplicative.ofAdd (Finsupp.single a 1)) ^ k = Multiplicative.ofAdd (Finsupp.single a k)
  rw [← ofAdd_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem mkZ_prodT (l : List String) (f : String → ℤ) :
    mkZ (prodT (l.map fun a => .pow (.var a) (f a))) (DZ_prodT l f)
      = (l.map fun a => ((unitVar a ^ f a : QZˣ) : QZ)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show mkZ (.pow (.var a) (f a)) (DZ_pow (phiZ_var a) (by simp))
        * mkZ (prodT (l.map fun a => .pow (.var a) (f a))) (DZ_prodT l f)
      = ((unitVar a ^ f a : QZˣ) : QZ) * (l.map fun a => ((unitVar a ^ f a : QZˣ) : QZ)).prod
    rw [ih, mkZ_var_pow]

theorem mkZ_rbZ (u : Pz) : mkZ (rbZ u) (DZ_rbZ u) = psiZ u := by
  have e := mkZ_prodT ((exz u).support.sort (· ≤ ·)) (exz u)
  have hprod : (((exz u).support.sort (· ≤ ·)).map
      fun a => ((unitVar a ^ exz u a : QZˣ) : QZ)).prod = ((unitsHomZ u.2 : QZˣ) : QZ) := by
    show _ = (((exz u).prod fun a k => unitVar a ^ k : QZˣ) : QZ)
    rw [Finsupp.prod, Units.coe_prod, ← Finset.prod_map_val,
      ← Finset.sort_eq (exz u).support (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]
  show mkZ (.num u.1) (DZ_num _) * mkZ _ (DZ_prodT _ _) = psiZ u
  rw [e, hprod, psiZ, MonoidHom.coprod_apply]
  rfl

/-- **R6 for M5**: every defined quotient equals the read-back of its value. -/
theorem R6_quotients {t : Term} {u : Pz} (h : phiZ t = some u) : QuoEq t (rbZ u) :=
  Quotient.exact ((psiZ_phiZ h).symm.trans (mkZ_rbZ u).symm)

/-! ### Regression: over all terms, the rules of M5 prove `0 = 1` -/

theorem eqvGen_map {α : Type*} {r : α → α → Prop} (f : α → α)
    (hf : ∀ x y, r x y → r (f x) (f y)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen r (f a) (f b) := by
  induction h with
  | rel x y h => exact .rel _ _ (hf x y h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- Must fail for `=_A` over all terms: the congruence generated by the rules of M5, with
steps through undefined terms, identifies `0` and `1`. Path:
`1 = 0^0 ← 0^1·0^(-1) ← 0·0^(-1) ← (0·0)·0^(-1) ← 0·(0·0^(-1))` and
`0·(0·0^(-1)) → 0·1 → 0`, where the middle uses the first part inside a product. Every step
is sound where its left side is defined (E1), but `0^(-1)` is not, which is why `QuoEq`
uses steps between defined terms. -/
theorem M5_collapse : Relation.EqvGen (GStep quoA quoG) (.num 0) (.num 1) := by
  let z : Term := .num 0
  let zi : Term := .pow z (-1)
  have qa : quoG .quotients := Or.inr (Or.inr rfl)
  -- `0·0^(-1)` equals `1`
  have e1 : Relation.EqvGen (GStep quoA quoG) (.mul z zi) (.num 1) := by
    have s1 : GStep quoA quoG (.mul (.pow z 1) zi) (.mul z zi) :=
      GStep.mul_l zi (GStep.root (Root.id_pow1 z rfl))
    have s2 : GStep quoA quoG (.mul (.pow z 1) zi) (.pow z (1 + -1)) :=
      GStep.ladder qa (Ladder.quo_add z 1 (-1))
    have s3 : GStep quoA quoG (.pow z 0) (.num 1) := GStep.root (Root.id_pow0 z rfl)
    exact ((Relation.EqvGen.rel _ _ s1).symm.trans _ _ _ (Relation.EqvGen.rel _ _ s2)).trans
      _ _ _ (Relation.EqvGen.rel _ _ s3)
  -- `0·(0·0^(-1))` equals `0` (through `0·1`)
  have e2 : Relation.EqvGen (GStep quoA quoG) (.mul z (.mul z zi)) z := by
    have c : Relation.EqvGen (GStep quoA quoG) (.mul z (.mul z zi)) (.mul z (.num 1)) :=
      eqvGen_map (fun x => .mul z x) (fun _ _ h => GStep.mul_r z h) e1
    exact c.trans _ _ _ (Relation.EqvGen.rel _ _ (GStep.root (Root.id_mul_r z rfl)))
  -- both are `(0·0)·0^(-1)`
  have a1 : GStep quoA quoG (.mul z (.mul z zi)) (.mul (.mul z z) zi) :=
    GStep.root (Root.assoc_mul z z zi rfl)
  have a0 : GStep quoA quoG (.mul z z) (.num (0 * 0)) := GStep.root (Root.num_mul 0 0 rfl)
  rw [mul_zero] at a0
  have a2 : GStep quoA quoG (.mul (.mul z z) zi) (.mul z zi) := GStep.mul_l zi a0
  exact (e2.symm.trans _ _ _ (Relation.EqvGen.rel _ _ a1)).trans _ _ _
    ((Relation.EqvGen.rel _ _ a2).trans _ _ _ e1)

/-- Between defined terms `0` and `1` stay apart (R3). -/
theorem M5_zero_ne_one : ¬ QuoEq (.num 0) (.num 1) := by
  intro h
  have := QuoEq.val h
  simp [phiZ] at this

end Quotients

end FricasSymbolic.Flat

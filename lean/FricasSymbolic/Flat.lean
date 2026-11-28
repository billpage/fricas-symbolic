import FricasSymbolic.Groups
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.String.Basic

/-!
# Part 3, flat rungs: the rules of a rung generate exactly its free algebra

Plan §5.1–5.2, R1–R3 and R6. A rung is a set of axiom groups; its rules are part 1's
`Root` (for `identities`, `numerals`, `associativity`) and `Ladder` (for the groups of
decision 0013), applied at any position (`GStep`). In the *flat* version the atoms are
the variables and a rung's terms are a fragment of `Term`: sums of atoms, linear
combinations, power products. `FEquiv A G D` is equality by steps of the rules that stay in
the fragment `D`. For each rung:

* `φ` maps the fragment to the free algebra (`Multiset`, `Finsupp`, …);
* "→": every step inside the fragment keeps `φ` (the rules hold in the free algebra);
* "←" and R6: every term is equal, by such steps, to the read-back `rb (φ t)`, so terms with
  the same `φ` are equal.

This file: generic definitions, and R1 (P3 and M3: associativity and commutativity of one
operator, `Multiset`).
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
  have hp : (a :: l).Perm (Multiset.sort (· ≤ ·) (↑(a :: l) : Multiset String)) :=
    (Multiset.coe_eq_coe.1 (Multiset.sort_eq _ _)).symm
  unfold rb1
  rw [hl]
  exact ht'.trans (comb_perm b hp (List.cons_ne_nil a l))

end AC

end FricasSymbolic.Flat

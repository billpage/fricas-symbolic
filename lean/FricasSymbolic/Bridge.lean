import FricasSymbolic.Flat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Part 4, E3 and E4: evaluation into `D` respects the rules

Plan §6, E3 and E4; decision 0011 (the bridge `eval` of `SymbolicTermFunctions2(R, A, D)`).

`InputFormEvaluation(D)` (`src/algebra/gsexpr.spad`) evaluates a term in any `D : Ring`.
What it can interpret depends on two categories of `D`:

* numerals: an integer always; a fractional numeral only if `D has Algebra(Fraction Integer)`;
* division and negative powers: only if `D has Field`, and then they fail on `0`
  ("division by zero").

Any other case stops with an error. `Interp D` records these two choices: `nq` interprets
numerals, partially, and `iv` gives inverses, partially. `evalG I ρ` is the evaluation, with
`none` where FriCAS stops. The four combinations are `Interp.ofRing`, `Interp.ofAlgebra`,
`Interp.ofField` and `Interp.ofFieldAlgebra`.

`SymbolicTermFunctions2` refuses a `D` without the category asserting a group's axioms: a
commutative ring for `commutativity`, `linear`, `powers`, `ring`; a field for `quotients`,
`field`; `Fraction Integer` in `D` for `numerals`. Given these, every step of the rules
refines evaluation in `D`: where the left side has a value, the right side has the same
value (`E3_commRing`, `E3_field`). With admissibility (spec §3.4: `linear`, `powers`, and
through them `quotients`, `ring`, `field`, require `numerals`), the field case with numerals
is E1 read in `D`. So `eval` of a normal form agrees with `eval` of the term wherever the
term has a value, and equal terms (by steps between terms with values in `D`) have equal
values (`respects`).

E4: without commutativity, evaluation into any ring respects the rules of part 1's groups
(`identities`, `annihilation`, `involutions`, `numerals`, `associativity`); the rules of
`linear` and `ring` hold there too (`E4_linear_ring`). `E4_matrices`: the rule `x·y → y·x`
fails for 2×2 matrices.
-/

namespace FricasSymbolic.Bridge

open Term

/-- What `InputFormEvaluation(D)` interprets: numerals (`nq`) and inverses (`iv`), each
partial, with the laws the rules need. -/
structure Interp (D : Type) [Ring D] where
  nq : ℚ → Option D
  iv : D → Option D
  nq_zero : nq 0 = some 0
  nq_one : nq 1 = some 1
  nq_neg : ∀ {p : ℚ} {a : D}, nq p = some a → nq (-p) = some (-a)
  nq_add : ∀ {p q : ℚ} {a b : D}, nq p = some a → nq q = some b → nq (p + q) = some (a + b)
  nq_mul : ∀ {p q : ℚ} {a b : D}, nq p = some a → nq q = some b → nq (p * q) = some (a * b)
  iv_spec : ∀ {x z : D}, iv x = some z → x * z = 1 ∧ z * x = 1

variable {D : Type}

/-- Every numeral has a value, by a ring map from `ℚ` (`D has Algebra(Fraction Integer)`). -/
def Interp.Full [Ring D] (I : Interp D) : Prop := ∃ f : ℚ →+* D, ∀ q, I.nq q = some (f q)

/-! ### The four interpretations of `InputFormEvaluation` -/

section Instances

/-- Integer numerals only. -/
def nqZ [Ring D] (q : ℚ) : Option D := if q.den = 1 then some (q.num : D) else none

theorem nqZ_iff [Ring D] {q : ℚ} {a : D} : nqZ q = some a ↔ ∃ n : ℤ, q = n ∧ a = n := by
  unfold nqZ
  constructor
  · intro h
    split_ifs at h with hq
    exact ⟨q.num, ((Rat.den_eq_one_iff q).1 hq).symm, (Option.some_injective _ h).symm⟩
  · rintro ⟨n, rfl, rfl⟩
    simp [Rat.den_intCast, Rat.num_intCast]

theorem nqZ_int [Ring D] (n : ℤ) : nqZ (n : ℚ) = some (n : D) := nqZ_iff.2 ⟨n, rfl, rfl⟩

theorem nqZ_neg [Ring D] {p : ℚ} {a : D} (h : nqZ p = some a) : nqZ (-p) = some (-a) := by
  obtain ⟨n, rfl, rfl⟩ := nqZ_iff.1 h
  exact nqZ_iff.2 ⟨-n, by push_cast; rfl, by push_cast; rfl⟩

theorem nqZ_add [Ring D] {p q : ℚ} {a b : D} (hp : nqZ p = some a) (hq : nqZ q = some b) :
    nqZ (p + q) = some (a + b) := by
  obtain ⟨n, rfl, rfl⟩ := nqZ_iff.1 hp
  obtain ⟨m, rfl, rfl⟩ := nqZ_iff.1 hq
  exact nqZ_iff.2 ⟨n + m, by push_cast; rfl, by push_cast; rfl⟩

theorem nqZ_mul [Ring D] {p q : ℚ} {a b : D} (hp : nqZ p = some a) (hq : nqZ q = some b) :
    nqZ (p * q) = some (a * b) := by
  obtain ⟨n, rfl, rfl⟩ := nqZ_iff.1 hp
  obtain ⟨m, rfl, rfl⟩ := nqZ_iff.1 hq
  exact nqZ_iff.2 ⟨n * m, by push_cast; rfl, by push_cast; rfl⟩

/-- `D : Ring`, not a field, without `Fraction Integer`. -/
def Interp.ofRing (D : Type) [Ring D] : Interp D where
  nq := nqZ
  iv _ := none
  nq_zero := by simpa using nqZ_int (D := D) 0
  nq_one := by simpa using nqZ_int (D := D) 1
  nq_neg := nqZ_neg
  nq_add := nqZ_add
  nq_mul := nqZ_mul
  iv_spec := by intro x z h; cases h

/-- `D : Ring` with `Fraction Integer`, not a field. -/
def Interp.ofAlgebra (D : Type) [Ring D] [Algebra ℚ D] : Interp D where
  nq q := some (algebraMap ℚ D q)
  iv _ := none
  nq_zero := by simp
  nq_one := by simp
  nq_neg := by intro p a h; cases h; simp
  nq_add := by intro p q a b h1 h2; cases h1; cases h2; simp
  nq_mul := by intro p q a b h1 h2; cases h1; cases h2; simp
  iv_spec := by intro x z h; cases h

/-- Inverses in a field, failing on `0`. -/
def ivF [Field D] [DecidableEq D] (x : D) : Option D := if x = 0 then none else some x⁻¹

theorem ivF_spec [Field D] [DecidableEq D] {x z : D} (h : ivF x = some z) :
    x * z = 1 ∧ z * x = 1 := by
  unfold ivF at h
  split_ifs at h with hx
  cases h
  exact ⟨mul_inv_cancel₀ hx, inv_mul_cancel₀ hx⟩

/-- `D : Field` without `Fraction Integer` (e.g. a prime field). -/
def Interp.ofField (D : Type) [Field D] [DecidableEq D] : Interp D where
  nq := nqZ
  iv := ivF
  nq_zero := by simpa using nqZ_int (D := D) 0
  nq_one := by simpa using nqZ_int (D := D) 1
  nq_neg := nqZ_neg
  nq_add := nqZ_add
  nq_mul := nqZ_mul
  iv_spec := ivF_spec

/-- `D : Field` with `Fraction Integer`. -/
def Interp.ofFieldAlgebra (D : Type) [Field D] [DecidableEq D] [Algebra ℚ D] : Interp D where
  nq q := some (algebraMap ℚ D q)
  iv := ivF
  nq_zero := by simp
  nq_one := by simp
  nq_neg := by intro p a h; cases h; simp
  nq_add := by intro p q a b h1 h2; cases h1; cases h2; exact congrArg some (map_add _ _ _)
  nq_mul := by intro p q a b h1 h2; cases h1; cases h2; exact congrArg some (map_mul _ _ _)
  iv_spec := ivF_spec

theorem Interp.ofAlgebra_full (D : Type) [Ring D] [Algebra ℚ D] : (Interp.ofAlgebra D).Full :=
  ⟨algebraMap ℚ D, fun _ => rfl⟩

theorem Interp.ofFieldAlgebra_full (D : Type) [Field D] [DecidableEq D] [Algebra ℚ D] :
    (Interp.ofFieldAlgebra D).Full :=
  ⟨algebraMap ℚ D, fun _ => rfl⟩

end Instances

/-! ### Evaluation -/

/-- Evaluation of a term in `D`, as `InputFormEvaluation(D)` does it; `none` where FriCAS
stops with an error. -/
def evalG [Ring D] (I : Interp D) (ρ : String → D) : Term → Option D
  | .num q => I.nq q
  | .var a => some (ρ a)
  | .add a b => do let x ← evalG I ρ a; let y ← evalG I ρ b; pure (x + y)
  | .sub a b => do let x ← evalG I ρ a; let y ← evalG I ρ b; pure (x - y)
  | .neg a => do let x ← evalG I ρ a; pure (-x)
  | .mul a b => do let x ← evalG I ρ a; let y ← evalG I ρ b; pure (x * y)
  | .div a b => do
      let x ← evalG I ρ a; let y ← evalG I ρ b; let z ← I.iv y; pure (x * z)
  | .pow a n => do
      let x ← evalG I ρ a
      if 0 ≤ n then pure (x ^ n.toNat) else do let z ← I.iv x; pure (z ^ (-n).toNat)

/-- `s` refines `t` in `D`: where `t` has a value, `s` has the same value. -/
def RefinesG [Ring D] (I : Interp D) (ρ : String → D) (s t : Term) : Prop :=
  ∀ v, evalG I ρ t = some v → evalG I ρ s = some v

section EvalLemmas

variable [Ring D] (I : Interp D) (ρ : String → D)

@[simp] theorem evalG_num (q : ℚ) : evalG I ρ (.num q) = I.nq q := rfl
@[simp] theorem evalG_var (a : String) : evalG I ρ (.var a) = some (ρ a) := rfl

theorem evalG_add {a b : Term} {v : D} : evalG I ρ (.add a b) = some v ↔
    ∃ x y, evalG I ρ a = some x ∧ evalG I ρ b = some y ∧ x + y = v := by
  simp [evalG, Option.bind_eq_some_iff]
theorem evalG_sub {a b : Term} {v : D} : evalG I ρ (.sub a b) = some v ↔
    ∃ x y, evalG I ρ a = some x ∧ evalG I ρ b = some y ∧ x - y = v := by
  simp [evalG, Option.bind_eq_some_iff]
theorem evalG_mul {a b : Term} {v : D} : evalG I ρ (.mul a b) = some v ↔
    ∃ x y, evalG I ρ a = some x ∧ evalG I ρ b = some y ∧ x * y = v := by
  simp [evalG, Option.bind_eq_some_iff]
theorem evalG_neg {a : Term} {v : D} : evalG I ρ (.neg a) = some v ↔
    ∃ x, evalG I ρ a = some x ∧ -x = v := by
  simp [evalG, Option.bind_eq_some_iff]
theorem evalG_div {a b : Term} {v : D} : evalG I ρ (.div a b) = some v ↔
    ∃ x y z, evalG I ρ a = some x ∧ evalG I ρ b = some y ∧ I.iv y = some z ∧ x * z = v := by
  simp [evalG, Option.bind_eq_some_iff]
theorem evalG_pow {a : Term} {n : ℤ} {v : D} : evalG I ρ (.pow a n) = some v ↔
    ∃ x, evalG I ρ a = some x ∧
      ((0 ≤ n ∧ x ^ n.toNat = v) ∨ (n < 0 ∧ ∃ z, I.iv x = some z ∧ z ^ (-n).toNat = v)) := by
  rcases hx : evalG I ρ a with _ | x
  · simp [evalG, hx]
  · by_cases hn : 0 ≤ n
    · simp [evalG, hx, hn]
    · rcases hz : I.iv x with _ | z
      · simp [evalG, hx, hn, hz]
      · simp [evalG, hx, hn, hz, show n < 0 by omega]

theorem evalG_pow_nat {a : Term} {n : ℤ} {x : D} (hn : 0 ≤ n) (hx : evalG I ρ a = some x) :
    evalG I ρ (.pow a n) = some (x ^ n.toNat) :=
  (evalG_pow I ρ).2 ⟨x, hx, Or.inl ⟨hn, rfl⟩⟩

end EvalLemmas

/-! ### Uniqueness of inverses -/

theorem inv_eq [Ring D] {x y z : D} (h1 : z * x = 1) (h2 : x * y = 1) : z = y := by
  calc z = z * (x * y) := by rw [h2, mul_one]
    _ = (z * x) * y := by rw [mul_assoc]
    _ = y := by rw [h1, one_mul]

theorem full_iv [Ring D] (I : Interp D) {f : ℚ →+* D}
    {q : ℚ} (hq : q ≠ 0) {z : D} (hz : I.iv (f q) = some z) : z = f q⁻¹ := by
  refine inv_eq (I.iv_spec hz).2 ?_
  rw [← map_mul, mul_inv_cancel₀ hq, map_one]

/-! ### The rules of part 1 hold in any ring -/

/-- Every rule of part 1's groups refines evaluation in any ring `D`, for any of the
interpretations, provided fractional numerals have values when `numerals` is used. -/
theorem root_refines [Ring D] (I : Interp D) (ρ : String → D) {A : Ax}
    (hnum : A.num = true → I.Full) {l r : Term} (h : Root A l r) : RefinesG I ρ r l := by
  intro v hl
  have z0 : ∀ {a : D}, I.nq 0 = some a → a = 0 := fun h =>
    (Option.some_injective _ (h.symm.trans I.nq_zero))
  have z1 : ∀ {a : D}, I.nq 1 = some a → a = 1 := fun h =>
    (Option.some_injective _ (h.symm.trans I.nq_one))
  cases h with
  | id_add_l x =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_add I ρ).1 hl
    rw [evalG_num, z0 ha, zero_add] at *; exact hb
  | id_add_r x =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_add I ρ).1 hl
    rw [z0 hb, add_zero]; exact ha
  | id_sub_r x =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_sub I ρ).1 hl
    rw [z0 hb, sub_zero]; exact ha
  | id_sub_l x =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_sub I ρ).1 hl
    rw [z0 ha, zero_sub]; exact (evalG_neg I ρ).2 ⟨b, hb, rfl⟩
  | id_neg_zero =>
    obtain ⟨a, ha, rfl⟩ := (evalG_neg I ρ).1 hl
    rw [z0 ha, neg_zero]; exact I.nq_zero
  | id_mul_l x =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hl
    rw [z1 ha, one_mul]; exact hb
  | id_mul_r x =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hl
    rw [z1 hb, mul_one]; exact ha
  | id_div x =>
    obtain ⟨a, b, z, ha, hb, hz, rfl⟩ := (evalG_div I ρ).1 hl
    rw [z1 hb] at hz
    have : z = 1 := by have := (I.iv_spec hz).1; rwa [one_mul] at this
    rw [this, mul_one]; exact ha
  | id_pow1 x =>
    obtain ⟨a, ha, ⟨-, rfl⟩ | ⟨hn, -⟩⟩ := (evalG_pow I ρ).1 hl
    · simpa using ha
    · omega
  | id_pow0 x =>
    obtain ⟨a, ha, ⟨-, rfl⟩ | ⟨hn, -⟩⟩ := (evalG_pow I ρ).1 hl
    · simpa using I.nq_one
    · omega
  | ann_l x =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hl
    rw [z0 ha, zero_mul]; exact I.nq_zero
  | ann_r x =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hl
    rw [z0 hb, mul_zero]; exact I.nq_zero
  | inv_neg x =>
    obtain ⟨a, ha, rfl⟩ := (evalG_neg I ρ).1 hl
    obtain ⟨b, hb, rfl⟩ := (evalG_neg I ρ).1 ha
    rw [neg_neg]; exact hb
  | inv_div x =>
    obtain ⟨a, b, w, ha, hb, hw, rfl⟩ := (evalG_div I ρ).1 hl
    obtain ⟨c, u, z, hc, hu, hz, rfl⟩ := (evalG_div I ρ).1 hb
    rw [z1 ha, one_mul]
    rw [z1 hc, one_mul] at hw
    -- `w` is the inverse of `z`, which is the inverse of `u`
    have : w = u := inv_eq (I.iv_spec hw).2 (I.iv_spec hz).2
    rw [this]; exact hu
  | num_add p q _ =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_add I ρ).1 hl
    exact I.nq_add ha hb
  | num_sub p q _ =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_sub I ρ).1 hl
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact I.nq_add ha (I.nq_neg hb)
  | num_mul p q _ =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hl
    exact I.nq_mul ha hb
  | num_neg p _ =>
    obtain ⟨a, ha, rfl⟩ := (evalG_neg I ρ).1 hl
    exact I.nq_neg ha
  | num_div p q hA hq =>
    obtain ⟨f, hf⟩ := hnum hA
    obtain ⟨a, b, z, ha, hb, hz, rfl⟩ := (evalG_div I ρ).1 hl
    rw [evalG_num, hf] at ha hb ⊢
    cases ha; cases hb
    rw [full_iv I hq hz, div_eq_mul_inv, map_mul]
  | num_pow p n hA hpn =>
    obtain ⟨f, hf⟩ := hnum hA
    obtain ⟨a, ha, ⟨hn, rfl⟩ | ⟨hn, z, hz, rfl⟩⟩ := (evalG_pow I ρ).1 hl
    · rw [evalG_num, hf] at ha ⊢; cases ha
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      simp
    · rw [evalG_num, hf] at ha ⊢; cases ha
      have hp : p ≠ 0 := fun h0 => hpn ⟨h0, hn⟩
      rw [full_iv I hp hz]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
      subst hk
      simp [zpow_neg]; rw [← map_pow, inv_pow]
  | assoc_add x y z _ =>
    obtain ⟨a, bc, ha, hbc, rfl⟩ := (evalG_add I ρ).1 hl
    obtain ⟨b, c, hb, hc, rfl⟩ := (evalG_add I ρ).1 hbc
    exact (evalG_add I ρ).2 ⟨a + b, c, (evalG_add I ρ).2 ⟨a, b, ha, hb, rfl⟩, hc, add_assoc _ _ _⟩
  | assoc_mul x y z _ =>
    obtain ⟨a, bc, ha, hbc, rfl⟩ := (evalG_mul I ρ).1 hl
    obtain ⟨b, c, hb, hc, rfl⟩ := (evalG_mul I ρ).1 hbc
    exact (evalG_mul I ρ).2 ⟨a * b, c, (evalG_mul I ρ).2 ⟨a, b, ha, hb, rfl⟩, hc, mul_assoc _ _ _⟩
  | an_add x n m _ _ _ =>
    obtain ⟨ab, c, hab, hc, rfl⟩ := (evalG_add I ρ).1 hl
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_add I ρ).1 hab
    exact (evalG_add I ρ).2 ⟨a, b + c, ha, I.nq_add hb hc, (add_assoc _ _ _).symm⟩
  | an_mul x n m _ _ _ =>
    obtain ⟨ab, c, hab, hc, rfl⟩ := (evalG_mul I ρ).1 hl
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hab
    exact (evalG_mul I ρ).2 ⟨a, b * c, ha, I.nq_mul hb hc, (mul_assoc _ _ _).symm⟩

/-! ### The rules of the ladder, in a ring without division -/

/-- Every rule of the ladder refines evaluation in a ring `D` that is not a field (no
inverses). The rules `x·y → y·x`, `(x·y)^n → x^n·y^n` need `D` commutative; the rules of
`linear` and `ring` hold in any ring. -/
theorem ladder_refines [Ring D] (I : Interp D) (ρ : String → D) (hiv : ∀ x, I.iv x = none)
    {g : Group} (hc : g = .linear ∨ g = .ring ∨ ∀ x y : D, x * y = y * x)
    {l r : Term} (h : Ladder g l r) : RefinesG I ρ r l := by
  intro v hl
  have nodiv : ∀ {a b : Term} {w : D}, evalG I ρ (.div a b) = some w → False := by
    intro a b w h
    obtain ⟨_, _, _, -, -, hz, -⟩ := (evalG_div I ρ).1 h
    rw [hiv] at hz; cases hz
  have nopow : ∀ {a : Term} {n : ℤ} {w : D}, evalG I ρ (.pow a n) = some w →
      0 ≤ n ∧ ∃ x, evalG I ρ a = some x ∧ x ^ n.toNat = w := by
    intro a n w h
    obtain ⟨x, hx, ⟨hn, rfl⟩ | ⟨-, z, hz, -⟩⟩ := (evalG_pow I ρ).1 h
    · exact ⟨hn, x, hx, rfl⟩
    · rw [hiv] at hz; cases hz
  have hm1 : I.nq (-1) = some (-1) := I.nq_neg I.nq_one
  cases h with
  | comm_add x y =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_add I ρ).1 hl
    exact (evalG_add I ρ).2 ⟨b, a, hb, ha, add_comm _ _⟩
  | comm_mul x y =>
    have hc' : ∀ x y : D, x * y = y * x := by simpa using hc
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hl
    exact (evalG_mul I ρ).2 ⟨b, a, hb, ha, hc' _ _⟩
  | lin_sub x y =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_sub I ρ).1 hl
    exact (evalG_add I ρ).2 ⟨a, -1 * b, ha, (evalG_mul I ρ).2 ⟨-1, b, hm1, hb, rfl⟩,
      by rw [neg_one_mul, sub_eq_add_neg]⟩
  | lin_neg x =>
    obtain ⟨a, ha, rfl⟩ := (evalG_neg I ρ).1 hl
    exact (evalG_mul I ρ).2 ⟨-1, a, hm1, ha, neg_one_mul a⟩
  | lin_collect x n m =>
    obtain ⟨u, w, hu, hw, rfl⟩ := (evalG_add I ρ).1 hl
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hu
    obtain ⟨c, b', hc', hb', rfl⟩ := (evalG_mul I ρ).1 hw
    rw [hb] at hb'; cases hb'
    exact (evalG_mul I ρ).2 ⟨a + c, b, I.nq_add ha hc', hb, (add_mul _ _ _)⟩
  | lin_scale x n m =>
    obtain ⟨a, u, ha, hu, rfl⟩ := (evalG_mul I ρ).1 hl
    obtain ⟨b, c, hb, hc', rfl⟩ := (evalG_mul I ρ).1 hu
    exact (evalG_mul I ρ).2 ⟨a * b, c, I.nq_mul ha hb, hc', mul_assoc _ _ _⟩
  | lin_distrib x y n =>
    obtain ⟨a, u, ha, hu, rfl⟩ := (evalG_mul I ρ).1 hl
    obtain ⟨b, c, hb, hc', rfl⟩ := (evalG_add I ρ).1 hu
    exact (evalG_add I ρ).2 ⟨a * b, a * c, (evalG_mul I ρ).2 ⟨a, b, ha, hb, rfl⟩,
      (evalG_mul I ρ).2 ⟨a, c, ha, hc', rfl⟩, (mul_add _ _ _).symm⟩
  | lin_zero x =>
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hl
    rw [show a = 0 from Option.some_injective _ (ha.symm.trans I.nq_zero), zero_mul]
    exact I.nq_zero
  | pow_add x m n hm hn =>
    obtain ⟨u, w, hu, hw, rfl⟩ := (evalG_mul I ρ).1 hl
    obtain ⟨-, a, ha, rfl⟩ := nopow hu
    obtain ⟨-, a', ha', rfl⟩ := nopow hw
    rw [ha] at ha'; cases ha'
    rw [← pow_add]
    exact evalG_pow_nat I ρ (by omega) ha |>.trans (by rw [Int.toNat_add hm hn])
  | pow_pow x m n hm hn =>
    obtain ⟨-, u, hu, rfl⟩ := nopow hl
    obtain ⟨-, a, ha, rfl⟩ := nopow hu
    rw [← pow_mul]
    exact evalG_pow_nat I ρ (Int.mul_nonneg hm hn) ha |>.trans (by rw [Int.toNat_mul hm hn])
  | pow_mul x y n hn =>
    have hc' : ∀ x y : D, x * y = y * x := by simpa using hc
    obtain ⟨-, u, hu, rfl⟩ := nopow hl
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hu
    exact (evalG_mul I ρ).2 ⟨_, _, evalG_pow_nat I ρ hn ha, evalG_pow_nat I ρ hn hb,
      ((Commute.mul_pow (hc' a b) _)).symm⟩
  | quo_div x y => exact (nodiv hl).elim
  | quo_add x m n =>
    obtain ⟨u, w, hu, hw, rfl⟩ := (evalG_mul I ρ).1 hl
    obtain ⟨hm, a, ha, rfl⟩ := nopow hu
    obtain ⟨hn, a', ha', rfl⟩ := nopow hw
    rw [ha] at ha'; cases ha'
    rw [← pow_add]
    exact evalG_pow_nat I ρ (by omega) ha |>.trans (by rw [Int.toNat_add hm hn])
  | quo_pow x m n =>
    obtain ⟨hn, u, hu, rfl⟩ := nopow hl
    obtain ⟨hm, a, ha, rfl⟩ := nopow hu
    rw [← pow_mul]
    exact evalG_pow_nat I ρ (Int.mul_nonneg hm hn) ha |>.trans (by rw [Int.toNat_mul hm hn])
  | quo_mul x y n =>
    have hc' : ∀ x y : D, x * y = y * x := by simpa using hc
    obtain ⟨hn, u, hu, rfl⟩ := nopow hl
    obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hu
    exact (evalG_mul I ρ).2 ⟨_, _, evalG_pow_nat I ρ hn ha, evalG_pow_nat I ρ hn hb,
      ((Commute.mul_pow (hc' a b) _)).symm⟩
  | ring_distrib x y z =>
    obtain ⟨a, u, ha, hu, rfl⟩ := (evalG_mul I ρ).1 hl
    obtain ⟨b, c, hb, hc', rfl⟩ := (evalG_add I ρ).1 hu
    exact (evalG_add I ρ).2 ⟨a * b, a * c, (evalG_mul I ρ).2 ⟨a, b, ha, hb, rfl⟩,
      (evalG_mul I ρ).2 ⟨a, c, ha, hc', rfl⟩, (mul_add _ _ _).symm⟩
  | ring_divn x q _ => exact (nodiv hl).elim

/-! ### Closing under contexts -/

/-- If every rule refines evaluation, so does every step. -/
theorem step_refines [Ring D] (I : Interp D) (ρ : String → D) {A : Ax} {G : Group → Prop}
    (hroot : ∀ {l r}, Root A l r → RefinesG I ρ r l)
    (hlad : ∀ {g l r}, G g → Ladder g l r → RefinesG I ρ r l)
    {s t : Term} (h : GStep A G s t) : RefinesG I ρ t s := by
  induction h with
  | root h => exact hroot h
  | ladder hg h => exact hlad hg h
  | add_l b _ ih =>
    intro v hs; obtain ⟨x, y, hx, hy, rfl⟩ := (evalG_add I ρ).1 hs
    exact (evalG_add I ρ).2 ⟨x, y, ih x hx, hy, rfl⟩
  | add_r a _ ih =>
    intro v hs; obtain ⟨x, y, hx, hy, rfl⟩ := (evalG_add I ρ).1 hs
    exact (evalG_add I ρ).2 ⟨x, y, hx, ih y hy, rfl⟩
  | sub_l b _ ih =>
    intro v hs; obtain ⟨x, y, hx, hy, rfl⟩ := (evalG_sub I ρ).1 hs
    exact (evalG_sub I ρ).2 ⟨x, y, ih x hx, hy, rfl⟩
  | sub_r a _ ih =>
    intro v hs; obtain ⟨x, y, hx, hy, rfl⟩ := (evalG_sub I ρ).1 hs
    exact (evalG_sub I ρ).2 ⟨x, y, hx, ih y hy, rfl⟩
  | neg _ ih =>
    intro v hs; obtain ⟨x, hx, rfl⟩ := (evalG_neg I ρ).1 hs
    exact (evalG_neg I ρ).2 ⟨x, ih x hx, rfl⟩
  | mul_l b _ ih =>
    intro v hs; obtain ⟨x, y, hx, hy, rfl⟩ := (evalG_mul I ρ).1 hs
    exact (evalG_mul I ρ).2 ⟨x, y, ih x hx, hy, rfl⟩
  | mul_r a _ ih =>
    intro v hs; obtain ⟨x, y, hx, hy, rfl⟩ := (evalG_mul I ρ).1 hs
    exact (evalG_mul I ρ).2 ⟨x, y, hx, ih y hy, rfl⟩
  | div_l b _ ih =>
    intro v hs; obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := (evalG_div I ρ).1 hs
    exact (evalG_div I ρ).2 ⟨x, y, z, ih x hx, hy, hz, rfl⟩
  | div_r a _ ih =>
    intro v hs; obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := (evalG_div I ρ).1 hs
    exact (evalG_div I ρ).2 ⟨x, y, z, hx, ih y hy, hz, rfl⟩
  | pow n _ ih =>
    intro v hs; obtain ⟨x, hx, h⟩ := (evalG_pow I ρ).1 hs
    exact (evalG_pow I ρ).2 ⟨x, ih x hx, h⟩

/-- The terms with a value in `D`. -/
def DefIn [Ring D] (I : Interp D) (ρ : String → D) (t : Term) : Prop := ∃ v, evalG I ρ t = some v

/-- If every step refines evaluation, then terms equal by steps between terms with values in
`D` have the same value: `eval` is well defined on the classes. -/
theorem respects [Ring D] (I : Interp D) (ρ : String → D) {A : Ax} {G : Group → Prop}
    (hstep : ∀ {s t}, GStep A G s t → RefinesG I ρ t s) {s t : Term}
    (h : Flat.FEquiv A G (DefIn I ρ) s t) : evalG I ρ s = evalG I ρ t :=
  Flat.FEquiv.invariant (evalG I ρ) (fun _ _ h ⟨v, hv⟩ _ => hv.trans (hstep h v hv).symm) h

/-! ### E3 -/

/-- **E3, commutative rings.** For a commutative ring `D` that is not a field (no inverses),
with fractional numerals when `numerals` is used, every step of any of the groups refines
evaluation in `D`. -/
theorem E3_commRing [CommRing D] (I : Interp D) (hiv : ∀ x, I.iv x = none) {A : Ax}
    {G : Group → Prop} (hnum : A.num = true → I.Full) (ρ : String → D) {s t : Term}
    (h : GStep A G s t) : RefinesG I ρ t s :=
  step_refines I ρ (root_refines I ρ hnum)
    (fun _ h => ladder_refines I ρ hiv (Or.inr (Or.inr mul_comm)) h) h

/-- In a field with all numerals, `evalG` is the evaluation of spec §2.2. -/
theorem evalG_eq_eval [Field D] [DecidableEq D] [CharZero D] (I : Interp D)
    (hiv : ∀ x, I.iv x = ivF x) {f : ℚ →+* D} (hf : ∀ q, I.nq q = some (f q))
    (ρ : String → D) (t : Term) : evalG I ρ t = t.eval ρ := by
  induction t with
  | num q =>
    rw [evalG_num, hf]
    exact congrArg some (DFunLike.congr_fun (RingHom.ext_rat f (Rat.castHom D)) q)
  | var a => rfl
  | add a b iha ihb => simp only [evalG, Term.eval, iha, ihb]
  | sub a b iha ihb => simp only [evalG, Term.eval, iha, ihb]
  | neg a iha => simp only [evalG, Term.eval, iha]
  | mul a b iha ihb => simp only [evalG, Term.eval, iha, ihb]
  | div a b iha ihb =>
    simp only [evalG, Term.eval, iha, ihb, hiv, ivF]
    cases a.eval ρ <;> cases b.eval ρ <;> simp
    split_ifs <;> simp [div_eq_mul_inv]
  | pow a n iha =>
    simp only [evalG, Term.eval, iha, hiv, ivF]
    cases a.eval ρ with
    | none => rfl
    | some x =>
      by_cases hn : 0 ≤ n
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        simp
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -k := ⟨n.natAbs, by omega⟩
        subst hk
        have hk0 : k ≠ 0 := by omega
        by_cases hx : x = 0
        · simp [hx, hk0]
        · simp [hx, hk0, zpow_neg, inv_pow]

/-- **E3, fields.** For a field `D`, with fractional numerals when `numerals` is used, every
step refines evaluation in `D`, for every admissible set of groups: every ladder group but
`commutativity` requires `numerals` (spec §3.4). With numerals, `D` has characteristic 0 and
this is E1 read in `D`. -/
theorem E3_field [Field D] [DecidableEq D] (I : Interp D) (hiv : ∀ x, I.iv x = ivF x)
    {A : Ax} {G : Group → Prop} (hnum : A.num = true → I.Full)
    (hadm : ∀ g, G g → g = .commutativity ∨ A.num = true) (ρ : String → D) {s t : Term}
    (h : GStep A G s t) : RefinesG I ρ t s := by
  by_cases hA : A.num = true
  · obtain ⟨f, hf⟩ := hnum hA
    have : CharZero D := ⟨fun m n hmn => by
      have : f m = f n := by simpa [map_natCast] using hmn
      exact_mod_cast f.injective this⟩
    intro v hv
    rw [evalG_eq_eval I hiv hf] at hv ⊢
    exact E1_step h D ρ v hv
  · refine step_refines I ρ (root_refines I ρ (fun h => absurd h hA)) ?_ h
    intro g l r hg hl
    have : g = .commutativity := (hadm g hg).resolve_right hA
    subst this
    intro v hv
    cases hl with
    | comm_add x y =>
      obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_add I ρ).1 hv
      exact (evalG_add I ρ).2 ⟨b, a, hb, ha, add_comm _ _⟩
    | comm_mul x y =>
      obtain ⟨a, b, ha, hb, rfl⟩ := (evalG_mul I ρ).1 hv
      exact (evalG_mul I ρ).2 ⟨b, a, hb, ha, mul_comm _ _⟩

/-! ### E4 -/

/-- **E4**: without commutativity, evaluation into any ring (with fractional numerals when
`numerals` is used) respects the rules of part 1's groups, whether or not `D` is a field. -/
theorem E4 [Ring D] (I : Interp D) {A : Ax} {G : Group → Prop}
    (hnum : A.num = true → I.Full) (hG : ∀ g, ¬ G g) (ρ : String → D) {s t : Term}
    (h : GStep A G s t) : RefinesG I ρ t s :=
  step_refines I ρ (root_refines I ρ hnum) (fun hg _ => (hG _ hg).elim) h

/-- The rules of `linear` and `ring` hold in any ring as well (a remark of plan §6: weaker
structures would do for some groups). -/
theorem E4_linear_ring [Ring D] (I : Interp D) (hiv : ∀ x, I.iv x = none) {A : Ax}
    {G : Group → Prop} (hnum : A.num = true → I.Full)
    (hG : ∀ g, G g → g = .linear ∨ g = .ring) (ρ : String → D) {s t : Term}
    (h : GStep A G s t) : RefinesG I ρ t s :=
  step_refines I ρ (root_refines I ρ hnum)
    (fun hg h => ladder_refines I ρ hiv
      (match hG _ hg with | .inl e => .inl e | .inr e => .inr (.inl e)) h) h

/-- Must fail: `x·y → y·x` does not hold for 2×2 matrices over `ℚ`, the reason
`SymbolicTermFunctions2` asks for a commutative ring with `commutativity`. -/
theorem E4_matrices :
    ∃ ρ : String → Matrix (Fin 2) (Fin 2) ℚ, ¬ RefinesG (Interp.ofAlgebra _) ρ
      (.mul (.var "y") (.var "x")) (.mul (.var "x") (.var "y")) := by
  refine ⟨fun a => if a = "x" then !![0, 1; 0, 0] else !![0, 0; 1, 0], fun h => ?_⟩
  have := h _ ((evalG_mul _ _).2 ⟨_, _, rfl, rfl, rfl⟩)
  obtain ⟨a, b, ha, hb, hab⟩ := (evalG_mul _ _).1 this
  simp only [evalG_var, Option.some.injEq] at ha hb
  subst ha hb
  have := congrFun (congrFun hab 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

end FricasSymbolic.Bridge

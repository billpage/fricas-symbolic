import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# Assumptions as subobjects (future work FW27)

The note `docs/notes/2026-12-18-assumptions-as-subobjects.md` proposes that an
assumption on a parameter ("p is even", "q is an odd prime") is a subset of the
parameters, presented by a kernel that denotes a monic (injective) map into it,
and that facts about kernels are equations between composite maps. This file
checks the statements the note relies on.

* A1 `factor_unique`: a map factors through a monic in at most one way.
* A2 `evenZ_injective`, `oddZ_injective`, `posN_injective`, `primeN_injective`:
  the four example kernels are monic.
* A3 `primeN_zero`, `primeN_pos_odd`: primes are counted from 0, and `primeN (z+1)`
  is odd.
* A4 `primeN_posN_eq_odd`: the fact "prime ∘ positive lands in the odd numbers"
  is the equation `primeN ∘ posN = oddZ ∘ h` with `h z = (p_{z+1} - 1)/2`.
* A5 `sign_evenZ`, `sign_oddZ`, `sign_primeN_posN`: the signs these facts decide.
* A6 `sign_sq`: the parity normal form `(-1)^(n^2) = (-1)^n`, from
  `n^2 = 2 binom(n,2) + n`.
* A7 `range_evenPos`: a conjunction of assumptions is a pullback (intersection),
  presented by a composite chart: even and positive is `z ↦ 2(z+1)`.
-/

namespace FricasSymbolic.Assumptions

/-- A1. A map factors through a monic in at most one way. -/
theorem factor_unique {α β γ : Type*} {m : β → γ} (hm : Function.Injective m)
    {h₁ h₂ : α → β} (h : m ∘ h₁ = m ∘ h₂) : h₁ = h₂ :=
  hm.comp_left h

/-- even(x) = 2x, a chart of the even integers. -/
def evenZ (x : ℤ) : ℤ := 2 * x
/-- odd(x) = 2x + 1, a chart of the odd integers. -/
def oddZ (x : ℤ) : ℤ := 2 * x + 1
/-- positive(x) = x + 1, a chart of the positive naturals. -/
def posN (x : ℕ) : ℕ := x + 1
/-- prime(n) = the n-th prime, counted from 0. -/
noncomputable def primeN (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- A2. The example kernels are monic. -/
theorem evenZ_injective : Function.Injective evenZ := by
  intro a b h; simp only [evenZ] at h; omega
theorem oddZ_injective : Function.Injective oddZ := by
  intro a b h; simp only [oddZ] at h; omega
theorem posN_injective : Function.Injective posN := by
  intro a b h; simp only [posN] at h; omega
theorem primeN_injective : Function.Injective primeN :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

/-- A3. Primes are counted from 0, and `primeN (z + 1)` is odd. -/
theorem primeN_zero : primeN 0 = 2 := Nat.nth_prime_zero_eq_two

theorem primeN_pos_odd (n : ℕ) (hn : 1 ≤ n) : Odd (primeN n) := by
  have hp : (primeN n).Prime := Nat.prime_nth_prime n
  have hne : primeN n ≠ 2 := by
    intro h2
    have := primeN_injective (h2.trans primeN_zero.symm)
    omega
  exact hp.odd_of_ne_two hne

/-- A4. The fact "prime ∘ positive lands in the odd numbers" as an equation of
maps, `primeN ∘ posN = oddZ ∘ h`; by A1 and A2 the factor `h` is unique. -/
theorem primeN_posN_eq_odd (z : ℕ) :
    ((primeN (posN z) : ℕ) : ℤ) = oddZ (((primeN (posN z) - 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨m, hm⟩ := primeN_pos_odd (posN z) (by simp [posN])
  rw [hm]
  simp only [oddZ]
  have : (2 * m + 1 - 1) / 2 = m := by omega
  rw [this]
  push_cast
  ring

/-- A5. Signs decided by the facts, as statements about the generic element. -/
theorem sign_evenZ (x : ℤ) : ((-1 : ℤˣ) ^ evenZ x) = 1 := by
  simp only [evenZ]; rw [zpow_mul]; simp

theorem sign_oddZ (x : ℤ) : ((-1 : ℤˣ) ^ oddZ x) = -1 := by
  simp only [oddZ]; rw [zpow_add, zpow_mul]; simp

theorem sign_primeN_posN (z : ℕ) : ((-1 : ℤˣ) ^ primeN (posN z)) = -1 :=
  (primeN_pos_odd (posN z) (by simp [posN])).neg_one_pow

/-- A6. Parity normal form: `n^2 = 2 binom(n,2) + n`, so `(-1)^(n^2) = (-1)^n`. -/
theorem sign_sq (n : ℤ) : ((-1 : ℤˣ) ^ (n ^ 2)) = (-1) ^ n := by
  have he : Even (n * (n - 1)) := Int.even_mul_pred_self n
  rw [show n ^ 2 = n * (n - 1) + n by ring, zpow_add, he.neg_one_zpow, one_mul]

/-- A7. A conjunction is a pullback: the naturals that are even and positive are
exactly the image of the composite chart `z ↦ 2 (z + 1)`. -/
theorem range_evenPos :
    Set.range (fun z : ℕ => 2 * posN z) = {n : ℕ | Even n ∧ 0 < n} := by
  ext n
  simp only [Set.mem_range, Set.mem_ofPred_eq, posN]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z + 1, by ring⟩, by omega⟩
  · rintro ⟨⟨k, hk⟩, hpos⟩
    exact ⟨k - 1, by omega⟩

end FricasSymbolic.Assumptions

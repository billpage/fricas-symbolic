import FricasSymbolic.Field

/-!
# Nested atoms: a counterexample to (N2) in the Spad normaliser

Plan §5.4, "Nested atoms". In the rungs without distributivity, a sum can be a factor of a
product and a product a term of a sum. With `linear`, a numeral still distributes over a
sum, `n·(x+y) → n·x + n·y`, so a sum factor is determined only up to a numeral:
`(2x + 2y)·z` and `2·((x+y)·z)` are equal under the rules. The Spad normaliser keeps the
two as different normal forms (run `20261128-164853-nested-atoms-n2`, `main` at
`80ae3e0`):

| `A` | term | normal form | term | normal form |
|---|---|---|---|---|
| P4 + M4 | `(2*x+2*y)*z` | `z*(2*x+2*y)` | `2*((x+y)*z)` | `2*z*(x+y)` |
| P4 + M4 | `(-x-y)*z` | `z*(-x-y)` | `-((x+y)*z)` | `-z*(x+y)` |
| P4 + M4 | `(2*x+2*y)^2` | `(2*x+2*y)^2` | `4*(x+y)^2` | `4*(x+y)^2` |
| P4 | `(2*x+2*y)*z` | `z*(2*x+2*y)` | `2*((x+y)*z)` | `2*z*(x+y)` |
| P4 + M5 | `(2*x+2*y)^(-1)` | `1/(2*x+2*y)` | `(1/2)*(x+y)^(-1)` | `1/2/(x+y)` |

`N2_counterexample` proves the first row's two normal forms equal under the rules of
`[identities, numerals, associativity, commutativity, linear, powers]`, by steps between
defined terms. So (N2) fails for this admissible set, and the nested version of R2 and R3
needs the normaliser to fix the numeral of a sum factor first (a design decision).
-/

namespace FricasSymbolic.Nested

open Term Flat _root_.FricasSymbolic.Field

/-- The rung P4 + M4: `identities`, `numerals`, `associativity` of part 1. -/
def nA : Ax := { id := true, num := true, assoc := true }

/-- Its ladder groups: `commutativity`, `linear`, `powers`. -/
def nG (g : Group) : Prop := g = .commutativity ∨ g = .linear ∨ g = .powers

/-- Equality by steps of P4 + M4 between defined terms. -/
abbrev NEq := FEquiv nA nG DF

/-- **Must fail for the Spad normaliser**: `z*(2*x+2*y)` and `2*z*(x+y)`, the normal forms
FriCAS gives for `(2*x+2*y)*z` and `2*((x+y)*z)`, are equal under the rules:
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

end FricasSymbolic.Nested

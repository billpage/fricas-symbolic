# Lean proofs for fricas-symbolic

Lean 4.36.0 with Mathlib v4.36.0, pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json` (never run `lake update`). The plan, the decisions and the
recorded results are in [`../docs/plans/lean-presentation-axioms.md`](../docs/plans/lean-presentation-axioms.md).

| Module | Contents |
|---|---|
| `FricasSymbolic/Term.lean` | terms, size, μ |
| `FricasSymbolic/Eval.lean` | partial evaluation in a field of characteristic 0 |
| `FricasSymbolic/Normalize.lean` | `Ax`, the smart constructors mirrored from `src/algebra/gsexpr.spad`, `nf` |
| `FricasSymbolic/Form.lean` | terms printed as FriCAS prints their `InputForm` |
| `FricasSymbolic/CrossCheck.lean`, `crosscheck/crosscheck.spad` | the differential test against `GeneralSymbolicExpression` |
| `FricasSymbolic/Soundness.lean` | L1, L2 |
| `FricasSymbolic/Rewriting.lean` | the rules of the spec as `Root`, `Step`, `IsNF`, `EqA` |
| `FricasSymbolic/Regressions.lean` | L7, L10 (regressions for the rule sets without (AN) and without `-0 → 0`) |
| `FricasSymbolic/Order.lean`, `crosscheck/ordercheck.spad` | part 2: `InputForm` trees and the term order mirrored from `SymbolicTermOrder`, with its differential test |
| `FricasSymbolic/OrderProofs.lean` | O1, O2: the term order is a strict total order (Prop. 4) |
| `FricasSymbolic/Ring.lean` | R4, E2: the Ring rung is `MvPolynomial σ ℚ`, and `eval` is its universal property |
| `FricasSymbolic/RingMirror.lean`, `crosscheck/ringcheck.spad` | the Ring rung's constructors mirrored from `gsexpr.spad` (`ratoms`, `toF`, `linBuild`, `prodBuild`), with its differential test |
| `FricasSymbolic/Flat.lean` | R1–R3 and R6 for the flat rungs P3, M3, P4, M4, M5: each rung's rules generate exactly its free algebra; the M5 collapse over undefined terms |
| `FricasSymbolic/Field.lean` | R5 and R6 for the rung `field`: defined terms are equal under its rules exactly when they denote the same rational function in `FractionRing (MvPolynomial String ℚ)` |
| `FricasSymbolic/Bridge.lean` | E3 and E4: evaluation into `D` as `InputFormEvaluation` does it refines every step, given the categories `SymbolicTermFunctions2` checks; the rule `x·y → y·x` fails for matrices |
| `FricasSymbolic/Nested.lean` | nested atoms: R2 and R3 for P4 + M4 (`R_P4M4`): defined terms are equal under the rules exactly when they have the same normal form of decision 0015; the regression theorem for the (N2) failure before it |
| `FricasSymbolic/NestedQuo.lean` | nested atoms: R2 and R3 for P4 + M5 (`R_P4M5`), with integer exponents and a sum atom alone unwrapped to its sum; soundness only for steps between defined terms |
| `FricasSymbolic/NestedLin.lean` | nested atoms: R2 and R3 for P4 (`R_P4`), where a power is an atom; `x·x` and `x^2` differ |
| `FricasSymbolic/NestedMirror.lean` | the Spad normaliser of the rungs P4, P4 + M4, P4 + M5 mirrored clause by clause (`partial_fixpoint` functions returning `Option`), the normaliser `nf` built from its constructors, and the differential test against `crosscheck/ringcheck.spad` |
| `FricasSymbolic/NestedSound.lean` | P4 + M4: trees read in any suitable structure (`rd`), here the classes modulo the rules; every function of the mirror is sound for any such reading (`sound4`), so `nf` is sound (`nf_sound`) and equal normal forms mean equal terms (`nf_eq_imp`) |
| `FricasSymbolic/NestedCanon.lean` | P4 + M4: trees read as values `V` of §5.8; `nf t` reads as `Nv t` (`nf_soundV`); normal-form trees (`NF`) are told apart by their values (`NF_inj`), using the homogeneity of the content and the injectivity of `rb` |
| `FricasSymbolic/NestedClosure.lean` | P4 + M4: on normal forms the mirror's functions return what one expects, so `nf` returns normal forms (`nf_ok`); canonicity: for defined terms, equal normal forms exactly when equal under the rules (`nf_eq_iff`) |
| `FricasSymbolic/Groups.lean` | E1: the axioms of every group of decision 0009 refine partial evaluation |
| `FricasSymbolic/RingReadback.lean` | the mirror's read-back is correct and canonical; with R4 the mirror decides `Ring` (`nfR_eq_iff`) |
| `FricasSymbolic/Confluence.lean` | L4, L5, L6, L8, L9: normal forms, termination, confluence (Theorem 3) |
| `Axioms.lean` | `#print axioms` of the cited theorems (not part of the library) |

**Build.** On STRIX: `lean_build("fricas-symbolic", ref)` on a pushed branch (skill
`lean`). Elsewhere: `lake exe cache get && lake build` in this folder. No CI job builds Lean.

**Differential test.** In Lean, `run A s0 n d` from `FricasSymbolic.CrossCheck`; in FriCAS, compile
`crosscheck/crosscheck.spad` after `gsexpr.spad` and call `run(s0, n, d)$LeanCrossCheck(A)`.
Equal results mean equal forms for all `n` terms.

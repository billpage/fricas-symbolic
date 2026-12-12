# Glossary

Terms as used in this repository, with where each is defined. Section numbers refer to [`docs/spec/sexpr-spec.md`](docs/spec/sexpr-spec.md).

| Term | Meaning here | Defined |
|---|---|---|
| **term**, **form**, **written form** | An expression as a labelled tree, as the user wrote it; FriCAS `InputForm`. | §2.1 |
| **value** | The element of `Expression R` that a term denotes, $`[\![t]\!]`$. | §2.2 |
| **evaluation** $`[\![\cdot]\!]`$ | The homomorphism from terms to `Expression R`. Partial where `Expression` is (division by zero). | §2.2 |
| **semantic equality** $`\equiv`$ | Same value. | §2.2 |
| **axiom set** $`A`$ | Equations between terms that a constructor applies automatically. | §2.3 |
| $`=_A`$ | Equality of terms modulo $`A`$: the least congruence containing $`A`$. | §2.3 |
| **sound** (S) | Every instance of every axiom holds in `Expression` where defined. | §2.3 |
| **normal form** $`\mathrm{nf}_A`$ | The result of rewriting with $`A`$ oriented left to right until no rule applies. | §2.4 |
| **terminating** (T), **confluent** (CR) | Rewriting always stops; and the normal form does not depend on the order of rewriting. | §2.4 |
| **design (I)**, **presentation** | `SymbolicExpression(R, A)`: pairs (form, value); equality is semantic. Named `GeneralSymbolicExpression` until 2026-12-11. | §3.3 |
| **design (II)** | `Symbolic(R, A)`: terms modulo $`A`$; equality is $`=_A`$. Named `SymbolicTerm` from 2026-11-26 to 2026-12-11. The 2017 implementation of the same name was retired on 2026-11-26 ([note](docs/notes/2026-11-26-retiring-symbolic.md)). | §3.2 |
| **preset** | A name in an axiom list standing for several groups: `basic` ($`A_P`$), `polynomial`, `rational`. | §3.4 |
| **canonical spelling** | The one accepted way to write an axiom list: maximal presets first, then the other groups in vocabulary order. | §3.4 |
| **redundant group** | A group whose rules the others already imply (`annihilation` with `linear`; `involutions` with `linear` and `quotients`); accepted with a warning. | §3.4 |
| **group**, **admissible** | An entry of the list $`A`$ (`identities`, `linear`, …), and a list whose groups are all known and whose requirements are all present. | §3.4 |
| **normaliser** $`N_A`$ | A function on terms that is correct ($`N_A(t) =_A t`$) and canonical (equal under $`A`$ ⇒ identical results): (N1), (N2). | §3.4 |
| **rung**, **ladder** | An admissible axiom set for one operator (P0–P4 for $`+`$, M0–M5 for $`\cdot`$), with its canonical form; the rungs and linking axioms form a lattice. | §3.4 |
| **atom** | A normal form whose head is not the operator under consideration: an operand that a rung treats as indivisible. | §3.4 |
| **term order** $`\prec`$ | The structural strict total order used to sort atoms. | §3.5 |
| **invariant (Val)** | In design (I), the stored value equals the evaluation of the stored form. `check(x)` tests it. | §3.3 |
| **structural / semantic primitives** | In design (I), `isPlus`, `isTimes`, `isPower` and operator kernels read the form; `=`, `zero?`, `numer`, `denom`, `kernels` read the value. | §3.3 |
| **root-collapsing rule** | A rule whose right side is a variable of its left side, a numeral or $`-x`$; normalising a new node then never restructures its children. | §3.3 |
| $`A_P`$, **presentation axioms** | Identities (Id), annihilation (Ann), involutions (Inv), numerals (Num). | §4.1 |
| **numeral** | A constant of $`\mathrm{Frac}(R)`$ written as a single leaf. | §0 |
| **2017 SEXPR** | `SymbolicExpression(R)` in the former `src/algebra/sexpr.spad`, as written in 2016–17, ported in 2026 and retired on 2026-11-26 ([note](docs/notes/2026-11-26-retiring-symbolic.md)). | §4.2 |

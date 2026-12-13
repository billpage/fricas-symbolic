# Glossary

Terms as used in this repository, with where each is defined. Section numbers refer to the [specification](docs/spec/sexpr-spec.md); "R§" is a section of [Realisation in FriCAS](docs/spec/realisation.md).

| Term | Meaning here | Defined |
|---|---|---|
| **term**, **form**, **written form** | An expression as a labelled tree, as the user wrote it; FriCAS `InputForm`. | §3.1 |
| **value** | The element of `Expression R` that a term denotes, $`[\![t]\!]`$. | §3.2 |
| **evaluation** $`[\![\cdot]\!]`$ | The homomorphism from terms to `Expression R`. Partial where `Expression` is (division by zero). | §3.2 |
| **semantic equality** $`\equiv`$ | Same value. | §3.2 |
| **axiom set** $`A`$ | Equations between terms that a constructor applies automatically. | §3.3 |
| $`=_A`$ | Equality of terms modulo $`A`$: joined by a chain of axiom steps between defined terms. | §3.3 |
| **sound** (S) | Every instance of every axiom holds in `Expression` where defined. | §3.3 |
| **normal form** $`\mathrm{nf}_A`$ | The result of rewriting with $`A`$ oriented left to right until no rule applies. | §3.4 |
| **terminating** (T), **confluent** (CR) | Rewriting always stops; and the normal form does not depend on the order of rewriting. | §3.4 |
| **presentation**; **design (I)** in older records | `SymbolicExpression(R, A)`: pairs (form, value); equality is semantic. Named `GeneralSymbolicExpression` until 2026-12-11. | §4.3 |
| **design (II)** in older records | `Symbolic(R, A)`: terms modulo $`A`$; equality is $`=_A`$. Named `SymbolicTerm` from 2026-11-26 to 2026-12-11. The 2017 implementation of the same name was retired on 2026-11-26 ([note](docs/notes/2026-11-26-retiring-symbolic.md)). | §4.2 |
| **preset** | A name in an axiom list standing for several groups: `basic` ($`A_P`$), `polynomial`, `rational`. | §5.2 |
| **canonical spelling** | The one accepted way to write an axiom list: maximal presets first, then the other groups in vocabulary order. | §5.2 |
| **redundant group** | A group whose rules the others already imply (`annihilation` with `linear`; `involutions` with `linear` and `quotients`); accepted with a warning. | §5.2 |
| **group**, **admissible** | An entry of the list $`A`$ (`identities`, `linear`, …), and a list whose groups are all known and whose requirements are all present. | §5.1 |
| **normaliser** $`N_A`$ | A function on terms that is correct ($`N_A(t) =_A t`$) and canonical (equal under $`A`$ ⇒ identical results): (N1), (N2). | §4.1 |
| **rung**, **ladder** | An admissible axiom set for one operator (P0–P4 for $`+`$, M0–M5 for $`\cdot`$), with its canonical form; the rungs and linking axioms form a lattice. | §5.5 |
| **atom** | A normal form whose head is not the operator under consideration: an operand that a rung treats as indivisible. | §5.5 |
| **term order** $`\prec`$ | The structural strict total order used to sort atoms. | §5.6, R§4 |
| **invariant (Val)** | In `SymbolicExpression`, the stored value equals the evaluation of the stored form. `check(x)` tests it. | §4.3 |
| **structural / semantic primitives** | In `SymbolicExpression`, `isPlus`, `isTimes`, `isPower` and operator kernels read the form; `=`, `zero?`, `numer`, `denom`, `kernels` read the value. | §4.3 |
| **root-collapsing rule** | A rule whose right side is a variable of its left side, a numeral or $`-x`$; normalising a new node then never restructures its children. | R§5 |
| $`A_P`$, **presentation axioms** | Identities (Id), annihilation (Ann), involutions (Inv), numerals (Num). | §5.3 |
| **numeral** | A constant of $`\mathrm{Frac}(R)`$ written as a single leaf. | §3.1, R§3 |
| **2017 SEXPR** | `SymbolicExpression(R)` in the former `src/algebra/sexpr.spad`, as written in 2016–17, ported in 2026 and retired on 2026-11-26 ([note](docs/notes/2026-11-26-retiring-symbolic.md)). | [rationale](docs/rationale.md) §5 |

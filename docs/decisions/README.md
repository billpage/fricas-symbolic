# Decision records

One file per decision, numbered in order: `NNNN-<topic>.md`. A record is short and is not rewritten after the decision; a later decision that changes it says so, and the earlier record's status becomes *Superseded by NNNN*.

Section numbers in the records written before 2026-12-13 refer to the specification as tagged in v0.1.0; [Appendix C of the specification](../spec/sexpr-spec.md#appendix-c-provenance) maps them to the present sections.

## Template

```
# NNNN. Title

- Status: Proposed | Accepted | Rejected | Superseded by NNNN
- Date: YYYY-MM-DD
- Decided by: name (for Accepted or Rejected)
- Spec: the sections this decision changes or relies on

## Context
What question had to be answered, and why now.

## Options
Each option with its mathematical and practical consequences.

## Decision
What was chosen.

## Consequences
What this commits the package to, and what it rules out.
```

## Records

| No. | Title | Status |
|---|---|---|
| [0001](0001-two-constructors.md) | Two constructors, one equality each | Accepted, 2026-11-25 |
| [0002](0002-presentation-axioms.md) | Presentation axioms for `SymbolicPair` (now `GeneralSymbolicExpression`) | Accepted, 2026-11-25 |
| [0003](0003-repository.md) | A separate package repository, with the spec in it | Accepted, 2026-11-25 |
| [0004](0004-display-shows-structure.md) | The display shows the stored structure | Accepted, 2026-11-26 |
| [0005](0005-associativity-group.md) | Associativity is an optional axiom group, not in $`A_P`$ | Accepted, 2026-11-26 |
| [0006](0006-name.md) | The name `GeneralSymbolicExpression(R, A)` | Accepted, 2026-11-26 |
| [0007](0007-symbolic-hidden-rewrites.md) | `SymbolicExpression` is rebuilt; `Symbolic` rewrites only by its axioms | Accepted, 2026-11-26 |
| [0008](0008-ladder-of-normalisers.md) | One library of normalisers, the ladder of axiom sets, and the term order | Accepted, 2026-11-26 |
| [0009](0009-symbolic-term-groups.md) | `SymbolicTerm(R, A)`, with axiom groups named in a list | Accepted, 2026-11-26 |
| [0010](0010-float-numerals.md) | Floats are numerals | Accepted, 2026-11-26 |
| [0011](0011-bridge-by-evaluation.md) | The bridge: evaluation by the universal property | Accepted, 2026-11-26 |
| [0012](0012-minus-zero.md) | Id contains the rule −0 → 0 | Accepted, 2026-11-26 |
| [0013](0013-group-rules.md) | The rules of each axiom group are listed in the spec | Accepted, 2026-11-27 |
| [0014](0014-equality-on-defined-terms.md) | Equality modulo the axioms is taken on defined terms | Accepted, 2026-11-28 |
| [0015](0015-primitive-sum-atoms.md) | Sum factors are primitive, and a negative product is a negated product | Accepted, 2026-11-29 |
| [0016](0016-one-name-per-domain.md) | Names for the first release: `Symbolic(R, A)`, `SymbolicExpression(R, A)`, presets, and one spelling for each axiom set | Accepted, 2026-12-11 |
| [0017](0017-eval-is-a-function-of-the-element.md) | `eval` is a function of the element: substitute into the value when the written form becomes undefined | Accepted, 2026-12-12 |
| [0018](0018-numeral-coefficients.md) | The coefficient domain's elements are numerals: refuse other coefficient domains when the type is built | Accepted, 2026-12-15 |
| [0019](0019-operators-and-special-functions.md) | The operators of `SymbolicExpression` are its own, and it exports the special functions | Proposed, 2026-12-15 |

# 0014. Equality modulo the axioms is taken on defined terms

- Status: Accepted
- Date: 2026-11-28
- Decided by: Bill Page (option (a))
- Spec: §0 ($`=_A`$, $`T_{\mathrm{def}}`$), §2.3 (definition of $`=_A`$, Lemma 1), §2.5 (new), §3.2, §3.4 ((N1), (N2))

## Context

Spec §2.3 defined $`=_A`$ as the least congruence on all terms containing every instance of $`A`$ (Birkhoff), and Lemma 1 said that soundness (S) implies $`s =_A t \Rightarrow s \equiv t`$ for defined terms. Evaluation is partial (division by zero), and the two do not fit together.

The Lean formalisation found a counterexample (plan [`lean-presentation-axioms.md`](../plans/lean-presentation-axioms.md) §5.6, theorem `M5_collapse`). Every rule of `quotients` is sound where its left side is defined (E1), yet over all terms the rules prove $`0 = 1`$:

```math
1 \leftarrow 0^0 \leftarrow 0^1\cdot 0^{-1} \leftarrow 0\cdot 0^{-1} \leftarrow (0\cdot 0)\cdot 0^{-1} \leftarrow 0\cdot(0\cdot 0^{-1}) \to^* 0\cdot 1 \to 0
```

The proof of Lemma 1 assumed that $`\equiv`$ is a congruence on all terms, which it is not once terms can be undefined.

FriCAS never builds the undefined terms on such a path. Under `quotients`, `0^(-1)`, `1/0` and `(x-x)^(-1)` stop with "division by zero" in both `GeneralSymbolicExpression` and `SymbolicTerm`, because both compute the value in `Expression R` before normalising (runs `20261128-153759-quotients-zero-inverse` and `20261128-154945-quotients-symbolic-zero2`, `main` at `744b4fd`).

## Options

1. **(a) Take $`=_A`$ on defined terms** (chosen): $`s =_A t`$ when a chain of axiom steps joins them with every term in the chain defined. Lemma 1 then holds, and it is how the Lean theorems state equality (`FEquiv`).
2. (b) Keep $`=_A`$ over all terms and give the rules of `quotients` and `field` side conditions that make both sides of every instance defined, e.g. $`x^m x^n \to x^{m+n}`$ only for $`x \ne 0`$. These conditions are semantic: the normaliser cannot check them on a symbolic $`x`$.
3. (c) Restrict Lemma 1 to the groups without division and negative powers, and state the others separately.

## Decision

$`=_A`$ is equality by steps of $`A`$ between defined terms (spec §2.3). It is a congruence in the sense of partial algebras: if $`s =_A t`$ and $`C[s]`$ is defined, then $`C[t]`$ is defined and $`C[s] =_A C[t]`$. (N1) and (N2) are required for defined terms. A new spec section, §2.5, explains how FriCAS keeps undefined values out of its domains (errors, or `Union(%, "failed")` results), and that a domain storing an undefined value as an element would need other axioms for division (meadows, wheels).

## Consequences

- Lemma 1 holds with the new definition, by induction on the chain.
- Where the oriented rules of $`A`$ form a terminating and confluent system that keeps values, as for $`A_P`$ with Assoc, the new $`=_A`$ agrees on defined terms with the old one, so Theorem 3 and part 1 of the Lean plan are unchanged.
- R3 for M5 (`R3_quotients`) and the planned R5 for Field are statements about this $`=_A`$.
- No code changes: the constructors already build only defined terms.
- Noted as optional, not implemented: `evalIfCan(t, φ) : Union(D, "failed")` in `SymbolicTermFunctions2`, for evaluation that would divide by zero in `D` after substitution, and a `Union`-valued read-back from `InputForm` (spec §3.2).

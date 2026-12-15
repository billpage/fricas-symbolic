# Kernels and operators of `SymbolicExpression`

*2026-12-15. A design note, not normative. It describes a defect of `SymbolicExpression(R, A)` in v0.1.0 and on `main` (`1d6d15c`), its cause, four ways to remove it, and a recommendation, with a prototype on branch `claude/kernel-twins-prototype` (`fb5545c`). All results are from FriCAS 1.4.0 release runs on the project's FriCAS server; run names are given with each result.*

## 1. The defect

Some kernels of `SymbolicExpression` stop FriCAS with a Lisp error of the form

```
>> System error:
The value #(|x| ... |%lift| NIL NIL) is not of type CONS
```

The value named is an element of `SymbolicExpression`. The kernels affected are those whose operator carries certain properties; which ones, and when, is in this table (runs `20261215-152526-kernel-note-survey2`, `20261215-152512-kernel-note-survey`, `20261215-123646-sexpr-kernel-specialprops`):

| Kernel, in `SymbolicExpression(Integer, [basic])` | What fails |
|---|---|
| `sqrt(x)`, `sqrt(2)`, `nthRoot(x, 3)` | displaying the kernel, e.g. `first kernels sqrt(x)`, `kernels(sqrt(2) + x)`, `retract(sqrt(2))@Kernel(SB)` |
| `summation(x, 'x)` | displaying the kernel |
| `D(f(x), 'x)` | displaying the kernel, and its `InputForm` |
| `rootOf(p, 'a)`, with two such kernels | `kernels(a + b)`, `numer(a + b)`, `#kernels(a)`: the computation itself |
| `exp`, `log`, `sin`, `factorial`, `binomial`, `integral`, user operators `f(x)` | nothing |

Arithmetic, `=`, `zero?`, `check`, `D`, `integrate` and `sum` are not affected, because they work on the value in `Expression R`. The `rootOf` case matters most: a library algorithm that calls `numer` or `kernels` on such an element stops.

## 2. The cause

FriCAS gives each function space its own copy of an operator. `operator(s)$CommonOperators` returns a `copy`, and the packages over a function space $`F`$ (`AlgebraicFunction(R, F)`, `ElementaryFunction(R, F)`, `CombinatorialFunction(R, F)`, `FunctionSpace& …`) put functions typed for $`F`$ on their copy. `Expression R` reaches these copies through its `operator` function, which dispatches to those packages over `Expression R` itself. Six property keys hold such functions; these are the keys that occur on the operators of `Expression Integer` (run `20261215-152526-kernel-note-survey2`):

| Key | Stored type | Read by |
|---|---|---|
| `%specialDisp` | `List F -> OutputForm` | `Kernel F`, `coerce` to `OutputForm` |
| `%specialInput` | `List F -> InputForm` | `Kernel F`, `convert` to `InputForm` |
| `%specialEqual` | `(Kernel F, Kernel F) -> Boolean` | `Kernel F`, when a new kernel enters the kernel cache |
| `%specialDiff` | `(List F, Symbol) -> F` | `FunctionSpace F`'s default `differentiate` |
| `%eval` | `List F -> F` | `BasicOperatorFunctions1 F`, `evaluate` |
| `%diff` | `List(List F -> F)` | `BasicOperatorFunctions1 F`, `derivative` |

For example `nthRoot` carries `%specialDisp`, `%eval` and `%diff`; `rootOf` carries `%specialEqual`, `%specialDisp`, `%specialDiff` and `%eval`; `exp` carries only `%diff` and `%eval`.

`SymbolicExpression` uses `Expression R`'s copies for its own kernels: `operator op == operator(op)$E`, and `liftK` builds a `Kernel %` with the operator of a `Kernel E`. FriCAS's `Kernel %` then calls a function typed for `Expression R` with arguments of `SymbolicExpression`. `Kernel` uses the first three keys itself, which is why display, `InputForm` and the kernel cache fail. The other three are read only by library packages over $`F`$ = `SymbolicExpression`; no current code path of the package reaches them, but any such package would.

## 3. What could be done

**A. Twins whose functions go through the value (recommended).** For each operator of `Expression R` that carries one of the six keys, `SymbolicExpression` keeps a *twin*: a copy whose functions are those of `Expression R` conjugated by the value. With $`\mathrm{val} : \% \to E`$ applied to each argument and $`\mathrm{lift} : E \to \%`$,

```math
f^{\sharp}(a_1, \dots, a_n) = \mathrm{lift}\big(f(\mathrm{val}\,a_1, \dots, \mathrm{val}\,a_n)\big), \qquad g^{\sharp}(k_1, k_2) = g(\mathrm{lowerK}\,k_1, \mathrm{lowerK}\,k_2),
```

where $`g`$ is the `%specialEqual` function, and the display and `InputForm` functions are applied to the values without a lift. The kernels of `%` use the twins (`liftK`, and the kernel of an operator node); the twin goes back to `Expression R`'s copy wherever an operator is passed to `Expression R` (`lowerK`, `elt`, `kernel`, the operator stored in a node). Operators that carry none of the keys, such as symbols and user operators (which may carry pattern-matching assertions), are their own twins, as now. The exported `operator` returns the twin, so a library package over `SymbolicExpression` that reads `%eval` or `%diff` gets functions on `SymbolicExpression`.

This is spec §4.3's rule for semantic primitives, "defined through the value", applied to the functions on operators, and it makes `liftK` and `lowerK` what the code's comment "kernels of % correspond one to one with kernels of E" intends: mutually inverse, now including what the kernel cache, display and `InputForm` do with a kernel. Neither the spec nor the Realisation states this correspondence yet.

**B. Operators from FriCAS's packages over `%`, as `Expression` does.** `operator` would dispatch to `AlgebraicFunction(R, %)`, `ElementaryFunction(R, %)` and the others, which put functions written for `%` on their own copies. This is how FriCAS does it, and it covers any key a package sets. Against it: those functions compute with `SymbolicExpression`'s operations, so an `%eval` function would build written forms by rules the package does not control (G1, G3); every package must be instantiable over `%`, and `FunctionalSpecialFunction(R, %)` is not, because `SymbolicExpression` does not export `SpecialFunctionCategory` (see §5); and it adds several large package instances to the domain for no gain in what is computed, since equality is by the value anyway.

**C. Strip the functions.** Kernels of `%` would use copies without the six keys. Display would fall back to `nthRoot(x, 2)`, and the cache would compare `rootOf` kernels structurally, losing the identification of kernels that differ only in a bound variable (what `%specialEqual` is for). Worse, `BasicOperator`'s `=` compares the sets of property keys, so a stripped copy is not `=` to `Expression R`'s operator, and `is?(k, op)` would answer differently in the two domains.

**D. Avoid kernels of `%`.** Not possible: `FunctionSpace R` requires `kernels : % -> List Kernel %` and the operations built on it.

## 4. The prototype of A

Branch `claude/kernel-twins-prototype` (`fb5545c`) changes only `src/algebra/symexpr.spad`: about 60 lines for the twins (`liftOp`, `lowerOp`, `makeTwin`, one helper per key so that each wrapper closes over its own function), and one-line changes in `liftK`, `lowerK`, `operator`, `elt`, `kernel`, `opnode` and `retractIfCan` to `Kernel %`. Results:

- Every case of §1 works: the kernels display as `sqrt(x)`, `sqrt(2)`, `sum(x, x)`, `prime(f, 1)(x)`, `integral(sin(x)/x, x)`; the `InputForm` of the `%diff` kernel is `(D (f x) (:: x Symbol))`; `kernels(a + b)` is `[b, a]` and `numer(a + b)` is `b+a` for two `rootOf` kernels (run `20261215-152806-twins-probe`).
- The correspondence holds: lowering the kernels of `a + b` gives exactly `kernels value(a + b)`; the twin of `nthRoot` is `=` to `Expression Integer`'s `nthRoot` but not the same object; `evaluate` and `derivative` on a twin act on `SymbolicExpression` (same run).
- `make check`: 261 and 415 tests, 0 unexpected failures or passes (run `20261215-152812-twins-make-check`). `docs/runs/exports.input` still finds every export (run `20261215-152834-twins-controls`).

Limits. The six keys are those of FriCAS 1.4.0; a key added later that holds a function typed for $`F`$ would need a line in `makeTwin`. A test can guard this: list the keys on the operators of `Expression Integer` and fail on one that is not known. And a function that a user sets on a user operator is shared by both domains, because user operators are their own twins; that is the price of keeping their pattern-matching assertions, and the same as today.

## 5. Two related findings, separate from this note

- **Roots written as `nthRoot(2, 2)`.** A value lifted from `Expression R`, such as an integral, writes a square root as the form `(nthRoot 2 2)`, while `sqrt(2::SB)` writes `(sqrt 2)` (run `20261215-152834-twins-controls`). Both evaluate to the same value, so (Val) and (Disp) hold; `lift` could write `(sqrt a)` when the index is 2.
- **Special functions leave the domain** (taken into decision [0019](../decisions/0019-operators-and-special-functions.md)). `abs(x)`, `Gamma(x)` and `besselJ(x, y)` for `x` in `SymbolicExpression(Integer, [basic])` give elements of `Expression(SymbolicExpression(Integer, [basic]))` (run `20261215-152526-kernel-note-survey2`): the domain does not export these functions, so the interpreter builds a tower. This is the situation of decision 0018 again, outside its reach, because `Expression R` accepts any `R`. Exporting `abs` and `SpecialFunctionCategory`, computed through the value like the other functions, would keep such terms in the domain.

## 6. Proposed next step

Taken up in decision [0019](../decisions/0019-operators-and-special-functions.md), together with the special functions of §5. If it is accepted: the prototype with the key guard, a testcase "(K): the kernels of `%` and their operator functions correspond to those of the value (Realisation §1, decision 0019)" covering §1's table, and a sentence in Realisation §1 stating the correspondence. The spec does not change: it already defines semantic primitives through the value.

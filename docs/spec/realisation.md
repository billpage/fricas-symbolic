# Realisation in FriCAS

*Part of the [specification](sexpr-spec.md) of fricas-symbolic **v0.1.0**, and normative in the same way. The [specification](sexpr-spec.md) gives the mathematics. This document fixes what the mathematics leaves to FriCAS: how partial operations behave, what the numerals of a floating-point domain are, the term order, how normal forms are stored as `InputForm` trees, and what "display" and "read back" mean. Section numbers without a document name refer to this document.*

## 1. Constructors and files

| Constructor | Abbreviation | File | Role |
|---|---|---|---|
| `SymbolicExpression(R, A)` | `SYMEXPR` | `src/algebra/symexpr.spad` | spec §4.3 |
| `SymbolicAxiomGroups` | `SYMGRP` | `symexpr.spad` | groups, presets, admissibility and spelling, spec §5.1–5.2 |
| `SymbolicTermOrder` | `SYMORD` | `symexpr.spad` | the term order $`\prec`$, §4 |
| `SymbolicNumeral(R)` | `SYMNUM` | `symexpr.spad` | numerals: arithmetic, rounding, forms and display, §3 |
| `InputFormEvaluation(D)` | `INFEVAL` | `symexpr.spad` | evaluation of forms in a ring `D` |
| `Symbolic(R, A)` | `SYMB` | `src/algebra/symbolic.spad` | spec §4.2 |
| `SymbolicEvaluation(R, A, D)` | `SYMEVAL` | `symbolic.spad` | the bridge `eval`, spec §4.2 |

`symbolic.spad` needs `symexpr.spad` compiled first.

**Coefficient domains.** Hypothesis (Coef) of spec §3.1 is checked when a type is built: `SymbolicExpression(R, A)` and `Symbolic(R, A)` accept as $`R`$ exactly the domains that are an `IntegerNumberSystem` (`Integer`), a `QuotientFieldCategory(Integer)` (`Fraction Integer`) or a `FloatingPointSystem` (`Float`, `DoubleFloat`), and signal an error for any other, as they do for an inadmissible $`A`$. So the interpreter cannot build a tower such as `SymbolicExpression(SymbolicExpression(Integer, [basic]), [polynomial])` when an expression mixes two axiom lists: it reports the error instead ([decision 0018](../decisions/0018-numeral-coefficients.md)).

**Every export is implemented.** The Spad compiler accepts a domain that leaves an operation of its categories undefined; a call then stops at run time with "The function … is missing". [`docs/runs/exports.input`](../runs/exports.input) instantiates both constructors over each admitted coefficient domain and looks up every exported signature whose condition holds, as the interpreter does; none is missing ([transcript](../runs/exports.out)). The operations of `FunctionSpace` and `AlgebraicallyClosedFunctionSpace` that have no default, such as `coerce` from `AlgebraicNumber`, `rootSum`, `minPoly` and `reducedSystem`, are semantic primitives of `SymbolicExpression` (spec §4.3): computed on the value and lifted back.

**Operators and kernels** (property (K); proposed in decision [0019](../decisions/0019-operators-and-special-functions.md)). FriCAS gives each function space its own copy of an operator, and packages over a function space $`F`$ put functions typed for $`F`$ on it, under the keys `%specialDisp`, `%specialInput`, `%specialEqual`, `%specialDiff`, `%eval` and `%diff`. `SymbolicExpression` keeps a twin of each operator of `Expression R` that carries such functions: a copy whose functions replace their arguments by their values, apply the function of `Expression R`, and lift a result. The kernels of `SymbolicExpression` use the twins, and an operator passed to `Expression R` is the original. So the maps between the kernels of `SymbolicExpression` and those of `Expression R` are mutually inverse and commute with what an operator's functions do: display, `InputForm`, the kernel cache's comparison, evaluation and differentiation.

**Special functions** (decision 0019, proposed). `SymbolicExpression` exports `LiouvillianFunctionCategory` and `SpecialFunctionCategory`, like `Expression R`. Each of their operations builds an operator node with the written operands, whose value is the function applied to the values. `hypergeometricF` and `meijerG`, whose arguments include lists written `(construct …)`, are computed on the values and lifted; both evaluators of written forms read their lists.

**No categories that depend on $`A`$.** FriCAS 1.4.0's Spad compiler cannot export a category conditionally on the value of a parameter such as $`A`$ (`if member?('ring, A) then CommutativeRing` stops with `System error: formatInfo`). One constructor `Symbolic(R, A)` therefore cannot claim the categories that a particular $`A`$ proves, and its algebra is reached through `eval` (spec §4.2).

## 2. Partiality

FriCAS makes partial operations total in two ways, and both keep the undefined result outside the domain: an error (`/`, and `^` with a negative exponent, on zero in a `Field`), or a `Union(%, "failed")` result (`recip`, `exquo`).

Both constructors build only defined terms. `SymbolicExpression` computes each term's value in `Expression R` before normalising, and `Symbolic` is represented by it. So both stop with "division by zero" on `0^(-1)`, `1/0` and `(x-x)^(-1)`, even under `quotients`, where `x-x` is an atom. Their elements are therefore normal forms of terms in $`T_{\mathrm{def}}`$, and $`=_A`$ (spec §3.3) is defined on exactly these.

Substituting into a written form can make one of its nodes undefined while the value of the whole stays defined. `SymbolicExpression` then substitutes into the value: property (Sub), spec §4.3.

## 3. Numerals

If $`R`$ is an exact domain, the numerals are the elements of $`K = \mathrm{Frac}(R)`$, and arithmetic on them is exact.

If $`R`$ is a floating-point domain (`Float` or `DoubleFloat`), every numeral is a **float numeral**: a decimal fraction with at most $`d`$ = `digits()` significant digits, $`d`$ taken when the numeral is made. Num evaluates exactly and then rounds the result to $`d`$ digits; so does every rule that combines numerals (Doubles, Squares and the rungs of spec §5.5). Num and those rules are then sound for the reals the numerals denote only up to that rounding, and two terms equal as reals may have different normal forms when their numerals round differently. Theorem 3 and the properties (N1)–(N3) hold exactly for exact numerals, and for float numerals wherever no rounding occurs.

**Stored forms.** Numerals are stored as the parser reads them, so that (Disp) holds:

- a negative numeral, exact or float, is the negation `(- n)` of the positive numeral `n`;
- a float numeral is the decimal literal it displays, `(($elt (Float) float) m e 10)`.

## 4. The term order

The term order $`\prec`$ of spec §5.6 is defined on terms as `InputForm` trees, by structural recursion. Constants of $`R`$ enter as their `InputForm` conversion, so $`R`$'s own order is not used. $`s \prec t`$ is decided by the first of these steps that separates $`s`$ and $`t`$:

1. **Kinds**, in this order: exact numerals (integer atoms, quotients `(/ m n)` of integer atoms with $`n \ne 0`$, and their negations `(- n)`); float numerals (float literals `(($elt (Float) float) m e b)` and `(float m e b)`, float atoms, and their negations); symbols; strings; other atoms; compound terms.
2. **Numerals** of one kind, by value in `Fraction Integer`; a float literal denotes $`m \cdot b^{e}`$ exactly. Ties between different trees of equal value, such as the atom `-3` and `(- 3)`, or `(/ 1 2)` and `(/ 2 4)`, are broken by shape: an atom before a compound term, and compound terms as in step 4. For exact numerals this puts an integer before a quotient, and orders quotients by numerator.
3. **Symbols** by `smaller?$Symbol`, the order of the `OrderedSet` `Symbol`. **Strings** by `String`'s order. **Other atoms** by their `unparse` text.
4. **Compound terms** $`(h\ t_1 \ldots t_n)`$ and $`(h'\ u_1 \ldots u_m)`$, lexicographically by head, number of arguments, and argument list. Heads (usually operator symbols) and arguments are compared by $`\prec`$ recursively; the argument lists have equal length once the arities are equal.

It is implemented as `SymbolicTermOrder` (`SYMORD`). Proposition 4 (spec §5.6) says it is a strict total order ([proof](proofs.md#a8-proposition-4)).

Display conventions are separate from $`\prec`$: in a P4 sum the constant is shown last, and in an M4 product the numeral first, as in $`2x + y + 1`$.

## 5. Normal forms as trees

Normal forms are stored as `InputForm` trees, built so that (Disp) holds.

**Flat rungs.** The flat lists of P2/P3 (and M2/M3) are stored as left-nested chains, which display as `a+b+c`. Under P3/M3 with `numerals`, all numerals of a chain fold into one, since numerals come first in $`\prec`$ and so become neighbours. With `identities` the identity element is dropped, and with `annihilation` a product with a factor $`0`$ is $`0`$.

**Trees of P4, M4 and M5.**

- *Sums (P4).* The terms $`c_i\, a_i`$ in $`\prec`$ order of their atoms, then the constant $`c`$ if $`c \ne 0`$. A term is $`a_i`$ if $`c_i = 1`$, otherwise $`c_i \cdot a_i`$. The first term is negated with unary minus if $`c_i < 0`$; each later term is added, or subtracted with $`\lvert c_i\rvert`$ if $`c_i < 0`$. Examples: $`y - 2x + 1`$ has form `(-(2*x))+y+1`, and $`3 - x`$ has form `(-x)+3`. The constant comes last, unlike in P3, where numerals come first in $`\prec`$.
- *Products (M4, M5).* The factors with $`e_i > 0`$ in $`\prec`$ order form the numerator, $`a_i^{e_i}`$, or $`a_i`$ if $`e_i = 1`$; the numeral $`c`$ leads it if $`c \ne 1`$. If some $`e_i < 0`$, the factors $`a_i^{-e_i}`$ form a denominator, and the tree is numerator `/` denominator. Examples: $`x/(2y)`$ has form `((1/2)*x)/y`, and $`x/(y x^2)`$ has form `1/(x*y)`. Under M4 alone a power with a negative exponent is an atom.
- *Both (P4 with M4 or M5).* The atoms of $`+`$ are the products, and a numeral factor of a product is its coefficient, so $`2xy + 3yx`$ has form `5*x*y`. The atoms of $`\cdot`$ include the primitive sums (spec §5.5), whose contents are multiplied into the coefficient: $`z(2x+2y)`$ has form `2*z*(x+y)`, $`(2x+2y)^2`$ has form `4*(x+y)^2`, and $`(2x+2y)^{-1}`$ under M5 has the form of $`\tfrac12 (x+y)^{-1}`$. A product with a negative numeral coefficient $`c`$ is the unary minus of the product with coefficient $`\lvert c\rvert`$, as the first term of a sum is: $`z(-x-y)`$ has form `-(z*(x+y))`, $`(-1)\cdot x`$ and $`-x`$ both have form `-x`, and $`(-2)xy`$ has form `-(2*x*y)`.

**Ring.** A polynomial is a P4 sum whose atoms are M4 monomials (spec §5.5). Examples: $`x(x+1)`$ has form `x+x^2`, and $`(x+1)(x-1)`$ has form `x^2-1`.

**Field.** A fraction $`p/q`$ with $`\gcd(p, q) = 1`$. A constant $`q`$ is divided into $`p`$, which gives a Ring form. Otherwise $`p`$ and $`q`$ are scaled to integer coefficients with no common factor and the first term of $`q`$ positive, as in `Fraction Polynomial Integer`; the tree is `p/q`, with a leading unary minus of $`p`$ in parentheses. Examples: $`(2x+2)/(4x-4)`$ has form `(x+1)/(2*x-2)`, and $`x/(2y)`$ has form `x/(2*y)`, where M5 gives `((1/2)*x)/y`.

**The order is not a degree order.** Terms and factors follow $`\prec`$: $`(x-y)^3`$ has form `3*x*y^2-3*y*x^2+x^3-y^3`.

**FriCAS containers.** Each rung is computed in a FriCAS domain and rebuilt as a tree as above:

| Rung | Container |
|---|---|
| P0, P1; M0, M1 | `InputForm` |
| P2, P3; M2, M3 | `List` |
| P4 | `FreeModule(K, S)` |
| M4 | `FreeModule(Integer, S)`, exponents $`\ge 1`$ |
| M5 | `FreeModule(Integer, S)` |
| Ring | `SparseMultivariatePolynomial(K, S)` |
| Field | `Fraction` of the above |

The Ring and Field rungs are computed in `Fraction Polynomial Fraction Integer`, with a fresh symbol for each atom, and rebuilt as above. (N2) for Field rests on FriCAS's polynomial gcd.

**Associativity.** The rule (A) of spec §5.4 builds a new inner node $`x \circ y`$, which must itself be normalised. Since the right operand of a normal $`\circ`$-node is never a $`\circ`$-node, the implementation is the recursion $`x \circ (y_1 \circ y_2) := (x \circ y_1) \circ y_2`$ through the domain's own operations. It terminates by the measure of [Appendix A.7](proofs.md#a7-theorem-3b-associativity).

**Root-collapsing rules.** If every rule's right side is a variable of its left side, a numeral, or $`-x`$, then normalising a new node never restructures its children. Each node can then store its children together with their values, and no subterm has to be evaluated again. All the rules of $`A_P`$ have this property; (A) does not.

**Rewrite rules.** `isPlus` gives the pattern matcher every term of a nested sum, so rewrite rules match either grouping, with or without `associativity`.

## 6. Display

In (Disp) (spec §6):

- $`\mathrm{display}_{1D}`$ is the text the interpreter prints: `Format1D`, after `precondition$OutputFormTools`;
- $`\mathrm{parse}`$ is `parse$InputForm`.

Two facts about FriCAS 1.4.0 make explicit parentheses necessary in `coerce: % -> OutputForm`. First, the 1-D formatter prints `a-(b+c)` as `a-b+c` (run `ASUS-20261125-163021-format1d-minus-paren`); 2-D output is correct. Second, `OutputForm`'s unary minus cancels `-(-a)`, which would hide the written form in `SymbolicExpression(R, [identities])`.

Results of library algorithms show their own construction. For example, the form of `sum(x, 'x)` is `(x-1)*(1/2+1/2*(x-1))`, built by FriCAS's summation algorithm. $`A_P`$ does not tidy it further, and should not; its value is correct, and `check` holds.

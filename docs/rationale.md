# Design rationale

*Why the [specification](spec/sexpr-spec.md) of fricas-symbolic v0.1.0 is as it is: where the goals come from, which alternatives were considered at each choice, and what was found along the way. This document is not normative. Each section ends with the [decision records](decisions/README.md) that hold the full context, the options and the evidence; the records are the authoritative account of what was decided, and when. Section numbers refer to the specification.*

## 1. The story in brief

The work began on fricas-devel in the thread "Symbolic (unevaluated) Expressions" (2016-11-14 to 2017-02-25). It asked for expressions that stay as written, yet can be simplified, compared and converted to `Expression`. The 2017 prototype stored an expression as an `InputForm` tree and claimed to be a `FunctionSpace`. In 2026 it was ported to FriCAS 1.4.0 and reviewed ([design review](notes/2026-11-24-design-review.md)). The review found that library algorithms gave wrong answers on it, because its equality meant two things at once.

The present design separates the two meanings into two constructors (§3). It then fixes what `SymbolicExpression` may tidy (§4), replaces the 2017 rewriting with normal forms of free algebras (§5), and names the axioms in a list (§6). The later decisions deal with structure, numerals, partiality, signs and substitution (§7–§11).

## 2. Where the goals come from

Message numbers $`[n]`$ refer to the fricas-devel thread "Symbolic (unevaluated) Expressions" (2016-11-14 to 2017-02-25), as in the [design review](notes/2026-11-24-design-review.md).

| Goal | Source |
|---|---|
| G1, display as entered | Bill [0] asked for expressions "completely unevaluated with no automatic simplifications"; Qian [3], to keep "the similarity of its input form". Bill, 2026-11-26: what the user sees is the stored structure, "what you see is what you get" (decision 0004). |
| G2, same meaning as `Expression` | Bill [0]: expressions "may be simplified, compared as and/or converted to fully evaluated expressions in the appropriate Expression domain". |
| G3, purely syntactic work | Kurt Pagani [2], [32], syntactic unification, where $`1+2 \ne 3`$; Bill [33]. |
| G4, rewrite rules on the written structure | Kurt Pagani in the thread "fricas: trigonometric simplification" (2017-01-25 to 2017-02-21), with the wiki page SandBoxSymbolicTrig; questions from Constantine Frangos (February 2017). |
| G5, selectable rewriting | Bill's 2016 design: `Symbolic(R, A)` with an axiom set as parameter. |
| G6, correct library algorithms | The design review, defect D1: `sum(x, 'x=1..10)` gave `100`. |
| G7, termination and determinism | Bill [27]: the 2017 rule set did not terminate under the hand-made term order. |
| G8, formatting through `coerce` | Waldek Hebisch [10]. |

## 3. Two constructors, one equality each

The 2017 `SymbolicExpression(R)` claimed `FunctionSpace R` while its `zero?`, `numer`, `denom` and `kernels` were syntactic and its `=` was semantic. FriCAS's integrator and summation rely on those primitives agreeing, and the review found wrong results: $`\int (x+1)^2\,dx = x(x+1)^2`$, $`\int dx/(x^2+1) = 0`$, $`\sum_{x=1}^{10} x = 100`$.

Three options were considered:

- **(a)** keep `FunctionSpace`, and compute `numer` and `denom` through `Expression`: equality becomes semantic, and the display can stay unevaluated;
- **(b)** drop `FunctionSpace`, and run algorithms in `Expression` through explicit conversion, which loses `RewriteRule`, since that needs a `FunctionSpace`;
- **(c)** both, one per constructor.

Option (c) was chosen, because one equality cannot serve both groups of goals (spec §2). The design review called the two sides *design (I)*, the pair domain, now `SymbolicExpression(R, A)`, and *design (II)*, terms modulo axioms, now `Symbolic(R, A)`; older records and notes use these labels. `SymbolicExpression` became an honest `FunctionSpace` by carrying the value beside the form.

Two refinements came from the prototype. Each node answers only the question that matches its written shape (spec §4.3): without this, the prototype runs of 2026-11-25 showed the integrator taking wrong paths. And the conversion from `Expression` uses `Expression`'s own structural `convert(v)@InputForm`, without going through the interpreter.

Decision [0001](decisions/0001-two-constructors.md); the analysis is in the [Q2 note](notes/2026-11-25-q2-functionspace.md).

## 4. What `SymbolicExpression` may tidy

Results of FriCAS's algorithms carry untidy written forms. Which rewrites may the pair domain apply automatically without losing what the user wrote?

**The presentation axioms.** The options were: no axioms; identities only; $`A_P`$ = Id ∪ Ann ∪ Inv ∪ Num; or larger sets with commutativity and collecting like terms, which reorder or merge what was written and need rewriting modulo AC. The axiom set became a parameter, and $`A_P`$ became the usual choice. The deciding comparison was `sum(x, 'x=1..10)`. With $`A_P`$ it displays `55`. With identities only it displays `(1+10-1)*(1/2+1/2*(1+10-1))-(1-1)*(1/2+1/2*(1-1))`. Num cannot tell numerals the user typed from numerals an algorithm built, so a default must favour one, and algorithm-built arithmetic is far more common. `SymbolicExpression(R, [identities])` keeps `1+2` where it matters. Not chosen: a default without Num, with an on-request `tidy` operation (closer to "no automatic simplifications", but one more step after every algorithm call). Decision [0002](decisions/0002-presentation-axioms.md).

**The display shows the stored structure.** The open question was whether the display should flatten $`a+(b+c)`$ to `a+b+c` while the stored tree keeps its grouping. A check of the display then found that it already lost grouping in three cases: $`a\cdot(b\cdot c)`$, $`a\cdot(b/c)`$ and $`a/(b/c)`$ printed as `a*b*c`, `a*b/c` and `a/b/c`. These read back as different trees, the last as a different value. The decision was that the user should have as much control as possible over the form, so what they see must be what is stored: property (Disp). Any change of structure, flattening included, is made by an axiom. Decision [0004](decisions/0004-display-shows-structure.md).

**Associativity is optional.** After (Disp), flattening can only come from an axiom. It is not in $`A_P`$, because $`A_P`$ is defined by a test (each rule removes something or folds numerals, and none reorders or regroups), and associativity regroups. Rewrite rules gain nothing from it, since `isPlus` already gives the pattern matcher all terms of a nested sum. As the group `associativity` it costs nothing to those who want it. Its completion rule (AN) was found while proving confluence: without it, $`x+(1+2)`$ has two normal forms. Decision [0005](decisions/0005-associativity-group.md).

**$`-0 \to 0`$.** The first proof of Theorem 3 joined the critical pair $`0-0`$ only through Num. The Lean formalisation found that, with Id but without Num, $`0-0`$ has the two normal forms $`0`$ and $`-0`$, and FriCAS showed the same split. The fix adds $`-0\to 0`$ to Id: it is sound, decreases size, and is the rule Knuth–Bendix completion adds for this pair. The alternatives were to restrict Theorem 3 to unions containing Num, which leaves `[identities]` without unique normal forms, or to drop $`0-x \to -x`$. Decision [0012](decisions/0012-minus-zero.md).

## 5. Why a ladder of free algebras

The 2016–17 design implemented its axioms as rewrite procedures on binary trees, ordered by a hand-made `smaller?` in `SINFunctions`. Assessed against soundness (S), termination (T), confluence (CR) and G1, the 2017 axioms came out as follows:

| Axiom (2017) | (S) in $`E`$ | (T) | (CR) | Presentation (G1) | Verdict |
|---|---|---|---|---|---|
| Commutative | yes | **cannot be oriented**; needs a total AC-compatible order. The 2017 `smaller?` is neither proven total nor AC-compatible, which explains the non-termination in [27] | modulo AC only | reorders input | `Symbolic` only, modulo AC |
| Associative | yes | orients to flattening | joinable with C only modulo AC | regroups | `Symbolic`; for `SymbolicExpression`, later made the optional group `associativity` (§4) |
| Doubles, Squares (collect like terms) | yes | $`x+x\to2x`$ does not decrease size; needs RPO | **fails as implemented:** results depend on term order ($`2x+3x \mapsto 3x+2x`$, run `…-160222-axioms-forms-table`); needs AC matching | merges terms | `Symbolic` only, after completion modulo AC |
| Cancels $`x-x\to0`$, Divides $`x/x\to1`$ | yes / only where $`x\ne0`$ | decreasing | joinable with Id, Num | hides what was written | `Symbolic`; not in $`A_P`$ |
| Inverse, right ($`x+(-y)\to x-y`$, …) | yes | decreasing | — | rewrites notation | `Symbolic` |
| Inverse, left ($`(-x)+y\to-(x-y)`$, …) | yes | **not decreasing**: size $`4\to4`$ | — | rewrites notation | drop or re-orient |
| Distributive | yes | expansion terminates only with a suitable RPO | interacts with all of the above | destroys factored forms | on request only (`expand`) |
| AntiCommutative (graded) | **no**: $`E`$ is commutative | — | — | — | `Symbolic` only, with a graded semantics and no conversion to $`E`$ |

**Rewriting modulo AC.** Commutativity cannot be oriented as a rule. Rewriting modulo a set $`B`$ of such axioms needs $`B`$-unification to check confluence (Peterson–Stickel; Jouannaud–Kirchner) and a $`B`$-compatible order for termination, such as AC-RPO (Rubio–Nieuwenhuis). A general AC rewriting engine with a completion check is a large project. The alternative, chosen in decision [0008](decisions/0008-ladder-of-normalisers.md), observes that the useful axiom sets are the axioms of known free algebras: free commutative semigroups, vector spaces, free abelian groups, polynomial rings and fields of fractions. Their canonical forms can be built directly. The proof obligation per rung is then (N1) and (N2), shown by the free-algebra normal form and testable exhaustively on small terms. No AC matching or completion is needed.

**The term order.** The 2017 `smaller?` carried a comment saying it was "not yet proven" to be a total order. Its replacement $`\prec`$ is proved total (Proposition 4). The first version of $`\prec`$ compared numerals with $`R`$'s own `smaller?` and so required $`R`$ to be `Comparable`. Both were unnecessary, and comparing by value alone is not total on trees (`2/4` and `1/2`), so $`\prec`$ is defined on `InputForm` trees, with ties of equal value broken by shape.

**Rewrites outside the axiom system.** The 2017 `Symbolic(R, A)` applied nine rewrites even with no axioms, against G3:

- $`0\cdot x\to0`$ and $`x \cdot 0 \to 0`$ (Ann);
- $`0-y\to-y`$ (Id);
- $`1/(x/y)\to y/x`$;
- $`-(x-y)\to y-x`$;
- $`-(x+y)\to(-x)+(-y)`$ (size-increasing);
- $`n\cdot x \mapsto`$ repeated doubling when $`n`$ is a `PositiveInteger` (`2*x` gives `x+x`, while an `Integer` 2 gives `2*x`);
- $`x^n\mapsto`$ repeated squaring when $`n`$ is a `PositiveInteger` (`x^3` gives `x*(x*x)`, while an `Integer` 3 gives `x^3`);
- $`x^{-n}\to 1/x^n`$;
- $`x^{p/q}\to \mathrm{nthRoot}(x,q)^p`$.

Also found hidden: $`x^1 \to x`$ and $`x^0 \to 1`$. Decision [0007](decisions/0007-symbolic-hidden-rewrites.md) removed the doubling, squaring and power rewrites, and tied the others to axioms. The ladder then replaced the 2017 axiom domains altogether, and the 2017 `Symbolic(R, A)` was retired on 2026-11-26. Its normal-form tests were ported, and the [note](notes/2026-11-26-retiring-symbolic.md) maps each 2017 axiom to its group. The assessment of the hidden rewrites is in the [note on commutativity and hidden rewrites](notes/2026-11-26-commutativity-and-hidden-rewrites.md) §3.

A finding of decision 0007 bears on what is still open: with syntactic equality, the rule set of the trigonometric example did not terminate on the 2017 `Symbolic`, and the 2017 `SymbolicExpression` avoided this only through its semantic `=`. User rewrite rules over `Symbolic` need a matcher that works modulo its axioms (§13); on `SymbolicExpression` the example works.

## 6. Naming the axioms: groups, rules, presets and spelling

**Groups in a list.** The 2017 `Symbolic(R, A)` named its axioms by domains combined with `join`. Most single-axiom domains (Cancels, Doubles, Squares, …) are parts of a rung, not admissible alone, and domain parameters are also hit by the FriCAS 1.4.0 `)lib` signature-ordering bug. The domain of terms modulo axioms was therefore rebuilt, first as `SymbolicTerm(R, A)`, with a `List Symbol` of group names and one vocabulary shared with the pair domain. Requirements are listed, not implied, so a list shows everything that applies. When `ring` was implemented, `ring` with `quotients` turned out to need `field` as well, or $`(y+1)^{-1}(y+1)`$ would distribute instead of becoming $`1`$. Decision [0009](decisions/0009-symbolic-term-groups.md).

**The rules of every group are listed in the spec**, so that the spec, the Spad code and the Lean development (`Ladder`) list the same rules. A FriCAS probe confirmed that the code already applied exactly these rules. Decision [0013](decisions/0013-group-rules.md).

**Presets, one spelling, warnings.** Three problems remained before the first release. The alias `SymbolicExpression(R)` gave wrong integrals and sums in some sessions, because kernels were cached under two domains that compare unequal across the alias. The names were long. And FriCAS identifies a domain by its arguments as written, so `[identities, numerals]` and `[numerals, identities]` were two domains that do not interoperate. The decision was:

- one constructor per design, with no one-argument form;
- the presets `basic`, `polynomial` and `rational`;
- one canonical spelling for each set of groups;
- a warning, not an error, for a redundant group.

Rejected alternatives were:

- a parameter of type `Union(Symbol, List Symbol)`, which would give each preset two spellings again;
- groups that imply their requirements, which would reverse decision 0009.

The redundancy probe also found that the code collapsed $`0\cdot x`$ to $`0`$ under `powers` alone, which no rule of `powers` does. The decision was that the code follows the spec. Decision [0016](decisions/0016-one-name-per-domain.md).

## 7. Structure through a bridge, not categories

Until decision 0011 the spec said that `Symbolic(R, A)` should have exactly the categories whose axioms follow from $`A`$: for example `AbelianMonoid` for $`+`$ with associativity, commutativity and $`0`$, and never `Ring` or `FunctionSpace` unless $`A`$ contains the ring axioms. FriCAS 1.4.0's Spad compiler cannot export a category that depends on the value of $`A`$ (`System error: formatInfo`), so that would need one constructor per rung. Bill: categories would be "nice in principle, but probably not necessary".

The alternative uses the universal property. $`T/{=_A}`$ is the free algebra in the variety of $`A`$, so any assignment of the symbols in an algebra $`D`$ satisfying $`A`$ extends to exactly one evaluation. Computation happens by crossing to a FriCAS domain that has the algebra:

- `Expression R`, for the value;
- `Polynomial K` or `Fraction Polynomial K`, for `factor`, `gcd` and `D`;
- `Float`, for numerical values;
- `Symbolic(R, B)` with more axioms, which re-normalises;
- `SymbolicExpression(R, B)`, where every operation of `Expression` applies.

The analogy: a polynomial ring is the free commutative algebra, and choosing values for its variables determines the value of every polynomial. `Symbolic(R, A)` is "the polynomial ring of the theory $`A`$". The same view explains why an algebra such as a graded-commutative one can be a valid $`A`$ with no conversion to `Expression`. Decision [0011](decisions/0011-bridge-by-evaluation.md).

**A symbol of unknown type.** Watt (2009, §5) asked that a computer algebra system handle symbols that stand for values of unknown type, before the structure they belong to is known, and noted that earlier systems blur the roles of a symbol: programming variable, indeterminate, parameter, quantified symbol and unification variable. An atom of `Symbolic(R, A)` is such a symbol. All that is known of it is the axioms $`A`$, and the universal property says that it may later be given a value in any algebra that satisfies them. Of Watt's roles, fricas-symbolic keeps three apart: the interpreter's variables, names bound to elements (`x : P := 'x`); the atoms, indeterminates of the free algebra to which `eval` gives values; and the pattern variables of rewrite rules (FW2). Quantified symbols occur only in the specification and the Lean proofs. Parameters as a kind of their own, such as the exponent parameters of [FW26](future-work.md), are proposed, not built. Watt's earlier remark that the algebraic structure of a domain defined by rewrite rules is often unclear (Watt 2006, talk abstract) is the problem that the ladder of §5 answers for the rungs it covers.

## 8. Numerals and floats

Bill's decision: floats are numerals, "even though equivalence is not exact, floats are normally treated as real values in almost all applications". Three facts shaped the details:

- `R = Float` was impossible, because the constructors required pattern matching over `Integer`, which `Float` lacks. `Expression Float` exports pattern matching over `Integer` or `Float` as `R` allows, and the constructors now do the same.
- A float's own `InputForm` is its binary mantissa, and large floats display as `0.1234 E 26`, which does not parse as a number. So a float numeral is stored as the decimal literal it displays.
- Negative numerals did not read back either: the parser reads `-3` as `(- 3)`.

Exactness per numeral was tried and rejected. With exact numerals kept in a float domain, $`(2.0-1)\,y + y`$ became `2*y` while $`2.0\,y`$ stayed `2.0*y`: two normal forms for equal terms, against (N2). Keeping `1.0` and `0.0` apart from `1` and `0` instead gives two zeros and two units, which is not a ring. So all numerals of a float domain are floats, as in `Expression Float`, and arithmetic on them is exact and then rounded. A consequence: `y + 0.1 + 0.2` is `y + 0.3`, which binary `Float` arithmetic does not give. Decision [0010](decisions/0010-float-numerals.md).

## 9. Partial operations

The spec first defined $`=_A`$ as the least congruence on all terms (Birkhoff). The Lean formalisation found that every rule of `quotients` is sound where its left side is defined, yet over all terms the rules prove $`0 = 1`$ ([Appendix A.2](spec/proofs.md#a2-equality-on-defined-terms)). The proof of Lemma 1 had assumed that $`\equiv`$ is a congruence on all terms, which it is not once terms can be undefined.

Options:

- **(a)** take $`=_A`$ on defined terms (chosen), which is how the Lean theorems state equality;
- **(b)** give the rules of `quotients` and `field` side conditions such as $`x \ne 0`$, which are semantic and cannot be checked on a symbolic $`x`$;
- **(c)** restrict Lemma 1 to the groups without division.

FriCAS never builds the undefined terms on such a path, because both constructors compute the value first, so no code changed.

A domain that stored an undefined value as an element, such as an extra `Union` case in its representation or a floating-point NaN, would need other axioms for division. Meadows have $`0^{-1} = 0`$ and $`x\cdot(x\cdot x^{-1}) = x`$ in place of $`x\cdot x^{-1} = 1`$ (Bergstra–Tucker). Wheels have an absorbing element $`0/0`$ (Carlström). The constructors do not do this. Decision [0014](decisions/0014-equality-on-defined-terms.md).

## 10. Sum factors and signs

(N2) failed in the normaliser for the rungs with `linear` but without `ring`: `z*(2*x+2*y)` and `2*z*(x+y)` are equal under the axioms, yet had different forms. A second failure turned up: `(-1)*x` and `-x` were stored as different trees. Options:

- **(1)** make a sum factor primitive and move its content into the coefficient, and store a product with a negative coefficient as a negated product (chosen);
- **(2a)** an equality finer than $`=_A`$, which would break the free-algebra promise and the bridge;
- **(2b)** refuse `linear` without `ring`, which contradicts decisions 0008 and 0009;
- **(2c)** restrict (N2), a weaker promise that leaves the user to know which terms fall outside it.

Option 1 keeps G1 and (Disp): factoring a numeral out of a sum is the axiom `linear` read from right to left, and the display shows the stored form. The Field rung already used the same convention. Decision [0015](decisions/0015-primitive-sum-atoms.md).

## 11. Substitution

On `SymbolicExpression(Integer, [basic])`, `sum(x^2, 'x=1..3)` stopped with "division by zero" where `Expression Integer` gives 14. The library sums by an antidifference $`g`$ whose value is right, $`(2x^3-3x^2+x)/6`$, but whose written form is $`(x-1)^2\cdot\big(\tfrac16+\tfrac12(x-1)+\tfrac13(x-1)^2\big)/(x-1)`$. `eval` substituted into the written form, and at $`x = 1`$ the node $`\ldots/(x-1)`$ divides by zero. The same happened for `eval((x^2-1)/(x-1), x = 1)`. Since equality is equality of values, `eval` was not a function on the domain.

The options were to keep the written substitution and document the error; to substitute into the value always (correct, but it loses the written form even where it could be kept); to substitute into the written form when every node stays defined and otherwise into the value (chosen, property (Sub)); or to simplify the forms that library algorithms produce, which treats only one source of removable singularities and changes forms that (Disp) keeps. Decision [0017](decisions/0017-eval-is-a-function-of-the-element.md).

## 12. Names

| Now | Earlier names |
|---|---|
| `SymbolicExpression(R, A)` | `SymbolicPair(R, A)` (prototype, until 2026-11-26); `GeneralSymbolicExpression(R, A)` (2026-11-26 to 2026-12-11) |
| `SymbolicExpression(R, [basic])` | `SymbolicExpression(R)`, an alias with $`A = A_P`$, deleted 2026-12-11 |
| `Symbolic(R, A)` | `SymbolicTerm(R, A)` (2026-11-26 to 2026-12-11). The 2017 domain `Symbolic(R, A)`, with axiom domains joined by `join`, is its predecessor, retired 2026-11-26. |
| `SymbolicEvaluation(R, A, D)` | `SymbolicTermFunctions2(R, A, D)` |

"Pair" named the representation rather than the purpose. "General" followed FriCAS's convention of making a fixed choice a parameter, but after the alias was removed there was no less general domain. The present pair of names reads as the spec's two equalities: `Symbolic` is equality modulo the axioms, and `SymbolicExpression` is equality of values in `Expression`. The name `Expression` is not used for a preset: it would need quoting, and it would suggest an equality that no axiom set reaches. Decisions [0006](decisions/0006-name.md) and [0016](decisions/0016-one-name-per-domain.md). Records and notes keep the names of their date.

## 13. Possible extensions and open questions

Proposals that go beyond these, with sources and a possible order, are in [`future-work.md`](future-work.md).

- **Display order of `Symbolic`.** Terms are sorted by $`\prec`$, not by degree: $`(x-y)^3`$ shows as `3*x*y^2-3*y*x^2+x^3-y^3`. A degree order is a possible later change, after wider review ([plan](plans/symbolic-ladder.md) §4).
- **User rewrite rules on `Symbolic`** (G4). `Symbolic` rewrites automatically only by the groups in $`A`$. A user rule, made with `rule` or `_rule`, is a `RewriteRule` over a `FunctionSpace` with pattern matching, and `Symbolic` is neither (decision 0011), so no rule can be built over it. Two consequences, checked on FriCAS 1.4.0 (script and transcript: [`docs/runs/symbolic-rewrite-rules.input`](runs/symbolic-rewrite-rules.input), [`.out`](runs/symbolic-rewrite-rules.out)):
  - A rule built over `Expression Integer` and applied to a `Symbolic` term seems to work, but the interpreter first converts the term to `Expression Integer`: `sin(b)^2+cos(b)^2` gives `1` of type `Expression Integer`, and the written form is lost.
  - The way that keeps the form crosses the bridge: `eval` into `SymbolicExpression(R, A)`, apply the rule there, and read back with `convert(form r)@Symbolic(R, A)`. This turns `2+(cos(x)*sin(y)-cos(y)*sin(x))` into `2+sin(y-x)` in `Symbolic(Integer, [basic])`.

  A matcher for `Symbolic` itself would have to match modulo $`A`$: with `commutativity`, a pattern must match a sum whatever the order of its operands (AC matching, decision 0008). With syntactic equality, termination of a rule set is also the user's problem: the trigonometric rule set did not terminate on the 2017 `Symbolic` (decision 0007). Whether such a matcher is wanted at all for `Symbolic` is open ([plan](plans/symbolic-ladder.md) §4).
- **Groups beyond `field`**, such as trigonometric identities.
- **`evalIfCan(t, φ) : Union(D, "failed")`**, returning `"failed"` where `eval` would divide by zero in $`D`$ (a defined term such as $`1/x`$ is undefined after $`x \mapsto 0`$); and a `Union`-valued read-back for a form with a division by zero, where `convert` signals an error. Noted, not implemented (decision 0014).
- **`eval` into a target whose axioms hold only on a subset**, such as `Float` for `field`, with the partiality left to the target (decision 0011).
- **Categories per rung**, as separate constructors, if they become worth their cost (decision 0011, option 1).
- **Tidying the forms of library results**, such as those of `sum`: a separate question from (Disp), which keeps them (decisions 0002, 0017).

## References

- J. A. Bergstra, J. V. Tucker, "The rational numbers as an abstract data type", *J. ACM* 54(2) (2007).
- J. Carlström, "Wheels — on division by zero", *Math. Struct. in Comp. Sci.* 14(1) (2004) 143–184.
- J.-P. Jouannaud, H. Kirchner, "Completion of a set of rules modulo a set of equations", *SIAM J. Comput.* 15(4) (1986) 1155–1194.
- G. E. Peterson, M. E. Stickel, "Complete sets of reductions for some equational theories", *J. ACM* 28(2) (1981) 233–264.
- A. Rubio, R. Nieuwenhuis, "A total AC-compatible ordering based on RPO", *Theoret. Comput. Sci.* 142 (1995) 209–227.
- S. M. Watt, "Symbolic computation versus computer algebra", talk, Symbolic Computation Group, University of Waterloo, 9 June 2006 (abstract).
- S. M. Watt, "On the future of computer algebra systems at the threshold of 2010", invited talk at the joint conference ASCM 2009 and MACIS 2009, Fukuoka, 14–17 December 2009; [paper](https://cs.uwaterloo.ca/~smwatt/pub/reprints/2009-macis-nextcas.pdf).
- fricas-devel, "Symbolic (unevaluated) Expressions", 2016-11-14 to 2017-02-25, and "fricas: trigonometric simplification", 2017-01-25 to 2017-02-21 (fricas-devel archive, Google Groups).

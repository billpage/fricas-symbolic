# Symbolic expressions for FriCAS: introduction and tutorial

*A re-introduction for fricas-devel readers and a starting point for new users. Written 2026-11-27, revised 2026-12-11 for the names of decision 0016 and 2026-12-12 for decision 0017, against `billpage/fricas-symbolic` and FriCAS 1.4.0 (SBCL 2.6.10).*

<!-- not in notebook -->
**Also a Jupyter notebook: [`tutorial.ipynb`](tutorial.ipynb).** The same tutorial for the [jFriCAS](https://github.com/fricas/jfricas) kernel. On GitHub it shows the recorded results; in Jupyter every example can be run and changed (open it from this directory, see [§6](#6-getting-set-up)).

**Every transcript in this document is output of [`tutorial.input`](tutorial.input), copied from a run, not typed.** The runs are listed in [§8](#8-how-this-document-was-checked). Results are shown in FriCAS's one-line form, which can be pasted back as input; at a terminal you see the same values in two-dimensional form.

**Contents.** Part I (§1–§5) says where the work comes from, what was wrong with the first attempt and what the design is now. Part II (§6 and nine use cases) is the tutorial, each use case with code you can run. Part III (§7–§9) lists known problems, how this was checked and where the work can go.

---

# Part I. Introduction

## 1. The problem

`Expression R` evaluates as it builds. That makes it a reliable field to compute in, and a poor place to keep what you wrote:

```text
x : Expression Integer := 'x
y : Expression Integer := 'y
(x+1)^2 - (x^2+2*x+1)
   0
   Type: Expression(Integer)
(x+1)^2 - x^2
   2*x+1
   Type: Expression(Integer)
cos(x)*sin(y) - cos(y)*sin(x)
   cos(x)*sin(y)-cos(y)*sin(x)
   Type: Expression(Integer)
(cos(x)*sin(y) - cos(y)*sin(x))*cos(x)
   cos(x)^2*sin(y)-cos(x)*cos(y)*sin(x)
   Type: Expression(Integer)
```

The first two results are canonical forms. The last one is worse for anyone who wants to *work on the shape of a formula*: multiplying `cos(x)*sin(y) - cos(y)*sin(x)` by `cos(x)` expanded it, so the pattern $`\cos x \sin y - \cos y \sin x`$ is gone and no rewrite rule can find it.

The request on fricas-devel in November 2016 was for expressions that **stay as written**, but can still be simplified, compared and converted to `Expression` when you ask. The question was how to do that without giving up what makes FriCAS reliable: integration, summation, limits and the rest of the library.

## 2. Where it started (2016–17)

The thread "Symbolic (unevaluated) Expressions" on fricas-devel ran from 2016-11-14 to 2017-02-25 (35 messages: Bill Page, Qian Yun, Kurt Pagani, Ralf Hemmecke, Waldek Hebisch), with questions from Constantine Frangos in February 2017 and a related thread, "fricas: trigonometric simplification" (2017-01-25 to 2017-02-21). The wiki pages SandBoxSymbolicExpressions and SandBoxSymbolicTrig carry the code and the examples.

What the prototype was:

- **A tree, not a value.** An element was an `InputForm`, a labelled tree. Bill's argument (2016-11-15): an unevaluated expression *is* a labelled tree, and `interpret` gives it a meaning. The opening message (2016-11-14) asked for expressions "completely unevaluated with no automatic simplifications".
- **Two constructors.** `Symbolic(R, A)` took an axiom set $`A`$ as a parameter, and `SymbolicExpression(R)` was the version with all axioms. Kurt Pagani's use case, syntactic unification where $`1+2 \ne 3`$, was the version with no axioms (Bill, 2017-02-12).
- **Axioms as rewrite rules,** implemented by categories such as `DoublesAxiom` and `CancelsAxiom`.
- **Rules as function calls.** Waldek Hebisch's advice (2017-02-04) was to write `_rule(...)`, and the trigonometric examples showed that rules acting on a formula as written were the real use case.

What was left open when the thread ended in February 2017: Bill reported that the rule set did not terminate under the hand-made term order (2017-02-10), and Frangos asked whether it could be released, whether it worked for matrices and whether built-in functions worked over it. The design review found no later thread on the subject.

## 3. What was wrong with the prototype

A design review on 2026-11-24 (`docs/notes/2026-11-24-design-review.md`) ported the 2017 code to FriCAS 1.4.0 and ran it. The prototype claimed to be a `FunctionSpace`, so library algorithms such as `integrate` and `sum` ran on it, but its `=` meant one thing (same value) while `zero?`, `numer`, `denom` and `kernels` meant another (same written form). The algorithms need those primitives to agree, and they did not:

| What was asked | 2017 prototype | Correct |
|---|---|---|
| `sum(x, 'x=1..10)` | `100` (marked "Wrong result" in the 2017 tests) | $`55`$ |
| $`\int (x+1)^2\,dx`$ | $`x(x+1)^2`$ | $`(x^3+3x^2+3x)/3`$ |
| $`\int dx/(x^2+1)`$ | $`0`$ | $`\arctan x`$ |
| `D(x^n, 'x)` | no `^` for the two domains involved | $`n x^{n-1}`$ |

Add to that a rule set whose termination rested on a hand-made order, and rewrites that were applied outside the declared axiom system.

## 4. The design now

The central observation (specification §2) is that **one equality cannot serve two goals**:

- to *display as written* and to do *purely syntactic work* you need equality of terms, where $`1+2 \ne 3`$;
- for *library algorithms to be correct* you need equality of meaning, where $`(x+1)^2-(x^2+2x+1)=0`$.

The decision (decision 0001, "Option (c)") was therefore two constructors with one equality each:

| | `Symbolic(R, A)` | `SymbolicExpression(R, A)` |
|---|---|---|
| An element is | a term, modulo the axioms $`A`$ | a pair (written form, value in `Expression R`) |
| `=` means | same normal form ($`=_A`$) | same value |
| It may claim | only the categories that $`A`$ proves | everything `Expression R` has, including `FunctionSpace` |
| Requirements on $`A`$ | sound, terminating, confluent | sound and terminating |
| Use it for | unification, term rewriting, $`1+2 \ne 3`$ | computing while keeping the written form |

The usual choice is `SymbolicExpression(R, [basic])`, with the presentation axioms $`A_P`$ (below). `Symbolic` was also the name of the 2017 domain with an axiom set as parameter; the new `Symbolic` is its successor, without the `FunctionSpace` claim it could not keep.

An analogy for the pair: writing $`\tfrac68`$ on paper while knowing it is $`\tfrac34`$. The page keeps what you wrote; every *decision* (is it zero? are these equal? what is its integral?) is made with the value. A `Symbolic` term is different: it is like a word in a language whose only laws are the ones you chose, and two words are equal exactly when those laws prove them equal.

```mermaid
flowchart LR
  I["InputForm<br/>(labelled tree)"]
  T["Symbolic(R, A)<br/>equality: same normal form"]
  G["SymbolicExpression(R, A)<br/>(written form, value)<br/>equality: same value"]
  E["Expression R"]
  D["any ring D satisfying A"]
  I -- "convert" --> T
  T -- "form" --> I
  G -- "form" --> I
  G -- "value" --> E
  T -- "coerce" --> E
  T -- "eval (the bridge)" --> D
```

**Axiom groups.** $`A`$ is a list of group names. The groups are `identities`, `annihilation`, `involutions`, `numerals`, `associativity`, `commutativity`, `linear`, `powers`, `quotients`, `ring` and `field`. Three *presets* stand for common sets: `basic` ($`A_P`$, below), `polynomial` (the axioms of a commutative ring) and `rational` (reduced fractions). Each set has one spelling: presets first, then the other groups in the order above. A list that is not admissible (an unknown group, a group without what it requires), or not spelled that way, is rejected when the type is built, and a group that the others already imply gets a warning ([use case 9](#use-case-9-choosing-and-checking-an-axiom-list)).

**The preset `basic`**, the presentation axioms $`A_P`$, is `identities, annihilation, involutions, numerals`: drop $`+0`$ and $`\times 1`$, collapse $`0\times a`$, $`-(-a)`$ and $`1/(1/a)`$, and fold arithmetic on numerals. It is sound, terminating and confluent (specification Theorem 3). It does **not** include associativity or commutativity: $`(x+1)+2`$ stays as it is.

**The ladder.** Adding groups moves up a ladder of normal forms (specification §5): associativity, then commutativity, then `linear` combinations, then `powers`, then `ring` (polynomials in the atoms), then `quotients` with `field` (reduced fractions). Each rung has a normaliser that is correct, canonical and value-preserving. [Use case 6](#use-case-6-purely-syntactic-work-with-symbolic) walks up it.

**The bridge.** `Symbolic(R, A)` is the *free algebra* in the variety defined by $`A`$. So any assignment of the symbols to elements of a ring $`D`$ that satisfies the axioms extends to exactly one evaluation `eval` of the whole term algebra into $`D`$ (decision 0011). Matrices, polynomials, fractions and floats are all instances ([use case 7](#use-case-7-interpreting-a-term-in-a-structure-the-bridge)).

**Two properties you can rely on.**

- **(Disp)**: the one-line display reads back as the stored form. What you see is what is stored ([use case 5](#use-case-5-a-display-you-can-paste-back)).
- **(Val)**: in `SymbolicExpression`, the value is what the written form evaluates to. The exported `check` tests this.

## 5. 2017 and now, at a glance

| | 2017 prototype | Now |
|---|---|---|
| Representation | `InputForm` tree | tree plus value (design I); canonical term (design II) |
| Equality | `=` semantic, `zero?` syntactic | one equality per constructor |
| Categories claimed | `FunctionSpace`, unconditionally | `FunctionSpace` only where the value is carried (design I) |
| Axioms | hand-made list of categories | named groups and presets, each group checked sound; admissibility and spelling checked at instantiation |
| Term order | `smaller?`, "not yet proven" total (code comment); rule set did not terminate under some orders tried | structural order, proved a strict total order (Prop. 4) |
| Rewrites | some outside the axiom system | removed or tied to a group (decision 0007) |
| Tests | Kurt Pagani's `sexpr2.input` | FriCAS unit tests: 213 and 407 tests, with must-fail cases |
| Verification | none recorded | `check` invariant, random-term properties, Lean 4 development in `lean/` |

---

# Part II. Tutorial

## 6. Getting set up

You need FriCAS 1.4.0 or later and the repository:

```
git clone https://github.com/billpage/fricas-symbolic
cd fricas-symbolic
make check        # compiles both packages and runs their unit tests
make tutorial     # runs docs/tutorial/tutorial.input and leaves build/tutorial/run.log
```

To work interactively, start FriCAS in the repository directory and compile the two files:

```
)compile src/algebra/symexpr.spad
)compile src/algebra/symbolic.spad
```

The same tutorial is also a Jupyter notebook for the [jFriCAS](https://github.com/fricas/jfricas) kernel, [`tutorial.ipynb`](tutorial.ipynb) (open it from this directory; its first cell compiles the two files).

`symexpr.spad` defines `SymbolicExpression`, `SymbolicTermOrder`, `SymbolicAxiomGroups`, `SymbolicNumeral` and `InputFormEvaluation`. `symbolic.spad` defines `Symbolic` and `SymbolicEvaluation`. If you load compiled libraries with `)lib` instead, load the directory twice (a FriCAS 1.4.0 ordering issue with `)lib )dir`).

In the transcripts below, `SE` stands for `SymbolicExpression(Integer, [basic])` and is introduced with a macro, `==>`. A `Type:` line is shown only when the type of a result is itself informative; results in the domain being demonstrated are not annotated.

## Use case 1. Keep what you typed, know what it means

You build an expression. It prints as you wrote it. Asking whether it is zero uses its value.

```text
SE ==> SymbolicExpression(Integer, [basic])
x : SE := 'x
y : SE := 'y
e := (x+1)^2 - (x^2+2*x+1)
   (x+1)^2-(x^2+2*x+1)
form e
   (- (^ (+ x 1) 2) (+ (+ (^ x 2) (* 2 x)) 1))
value e
   0
   Type: Expression(Integer)
zero? e
   true
b := (x+1)^2 - x^2
   (x+1)^2-x^2
b
   (x+1)^2-x^2
zero? b
   false
value b
   2*x+1
   Type: Expression(Integer)
eval((x+1)^2, x = y+1)
   (y+1+1)^2
form eval((x+1)^2, x = y+1)
   (^ (+ (+ y 1) 1) 2)
```

Things to notice:

- `e` prints exactly as entered; `form e` is the `InputForm` tree that is stored; `value e` is the `Expression Integer` it means. `zero? e` is `true` because the value is $`0`$.
- `b` is *not* zero, and its value is `2*x+1`, but it still prints as `(x+1)^2-x^2`.
- Substitution rebuilds the tree: `eval((x+1)^2, x = y+1)` gives `(y+1+1)^2`. Nothing is folded, because associativity and numeral arithmetic across brackets are not in `basic`.

Equality follows the value:

```text
a := (x+1)^2
   (x+1)^2
(a = x^2+2*x+1)@Boolean
   true
(a - (x^2+2*x+1) = 0)@Boolean
   true
(a = (x+1)*(x+1))@Boolean
   true
```

`=` between two `SymbolicExpression`s with `@Boolean` asks whether the values agree. (Without `@Boolean`, `=` builds an `Equation`, as in the rest of FriCAS.)

## Use case 2. Calculus on expressions that remember their form

`SymbolicExpression` is an honest `FunctionSpace`: `D`, `integrate`, `limit` and `sum` are the library's own algorithms, run on the *value*. The results come back as pairs that carry a form.

```text
F := integrate((x+1)^2, 'x)
   (x^3+3*x^2+3*x)/3
zero?(D(F, 'x) - (x+1)^2)
   true
H := integrate(sin(x)*cos(x), 'x)
   -cos(x)^2/2
zero?(D(H, 'x) - sin(x)*cos(x))
   true
check(F) and check(H)
   true
limit(sin(x)/x, x = 0)
   1
   Type: Union(OrderedCompletion(SymbolicExpression(Integer,[basic])),...)
integrate(1/(x^2+1), 'x)
   atan(x)
sum(x, 'x=1..10)
   55
n : SE := 'n
D(x^n, 'x)
   n*x^(n-1)
D(x^n, 'x) - n*x^(n-1)
   n*x^(n-1)-n*x^(n-1)
zero? %
   true
```

`check` tests the invariant (Val) on a result. $`\int dx/(x^2+1)`$ and $`\sum_{x=1}^{10} x`$ are the two results the 2017 prototype got wrong (§3). The last three lines show the derivative of a symbolic power, `D(x^n, 'x)`, which the prototype could not do.

Until decision 0016, `SymbolicExpression(Integer)` was an alias of the two-argument domain, and in some sessions it gave wrong integrals and sums (an earlier version of this document, known issue 1). The alias is gone, and so is the problem: in fresh sessions with integrals first and with sums first the results are right (decision 0016, runs `sexpr-rename-defect1-integrate-first` and `-sum-first`).

**Substitution is a function of the element** (decision 0017). A written form can contain a denominator that cancels in its value. `eval` substitutes into the written form when every node of it stays defined, and otherwise into the value:

```text
SE ==> SymbolicExpression(Integer, [basic])
x : SE := 'x
y : SE := 'y
n : SE := 'n
t := (x^2-1)/(x-1)
   (x^2-1)/(x-1)
eval(t, x = y)
   (y^2-1)/(y-1)
eval(t, x = 1)
   2
g := sum(x^2, 'x)
   (x-1)^2*((1/6+1/2*(x-1)+1/3*((x-1)*(x-1)))/(x-1))
sum(x^2, 'x=1..3)
   14
s := sum(x^2, 'x=1..n)
   (1+n-1)^2*((1/6+1/2*(1+n-1)+1/3*((1+n-1)*(1+n-1)))/(1+n-1))
zero?(s - n*(n+1)*(2*n+1)/6)
   true
```

$`(x^2-1)/(x-1)`$ is the element $`x+1`$, so at $`x=1`$ it is $`2`$, as in `Expression Integer`; at $`x = y`$ the written form is kept. The antidifference that `sum` finds for $`x^2`$ has $`x-1`$ in a denominator, and a definite sum from $`1`$ evaluates it at $`x = 1`$; until decision 0017 this stopped with "division by zero". The form of the sum to $`n`$ shows the structure of the summation algorithm (`1+n-1`, a denominator that cancels); its value is $`n(n+1)(2n+1)/6`$.

## Use case 3. Rewrite rules that act on what was written

This is the use case from the trigonometric thread. The rules are the two addition-theorem identities, written with the function form `_rule`:

```text
t1 := cos(x)*sin(y) - cos(y)*sin(x)
   cos(x)*sin(y)-cos(y)*sin(x)
rs := _rule(cos(x)*sin(y)-sin(x)*cos(y), sin(y-x))
   %W+(cos(x)*sin(y)-sin(x)*cos(y))==%W+sin(y-x)
   Type: RewriteRule(Integer,Integer,SymbolicExpression(Integer,[basic]))
rc := _rule(cos(x)*cos(y)-sin(x)*sin(y), cos(x+y))
   %X+(cos(x)*cos(y)-sin(x)*sin(y))==%X+cos(x+y)
   Type: RewriteRule(Integer,Integer,SymbolicExpression(Integer,[basic]))
rs t1
   sin(y-x)
(rs t1 = sin(y-x))@Boolean
   true
t1 = sin(y-x)
   cos(x)*sin(y)-cos(y)*sin(x)=sin(y-x)
   Type: Equation(SymbolicExpression(Integer,[basic]))
t2 := - sin(x)*sin(y) + cos(x)*cos(y)
   -sin(x)*sin(y)+cos(x)*cos(y)
rc t2
   cos(y+x)
w := 'w
   w
   Type: Variable(w)
big := tan(x)*tan(y) + t1*cos(w) + t2*w + 5
   tan(x)*tan(y)+(cos(x)*sin(y)-cos(y)*sin(x))*cos(w)+(-sin(x)*sin(y)+cos(x)*cos(y))*w+5
rc rs big
   tan(x)*tan(y)+sin(y+(-1)*x)*cos(w)+cos(y+x)*w+5
check(rc rs big)
   true
```

- `rs` fires on `t1` and gives `sin(y-x)`; `rc` fires on `t2`. In `big`, both rules find their pattern *inside a larger expression*, because the written structure is kept.
- `t1 = sin(y-x)`, without `@Boolean`, is only an `Equation`. `Expression Integer` does not identify `sin(y-x)` with its expansion, so as a Boolean it would be false (the test suite records `(t1 = sin(y-x))@Boolean` as an expected failure). The rule is what makes the step.
- In the last result, `y+(-1)*x` and `cos(y+x)` are displayed in the order of the structural term order, not the order typed. `check` confirms that the value of the result is what its form evaluates to.

The same rules on plain `Expression Integer` (`x`, `y` and `w` are now variables of that type):

```text
x : Expression Integer := 'x
y : Expression Integer := 'y
w : Expression Integer := 'w
t1 := cos(x)*sin(y) - cos(y)*sin(x)
   cos(x)*sin(y)-cos(y)*sin(x)
   Type: Expression(Integer)
t2 := - sin(x)*sin(y) + cos(x)*cos(y)
   -sin(x)*sin(y)+cos(x)*cos(y)
   Type: Expression(Integer)
rs := _rule(cos(x)*sin(y)-sin(x)*cos(y), sin(y-x))
   cos(x)*sin(y)-cos(y)*sin(x)+%Y==sin(y-x)+%Y
   Type: RewriteRule(Integer,Integer,Expression(Integer))
rc := _rule(cos(x)*cos(y)-sin(x)*sin(y), cos(x+y))
   -sin(x)*sin(y)+cos(x)*cos(y)+%Z==cos(y+x)+%Z
   Type: RewriteRule(Integer,Integer,Expression(Integer))
rs t1
   sin(y-x)
   Type: Expression(Integer)
rc t2
   cos(y+x)
   Type: Expression(Integer)
big := tan(x)*tan(y) + t1*cos(w) + t2*w + 5
   tan(x)*tan(y)+(-w*sin(x)+cos(w)*cos(x))*sin(y)-cos(w)*cos(y)*sin(x)+w*cos(x)*cos(y)+5
   Type: Expression(Integer)
rc rs big
   tan(x)*tan(y)+(-w*sin(x)+cos(w)*cos(x))*sin(y)-cos(w)*cos(y)*sin(x)+w*cos(x)*cos(y)+5
   Type: Expression(Integer)
```

A single product is fine, but in `big` the pattern is gone before the rule sees it: `Expression Integer` expanded the products, and `rc rs big` returns `big` unchanged. That is the difference the new domain makes.

## Use case 4. Choose how much the display is tidied

The axiom list decides what is rewritten as you build. With only `identities`, numbers are not folded:

```text
GI ==> SymbolicExpression(Integer, [identities])
u : GI := 'u
form(u+0)
   u
form(1*u)
   u
form((1::GI)+2)
   (+ 1 2)
value((1::GI)+2)
   3
   Type: Expression(Integer)
form(0*u)
   (* 0 u)
form(-(-u))
   (- (- u))
```

`1*u` and `u+0` are dropped, but `1+2`, `0*u` and `-(-u)` are kept (the value of `(1::GI)+2` is `3`). With `basic` everything on the list is applied:

```text
u : SymbolicExpression(Integer, [basic]) := 'u
form(u+0)
   u
form((1::SymbolicExpression(Integer, [basic]))+2)
   3
form(0*u)
   0
form(-(-u))
   u
form(1/(1/u))
   u
value(0*u)
   0
   Type: Expression(Integer)
(u+u = 2*u)@Boolean
   true
zero?(u+u-2*u)
   true
```

An axiom list changes what is *displayed*, never what is *meant*. Equality is still by value:

```text
GE ==> SymbolicExpression(Integer, [basic])
u : GE := 'u
v : GE := 'v
(u+v = v+u)@Boolean
   true
zero?(u+v-(v+u))
   true
GC ==> SymbolicExpression(Integer, [basic, commutativity])
s : GC := 'u
t : GC := 'v
form(t+s)
   (+ u v)
(t+s = s+t)@Boolean
   true
```

Without `commutativity`, `u+v = v+u` is true (same value) but the forms differ. Adding the `commutativity` group sorts the operands of each sum, so `v+u` is stored, and displayed, as `u+v`.

## Use case 5. A display you can paste back

Property (Disp): the one-line display reads back as the stored form. Here is the round trip, with the reader written as a one-line function:

```text
SE ==> SymbolicExpression(Integer, [basic])
x : SE := 'x
y : SE := 'y
rt(t : SE) : Boolean == (parse(unparse form t)$InputForm = form t)@Boolean
rt((x+1)^2 - (x^2+2*x+1))
   true
rt(sin(x+y)^2 + cos(x)*y)
   true
rt(x - (y - 1))
   true
rt(1/(x+y))
   true
unparse form(x - (y - 1))
   "x-(y-1)"
```

`rt` parses the text of `form t` and compares it with `form t`. Parentheses are printed where the structure needs them: `x-(y-1)` is *not* `x-y-1`. The test suite checks it on 28 shapes and 12 mixed integer cases (specification §6).

## Use case 6. Purely syntactic work with `Symbolic`

`Symbolic(R, A)` is the domain for term-level work: equality is "same normal form under $`A`$". Each transcript below uses a different axiom list, and each answers the same kind of question.

**No axioms.** Nothing is rewritten:

```text
T0 ==> Symbolic(Integer, [])
x : T0 := 'x
y : T0 := 'y
(x+0 = x)@Boolean
   false
(x+y = y+x)@Boolean
   false
form(x+0)
   (+ x 0)
form((1::T0)+1+1)
   (+ (+ 1 1) 1)
v0 := (x+0)::Expression Integer
   x
   Type: Expression(Integer)
v0
   x
   Type: Expression(Integer)
```

`x+0` is not `x`, `1+1+1` keeps its shape, and the *value* (`(x+0)::Expression Integer`) is `x`. This is Kurt Pagani's 2017 use case.

**`basic`.** Identities, annihilation, involutions, numerals:

```text
TP ==> Symbolic(Integer, [basic])
x : TP := 'x
y : TP := 'y
(x+0 = x)@Boolean
   true
(0*x = 0)@Boolean
   true
(-(-x) = x)@Boolean
   true
((1::TP)+2 = 3)@Boolean
   true
(x+y = y+x)@Boolean
   false
((x+1)+2 = x+3)@Boolean
   false
```

**Add associativity.** Sums are bracketed to the left and numerals gathered at the end, so `x+(y+1)+2` is stored as `(x+y)+3`:

```text
TA ==> Symbolic(Integer, [basic, associativity])
x : TA := 'x
y : TA := 'y
((x+1)+2 = x+3)@Boolean
   true
(x+(y+1) = (x+y)+1)@Boolean
   true
(x+y = y+x)@Boolean
   false
form(x+(y+1)+2)
   (+ (+ x y) 3)
```

**Add commutativity and `linear`.** Sums become linear combinations of their atoms, in the structural order (`y-2*x+1` is stored as `-2*x+y+1`):

```text
TL ==> Symbolic(Integer, [identities, numerals, associativity, commutativity, linear])
x : TL := 'x
y : TL := 'y
(x+y = y+x)@Boolean
   true
(2*x+3*x = 5*x)@Boolean
   true
(y-2*x+1 = 1-2*x+y)@Boolean
   true
form(y-2*x+1)
   (+ (+ (- (* 2 x)) y) 1)
(x*y = y*x)@Boolean
   true
(x*y+x*y = 2*(x*y))@Boolean
   true
(x*(y+1) = x*y+x)@Boolean
   false
```

**`polynomial`: add `powers` and `ring`.** Terms are polynomials in their atoms; function applications such as `sin(x)` are atoms:

```text
TR ==> Symbolic(Integer, [polynomial])
x : TR := 'x
y : TR := 'y
((x+y)^2 = x^2+2*x*y+y^2)@Boolean
   true
((x+1)*(x-1) = x^2-1)@Boolean
   true
form((x+1)*(x-1))
   (- (^ x 2) 1)
(sin(x)*(sin(x)+1) = sin(x)^2+sin(x))@Boolean
   true
(sin(x)^2+cos(x)^2 = 1)@Boolean
   false
(x/y*y = x)@Boolean
   false
```

Note the last two lines: `sin(x)^2+cos(x)^2 = 1` is `false` because no axiom says it is true, and `x/y*y = x` is `false` because there are no quotients yet.

**`rational`: add `quotients` and `field`.** Reduced fractions:

```text
TF ==> Symbolic(Integer, [rational])
x : TF := 'x
y : TF := 'y
(x/y*y = x)@Boolean
   true
((x^2-1)/(x-1) = x+1)@Boolean
   true
form((x^2-1)/(x-1))
   (+ x 1)
((x^2-1)/(x-1))::Expression Integer
   x+1
   Type: Expression(Integer)
(sin(x)^2+cos(x)^2 = 1)@Boolean
   false
```

Here `x/y*y = x` and `(x^2-1)/(x-1) = x+1` are true; `sin(x)^2+cos(x)^2 = 1` is still false.

Summary of what each rung identifies (only the cells that were run are filled):

| Axiom list | `x+0 = x` | `(x+1)+2 = x+3` | `x+y = y+x` | `2*x+3*x = 5*x` | `x*(y+1) = x*y+x` | `(x+y)^2 = x^2+2*x*y+y^2` | `x/y*y = x` |
|---|---|---|---|---|---|---|---|
| none | no | | no | | | | |
| `basic` | yes | no | no | | | | |
| `basic`, associativity | | yes | no | | | | |
| identities, numerals, associativity, commutativity, `linear` | | | yes | yes | no | | |
| `polynomial` | | | | | | yes | no |
| `rational` | | | | | | | yes |

## Use case 7. Interpreting a term in a structure: the bridge

Because `Symbolic(R, A)` is the free algebra for $`A`$, a term can be interpreted in *any* ring that satisfies the axioms, once you say what each symbol stands for. This is the point of keeping `x+y` and `y+x` apart when commutativity is not assumed: matrices.

```text
TN ==> Symbolic(Integer, [identities, associativity])
M2 ==> SquareMatrix(2, Fraction Integer)
p : TN := 'p
q : TN := 'q
mp : M2 := matrix [[1, 2], [3, 4]]
mq : M2 := matrix [[0, 1], [1, 0]]
ev(t : TN) : M2 == eval(t, (s : Symbol) : M2 +-> (s = 'p => mp; mq))$SymbolicEvaluation(Integer, [identities, associativity], M2)
(p*q = q*p)@Boolean
   false
ev(p*q)
   [[2, 1], [4, 3]]
   Type: SquareMatrix(2,Fraction(Integer))
ev(q*p)
   [[3, 4], [1, 2]]
   Type: SquareMatrix(2,Fraction(Integer))
ev((p+q)^2)
   [[13, 15], [20, 28]]
   Type: SquareMatrix(2,Fraction(Integer))
(mp+mq)^2
   [[13, 15], [20, 28]]
   Type: SquareMatrix(2,Fraction(Integer))
```

`p*q` and `q*p` are different terms, and they evaluate to different matrices; `(p+q)^2` evaluates to the matrix square of the sum. The function `ev` is `SymbolicEvaluation(Integer, [identities, associativity], M2)` applied with a map of symbols to matrices.

Fractions and floats as targets (here for `rational`):

```text
TF ==> Symbolic(Integer, [rational])
FP ==> Fraction Polynomial Integer
x : TF := 'x
y : TF := 'y
t := (x^2-1)/(x-1) + y/2
   x+1/2*y+1
toFP(t : TF) : FP == eval(t, (s : Symbol) : FP +-> s::FP)$SymbolicEvaluation(Integer, [rational], FP)
toFP t
   (y+2*x+2)/2
   Type: Fraction(Polynomial(Integer))
eval(t, (s : Symbol) : Float +-> (s = 'x => 2.0; 0.5))$SymbolicEvaluation(Integer, [rational], Float)
   3.25
   Type: Float
```

The same term goes to `Fraction Polynomial Integer` (exactly) and to `Float` (numerically).

The bridge refuses targets that do not satisfy the axioms:

```text
AC ==> [identities, numerals, associativity, commutativity]
M2 ==> SquareMatrix(2, Fraction Integer)
q : Symbolic(Integer, AC) := 'q
eval(q, (s : Symbol) : M2 +-> 1)$SymbolicEvaluation(Integer, AC, M2)
   >> Error detected within library code:
   SymbolicEvaluation: axiom group commutativity needs a commutative ring D
TS ==> Symbolic(Integer, [identities, numerals, associativity, commutativity, linear])
r : TS := 'r
eval(sin(r), (s : Symbol) : Polynomial Fraction Integer +-> 1)$SymbolicEvaluation(Integer, [identities, numerals, associativity, commutativity, linear], Polynomial Fraction Integer)
   >> Error detected within library code:
   InputFormEvaluation: no interpretation in D of the operator sin
```

A commutative list cannot be evaluated in a noncommutative ring, and `sin` has no interpretation in `Polynomial`. Both errors are intended.

Terms also move between axiom lists by *reading back*: take the form of a term and `convert` it into another `Symbolic` domain.

```text
T0 ==> Symbolic(Integer, [])
TL ==> Symbolic(Integer, [identities, numerals, associativity, commutativity, linear])
a : T0 := 'x
b : T0 := 'y
w := (a + a) + 0*b
   x+x+0*y
form w
   (+ (+ x x) (* 0 y))
nf := convert(form w)@TL
   2*x
form nf
   (* 2 x)
convert(form nf)@T0
   2*x
(convert(form w)@T0 = w)@Boolean
   true
```

Adding axioms normalises `x+x+0*y` to `2*x`; dropping them again keeps the normal form as written, and the original term is recovered exactly from its own form.

## Use case 8. Moving in and out

`Expression` to `SymbolicExpression` and back, and what the conversion does *not* do: it does not read interpreter variables.

```text
SE ==> SymbolicExpression(Integer, [basic])
z := 5
   5
   Type: PositiveInteger
ez := ('z)::Expression Integer + 1
   z+1
   Type: Expression(Integer)
sz := ez :: SE
   z+1
form sz
   (+ z 1)
value sz
   z+1
   Type: Expression(Integer)
check sz
   true
ex : Expression Integer := (sin('x)+1)^2
sx := ex :: SE
   sin(x)^2+2*sin(x)+1
form sx
   (+ (+ (^ (sin x) 2) (* 2 (sin x))) 1)
value sx
   sin(x)^2+2*sin(x)+1
   Type: Expression(Integer)
```

`z` was assigned `5` in the interpreter, but the symbol `'z` in the converted expression stays a symbol: `z+1`. Floats are *decimal numerals* in the written form (decision 0010):

```text
GF ==> SymbolicExpression(Float, [basic])
x : GF := 'x
form(x + 1.5)
   (+ x (($elt (Float) float) 15 -1 10))
form((1.5 :: GF) + 2.25)
   (($elt (Float) float) 375 -2 10)
value((1.5 :: GF) + 2.25)
   3.75
   Type: Expression(Float)
form(0.0*x)
   (($elt (Float) float) 0 0 10)
form(-(-x))
   x
```

The form `($elt (Float) float) 15 -1 10` is mantissa 15, exponent $`-1`$, base 10, i.e. $`1.5`$. `1.5 + 2.25` is folded to the numeral $`3.75`$; `0.0*x` is annihilated.

## Use case 9. Choosing and checking an axiom list

The presets expand to their groups, and each set of groups has one spelling (decision 0016). `SymbolicAxiomGroups` shows both:

```text
expand([basic])$SymbolicAxiomGroups
   [identities, annihilation, involutions, numerals]
   Type: List(Symbol)
expand([polynomial])$SymbolicAxiomGroups
   [identities, numerals, associativity, commutativity, linear, powers, ring]
   Type: List(Symbol)
expand([rational])$SymbolicAxiomGroups
   [identities, numerals, associativity, commutativity, linear, powers, quotients, ring, field]
   Type: List(Symbol)
canonical([commutativity, associativity, identities, numerals, linear, powers, ring])$SymbolicAxiomGroups
   [polynomial]
   Type: List(Symbol)
canonical([numerals, identities, involutions])$SymbolicAxiomGroups
   [identities, involutions, numerals]
   Type: List(Symbol)
0 :: Symbolic(Integer, [numerals, identities])
   >> Error detected within library code:
   Symbolic: write the axiom groups as [identities,numerals]
0 :: SymbolicExpression(Integer, [identities, annihilation, involutions, numerals])
   >> Error detected within library code:
   SymbolicExpression: write the axiom groups as [basic]
redundant([basic, polynomial])$SymbolicAxiomGroups
   [annihilation]
   Type: List(Symbol)
u : Symbolic(Integer, [basic, polynomial]) := 'u
   Warning: in the axiom groups [basic,polynomial], annihilation is redundant: linear implies it.
v : Symbolic(Integer, [polynomial]) := 'v
```

The two errors are intended: `[numerals, identities]` must be written `[identities, numerals]`, and the four groups of `basic` written out must be written `[basic]`. Without this rule they would be different domains with the same terms, which do not mix. `[basic, polynomial]` is accepted, but `annihilation` adds nothing once `linear` is there, so the domain is built with a warning, printed once.

An axiom list is also checked for admissibility when the type is built, so a mistake is an error at once, with a message that says what is missing:

```text
0 :: SymbolicExpression(Integer, [linear])
   >> Error detected within library code:
   SymbolicExpression: axiom group linear requires commutativity
0 :: SymbolicExpression(Integer, [foo])
   >> Error detected within library code:
   SymbolicExpression: unknown axiom group foo
0 :: Symbolic(Integer, [polynomial, quotients])
   >> Error detected within library code:
   Symbolic: axiom groups ring and quotients together require field
0 :: Symbolic(Integer, [rational])
   0
```

The first three lines are errors (`linear` needs `commutativity`; `foo` is not a group; `ring` and `quotients` together need `field`); the fourth, `rational`, is accepted.

---

# Part III. Where this stands

## 7. Known issues

None are known at this revision. Two problems found while this document was written have been fixed: wrong integrals and sums of the alias `SymbolicExpression(Integer)`, gone with the alias (decision 0016), and definite sums from $`1`$ such as `sum(x^2, 'x=1..3)` that stopped with "division by zero" (decision 0017, [use case 2](#use-case-2-calculus-on-expressions-that-remember-their-form)).

One behaviour may surprise, but it is by design: results of rewrite rules print in the structural order (`cos(y+x)`, `sin(y+(-1)*x)`), while the values are what you wrote (property (Disp), [use case 3](#use-case-3-rewrite-rules-that-act-on-what-was-written)).

## 8. How this document was checked

All runs: FriCAS 1.4.0 (release), SBCL 2.6.10, 2026-12-12. The libraries are those compiled from `src/algebra/symexpr.spad` and `symbolic.spad` at commit `a5ae864` (compile run `ASUS-20261212-103436-tut-0017-compile`); `src/` is the same at `280c5b4`. The scripts are fetched from GitHub at a commit hash, so the record is exact.

| What | Run | Result |
|---|---|---|
| `src/input/symexpr.input` at `280c5b4` | `d0017-make-check` | 236 tests, unexpected failures 0, expected failures 23, unexpected passes 0 |
| `src/input/symbolic.input` at `280c5b4` | `d0017-make-check` | 407 tests, unexpected failures 0, expected failures 33, unexpected passes 0 |
| `docs/tutorial/tutorial.input` at `a5ae864` | `tut-0017-walkthrough` | every transcript above; 7 intended library errors (use cases 7 and 9) |

The transcript is kept in [`transcripts/`](transcripts/), and this document is generated from them by [`tools/tutorial/build_tutorial.py`](../../tools/tutorial/build_tutorial.py) (see [`tools/tutorial/README.md`](../../tools/tutorial/README.md)): edit `tutorial.src.md`, not `tutorial.md`. `make tutorial` runs the walk-through in a fresh session that compiles the source itself (the 7 intended library errors appear), but its log is in FriCAS's two-dimensional form with equation numbers and is not what the generator reads.

A CI job would need FriCAS installed; this repository's CI is not set up for that, so these runs are the record. The generator itself needs no FriCAS: `make tutorial-md-check` fails if `tutorial.md` no longer matches its template and transcripts.

## 9. Where this can go

What follows is for discussion, not a plan.

1. **Questions the 2017 thread left open.** Does it work for matrices (determinant, nullspace)? Do built-in functions work over it? Should any of it go into FriCAS proper? A design change to core algebra goes to fricas-devel for discussion before any code; this document is a step towards that discussion.
2. **More rungs and axiom groups.** The ladder stops at `field`. Whether trigonometric identities such as $`\sin^2 + \cos^2 = 1`$ should be an axiom group is an open design question.
3. **Verification.** `lean/` holds a Lean 4 / Mathlib development of the design; `lean/README.md` lists what is proved. No CI job builds it yet.
4. **The `Symbolic` side of rewrite rules** (G4 in the specification) is open: rules act on the written form in `SymbolicExpression`, but not yet on `Symbolic`.

## References

The full list is in [`references/bibliography.md`](../../references/bibliography.md). Those cited here:

- Garrett Birkhoff, "On the structure of abstract algebras", *Proc. Cambridge Philos. Soc.* 31 (1935): the variety defined by a set of equations has free algebras.
- D. E. Knuth and P. B. Bendix, "Simple word problems in universal algebras" (1970): completion.
- M. H. A. Newman, "On theories with a combinatorial definition of equivalence", *Ann. Math.* 43 (1942): confluence from local confluence and termination.
- G. Huet, "Confluent reductions: abstract properties and applications to term rewriting systems", *J. ACM* 27 (1980).
- G. Peterson and M. Stickel, "Complete sets of reductions for some equational theories", *J. ACM* 28 (1981): rewriting modulo associativity and commutativity.
- J.-P. Jouannaud and H. Kirchner, "Completion of a set of rules modulo a set of equations", *SIAM J. Comput.* 15 (1986).
- N. Dershowitz and J.-P. Jouannaud, "Rewrite systems", in *Handbook of Theoretical Computer Science* B (1990).
- J.-P. Jouannaud and C. Marché, "Termination and completion modulo associativity, commutativity and identity", *Theor. Comput. Sci.* 104 (1992).
- F. Baader and T. Nipkow, *Term Rewriting and All That* (Cambridge University Press, 1998).
- R. W. Gosper, "Decision procedure for indefinite hypergeometric summation", *Proc. Natl. Acad. Sci. USA* 75 (1978): the summation algorithm behind `sum`.
- fricas-devel: "Symbolic (unevaluated) Expressions", 2016-11-14 to 2017-02-25; "fricas: trigonometric simplification.", 2017-01-25 to 2017-02-21.
- In this repository: `docs/spec/sexpr-spec.md` (specification), `docs/decisions/` (decisions 0001–0017), `ORIENTATION.md`, `GLOSSARY.md`, `docs/notes/2026-11-24-design-review.md`.

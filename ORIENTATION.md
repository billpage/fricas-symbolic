# Orientation

**The idea of the package in a few pages, with examples. Start here.** Current to release v0.1.0 (December 2026). When this page and the [specification](docs/spec/sexpr-spec.md) disagree, the specification is right.

## 1. The problem

FriCAS's `Expression R` evaluates as it builds:

```text
x : Expression Integer := 'x
(x+1)^2 - (x^2+2*x+1)
   0
```

That makes `Expression` a reliable field to compute in. It also makes it a poor place to keep what someone wrote, or to apply a rewrite rule to the written shape of a formula, because that shape is gone as soon as the expression is built.

The fricas-devel thread "Symbolic (unevaluated) Expressions" (2016–17) asked for expressions that **stay as written**, yet can still be simplified, compared and converted to `Expression`, and that work with the library: integration, summation, limits and rewrite rules.

## 2. The idea: two domains, one equality each

Those two wishes need two different meanings of `=`:

- To keep what was written, and to do purely syntactic work such as unification, `1+2` must differ from `3`. Equality has to be equality of **terms**.
- For `integrate` and `sum` to be correct, `(x+1)^2 - (x^2+2*x+1)` must be zero. Equality has to be equality of **values**.

No single `=` can do both. The 2017 prototype tried: its `=` compared values while `zero?` compared terms. The library then gave wrong answers, such as `sum(x, 'x=1..10) = 100`. So the package has two constructors, each with one equality:

- **`SymbolicExpression(R, A)`** stores each element as a pair: the **written form**, and its **value** in `Expression R`. The display shows the form. Every question about meaning (`=`, `zero?`, `numer`, `kernels`, `integrate`, …) is answered from the value. It is like writing $`\tfrac68`$ on paper while knowing it is $`\tfrac34`$: the page keeps what you wrote, and every decision is made with the value.
- **`Symbolic(R, A)`** stores a term and nothing else. Two terms are equal exactly when the axioms in $`A`$ prove them equal. It is like a word in a language whose only laws are the ones you chose.

In both, $`A`$ is a list of **axiom groups**: rules such as "drop $`+0`$" or "sort the operands of $`+`$". Both constructors bring every term to a normal form with the same rules. What differs is what is compared:

```mermaid
flowchart LR
  W["what you write:<br/>a term t"]
  N["the normal form of t<br/>under the groups in A"]
  V["the value of t<br/>in Expression R"]
  P["SymbolicExpression(R, A)<br/>element: (normal form, value)<br/>equal: same value"]
  S["Symbolic(R, A)<br/>element: the normal form<br/>equal: same normal form"]
  D["any algebra D whose<br/>laws include A"]
  W -- "normalise by A" --> N
  W -- "evaluate" --> V
  N --> P
  V --> P
  N --> S
  S -. "eval (the bridge)" .-> D
```

So $`A`$ decides how much `SymbolicExpression` tidies the **display**, but never changes its equality. For `Symbolic`, $`A`$ decides the **equality** itself.

The dotted arrow is the bridge. `Symbolic(R, A)` is the free algebra of the laws in $`A`$, so any assignment of its symbols to elements of a structure obeying those laws extends to exactly one evaluation of every term. The structure can hold matrices, polynomials or floats ([tutorial, use case 7](docs/tutorial/tutorial.md#use-case-7-interpreting-a-term-in-a-structure-the-bridge)).

## 3. The same input in seven domains

Each row builds `1+2`, `(x+1)^2 - (x^2+2*x+1)` and `y+x` in one domain, shows how each is displayed, and asks whether it equals `3`, `0` and `x+y` respectively:

| Domain | `1+2` shown as | `= 3`? | `(x+1)^2-(x^2+2*x+1)` shown as | `= 0`? | `y+x` shown as | `= x+y`? |
|---|---|---|---|---|---|---|
| `Expression Integer` | `3` | true | `0` | true | `y+x` | true |
| `SymbolicExpression(Integer, [])` | `1+2` | true | `(x+1)^2-(x^2+2*x+1)` | true | `y+x` | true |
| `SymbolicExpression(Integer, [basic])` | `3` | true | `(x+1)^2-(x^2+2*x+1)` | true | `y+x` | true |
| `Symbolic(Integer, [])` | `1+2` | false | `(x+1)^2-(x^2+2*x+1)` | false | `y+x` | false |
| `Symbolic(Integer, [basic])` | `3` | true | `(x+1)^2-(x^2+2*x+1)` | false | `y+x` | false |
| `Symbolic(Integer, [commutativity])` | `1+2` | false | `(1+x)^2-(1+(2*x+x^2))` | false | `x+y` | true |
| `Symbolic(Integer, [polynomial])` | `3` | true | `0` | true | `x+y` | true |

Read down the "`= ?`" columns. For `SymbolicExpression` they always agree with `Expression`, whatever $`A`$ is. For `Symbolic` they grow as $`A`$ grows, from identity of trees (`[]`) to identity of polynomials (`[polynomial]`). The display columns show the price of each group. `[basic]` changes only `1+2`. `[commutativity]` already reorders what was written, and `[polynomial]` expands it.

Because `SymbolicExpression` answers questions about meaning from the value, the library works on it:

```text
SE ==> SymbolicExpression(Integer, [basic])
x : SE := 'x
e := (x+1)^2 - (x^2+2*x+1)
   (x+1)^2-(x^2+2*x+1)
zero? e
   true
value e
   0
integrate((x+1)^2, 'x)
   (x^3+3*x^2+3*x)/3
sum(x, 'x=1..10)
   55
```

`Symbolic` makes no such claim. It has no `zero?`: whether it is a ring depends on $`A`$, so it claims no algebraic categories, and `=` is its test of equality.

## 4. The axiom groups

A list $`A`$ names groups from one vocabulary:

- `identities`, `annihilation`, `involutions`, `numerals`: drop $`0`$ and $`1`$ where they do nothing, collapse $`0\cdot x`$, $`-(-x)`$ and $`1/(1/x)`$, and fold arithmetic on numbers.
- `associativity`, `commutativity`: flatten, and sort.
- `linear`, `powers`, `quotients`: collect like terms, collect powers, and allow negative exponents.
- `ring`, `field`: polynomials and reduced fractions in the atoms.

Three **presets** name common sets. `basic` is the first group of four and is the usual choice for `SymbolicExpression`. `polynomial` gives the laws of a commutative ring, and `rational` gives reduced fractions. Some groups require others, and each set of groups has one spelling: presets first, then the remaining groups in the order above. A list that breaks either rule is rejected when the domain is built, with a message naming the missing group or the correct spelling ([tutorial, use case 9](docs/tutorial/tutorial.md#use-case-9-choosing-and-checking-an-axiom-list)).

Every group is **sound**: each of its rules holds in `Expression` wherever its left side is defined. This is what lets `SymbolicExpression` tidy the form without the form and the value drifting apart.

## 5. Which one to use

| You want to … | Use |
|---|---|
| compute (integrate, sum, take limits) and keep what was written on screen | `SymbolicExpression(R, [basic])` |
| keep even `1+2` and `0*x` exactly as typed | `SymbolicExpression(R, [])` |
| apply rewrite rules to the written shape of a formula | `SymbolicExpression(R, A)`, with the smallest $`A`$ that gives the shape you want |
| unify or match terms syntactically, where `1+2` is not `3` | `Symbolic(R, [])` |
| decide equality in a chosen theory, such as commutative rings | `Symbolic(R, A)` with that theory's groups, e.g. `[polynomial]` |
| interpret one term in many structures (matrices, polynomials, floats) | `Symbolic(R, A)` and `eval` |

## 6. What is open

- **The display order of `Symbolic`.** Terms are sorted by a structural order that is proved total, but it is not a degree order: `(x+1)^2` shows as `2*x+x^2+1` under `[polynomial]`.
- **Rewrite rules of your own on `Symbolic`.** `Symbolic` rewrites automatically only by the axiom groups in $`A`$. A rule made with `rule` or `_rule` needs a domain with pattern matching (a `FunctionSpace`), which `Symbolic` is not; on `SymbolicExpression` such rules work today. For a `Symbolic` term, carry it to `SymbolicExpression` with `eval`, apply the rule there, and read the result back. A matcher for `Symbolic` itself would have to match modulo $`A`$: with `commutativity`, for example, a pattern must match a sum whatever the order of its operands.
- **Groups beyond `field`,** such as trigonometric identities.

Further directions (noncommutative and graded rungs, Cartan's calculus, something like REDUCE's EXCALC) are collected in [`docs/future-work.md`](docs/future-work.md). Comments on any of these are welcome in Issues or Discussions ([tutorial §9](docs/tutorial/tutorial.md#9-where-this-can-go)).

## 7. Where to read next

1. The [tutorial](docs/tutorial/tutorial.md): nine use cases with code you can run.
2. The [specification](docs/spec/sexpr-spec.md): what each constructor promises. It starts with a one-page summary; the realisation in FriCAS and the proofs are separate documents.
3. The [design rationale](docs/rationale.md): why the specification is as it is, and what was considered instead.
4. The [glossary](GLOSSARY.md), for the words.
5. The [decision records](docs/decisions/README.md): what was decided, when and why, each in full.
6. The tests in `src/input/`, which read as worked examples. [`docs/INDEX.md`](docs/INDEX.md) says which test checks which part of the specification.

---

*Every result on this page was copied from a FriCAS 1.4.0 run of [`docs/runs/orientation.input`](docs/runs/orientation.input), not typed by hand; §6's remark on rewrite rules is from [`docs/runs/symbolic-rewrite-rules.input`](docs/runs/symbolic-rewrite-rules.input). The transcripts are in [`docs/runs/`](docs/runs/README.md).*

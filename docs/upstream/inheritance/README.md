# Domain inheritance and the two meanings of `%`

A supplement to problem 3 of the [list of FriCAS problems](../README.md) and to its report, [Kernels from two caches compare equal](../alias-kernel-cache/README.md). That report shows *where* kernels of two domains meet. This document asks why the language lets them meet, when inheriting from a domain is right, and how such code should be written.

Written 2026-12-21. FriCAS source references are to upstream `master` at [`50fcb9c9`](https://github.com/fricas/fricas/tree/50fcb9c9b8f54e25e7da96bcaa9be09981016541), Aldor references to [`7814859a`](https://github.com/aldorlang/aldor/tree/7814859a96e86f32d21a8e6e9a17b3ab5b5307ab). Statements about behaviour come from the runs in [§11](#11-runs); statements that are not checked are marked as such.

## Summary

1. `D() : C == E` and `D() : C == E add …` define a **new domain** `D` that runs functions of `E`. Neither is a synonym for `E`.
2. Inside `E`'s functions `%` means `E`. In `D`'s exports `%` means `D`. The compiler has a name for each: `%` for the domain that was asked, and an internal `$$` for the domain whose code is running (§3).
3. For an export such as `toBox : List % -> SortedBox %`, inheritance therefore turns a value of type `SortedBox(E)` into one of type `SortedBox(D)`. Written out as a function, the same conversion is a type error. Inherited, it is not checked, neither by the compiler nor at run time (§4).
4. It is harmless under two conditions (§5): the constructor `T` in `T(%)` must depend only on the operations of its argument, and `D` must not change an operation that `T` uses. The documentation of Scratchpad II and Aldor states a condition for the representation of `D` and `E`; we found none for types built from `%`.
5. The failure needs no kernels and no cache. A sorted list is enough, in Spad and in Aldor (§6).
6. `Kernel` breaks the first condition, because its `=` reads a cache that belongs to the instance. The prototype change to `Kernel` restores the condition for `=` and `<`; Waldek Hebisch's patch removes the need for it in `AlgebraicNumber`. The two are independent (§7).
7. Aldor has what Spad lacks, a synonym that a library can export: `A == Base`, without a declared type (§8).

## 1. The question

`AlgebraicNumber` is defined as `Expression Integer add …`. On `master`, with `w` the number `sqrt(2)` and `v` a kernel for `sqrt(5)` made by `kernel`, `v = w` is `true`. The two kernels have the same position in two different caches, that of `Kernel(Expression Integer)` and that of `Kernel(AlgebraicNumber)`.

`Kernel(Expression Integer)` and `Kernel(AlgebraicNumber)` are different types, and Spad is strongly typed. So how can a value of one be compared with a value of the other, without a `pretend` anywhere in the program?

## 2. What the definitions mean

Three definitions look alike:

| Definition | What it makes |
|---|---|
| `EI ==> Expression Integer` | a macro: another spelling of the same domain, known in one file or session |
| `D() : C == E` | a new domain whose functions all come from `E` or from category defaults |
| `D() : C == E add …` | the same, with some functions defined in the capsule |

The second is the "short form" of the FriCAS book ([`ug13.htex`](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/doc/htex/ug13.htex), section *Short Forms*). Its example is `RationalNumber() == Fraction(Integer)`, described as a little stub that passes each request on to `Fraction(Integer)`, and the reader is told that this gives "precisely what you want". The library uses the form freely. In a build of `master`, 172 of 1012 constructors (default packages not counted) have a domain to inherit from, and 51 of these define no function of their own, among them `MultivariatePolynomial`, `PrimeField`, `Quaternion`, `Table` and `PAdicInteger` ([`survey_add_forms.py`](survey_add_forms.py)).

An operation of `D` comes from the first of these places that has it (same chapter, section *Defaults*):

1. the capsule of `D`;
2. the domain `E`, then the domain that `E` inherits from, and so on;
3. the default packages of `D`'s categories;
4. the default packages of `E`'s categories.

What `%` means in the code that is found depends on the place:

| Found in | `%` in that code |
|---|---|
| capsule of `D` | `D` |
| capsule of `E` | `E` |
| default package of a category of `D` | `D`: the package takes the domain as an argument |

So an operation taken from `E` is bound early. It keeps calling `E`'s own functions, even those that `D` defines anew. A default is bound late, and calls `D`'s. One domain `D` thus mixes code for which `%` is `E` with code for which `%` is `D`. In `AlgebraicNumber`, `=` and `kernels` are of the first kind, `kernel` is of the second ([kernel report](../alias-kernel-cache/README.md), *Cause*).

## 3. Two names for "this domain"

The compiler needs both meanings, and has a name for each.

| Name | Code in signatures | Meaning |
|---|---|---|
| `%`, formerly `$` | 0 | the domain that was asked for the operation (`dollar` in the Boot code) |
| `$$` | 2 | the domain in whose code the type is written (`domain` in the Boot code) |

`$$` is internal. We found no sign that it was ever part of Spad. Where it can be seen:

- [`nrunfast.boot`](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/nrunfast.boot#L360): `domainVal(dollar, domain, index)` returns `dollar` for index 0 and `domain` for index 2; `newExpandLocalTypeArgs` (line 345) replaces `$$` by the name of `domain`.
- [`interop.boot`](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/interop.boot#L441): `lazyMatchArg2` compares `%` with `dollar` and `$$` with `domain`.
- [`nruncomp.boot`](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/nruncomp.boot#L246) and [`nrunopt.boot`](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/nrunopt.boot#L117): `NRTgetLocalIndex` and `makeCompactSigCode` encode `$$` as 2 and `%` as 0.

### An example

[`sortedbox.spad`](sortedbox.spad) defines a sorted list `SortedBox(S)`, whose `member?` relies on the order of `S`, and a domain with an export that mentions it:

```spad
HasBox() : Category == Join(Comparable, CoercibleTo OutputForm) with
    num : Integer -> %
    toBox : List % -> SortedBox %

EBase() : HasBox == Integer add
    Rep := Integer
    num n == n pretend %
    toBox l == box(l)$SortedBox(%)
```

The source says `SortedBox(%)` twice, once in the category and once in the body. The compiled `EBASE.lsp` keeps them apart: its template holds both `(|SortedBox| $$)`, from which the body takes `box`, and `(|SortedBox| %)`, for the signature of `toBox`.

Now let `DRev() : HasBox == EBase add …` inherit `toBox`. Asked for `toBox`, `DRev` answers with the function of `EBase`, in whose domain vector the slot for `SortedBox $$` holds `SortedBox(EBase)`. The signature, read by the asker, says `SortedBox(DRev)`.

## 4. What is checked

**The conversion itself is a type error.** [`convert.spad`](convert.spad) contains the identity as a function from `TaggedBox(DTag)` to `TaggedBox(ETag)`, where `DTag` is a short form of `ETag`. The compiler refuses it: "Cannot coerce x of mode (TaggedBox (DTag)) to mode (TaggedBox (ETag))". Inheriting a function makes the same conversion silently.

**At run time the lookup accepts both readings.** `lazyMatchArgDollarCheck` compares the type arguments of a requested signature with those of a stored one, to any depth. One of its tests ([`nrunfast.boot`, line 287](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/nrunfast.boot#L287)) is

```boot
x = dollarName and arg = domainName => true
```

which accepts `T(E)` where `T(D)` is requested, for every constructor `T`. Without some such rule no operation on `List %` could be inherited, so the rule is needed. What is missing is the question whether it is right for the `T` at hand.

**The compiler does not check the parent's category.** [`notafield.spad`](notafield.spad) declares `NotAField() : Field == Integer`. It compiles without an error, and `NotAField has Field` is then `true`; `inv(2::NotAField)` stops with "not invertible". The same definition with a capsule is accepted too, and so is a short form with an export `foo` that nobody defines (problem 6 of the list). The reason is in [`define.boot`](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/define.boot#L99):

- `addEmptyCapsuleIfNecessary` turns the short form `E` into `E add` with an empty capsule, so both forms take the same path;
- `compAdd` (line 834) compiles `E` with `$EmptyMode`, which accepts any type, checks only that the result is a domain, and goes on to the capsule. The category of `E` is not compared with the declared one.

A prototype that does compare them is described in [checks.md](checks.md).

The compiler does print "non extending category" for `NotAField`, but that is another matter. The message comes from `NRTgetLookupFunction` (`nrunopt.boot`, line 655), which asks the converse, whether `D` exports everything that `E` does, to choose between two ways of lookup. It appears for sound definitions too, such as `ETag`, and is not an error.

**The representation is not checked either.** [`repcheck.spad`](repcheck.spad) defines `Integer add` with `Rep := String`. It compiles and can be used; the inherited `=` then stops with a Lisp error, because it is applied to strings.

In all, inheritance in Spad works as an unchecked `pretend` between $`T(E)`$ and $`T(D)`$ for every type $`T(\%)`$ in an inherited signature. That may be the right choice, but then the conditions belong in the documentation.

## 5. When inheriting is right

Let `D` inherit from `E`, with the same representation. For a constructor $`T`$ say that

> **(1)** $`T`$ is *extensional* if what $`T(S)`$ does depends only on what the operations of $`S`$ do. Two domains with the same representation, whose operations used by $`T`$ agree, give instances of $`T`$ with the same representation, whose operations agree on all values, whichever instance made them.

> **(2)** `D` *respects* $`T`$ if every operation that $`T`$ uses of its argument does the same in `D` as in `E`.

**Claim.** Let `f` be an operation of `E` in whose signature `%` occurs only by itself or inside types $`T_1(\%), \dots, T_n(\%)`$. If each $`T_i`$ satisfies (1) and (2), then values can pass between the inherited `f` and any code for `D` as the signature of `f` in `D` says.

*Argument.* An argument of type `%` has the same representation in both domains. An argument of type $`T_i(D)`$ is a value of the representation that $`T_i(D)`$ and $`T_i(E)`$ share, by (1), which applies because of (2). Again by (1) and (2), the operations of $`T_i(E)`$ do with it what those of $`T_i(D)`$ would. The same holds for the result. For nested types such as $`T_1(T_2(\%))`$, apply the argument from the inside out: by (1), $`T_2(D)`$ and $`T_2(E)`$ have the same operations, so $`T_1`$ is given two arguments that agree. ∎

This is an argument about the language as described above, not a theorem about its implementation.

Remarks.

- The claim is about types. It does not say that `f` calls the operations that `D` defines anew; by early binding it does not. That is a separate matter, and the ordinary reason to define `f` again.
- The same conditions are needed for defaults, which run with `%` = `D` on values made by `E`'s code.
- Condition (1) concerns the author of $`T`$, condition (2) the author of `D`. Neither can be seen from the signature of `f`.
- (1) holds for constructors whose functions compute from their arguments and the operations of `S` alone, such as `List`. It fails for a constructor that keeps a state for each instance and lets the result of an exported operation depend on it.
- For a short form, where `D` defines nothing, (2) concerns only the defaults that `D` takes with `%` = `D`; if these too meet the conditions, only (1) remains.

## 6. Examples without kernels

The files are in this directory. The Spad examples are tested by [`examples.input`](examples.input): 19 tests, of which 5 are marked as failing (`xftestEquals`) and do fail. The Aldor ones are [`aldor-inherit.as`](aldor-inherit.as), run without FriCAS.

| Domain | Inherits | Condition | FriCAS | Aldor |
|---|---|---|---|---|
| `EAlias == EBase` | `toBox` | both hold | right | right |
| `DRev == EBase add`, order reversed | `toBox` | (2) fails | `member?` finds 1 of the 5 elements | the same |
| `DRev2`, as `DRev`, `toBox` defined again | — | — | right | right |
| `DTag == ETag`, `T` numbers its elements | `tag` | (1) fails | the boxes of 1 and 2 are equal | see §8 |

In the second row two values of the same type, `SortedBox(DRev)`, hold the same elements in opposite orders. One was made by the inherited `toBox`, the other by `box$SortedBox(DRev)`. No function of `SortedBox` is wrong.

`TaggedBox` ([`taggedbox.spad`](taggedbox.spad)) is the kernel cache reduced to its essentials. Each instance numbers the elements it meets, and `=` compares the numbers.

## 7. What this says about `Kernel`

**`Kernel` is not extensional.** `k1 = k2` and `k1 < k2` compare positions, and a position is a number given by the cache of one instance. A domain that exports `ExpressionSpace` promises operations on `Kernel(%)`. If it inherits some of them from another function space and takes others from defaults, condition (1) is what it relies on, and (1) fails.

There are two ways out, one at each end.

**Make `Kernel` extensional.** In the prototype (fricas-dev branch [`claude/kernel-cache-tag`](https://github.com/billpage/fricas-dev/compare/master...claude/kernel-cache-tag)) each kernel records the instance that numbered it. `=` and `<` use positions only for kernels of their own instance, and replace any other kernel by an equal one of their own. The result of `=` is then that of `triage`, which compares height, operator and arguments, whatever instance the kernels come from. The argument is by induction on the height, since the arguments of a kernel contain only kernels of smaller height. It rests on two assumptions that we have not examined: that `=` and `smaller?` of the argument domain do not themselves depend on the instance, and that operators with an equality of their own (`%specialEqual`), which the cache treats separately, cause no exception.

**Keep `Kernel(%)` out of the inherited exports.** This is Waldek Hebisch's advice on fricas-devel (2026-12-21): delegate with `Rep := Expression(Integer)`, and preferably do not export `ExpressionSpace`. His patch does it for `AlgebraicNumber`. The kernels of `AlgebraicNumber` become a type of their own, `AlgebraicNumberKernel`, defined by `Kernel(Expression Integer) add …`, so there is only one cache. The `pretend`s in the patch are justified by that definition.

| | `AlgebraicNumber` | alias of `Expression Integer` | old code after `)killcaches` (#243) |
|---|---|---|---|
| `master` | wrong | wrong | wrong |
| patch for `AlgebraicNumber`¹ | right | wrong | wrong |
| change to `Kernel` | right | right | right |
| both | right | right | right |

¹ With two definitions added, for `eval` with lists of kernels and `minPoly`, which the patch as sent leaves without an implementation.

The change to `Kernel` restores condition (1) for its comparisons. It does nothing about condition (2): a domain that inherits from a function space and changes its order can still go wrong, as `DRev` does. It also does not make an alias the same domain. `AliasA` keeps a cache of its own, and a comparison with a kernel of the other cache costs a lookup.

## 8. Aldor

Aldor was developed at IBM Research under the working name A♯, at first to replace the compiler of Axiom. Its User Guide is in the source repository (`aldor/aldorug`; quoted here by file and section). It settles some of the questions above, and leaves the main one open.

**`%` is tied to one `add` expression.** In `D : C == A add B`, `%` and `D` are equivalent inside `B`, and only there: "The equivalence is a property of the definition." (`langtype.tex`, section *Domains*, under *Abstract datatypes*). Outside, `D` is a type of its own.

**The condition for inheriting names the representation only.** A domain may inherit from another only if their representation types are compatible (same section, under *Domain inheritance*). Packages may be inherited from freely, since they have no representation. Types built from `%` are not mentioned.

**`%%` is a second name for the domain, with another purpose than `$$`.** A `with` expression defines a constant `%%` for each category it inherits from, whose value is the domain seen as a member of that category (`langenvs.tex`, line 562). A footnote in the section *Subtypes* explains the use: a domain belongs to a named category if it exports `%%` with that category as type. The compiler calls the symbol `ssymSelfSelf` (`spesym.c`). It also appears as `%%` in the `.asy` files that FriCAS reads. Bill Page asked about these bindings on axiom-developer in March 2006; Ralf Hemmecke's answer relates them to `has`.

**The lookup is like that of FriCAS.** In `aldordomainrep.as`, `getExportInner!` searches the exports of the domain, then those of its parents, then the defaults. It passes the original domain along under the name `pcent`, and hands it to the defaults (line 291). An export found in a parent is returned as it is stored (line 271).

Test results, with Aldor's own library and without FriCAS:

| Question | Aldor | FriCAS |
|---|---|---|
| Is `A == Base`, no declared type, the same type as `Base`? | yes, also when imported from a compiled library | no, a new domain ([`convert-untyped.spad`](convert-untyped.spad)) |
| Is `A: C == Base` the same type as `Base`? | no, also not with `define` | no |
| Is a macro the same type? | yes | yes |
| Is a parent rejected that lacks a promised export? | yes, with and without `add` | no (§4) |
| Does `DRev` inherit a wrong `toBox`? | **yes** | yes |

The files are [`aldor-alias.as`](aldor-alias.as), [`aldor-lib.as`](aldor-lib.as), [`aldor-client.as`](aldor-client.as) and [`aldor-notafield.as`](aldor-notafield.as).

So Aldor closes the gaps around the problem: a proper synonym, and a check of the parent's exports. The gap itself is there too, for the same reason.

One result was unexpected. With `TaggedBox`, whose instances keep a state, the mixed comparison is wrong in Aldor even for `EBase` alone, where nothing is inherited: `TaggedBox(%)` inside `EBase` and `TaggedBox(EBase)` outside behave as two instances. Within either one, 1 and 2 are told apart. We have not traced the cause. In FriCAS there is one instance in this case (tested in `examples.input`). It suggests that condition (1) is sound advice in Aldor for any constructor, inherited or not.

**Poll and Thompson** (1999) describe Aldor's type system formally and criticise it. They find that a definition with a type is opaque and one without a type is transparent, that `define` has no visible effect on this, and that the compiler uses several notions of equality of types in different contexts (their §§7.1.4, 14 and 17). They recommend a single, transparent form of definition, with abstract data types for hiding (§18). Our tests agree on the first two points. They mention `d add {…}` as an abbreviation and leave it out (§7.1.1), so the present question does not arise in their account.

## 9. History

| Date | Source | What it shows |
|---|---|---|
| March 1983 | comment signed `RDJ 3/83`, presumably Richard D. Jenks, in `evalAndSub` ([`modemap.boot`, line 192](https://github.com/fricas/fricas/blob/50fcb9c9b8f54e25e7da96bcaa9be09981016541/src/interp/modemap.boot#L192)) | points to `MPOLY`, today a short form, for a case in which `$` is an actual argument; the next line handles `$$` |
| June 1984 | *Scratchpad II Abbreviated Primer and Examples*, pp. 13–16 | `$` stands for the domain being created. `QuotientField` is `Localization(D,D,D) add …`, and `RationalNumber` a short form. The two representations "must be isomorphic", and the system is said to check this on instantiation |
| 1994 on | Aldor User Guide | compatible representations are required; `%` is bound by the `add`; `%%` stands for category membership |
| July 1999 | Poll and Thompson | transparent and opaque definitions in Aldor |
| August 2007 | FriCAS at `71adcfee`, from the Axiom sources | `$` and `$$` as described in §3. A comment in `NRTmakeSlot1Info` (`nruncomp.boot`) lists the cases `a:T == b add c` and `a:T == b` |
| December 2008 | OpenAxiom `fb209a8`, `i-output.boot` | types are printed with `%` for `$` and `%%` for `$$` |
| April 2023 | FriCAS `456f8b40` | the Boot code uses `%` in types in place of `$`; `$$` keeps its name |

The check of 1984 is no longer there: `repcheck.spad` compiles and can be instantiated. When it was dropped we do not know. We also do not know when `$$` was introduced. The 1983 comment is about the code next to it, which may have changed since.

## 10. Conclusions

### For writing Spad

1. **To shorten a name, use a macro.** `EI ==> Expression Integer` is the same domain. Its limit is that a library cannot export it.
2. **To make a new domain by inheritance,** go through the exports whose types contain some `T(%)`. For each, ask whether `T` keeps a state (condition 1), and whether the new domain changes an operation that `T` uses (condition 2). If in doubt, define the export again, as `DRev2` does. This costs one line for each export.
3. **To make a new domain by delegation,** set `Rep := E` and define the exports through `Rep`. Do not export operations on a `T(%)` that is not extensional, or give `%` a type of its own in its place, as `AlgebraicNumberKernel` does.
4. **When writing a constructor `T`,** do not let the result of an exported operation depend on a state of the instance. Where a cache is needed for speed, its contents must not show, or each value must record which cache it belongs to.

### For FriCAS

These are questions for fricas-devel, not proposals with code.

1. State the two conditions in the book, in the sections *Add Domain* and *Short Forms*.
2. Should `compAdd` report exports of the declared category that neither the parent, nor the capsule, nor a default provides, as Aldor does (§4, §8)?
3. Could the compiler report inherited exports that mention `T(%)` when the capsule defines an operation from the category that `T` requires of its argument? That is condition (2), which can be tested roughly from signatures.
4. Is there a use for an exported synonym, like Aldor's `A == Base`? It would make `D` the same domain as `E`, with one cache and nothing to convert. The short form *with* a category could not be given this meaning, since that category can be smaller than the one of `E`. The form without one, `D() == E`, could, but that would change what existing code means.
5. `Kernel` can be made extensional in its comparisons at little cost (§7). `MakeCachableSet` uses the same `SortedCache` and compares positions too; whether it is ever reached by inheritance we have not examined.

### Limits of this analysis

- A search of the library for both conditions, and a compiler change that checks the parent, are in a follow-up, [Can the compiler check inheritance?](checks.md)
- The claim in §5 is argued, not proved, and rests on our reading of the lookup code.
- Why Aldor has two instances of `TaggedBox(EBase)` (§8) was not traced.
- The same difficulty is known from object-oriented languages. Cook, Hill and Canning (1990) show that a class which inherits a method with an argument of the type of `self`, such as `eq`, need not be a subtype of its parent. Their inherited code is typed with the type of `self` as a parameter, supplied by the inheritor. In Spad the default packages work that way, and inheritance from a domain does not. We have not worked out the comparison further.

## 11. Runs

All on 2026-12-21, with the `run_fricas` tool on the server; the example files were fetched at the commit named.

| Run | Content |
|---|---|
| `20261221-220502-inh-examples-final` | commit `b85d11e`. `examples.input` on FriCAS 1.4.0 and on the development build of fricas-dev `43d0d8e`: each 19 tests, 5 expected failures, 0 unexpected failures or passes. `convert.spad` refused. `notafield.spad` accepted. All Aldor files, Aldor 1.4.0 (`7814859a`) |
| `20261221-220307-inh-examples-dev` | commit `8d6049b`. The template of `EBase` with both forms of `SortedBox`; `toBox` asked of `DRev` comes from `EBase`, whose slot holds `SortedBox(EBase)` |
| `20261221-220333-inh-aldor-standalone2` | commit `247ed7d`. The synonym imported from a compiled library |
| `20261221-125330-skill-spad-uses-aldor-cat-dev`, `20261221-130201-aldor-cat-asy-look` | `%%` in a `.asy` file |

The table in §7 was made with local builds of `50fcb9c9` (SBCL 2.2.9) with and without the two changes, using the [tests of the kernel report](../alias-kernel-cache/test.input), five tests of `AlgebraicNumber`, and `killcaches.input` of the prototype. The numbers in §2 are from the unchanged build. The cause in §4 was read in the source and confirmed there by tracing the compiler on `NotAField`: the declared category reaches `compFunctorBody` with the body `Integer add` and an empty capsule, and no call of `coerceHard` or `extendsCategoryForm` compares the category of `Integer` with `Field`.

| `20261221-220928-inh-untyped-release`, `20261221-220929-inh-untyped-dev` | commit `17317f4`. `convert-untyped.spad` refused on both builds |

To repeat the examples: `fricas -nosman < examples.input`, and `aldor -grun -laldor aldor-inherit.as`; the other Aldor files say in their first lines how they are compiled. CI does not run them.

## 12. References

**FriCAS and Axiom**

- FriCAS sources, https://github.com/fricas/fricas: `src/interp/{nrunfast,interop,nruncomp,nrunopt,modemap,define,compiler,c-util}.boot`, `src/algebra/{kl,constant,fspace}.spad`.
- FriCAS book, chapter on domains: `src/doc/htex/ug13.htex`, sections *Add Domain*, *Defaults* and *Short Forms*. The book goes back to R. D. Jenks, R. S. Sutor, *AXIOM: The Scientific Computation System*, Springer (1992).
- S. R. Balzac, J. H. Davenport, P. Gianni, R. D. Jenks, V. S. Miller, S. C. Morrison, M. Rothstein, C. J. Sundaresan, R. S. Sutor, B. M. Trager, *Scratchpad II Abbreviated Primer and Examples*, IBM Thomas J. Watson Research Center, edition of 28 June 1984. Scan in T. Daly's Axiom repository, https://github.com/daly/axiom, under the name `books/Newsletter.June84.pdf`; page 16 of the text is page 19 of the file.
- OpenAxiom sources, https://github.com/GabrielDosReis/open-axiom: `src/interp/i-output.boot`, `primaryForm2String`.
- fricas-devel, "Kernels from two caches compare equal (AlgebraicNumber)", 2026-12-21: Bill Page's report, Waldek Hebisch's answers and patch.
- fricas/fricas [#243](https://github.com/fricas/fricas/pull/243), F. Hassler, "Clear compiled user functions when constructor caches are cleared", 2026-10-30.

**Aldor**

- *Aldor User Guide*, sources in https://github.com/aldorlang/aldor, `aldor/aldorug`: `langtype.tex` (sections *Subtypes* and *Domains*), `langenvs.tex` (`with`, `define`, `%%`).
- Aldor run-time system, same repository, `aldor/aldor/lib/libfoam/al/aldordomainrep.as`; compiler, `aldor/aldor/src/spesym.c`.
- E. Poll, S. Thompson, "The Type System of Aldor", Technical Report 11-99, Computing Laboratory, University of Kent at Canterbury (July 1999), https://kar.kent.ac.uk/21800/.
- axiom-developer, "Aldor %% bindings", [Bill Page, 2006-03-14](https://lists.nongnu.org/archive/html/axiom-developer/2006-03/msg00143.html), and [Ralf Hemmecke, 2006-03-15](https://lists.nongnu.org/archive/html/axiom-developer/2006-03/msg00160.html).

**Inheritance and types**

- W. R. Cook, W. L. Hill, P. S. Canning, "Inheritance is not subtyping", *Principles of Programming Languages (POPL)* 1990, 125–135, https://www.cs.utexas.edu/~wcook/papers/InheritanceSubtyping90/CookPOPL90.pdf.

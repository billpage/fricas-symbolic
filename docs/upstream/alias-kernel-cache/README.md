# Kernels from two caches compare equal: `AlgebraicNumber`, and domains defined as `Expression Integer`

Draft report for fricas-devel (Bill posts it). It uses only FriCAS library code; nothing from fricas-symbolic is needed. Rewritten on 2026-12-21 after tracing the cause.

## Summary

`Kernel` compares two kernels by their positions in its cache once both have one, and each `Kernel(F)` has its own cache, so two different kernels can have the same position. A domain built on another function space, as `D == E add …` or as `D == E`, runs `E`'s own functions with `E` as `%`, so their kernels go into `E`'s cache. But the operations that `D` takes from category defaults are instantiated with `D` as `%`, and their kernels go into `D`'s cache. Kernels from both caches then meet in `E`'s code, and two different kernels with the same position compare equal (and kernels from the two caches can also be ordered wrongly).

`AlgebraicNumber` is built this way (`Implementation ==> FE add`, with `FE ==> Expression Z`), so the library itself gives wrong results:

```
w := sqrt(2)$AlgebraicNumber
op := operator(first kernels(w))
u := kernel(op, [3::AlgebraicNumber, 2::AlgebraicNumber])$AlgebraicNumber
v := kernel(op, [5::AlgebraicNumber, 2::AlgebraicNumber])$AlgebraicNumber
(v = w)@Boolean      -- true
v - w                -- 0
v^2                  -- 5
w^2                  -- 2
```

`w` (from `sqrt`) is at position 2048 in the cache of `Kernel(Expression Integer)`; `v` (from `kernel`) is at position 2048 in the cache of `Kernel(AlgebraicNumber)`.

A user domain defined as `Expression Integer`, with nothing else ([`alias.spad`](alias.spad)), shows the same in calculus:

```
a : AliasA := 'a
e : Expression Integer := 'e
sin(a)
sin(e)                       -- sin(a)
atan(a)
integrate(1/(e^2+1), 'e)     -- 0
```

and an `AliasA` symbol can be taken for any `Expression Integer` kernel with its position: in one session `sin(b)` gave `0` and `atan(b)` gave `%pi/3` for the symbol `b`.

## Results

FriCAS 1.4.0 and current master (`2938ecd7`, 2026-12-21) give the same results.

- [`repro.input`](repro.input): both examples above.
- [`test.input`](test.input): unit tests. Each test builds ten kernels in the second cache, so that one of them has the position of the kernel it is compared with, whatever the caches held before; results are compared by their written form (`unparse`), not by `=`. On both builds: 3 unexpected failures (the three marked "expected" in the file), 1 expected failure (the control), the other 3 tests pass.

## Cause

1. **`Kernel` compares positions** (`src/algebra/kl.spad`): `k1 = k2` and `k1 < k2` return `p1 = p2` and `p1 < p2` as soon as both positions are non-zero, and the search in the cache (`triage`) compares arguments with `=` of the argument domain. `SortedCache` keeps each cache sorted in the order of `triage`, and the positions follow that order: the first kernel gets 1024, a kernel that sorts after all others gets the last position plus 1024, one that sorts between two others gets the midpoint of their positions, and when there is no gap left the positions from there on are shifted up by 1024. In the examples here every new kernel sorted last in its cache, so all positions are multiples of 1024. A position is meaningful only in the cache that assigned it.
2. **Two caches for one set of values.** Where each operation of the domain comes from, found with `compiledLookup` (dev build of 2026-12-21):

   | Domain | Operation | Comes from | Kernels go to the cache of |
   |---|---|---|---|
   | `AlgebraicNumber` | `=`, `kernels` | `Expression(Integer)` | `Kernel(Expression Integer)` |
   | `AlgebraicNumber` | `sqrt` | `RadicalCategory&(AlgebraicNumber)` | `Kernel(Expression Integer)` (the first kernel built by `kernel` afterwards still gets 1024) |
   | `AlgebraicNumber` | `kernel(op, x)` | `ExpressionSpace2&(AlgebraicNumber, Kernel(AlgebraicNumber))` | `Kernel(AlgebraicNumber)` |
   | `AliasA` | `sin`, `atan` | `Expression(Integer)` | `Kernel(Expression Integer)` |
   | `AliasA` | `coerce : Symbol -> %`, `kernels` | `FunctionSpace2&(AliasA, Integer, Kernel(AliasA))` | `Kernel(AliasA)` |

   For `AlgebraicNumber`, 42 of its 168 operations come from `ExpressionSpace2&(AlgebraicNumber, Kernel(AlgebraicNumber))` or `InnerEvalable&(AlgebraicNumber, …)`, among them `kernel`, `elt(op, …)`, `eval`, `subst`, `map`, `paren` and `box`. The other 126 were not classified.
3. **Where they meet.** `v = w` runs `Expression Integer`'s `=`, which compares the kernels `sqrt(5)` (position 2048 in `AlgebraicNumber`'s cache) and `sqrt(2)` (position 2048 in `Expression Integer`'s cache) by position. For the alias, `sin(a)` enters its kernel in `Expression Integer`'s cache, with the argument `a` from `AliasA`'s cache; `sin(e)` then finds it there, because `triage` compares `e` and `a` by position.

This is the same kind of failure as fricas/fricas #243 (Fabian Hassler, merged as `1411865` on 2026-10-30), where compiled user functions kept using the old kernel cache after `)killcaches`, and kernels from the old and the new cache were compared by position.

## Possible directions

For discussion; nothing is implemented.

1. **Local, in `AlgebraicNumber`:** define there the operations that build kernels, by those of `Rep`, so that all of its kernels go into `Kernel(Expression Integer)`'s cache. This fixes `AlgebraicNumber`, but not other domains built the same way.
2. **In `Kernel`:** do not trust positions from another cache. A kernel would have to record which cache numbered it; that costs a slot in every kernel.
3. **One cache for both:** let `Kernel(D)` use the cache of `Kernel(E)` when `D`'s representation is `E`. It is not clear how `Kernel` would know.
4. **For `D == E` without `add`:** make `D` the same domain as `E`, or reject a function space defined so. The library defines `FlexibleArray` and `DifferentialPolynomial` this way, so the form itself is in use.

Why the language lets kernels of two domains meet, and when `D == E add …` is right, is the subject of a separate document, [Domain inheritance and the two meanings of `%`](../inheritance/README.md).

## Questions for the list

1. Is `AlgebraicNumber` worth fixing on its own (direction 1), or should the fix be in `Kernel` (direction 2 or 3)?
2. Should a function space defined as `D == E` with no `add` be supported?

## Answer on fricas-devel and a prototype

**Waldek Hebisch, 2026-12-21:** aliases of `Expression Integer` should not be written ("do not do this"); the right approach is delegation, with `Expression(Integer)` as `Rep`, and best not to export `ExpressionSpace` or its descendants. `AlgebraicNumber` is unsound as it is, but works when used as intended: currently one should not create kernels in it. In the future it should either not export `ExpressionSpace`, or use a kernel domain of its own, such as `AlgebraicNumberKernel : KernelCategory(AlgebraicNumber)` with `Rep := Kernel(Expression(Integer))`; he tried patches in that spirit, but each failed to compile or led to regressions. Direction 4 "does not help". He did not comment on direction 2.

**Prototype of direction 2** (2026-12-21; fricas-dev branch [`claude/kernel-cache-tag`](https://github.com/billpage/fricas-dev/compare/master...claude/kernel-cache-tag), commits `8ad1895`, `740658b`, on upstream `50fcb9c`):

- `src/lisp/primitives.lisp`: a fifth slot `CACHE` in `SPAD_KERNEL`, and a setter macro.
- `src/algebra/kl.spad`, `Kernel`: each instance has a tag (an uninterned symbol made by `MAKE-SYMBOL` when the domain is instantiated); `setPosition` stores it in the kernel; `=` and `<` compare positions only when both kernels carry this instance's tag. A kernel of another cache is not changed: it is compared through an equal kernel of this cache (a copy entered with `kernelEnterInCache`).
- Tests: testcase "kernels from two caches" in `bugs2026.input` (the `AlgebraicNumber` example, ten kernels); testcase "anonymous function after )killcaches" in `killcaches.input` (the case that #243 left open).

Results:

| Check | Result |
|---|---|
| `AlgebraicNumber`: `v = w`, `v - w` | `false`, `sqrt(5) - sqrt(2)` (master: `true`, `0`) |
| alias: `sin(b)`, `sin(e)`, integral of `1/(e^2+1)` | `sin(b)`, `sin(e)`, `atan(e)` (master: `0`, `sin(a)`, `0`) |
| anonymous function after `)killcaches` | `4` (master: `x1`) |
| memory | none: a kernel takes 48 bytes with 4 or 5 slots (SBCL 2.6.10 rounds to an even number of words) |
| full `make check` with Aldor, STRIX | no unexpected failures; 46 s, the same as master |
| `integ.input` (1300 tests), 3 alternating runs on STRIX | 61.0, 58.3, 58.3 s against 60.0, 57.7, 57.7 s for master: about 1 % slower |
| all 70 test outputs, local builds (SBCL 2.2.9) against master `50fcb9c` | identical apart from the new tests (and line breaks of file paths) |
| fricas-dev CI on `8ad1895` | both Linux runs pass |

The first version used `GENSYM` for the tag, which advanced the counter that the interpreter also uses to name anonymous functions ("Compiling function G122" instead of "G120"); `MAKE-SYMBOL` does not.

## Status inside fricas-symbolic (not for the post)

fricas-symbolic is not affected now: `SymbolicExpression(R, A)` and `Symbolic(R, A)` have representations of their own (a `Record`, and `G`), not `Expression R add`, and convert to and from `Expression R` explicitly. Until decision 0016 (2026-12-11), `SymbolicExpression R` was an alias of `GeneralSymbolicExpression(R, A)` and gave wrong integrals and sums (`integrate(1/(x^2+1),'x)` was `0`). That alias was of a domain with its own representation, not of `Expression R`, and its kernels appeared to share one cache, so whether the same mechanism caused it was never shown; the alias is gone. Any future domain built as `Expression R add …` would be affected.

## Records

Runs (FriCAS tool, on ASUS), 2026-12-21:

- `20261221-130245-kc-recheck-dev`, `-130247-kc-recheck-release`: the alias repro on both builds.
- `-130331-kc-trace-1`, `-130336-kc-trace-2`, `-130339-kc-trace-3`: `AliasA` is its own domain with its own `Kernel` and `SortedCache`; its generated code.
- `-130359-kc-trace-4`, `-130441-kc-trace-5`: where `coerce`, `sin` and `kernels` come from; `sin(b)` = 0 next to `%pi` at the same position.
- `-130536-kc-an-probe` to `-130601-kc-an-probe4`: `AlgebraicNumber`; `-130616-kc-release-both`: the same on 1.4.0.
- `-130803-kc-an-default-ops2`: the 42 operations of `AlgebraicNumber` from defaults.
- `-130714-kc-unittest-dev`, `-130725-kc-unittest-release`: [`test.input`](test.input), both 3 unexpected failures, 1 expected failure, 7 tests.
- `-154017-kernel-size-count`, `-154030-kernel-count-2`, `-154052-kernel-count-3`: kernel size (48 bytes with 4 or 5 slots) and live kernel counts (111–455).
- `-155755-trial-kernel-cache-tag`: trial builds with Aldor of the prototype (`8ad1895`) and master (`50fcb9c`), `make check` and `integ.input` timings; `-161553-trial-kc-diff-outputs3`, `-161600-trial-kc-diff-show`: output comparison (differences then only from `GENSYM`, fixed in `740658b`).

Earlier runs of the first version (November 2026): `kc-K-two-aliases-release`, `kc-K-two-aliases-dev`, `kc-T1` to `kc-T4`, `kc-P-visible-*`, `kc-Q-positions-*`, `kc-final-*`, `kc-repo-file-*`, `kc-unittest-release`.

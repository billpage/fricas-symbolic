# A domain defined as an alias of `Expression Integer` makes `Expression Integer` return wrong kernels

Draft report for fricas-devel (Bill posts it). It uses only FriCAS library code: nothing from fricas-symbolic is needed.

## Summary

Define a domain whose implementation is another domain and nothing else, here `Expression Integer`:

```spad
AliasA() : Exports == Implementation where
  Exports ==> Join(AlgebraicallyClosedFunctionSpace Integer, ...)
  Implementation ==> Expression Integer
```

Once a symbol or an elementary function has been built in `AliasA`, the same operation in plain `Expression Integer` can return the kernel built in `AliasA`.

```
a : AliasA := 'a
e : Expression Integer := 'e
sin(a)    -- sin(a), correct
sin(e)    -- prints sin(a); expected sin(e)
```

Files in this directory: [`alias.spad`](alias.spad), [`repro.input`](repro.input), [`test.input`](test.input) (unit tests: 2 unexpected failures, 1 expected failure).

## Results

Same output on FriCAS 1.4.0 and on a build of current upstream master (`FriCAS 2025.12.23git`, built 2026-11-24).

| Step | Result | Expected |
|---|---|---|
| `position(kernels(a).1)` | 1024 | |
| `position(kernels(e).1)` | 1024 | |
| `((a pretend Expression Integer) = e)@Boolean` | `true` | `false` |
| `sin(e)` after `sin(a)` | `sin(a)` | `sin(e)` |

Isolation (release, one fresh session each):

| Session | `kernels(atan(...))` |
|---|---|
| `Expression Integer` only | correct |
| one alias only | correct |
| alias first, then `Expression Integer` | `kernels(atan(e))` is `[atan(a)]` |
| `Expression Integer` first, then the alias | `kernels(atan(a))` is `[atan(e)]` |

The second domain's kernel with the same operator collapses onto the first one's. A user-defined `BasicOperator` `f` is not affected, only `sin`, `atan` and similar. With the order `sin(a)`, `sin(e)`, `atan(a)`, `atan(e)`, then `integrate(1/(e^2+1), 'e)` returns `0` and `D(atan(e), 'e)` returns `0` (release and dev); in another order the same integral is correct.

## Likely cause (reading `kl.spad`, not yet traced further)

In `Kernel`, `k1 = k2` and `k1 < k2` compare `position` as soon as both positions are non-zero, and `position` is a slot of the kernel object that is meaningful only for the cache that numbered it. `Kernel(AliasA)` and `Kernel(Expression Integer)` have separate `SortedCache`s, both numbered from 1024, and the kernels of the two meet inside code that was compiled for `Expression Integer`. The two symbol kernels above have equal positions in different caches and compare equal. This is the same kind of failure as PR #243 (kernels compared by position across two caches, merged 2026-10-30) and fits Waldek's remarks on the global kernel cache.

## Questions for the list

1. Is a domain defined as `Implementation ==> OtherDomain` (no `add`) supported when the domain is a function space? If not, should the compiler or `)abbrev` refuse it?
2. If it is supported, should `Kernel(AliasA)` share the cache of the domain it aliases?

## Status inside fricas-symbolic (not for the post)

*Update 2026-12-11: fricas-symbolic no longer has the alias (decision 0016), and the wrong integrals and sums are gone with it; the report on aliases of `Expression Integer` itself is unaffected.* Until then `SymbolicExpression R` was such an alias of `GeneralSymbolicExpression(R, A)` (now `SymbolicExpression(R, A)`), and it returned wrong integrals and sums (`integrate(1/(x^2+1),'x)` is `0`). The explicit `GeneralSymbolicExpression` is right. **This report does not explain that failure yet**: kernels of `SymbolicExpression` and of the domain behind it appear to share one cache (positions 1024 and 2048, a fresh `Kernel(SymbolicExpression)` kernel is the same object), so the position collision above does not occur there. Do not claim a link in the post.

## Records

Runs (FriCAS tool, on ASUS): `kc-K-two-aliases-release`, `kc-K-two-aliases-dev`, `kc-T1` to `kc-T4` (isolation), `kc-P-visible-release`, `kc-P-visible-dev`, `kc-Q-positions-release`, `kc-Q-positions-dev`, `kc-final-release`, `kc-final-dev`, `kc-repo-file-release`, `kc-repo-file-dev`, `kc-unittest-release`. The `kc-J`, `kc-R` runs are the fricas-symbolic side.

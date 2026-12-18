# Recorded runs behind the documentation

FriCAS results quoted in the documentation outside the tutorial come from the scripts here; [`excalc/`](excalc/README.md) also holds REDUCE runs, recorded as its README describes. Each `.out` file is the transcript of one run of its `.input` file, copied unchanged from the run's output, not typed. The tutorial keeps its own scripts and transcripts in [`../tutorial/`](../tutorial/).

| Script | Transcript | Used in |
|---|---|---|
| [`orientation.input`](orientation.input) | [`orientation.out`](orientation.out) | [`ORIENTATION.md`](../../ORIENTATION.md): §1, the table and the session of §3, and the remarks of §3 and §6 |
| [`exports.input`](exports.input) | [`exports.out`](exports.out) | [`docs/spec/realisation.md`](../spec/realisation.md) §1: every operation that the categories of the two constructors promise is implemented |
| [`future-work-domains.input`](future-work-domains.input) | [`future-work-domains.out`](future-work-domains.out) | [`docs/future-work.md`](../future-work.md) FW2, §3 and §4: which FriCAS 1.4.0 domains exist; no interior product or Lie derivative; what `RewriteRule` and the pattern matcher require; matching on `Polynomial Integer` without rules |
| [`symbolic-exponents.input`](symbolic-exponents.input) | [`symbolic-exponents.out`](symbolic-exponents.out) | [`docs/future-work.md`](../future-work.md) FW19 and FW26: symbolic exponents in `Expression Integer`, `SymbolicExpression` and `Symbolic`; the sign $`(-1)^k`$ |
| [`symbolic-rewrite-rules.input`](symbolic-rewrite-rules.input) | [`symbolic-rewrite-rules.out`](symbolic-rewrite-rules.out) | [`ORIENTATION.md`](../../ORIENTATION.md) §6 and [`docs/rationale.md`](../rationale.md) §13: user rewrite rules on `Symbolic` |
| [`excalc/`](excalc/README.md) | `.out` beside each script | [`docs/future-work.md`](../future-work.md) §5: the EXCALC acceptance corpus, Kurt Pagani's REDUCE/EXCALC and FriCAS `extcalc` examples, with their own README |

**How a transcript was recorded.** As for the tutorial ([`tools/tutorial/README.md`](../../tools/tutorial/README.md)): `src/algebra/symexpr.spad` and `symbolic.spad` were compiled in a run of their own at the commit named in the transcript's `)system curl` line; then the script, fetched at that commit and checked by `sha256sum`, was read with the libraries loaded (`)lib` twice, for the FriCAS 1.4.0 ordering problem). Results are in FriCAS's one-line form. A transcript ends at the line `-- ==== end`. Messages that a script marks as intended errors are part of the record.

**To re-run** in a FriCAS session started in the repository directory:

```
)compile src/algebra/symexpr.spad
)compile src/algebra/symbolic.spad
)read docs/runs/orientation.input
```

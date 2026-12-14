# Symbolic expressions for FriCAS: introduction and tutorial

*A re-introduction for fricas-devel readers and a starting point for new users. Written 2026-11-27, revised 2026-12-11 for the names of decision 0016 and 2026-12-12 for decision 0017, against `billpage/fricas-symbolic` and FriCAS 1.4.0 (SBCL 2.6.10).*

**Also a Jupyter notebook: [`tutorial.ipynb`](tutorial.ipynb).** The same tutorial for the [jFriCAS](https://github.com/fricas/jfricas) kernel. On GitHub it shows the recorded results; in Jupyter every example can be run and changed (open it from this directory, see [§6](tutorial.md#6-getting-set-up)).

**Every transcript in [the tutorial](tutorial.md) is output of [`tutorial.input`](tutorial.input), copied from a run, not typed.** The runs are listed in [§8](tutorial.md#8-how-this-document-was-checked). Results are shown in FriCAS's one-line form, which can be pasted back as input; at a terminal you see the same values in two-dimensional form.

**Contents.** Part I (§1–§5) says where the work comes from, what was wrong with the first attempt and what the design is now. Part II (§6 and nine use cases) is the tutorial, each use case with code you can run. Part III (§7–§9) lists known problems, how this was checked and where the work can go.

## Files

| File | What it is |
|---|---|
| [`tutorial.md`](tutorial.md) | The tutorial. **Start here.** |
| [`tutorial.ipynb`](tutorial.ipynb) | The same tutorial as a Jupyter notebook for the [jFriCAS](https://github.com/fricas/jfricas) kernel, with the recorded results saved in it. |
| [`tutorial.input`](tutorial.input) | The FriCAS script behind every transcript, in sections marked `-- ==== NAME`. |
| [`transcripts/`](transcripts/) | The recorded run of that script. |
| [`tutorial.src.md`](tutorial.src.md) | The text of the tutorial, with a placeholder where each transcript goes. **Edit this file**, not the three generated ones. |

`tutorial.md`, `tutorial.ipynb` and this README are generated from `tutorial.src.md` and the transcripts by the tools in [`tools/tutorial/`](../../tools/tutorial/README.md) (`make tutorial-md`, `make notebook`); `make lint` fails if any of them is out of date. The README's opening is the opening of the tutorial, up to its first horizontal rule.

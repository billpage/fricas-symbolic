<!--abstract-->

## Files

| File | What it is |
|---|---|
| [`tutorial.md`](tutorial.md) | The tutorial. **Start here.** |
| [`tutorial.ipynb`](tutorial.ipynb) | The same tutorial as a Jupyter notebook for the [jFriCAS](https://github.com/fricas/jfricas) kernel, with the recorded results saved in it. |
| [`tutorial.input`](tutorial.input) | The FriCAS script behind every transcript, in sections marked `-- ==== NAME`. |
| [`transcripts/`](transcripts/) | The recorded run of that script. |
| [`tutorial.src.md`](tutorial.src.md) | The text of the tutorial, with a placeholder where each transcript goes. **Edit this file**, not the three generated ones. |

`tutorial.md`, `tutorial.ipynb` and this README are generated from `tutorial.src.md` and the transcripts by the tools in [`tools/tutorial/`](../../tools/tutorial/README.md) (`make tutorial-md`, `make notebook`); `make lint` fails if any of them is out of date. The README's opening is the opening of the tutorial, up to its first horizontal rule.

# Documentation

| Directory | Role | Normative? |
|---|---|---|
| [`spec/`](spec/) | The specification: [`sexpr-spec.md`](spec/sexpr-spec.md), the mathematics (summary, goals, framework, the constructors and what each promises, the axiom groups); [`realisation.md`](spec/realisation.md), what the mathematics leaves to FriCAS; [`proofs.md`](spec/proofs.md), the proofs. | **Yes.** The code follows it; a design change edits it first. |
| [`rationale.md`](rationale.md) | Why the specification is as it is: where the goals come from, the alternatives at each choice, and what was found on the way. | No. The decision records are the authoritative account. |
| [`decisions/`](decisions/) | One short record per design decision: context, options, decision, consequences, and who decided. | Records what was decided; the spec says what follows. |
| [`plans/`](plans/) | Plans for larger pieces of work; each doubles as the hand-off for the conversation or contributor who takes it on. | No. |
| [`notes/`](notes/) | Analyses, design reviews, history. Dated in the file name. | No. Where a note and the spec differ, the spec wins. |
| [`tutorial/`](tutorial/) | A tutorial with interpreter transcripts: where the work came from, how the design differs and why, nine use cases, known issues. The transcripts come from `tutorial.input`; `tutorial.ipynb` is the same tutorial as a jFriCAS notebook. | No. |
| [`future-work.md`](future-work.md) | Proposals beyond the present release: open questions, noncommutative and graded rungs, Cartan's calculus, EXCALC as a source of requirements. | No. A proposal becomes a decision record and a spec change before any code. |
| [`wiki/`](wiki/README.md) | The template of the package's page on wiki.fricas.org (source and tutorial examples, run by the wiki's FriCAS) and how to rebuild it. | No. |
| [`runs/`](runs/README.md) | The FriCAS scripts behind results quoted outside the tutorial (ORIENTATION, the rationale), with their recorded transcripts. | No. |
| [`INDEX.md`](INDEX.md) | Every label in the spec (goals G1–G8, conditions, axioms, results) with its section, its standing and the tests that check it; how the whole is verified. | Bookkeeping. |

Words are defined in the [glossary](../GLOSSARY.md); the [orientation](../ORIENTATION.md) is the place to start.

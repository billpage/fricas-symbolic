# The page on wiki.fricas.org

[wiki.fricas.org](https://wiki.fricas.org) (MathAction, a ZWiki that runs FriCAS 1.4.0) compiles the `\begin{spad}` blocks of a page and runs its `\begin{axiom}` blocks, in one FriCAS session, when the page is saved or previewed. The package's page there carries the release's source and a selection of the tutorial's examples, so readers can see it work without installing anything. It replaces, for this release, the 2016–17 page SandBoxSymbolicExpressions, whose code no longer compiles with FriCAS 1.4.0 ("eval is local and exported").

| File | Role |
|---|---|
| `page.src.stx` | The text of the page in ZWiki structured text, with placeholders. **Edit this file.** |
| `../../tools/wiki/build_wiki_page.py` | Builds the page: `<<version>>` becomes the release tag, `<<spad:PATH>>` a `\begin{spad}` block with the file at that tag (`git show`), `<<input:SECTION>>` a `\begin{axiom}` block with the commands of that section of `docs/tutorial/tutorial.input`. |

## Use

```sh
python3 tools/wiki/build_wiki_page.py --version v0.1.0            # build/wiki/page.stx, to paste into the wiki
python3 tools/wiki/build_wiki_page.py --version v0.1.0 --script   # build/wiki/page.input, to check with FriCAS first
```

The script variant fetches the two files at the tag from GitHub, compiles them and runs the page's commands in one session, as the wiki does. Run it with `run_fricas` (which stops at the first error) before updating the page.

**TeX.** The wiki typesets results with FriCAS's TeX output and renders all of a page's formulas in one LaTeX run, so one LaTeX error leaves *every* formula on the page as raw `\begin{equation}…` source. FriCAS 1.4.0's `TexFormat` (`src/algebra/tex.spad`) escapes only a leading `%` and `_` in a symbol, so an `InputForm` result that contains `^` (or `&`, `#`, `$`, `~`, `{`, `}`, a backslash) is invalid LaTeX: `form e` prints `\left( - \ {\left( ^ \ …`. The generator finds such commands from their recorded results in `docs/tutorial/transcripts/` and wraps them in `)set output tex off`, `)set output algebra on` and back, so their results show as plain text. The real fix is in FriCAS's `tex.spad` (an upstream candidate).

Notes on the markup: a one-line paragraph followed by indented text is a heading; `'text'` is code; `"label":URL` is a link; a CamelCase word becomes a link to a wiki page unless written `!LikeThis`; `$...$` is LaTeX. Text inside `\begin{spad}` and `\begin{axiom}` is passed to FriCAS unchanged.

## Record

- 2026-12-14: page built for `v0.1.0`. Run `ASUS-20261214-131518-wiki-page-check` (FriCAS 1.4.0 release, files fetched at the tag): both files compile and every command on the page runs without an error. Run `ASUS-20261214-131533-wiki-tex-output`: results print through FriCAS's TeX output (which the wiki uses) with the parentheses of the written form kept.
- 2026-12-14: the page as first posted (SandBoxSymbolicExpressionsPackage) ran, but its formulas were shown unrendered: the wiki's LaTeX log had errors ("Missing { inserted") at the results of `form e`, `form eval((x+1)^2, x = y+1)` and `form((x+1)*(x-1))`. Reproduced in run `ASUS-20261214-141841-wiki-tex-inputform` (`'^` alone prints as `^`; `%foo` and `a_b` are escaped, `&` and `#` are not). Those three commands are now wrapped as above.

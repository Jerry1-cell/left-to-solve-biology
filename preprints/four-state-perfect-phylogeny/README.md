# Five-character locality and the grid obstruction for four-state perfect phylogeny

**Lane Watkins · Revision 6 · 12 December 2026**

[Read the 65-page PDF](https://aixiv.online/pdf/2612.04096v1) · [aiXiv 2612.04096v1](https://aixiv.online/abs/2612.04096) · [Diderot](https://projectdiderot.com/papers/bdae610e-cfa9-4403-a9c0-0e535b8a2eb1) · [Exact LaTeX source](https://github.com/Jerry1-cell/left-to-solve-biology/blob/9d01a29c41e094f7abee765d868405aa2b2ee1d7/preprints/four-state-perfect-phylogeny/main.tex)

Lane Watkins directed the project and arranged submission. ChatGPT and OpenAI Codex developed the arguments, checked cases and drafted the paper. Antigravity contributed an argument about blocked states and earlier computational checks.

[Read the research note](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md) · [Review on Left to Solve](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/312)

Can different trees for every group of five characters guarantee a single tree for the whole table? For complete, unordered characters with at most four observed states each, Part A proposes that they can. The known six-taxon grid shows four can fail. Part B proposes that the grid accounts for every minimal five-character failure, allowing repeated rows, permutations and separate state names in each column.

## Reading the two arguments

| Question | Start here | Where the argument needs scrutiny |
| --- | --- | --- |
| Does testing five suffice? | [Part A, Theorem 1.1](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md#part-a-locality) | Why a [minimal five-column obstruction uses all four states](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md#4-five-column-obstructions-use-all-four-states), how [deletions limit repeated choices](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md#5-what-can-recur-after-a-column-deletion), and how [Sections 7–9](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md#7-a-column-with-two-singletons) exclude larger failures. |
| Which five-column failures are possible? | [Part B, Theorem B](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md#part-b-classification) | Check the reduction to a smallest exception, the [two seven-taxon cases](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md#3-seven-taxa-and-five-partial-splits), and [the final gluing argument](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md#9-eight-taxa-with-two-three-block-columns). |

Part A stands alone. Part B uses Sections 1–4 of Part A. Each part starts its own section numbering. When commenting on [PR 312](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/312), please identify the part, section and passage. A counterexample should specify which hypotheses it satisfies.

## Source and provenance

This is a typesetting edition of the [revision 6 text at commit `b67880c07282`](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md). The proof text has its original order. Numbered statements, distinct table labels, cross-references and a reading guide make it easier to compare the arguments. The [credits](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md#declarations) document the prior construction, related work, use of AI and the scope of earlier checks.

The 3,583 mathematical expressions in the two parts were compared with the public note in order. Neither proof depends on enumerating tables. Both are proposals for independent mathematical review. The [earlier computer-assisted version](https://github.com/Jerry1-cell/left-to-solve-biology/blob/32dc440a013583e04ff4ba315029177edd3d4695/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md) is a separate argument. There is no claim here of formal verification, an improved lower-bound example or a result accepted by Left to Solve.

## Citing this edition

Lane Watkins. *Five-character locality and the grid obstruction for four-state perfect phylogeny*. aiXiv 2612.04096v1 [math.CO], 12 December 2026. The first preprint version corresponds to revision 6 of the research note. Both archives provide the same paper. [Export BibTeX](https://aixiv.online/bibtex/2612.04096).

The SHA-256 digest of [main.tex](main.tex) matches the published aiXiv source record.

`96d2d3e9142a30d21038057cfe3e1cd72617e5d2ea24a3c98e83057110a5cb17`

## Typesetting

The UTF-8 file [main.tex](main.tex) includes both parts, all tables and the bibliography. The source targets pdfLaTeX with Latin Modern fonts and the packages listed in the preamble. In a clean directory containing the file, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -pdflatex="pdflatex -no-shell-escape %O %S" main.tex
```

Alternatively, run pdfLaTeX until the contents and cross-references stabilize. This version includes a single contents page and a linked bibliography.

## License

The paper and its LaTeX source are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Please credit Lane Watkins, retain the AI disclosure and identify any changes. This notice covers the preprint and its source only.

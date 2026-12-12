# Open invitation to review four-state perfect phylogeny

Can testing every five columns guarantee a common tree for any number of complete four-state characters? We welcome independent mathematical review, Lean contributions and attempts to find a counterexample. A check of one lemma is useful.

Please [reply on the original research thread](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/312) with the section or lemma you would like to check. For a proposed correction, give the earliest failing inference and a small example if possible. For a computational check, include the exact input, method and result. No access to private material is needed.

## The remaining upper-bound question

Lean proves [`upper_iff_37_by_13`](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L2922-L2933). If five-column locality fails anywhere, it already fails on a table with exactly **37 rows and 13 columns**, allowing repetitions. The proof minimizes the number of columns first, then the rows, then the total number of labels. It establishes a size bound on a first failure. It leaves open whether any such failure exists.

A [second reduction](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L2935-L2945) gives **28 rows and 10 columns** under the separate hypothesis `TwelveByFive`. Proving that hypothesis would make the second reduction unconditional. Neither result uses the computational claims of the research note as facts.

## A specific Lean problem for reviewers

The [fixed-size proposition](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L2238-L2278) asks whether every minimally incompatible table of 12 rows and five columns over four possible labels uses every label in each column. Repeated rows are allowed. Can you prove this in Lean or supply a table that violates it?

The implication runs both ways. A counterexample of any size can be minimized while preserving one missing label. After deleting a different column, all rows stay distinct. Four compatible columns give at most 13 rows, and the missing label brings this down to 12. Repeating a row pads smaller examples to 12. Conversely, a bad 12-row table would already refute the arity claim. This reduction does not verify the finite proposition. The new finite display theorem below supplies that part of a potential certificate checker.

## Where help would make a difference

| Area | First question to test |
| --- | --- |
| [Lean statement](https://github.com/Jerry1-cell/left-to-solve-biology/blob/bbd77bff1d8e56fb98c03d1e0773e5253ef90850/Statements/perfect-phylogeny-local-obstructions-four-states.lean) | Does the use of injectively embedded taxa and preconnected induced state classes model the intended problem, including unused labels? |
| [Five-column classification](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L29-L87) | Can the search be converted to a certificate for `TwelveByFive`? A counterexample must come with all five deletion displays and a proof of full incompatibility. |
| [Tree geometry](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L99-L107) | Does the same merger work across omissions even if unobserved joint labels occur on a path? |
| [Six columns](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L135-L148) | Can an independent computation using minimal hitting sets find a triangle requiring three demands while every pair stays feasible? |
| [Seven columns](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L160-L198) | Does the basis exchange handle every position of the extra dimension, including parallel edges? |
| [Eight or more columns](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L212-L220) | Does one fixed split follow for all retained displays from disjointness in one display? |

## What is proved in Lean

[FourState.lean](FourState.lean) is a standalone development. It does not import the proposed statement or rely on its placeholder. Run `lake env lean research/four-state/FourState.lean` from this branch with the repository's Lean and Mathlib 4.33.1 dependencies available.

- `grid_incompatible` rules out every finite display of the six-row grid by uniqueness of paths in a tree. `grid_local` checks explicit parent arrays and full vertex labels for the five deletions. Together they prove `lower_bound : ¬ Locality 4`. The example is due to Shutters, Vakati and Fernández-Baca, [2013](https://doi.org/10.1186/1748-7188-8-11).
- `locality_iff_critical` reduces the upper bound to proving every minimally incompatible subfamily has at most five columns. `cover_repairs` and `count_other_repairs` formalize the omission count. `sharp_repair_count` takes its arity premise explicitly.
- [Minimality and mergers](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L733-L998) reduce the exact theorem to excluding first failures. A fixed singleton merger can work after at most four other omissions. That number falls to three under the explicit hypothesis `FullArityAtFive`.
- [Subtree Helly and singleton states](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L999-L1444) imply that any singleton in a first failure limits it to 13 columns. A second singleton or an unused label in that column brings the limit to nine. The corresponding conditional limits are ten and seven.
- [The anchor argument](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L1446-L1849) proves that changing a single entry in a first failure must introduce an unseen pair. Hence deleting any column preserves distinct rows.
- [Counting projected rows](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L1851-L2078) gives $N+2 \le 3k$ for a first failure with $N$ rows and $k$ retained columns. When $N>3k-5$, each pair of retained columns has two rows differing in exactly those positions.

- [Marked splits](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L2280-L2605) allow gluing two smaller tables across a marker row. A fixed split with two or more rows on each side can be marked after at most five distinct deletions, or four under `FullArityAtFive`.
- [Counting end states](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L2608-L2849) gives the column bound. A display has at least two end states in any nonconstant character. If the column has no singleton, each of its four states contributes to at most five deletions. Thus $2(k-1)\le20$. If it has a singleton, the merger bound gives $k\le13$. The row bound now gives $N\le37$.
- [Structural restrictions](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L3251-L3438) show that when no selected column has a singleton, the first failure has at most nine columns. At 13 columns, every column has a singleton and no state can be crossed by two states of any one other column.

### Finite display certificates

[Small displays](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L2948-L3123) may place equal projected rows at the same vertex. Collapsing equal tuples preserves the tree and connectivity of each state. The reverse direction attaches distinct pendant copies. For $s$ selected columns, at most $3s+1$ vertices are needed before attaching copies. This gives 16 vertices for a five-column test and 40 for 13 columns.

[The reference decision procedure](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean#L3126-L3248) quantifies over Boolean adjacency matrices, vertex labels and row positions. It uses closed subsets to check reachability. The theorem `exact_iff_boxAnswer` reduces the exact threshold to `boxAnswer 37 13 = true`. The procedure is designed to specify a finite computation. The input space alone contains $4^{481}$ labelled tables. Direct enumeration is impractical, and no full evaluation is claimed. The key remaining work is a proof that rules out all first failures, or a smaller certified search covering every such case.

### Verification and remaining work

I checked the [standalone source at commit b6dcad40](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b6dcad40973a4c01715ed94fc43310192ccdd422/research/four-state/FourState.lean) with Lean 4.33.1 on Windows. The compiler exited successfully with no warnings. Smoke tests returned true for zero columns with either zero rows or one row and an empty selection on two identical rows. I ran `#print axioms` for all 151 lemma and theorem declarations. The only dependencies reported were `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses in theorem types still need proof before a conditional result can be applied. These were local checks. Independent replay is welcome.

The upper bound `Locality 5` remains to be proved in Lean. The [proposed statement](https://github.com/Jerry1-cell/left-to-solve-biology/blob/bbd77bff1d8e56fb98c03d1e0773e5253ef90850/Statements/perfect-phylogeny-local-obstructions-four-states.lean) is on a separate fork branch for proposed maintainer review. It contains the one placeholder required by the statement format. The [research note](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1) gives the mathematical argument and finite checks for review. This work makes no claim of official acceptance.

The Lean development was prepared with Codex. See [the research note's acknowledgements](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L244-L250) for attribution of the underlying arguments.

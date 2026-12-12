# Open invitation to review four-state perfect phylogeny

Can testing every five columns guarantee a common tree for any number of complete four-state characters? We welcome independent mathematical review, Lean contributions and attempts to find a counterexample. A check of one lemma is useful.

Please [reply on the original research thread](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/312) with the section or lemma you would like to check. For a proposed correction, give the earliest failing inference and a small example if possible. For a computational check, include the exact input, method and result. No access to private material is needed.

## Where help would make a difference

| Area | First question to test |
| --- | --- |
| [Lean statement](https://github.com/Jerry1-cell/left-to-solve-biology/blob/bbd77bff1d8e56fb98c03d1e0773e5253ef90850/Statements/perfect-phylogeny-local-obstructions-four-states.lean) | Does the use of injectively embedded taxa and preconnected induced state classes model the intended problem, including unused labels? |
| [Five-column classification](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L29-L87) | Can a minimal obstruction with five columns have a column using only three states? Ruling that out proves the exact hypothesis `FullArityAtFive` needed by `sharp_repair_count`. |
| [Tree geometry](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L99-L107) | Does the same merger work across omissions even if unobserved joint labels occur on a path? |
| [Six columns](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L135-L148) | Can an independent computation using minimal hitting sets find a triangle requiring three demands while every pair stays feasible? |
| [Seven columns](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L160-L198) | Does the basis exchange handle every position of the extra dimension, including parallel edges? |
| [Eight or more columns](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L212-L220) | Does one fixed split follow for all retained displays from disjointness in one display? |

## What is proved in Lean

[FourState.lean](FourState.lean) is a standalone development. It does not import the proposed statement or rely on its placeholder. Run `lake env lean research/four-state/FourState.lean` from this branch with the repository's Lean and Mathlib 4.33.1 dependencies available.

- `grid_incompatible` rules out every finite display of the six-row grid by uniqueness of paths in a tree. `grid_local` checks explicit parent arrays and full vertex labels for the five deletions. Together they prove `lower_bound : ¬ Locality 4`. The example is due to Shutters, Vakati and Fernández-Baca, [2013](https://doi.org/10.1186/1748-7188-8-11).
- `locality_iff_critical` reduces the upper bound to proving every minimally incompatible subfamily has at most five columns. `cover_repairs` and `count_other_repairs` formalize the omission count. `sharp_repair_count` takes its arity premise explicitly.

The upper bound `Locality 5` remains to be proved in Lean. The [proposed statement](https://github.com/Jerry1-cell/left-to-solve-biology/blob/bbd77bff1d8e56fb98c03d1e0773e5253ef90850/Statements/perfect-phylogeny-local-obstructions-four-states.lean) is separate and awaits maintainer review. The [research note](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1) gives the mathematical argument and finite checks for review. This work makes no claim of official acceptance.

The Lean development was prepared with Codex. See [the research note's acknowledgements](https://github.com/Jerry1-cell/left-to-solve-biology/blob/7c6af85b9e69e12873d2eaee7b7359cc5fb6368f/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md?plain=1#L244-L250) for attribution of the underlying arguments.

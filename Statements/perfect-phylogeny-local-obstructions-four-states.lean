import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Basic

/-!
Four-state perfect phylogeny for complete, unordered characters.

Rows, columns and tree vertices are finite and independently indexed. The
tree can have arbitrarily many extra vertices. Taxa need not be leaves.
No condition requires all four labels to occur in a column.
-/

namespace Bio.perfect_phylogeny_local_obstructions_four_states

/-- A single tree displays the selected columns of the table. Only those
columns must agree with the observed entries and have connected state
classes. Preconnectedness allows a state class to be empty. -/
def Compatible {n k : ℕ} (C : Fin n → Fin k → Fin 4)
    (S : Finset (Fin k)) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (taxon : Fin n ↪ Fin m)
      (label : Fin m → Fin k → Fin 4),
    T.IsTree ∧
    ∀ i ∈ S, (∀ x, label (taxon x) i = C x i) ∧
      ∀ a : Fin 4, (T.induce {v | label v i = a}).Preconnected

/-- Each test may use its own tree. The conclusion asks for one tree
simultaneously displaying every column, with no bound on the table size. -/
def Locality (b : ℕ) : Prop :=
  ∀ (n k : ℕ) (C : Fin n → Fin k → Fin 4),
    (∀ S : Finset (Fin k), S.card ≤ b → Compatible C S) →
      Compatible C Finset.univ

/-- The proposed exact threshold for four-state characters is five.
Locality is monotone in its test size, so failure at four gives sharpness. -/
theorem statement : Locality 5 ∧ ¬ Locality 4 := by
  sorry

end Bio.perfect_phylogeny_local_obstructions_four_states

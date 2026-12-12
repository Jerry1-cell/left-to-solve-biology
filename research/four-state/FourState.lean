import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation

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


open SimpleGraph

section Paths

variable {V : Type} {T : SimpleGraph V}

/-- Restrict edges while keeping the original vertex type. -/
def within (G : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ P u ∧ P v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma within_le (G : SimpleGraph V) (P : V → Prop) : within G P ≤ G :=
  fun _ _ h => h.1

lemma within_reach {P : V → Prop} {x y : V}
    (h : (T.induce {z | P z}).Preconnected) (hx : P x) (hy : P y) :
    (within T P).Reachable x y := by
  let f : T.induce {z | P z} →g within T P :=
    { toFun := fun u => u.val
      map_rel' := fun {u v} huv => ⟨induce_adj.mp huv, u.property, v.property⟩ }
  exact (h ⟨x,hx⟩ ⟨y,hy⟩).map f

lemma lift_edges {H : SimpleGraph V} (le : H ≤ T) {x y : V} (p : H.Walk x y) :
    (p.mapLe le).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ p ih => exact congrArg (List.cons _) ih

/-- In a forest, subgraphs connecting the same vertices share their unique path. -/
lemma common_path (ht : T.IsAcyclic) {G H : SimpleGraph V} (g : G ≤ T) (h : H ≤ T)
    {x y : V} (p : G.Reachable x y) (q : H.Reachable x y) :
    (G ⊓ H).Reachable x y := by
  obtain ⟨a,ha⟩ := p.exists_isPath
  obtain ⟨b,hb⟩ := q.exists_isPath
  have eq : a.mapLe g = b.mapLe h := congrArg Subtype.val
    ((ht.subsingleton_path x y).allEq ⟨a.mapLe g,ha.mapLe g⟩ ⟨b.mapLe h,hb.mapLe h⟩)
  have ee : a.edges = b.edges := by rw [← lift_edges g a, eq, lift_edges h b]
  refine ⟨a.transfer _ ?_⟩
  intro e he
  rw [edgeSet_inf]
  exact ⟨a.edges_subset_edgeSet he, b.edges_subset_edgeSet (ee ▸ he)⟩

lemma both (ht : T.IsAcyclic) {P Q : V → Prop} {x y : V}
    (p : (within T P).Reachable x y) (q : (within T Q).Reachable x y) :
    (within T (fun u => P u ∧ Q u)).Reachable x y := by
  apply (common_path ht (within_le _ _) (within_le _ _) p q).mono
  exact fun _ _ e => ⟨e.1.1, ⟨e.1.2.1,e.2.2.1⟩, ⟨e.1.2.2,e.2.2.2⟩⟩

lemma reach_closed {G : SimpleGraph V} {x y : V} (h : G.Reachable x y)
    (P : V → Prop) (hx : P x) (step : ∀ u v, G.Adj u v → P u → P v) : P y := by
  have r := (G.reachable_iff_reflTransGen x y).mp h
  clear h
  induction r with
  | refl => exact hx
  | tail _ e ih => exact step _ _ e ih

/-- Two disjoint connected regions of a tree cannot both be traversed
by each of two other disjoint regions. -/
lemma no_rectangle (ht : T.IsAcyclic) {A B C D : V → Prop} {x y z w : V}
    (pa : (within T A).Reachable x z) (pb : (within T B).Reachable y w)
    (pc : (within T C).Reachable x y) (pd : (within T D).Reachable z w)
    (hx : A x) (hy : B y) (ab : ∀ v, A v → B v → False)
    (cd : ∀ v, C v → D v → False) : False := by
  let H := (within T A ⊔ within T B) ⊔ within T D
  have h : H ≤ T := sup_le (sup_le (within_le _ _) (within_le _ _)) (within_le _ _)
  have r : H.Reachable x y := by
    exact (pa.mono (le_sup_left.trans le_sup_left)).trans
      ((pd.mono le_sup_right).trans (pb.symm.mono (le_sup_right.trans le_sup_left)))
  apply ab y _ hy
  apply reach_closed (common_path ht (within_le _ _) h pc r) A hx
  intro u v e au
  rcases e.2 with (a | b) | d
  · exact a.2.2
  · exact (ab u au b.2.1).elim
  · exact (cd u e.1.2.1 d.2.1).elim

end Paths

/-- The six-taxon grid of Shutters, Vakati and Fernández-Baca.
The first three rows form the A chain and the last three form the B chain. -/
def grid : Fin 6 → Fin 5 → Fin 4 :=
  ![![0,0,2,2,0], ![0,0,0,0,2], ![2,2,0,0,1],
    ![1,3,1,3,0], ![1,1,1,1,3], ![3,1,3,1,1]]

theorem grid_incompatible : ¬ Compatible grid Finset.univ := by
  rintro ⟨m,T,t,L,ht,all⟩
  have h (i : Fin 5) := all i (Finset.mem_univ _)
  let R (i : Fin 5) (a : Fin 4) := fun v => L v i = a
  have r (x y : Fin 6) (i : Fin 5) (a : Fin 4)
      (hx : grid x i = a) (hy : grid y i = a) :
      (within T (R i a)).Reachable (t x) (t y) :=
    within_reach ((h i).2 a) (((h i).1 x).trans hx) (((h i).1 y).trans hy)
  let A := fun v => (R 0 0 v ∧ R 1 0 v) ∨ (R 2 0 v ∧ R 3 0 v)
  let B := fun v => (R 0 1 v ∧ R 2 1 v) ∨ (R 1 1 v ∧ R 3 1 v)
  have left (P Q : Fin m → Prop) : within T P ≤ within T (fun v => P v ∨ Q v) :=
    fun _ _ e => ⟨e.1,.inl e.2.1,.inl e.2.2⟩
  have right (P Q : Fin m → Prop) : within T Q ≤ within T (fun v => P v ∨ Q v) :=
    fun _ _ e => ⟨e.1,.inr e.2.1,.inr e.2.2⟩
  have pa : (within T A).Reachable (t 0) (t 2) :=
    ((both ht.isAcyclic (r 0 1 0 0 rfl rfl) (r 0 1 1 0 rfl rfl)).mono (left _ _)).trans
      ((both ht.isAcyclic (r 1 2 2 0 rfl rfl) (r 1 2 3 0 rfl rfl)).mono (right _ _))
  have pb : (within T B).Reachable (t 3) (t 5) :=
    ((both ht.isAcyclic (r 3 4 0 1 rfl rfl) (r 3 4 2 1 rfl rfl)).mono (left _ _)).trans
      ((both ht.isAcyclic (r 4 5 1 1 rfl rfl) (r 4 5 3 1 rfl rfl)).mono (right _ _))
  have ne : (0 : Fin 4) ≠ 1 := by decide
  refine no_rectangle ht.isAcyclic pa pb (r 0 3 4 0 rfl rfl) (r 2 5 4 1 rfl rfl)
    (.inl ⟨(h 0).1 0,(h 1).1 0⟩) (.inl ⟨(h 0).1 3,(h 2).1 3⟩) ?_ ?_
  · rintro v (a|a) (b|b)
    · exact ne (a.1.symm.trans b.1)
    · exact ne (a.2.symm.trans b.1)
    · exact ne (a.1.symm.trans b.2)
    · exact ne (a.2.symm.trans b.2)
  · exact fun _ a b => ne (a.symm.trans b)

section Certificates

/-- Parent edges always point towards a lower index, apart from the root. -/
def parentGraph (p : Fin 10 → Fin 10) : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel (fun u v => p u = v)

lemma parentStep {p : Fin 10 → Fin 10} (hp : ∀ i, i ≠ 0 → p i < i)
    (i : Fin 10) (hi : i ≠ 0) : (parentGraph p).Adj i (p i) :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨(hp i hi).ne', .inl rfl⟩

lemma parentReach {p : Fin 10 → Fin 10} (hp : ∀ i, i ≠ 0 → p i < i)
    (i : Fin 10) : (parentGraph p).Reachable i 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i; exact .rfl
    · exact (parentStep hp i hi).reachable.trans (ih (p i) (hp i hi))

lemma parentTree {p : Fin 10 → Fin 10} (h0 : p 0 = 0) (hp : ∀ i, i ≠ 0 → p i < i) :
    (parentGraph p).IsTree := by
  have c : (parentGraph p).Connected :=
    ⟨fun u v => (parentReach hp u).trans (parentReach hp v).symm⟩
  let f : Fin 9 → (parentGraph p).edgeSet :=
    fun i => ⟨s(i.succ, p i.succ), (mem_edgeSet _).mpr (parentStep hp _ i.succ_ne_zero)⟩
  have surj : Function.Surjective f := by
    have e (u : Fin 10) (hu : u ≠ 0) : ∃ i, (f i).val = s(u, p u) := by
      cases u using Fin.cases with
      | zero => exact (hu rfl).elim
      | succ i => exact ⟨i,rfl⟩
    rintro ⟨⟨u,v⟩,h⟩
    have adj := (SimpleGraph.fromRel_adj _ _ _).mp ((mem_edgeSet _).mp h)
    rcases adj with ⟨ne,eq|eq⟩
    · subst v
      obtain ⟨i,hi⟩ := e u (by intro hh; subst u; exact ne h0.symm)
      exact ⟨i,Subtype.ext hi⟩
    · subst u
      obtain ⟨i,hi⟩ := e v (by intro hh; subst v; exact ne h0)
      exact ⟨i,Subtype.ext (hi.trans Sym2.eq_swap)⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨c, Nat.le_antisymm ?_ c.card_vert_le_card_edgeSet_add_one⟩
  have le := Nat.card_le_card_of_surjective f surj
  rw [Nat.card_fin] at le ⊢
  exact Nat.succ_le_succ le

/-- A colour class is connected if every vertex except its earliest one
has its parent in that class. -/
lemma fibreReach {p : Fin 10 → Fin 10} (hp : ∀ i, i ≠ 0 → p i < i)
    (L : Fin 10 → Fin 4) (step : ∀ u v, v < u → L v = L u → L (p u) = L u)
    (a : Fin 4) (x y : {u | L u = a}) :
    ((parentGraph p).induce {u | L u = a}).Reachable x y := by
  have down (u v : {z | L z = a}) (lt : v.val < u.val) :
      ∃ w : {z | L z = a}, w.val < u.val ∧
        ((parentGraph p).induce {z | L z = a}).Adj u w := by
    have nz : u.val ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) lt)
    have he : L (p u.val) = a :=
      (step u.val v.val lt ((show L v.val = a from v.property).trans
        (show L u.val = a from u.property).symm)).trans u.property
    exact ⟨⟨p u.val, he⟩, hp _ nz, induce_adj.mpr (parentStep hp _ nz)⟩
  rcases lt_trichotomy x.val y.val with h | h | h
  · obtain ⟨w,hw,ha⟩ := down y x h
    exact (fibreReach hp L step a x w).trans ha.symm.reachable
  · exact (Subtype.ext h : x = y) ▸ SimpleGraph.Reachable.rfl
  · obtain ⟨w,hw,ha⟩ := down x y h
    exact ha.reachable.trans (fibreReach hp L step a w y)
termination_by x.val.val + y.val.val
decreasing_by all_goals simp only [Fin.lt_def] at *; all_goals omega

end Certificates

/-- Row d lists the parents of vertices 0 through 9 after omitting column d.
The first four vertices are internal. Vertices 4 through 9 are the taxa. -/
def parents : Fin 5 → Fin 10 → Fin 10 :=
  ![![0,0,1,1,0,2,2,0,3,3],
    ![0,0,1,0,0,2,2,3,3,1],
    ![0,0,0,1,2,2,1,0,3,3],
    ![0,0,0,0,2,2,1,3,3,1],
    ![0,0,0,1,2,2,0,3,3,1]]

/-- The five full labellings. The entry for the omitted character is ignored. -/
def lab : Fin 5 → Fin 10 → Fin 5 → Fin 4 :=
  ![![![0,0,1,0,0],![0,0,1,0,1],![0,0,0,0,1],![0,1,1,1,1],
      ![0,0,2,2,0],![0,0,0,0,2],![2,2,0,0,1],![1,3,1,3,0],![1,1,1,1,3],![3,1,3,1,1]],
    ![![0,0,0,1,0],![0,0,0,1,1],![0,0,0,0,1],![1,0,1,1,0],
      ![0,0,2,2,0],![0,0,0,0,2],![2,2,0,0,1],![1,3,1,3,0],![1,1,1,1,3],![3,1,3,1,1]],
    ![![1,0,0,0,0],![1,0,0,0,1],![0,0,0,0,0],![1,1,0,1,1],
      ![0,0,2,2,0],![0,0,0,0,2],![2,2,0,0,1],![1,3,1,3,0],![1,1,1,1,3],![3,1,3,1,1]],
    ![![0,1,0,0,0],![0,1,0,0,1],![0,0,0,0,0],![1,1,1,0,0],
      ![0,0,2,2,0],![0,0,0,0,2],![2,2,0,0,1],![1,3,1,3,0],![1,1,1,1,3],![3,1,3,1,1]],
    ![![0,0,0,0,0],![0,1,0,1,0],![0,0,0,0,0],![1,1,1,1,0],
      ![0,0,2,2,0],![0,0,0,0,2],![2,2,0,0,1],![1,3,1,3,0],![1,1,1,1,3],![3,1,3,1,1]]]

def rowMap : Fin 6 ↪ Fin 10 where
  toFun x := ⟨x.val + 4, by omega⟩
  inj' := by intro x y h; apply Fin.ext; exact Nat.add_right_cancel (congrArg Fin.val h)

lemma parent_ok : ∀ d : Fin 5, parents d 0 = 0 ∧
    ∀ i : Fin 10, i ≠ 0 → parents d i < i := by decide

lemma leaf_ok : ∀ (d i : Fin 5) (x : Fin 6), lab d (rowMap x) i = grid x i := by
  decide

set_option maxHeartbeats 2000000 in
lemma colour_ok : ∀ (d i : Fin 5), i ≠ d → ∀ (u v : Fin 10),
    v < u → lab d v i = lab d u i → lab d (parents d u) i = lab d u i := by
  decide

theorem grid_local : ∀ S : Finset (Fin 5), S.card ≤ 4 → Compatible grid S := by
  intro S hs
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin 5)).card by
      simpa using (show S.card < 5 from Nat.lt_succ_of_le hs))
  have hp := parent_ok d
  refine ⟨10,parentGraph (parents d),rowMap,lab d,parentTree hp.1 hp.2,?_⟩
  intro i hi
  have ne : i ≠ d := fun e => hd (e ▸ hi)
  exact ⟨leaf_ok d i, fun a => fibreReach hp.2 (fun v => lab d v i) (colour_ok d i ne) a⟩

/-- Sharpness of the proposed five-character threshold. -/
theorem lower_bound : ¬ Locality 4 :=
  fun h => grid_incompatible (h 6 5 grid grid_local)

section Reduction

/-- A minimal obstruction on the indicated subfamily. Its ambient table may
have other columns. Every one-column deletion must have a display. -/
def Critical {n k : ℕ} (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) : Prop :=
  ¬ Compatible C S ∧ ∀ i ∈ S, Compatible C (S.erase i)

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S U : Finset (Fin k)}

lemma Compatible.restrict (h : Compatible C S) (sub : U ⊆ S) : Compatible C U := by
  obtain ⟨m,T,t,L,tree,ok⟩ := h
  exact ⟨m,T,t,L,tree,fun i hi => ok i (sub hi)⟩

lemma Critical.smaller (h : Critical C S) (sub : U ⊆ S) (size : U.card < S.card) :
    Compatible C U := by
  obtain ⟨i,hi,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  exact (h.2 i hi).restrict (Finset.subset_erase.mpr ⟨sub,hu⟩)

theorem critical_subset (bad : ¬ Compatible C S) :
    ∃ U ⊆ S, Critical C U := by
  classical
  let F := S.powerset.filter (fun U => ¬ Compatible C U)
  have mem : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),bad⟩
  obtain ⟨U,hU,small⟩ := Finset.exists_min_image F Finset.card ⟨S,mem⟩
  obtain ⟨su,bu⟩ := Finset.mem_filter.mp hU
  have sub := Finset.mem_powerset.mp su
  refine ⟨U,sub,bu,?_⟩
  intro i hi
  by_contra fail
  exact (Finset.card_erase_lt_of_mem hi).not_ge (small (U.erase i)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i U).trans sub),fail⟩))

/-- Keep a fixed ambient index type by filling unselected columns with
copies of any one selected column. -/
lemma reindex {f : Fin k → Fin k} {U : Finset (Fin k)} :
    Compatible (fun x i => C x (f i)) U ↔ Compatible C (U.image f) := by
  constructor
  · rintro ⟨m,T,t,L,tree,ok⟩
    classical
    have ex (j : Fin k) (hj : j ∈ U.image f) : ∃ i ∈ U, f i = j := Finset.mem_image.mp hj
    let pick (j : Fin k) := if h : j ∈ U.image f then Classical.choose (ex j h) else j
    refine ⟨m,T,t,(fun v j => L v (pick j)),tree,?_⟩
    intro j hj
    have spec : pick j ∈ U ∧ f (pick j) = j := by
      simp only [pick, dif_pos hj]
      exact Classical.choose_spec (ex j hj)
    exact ⟨fun x => ((ok (pick j) spec.1).1 x).trans (congrArg (C x) spec.2),
      (ok (pick j) spec.1).2⟩
  · rintro ⟨m,T,t,L,tree,ok⟩
    exact ⟨m,T,t,(fun v i => L v (f i)),tree,
      fun i hi => ok (f i) (Finset.mem_image_of_mem _ hi)⟩

theorem locality_iff_critical (b : ℕ) : Locality b ↔
    ∀ (n k : ℕ) (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)), Critical C S → S.card ≤ b := by
  constructor
  · intro loc n k C S h
    by_contra! large
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le b) large)
    let f : Fin k → Fin k := fun i => if i ∈ S then i else j
    have mem (i : Fin k) : f i ∈ S := by
      by_cases hi : i ∈ S
      · simp [f,hi]
      · simpa [f,hi] using hj
    have data : ∀ U : Finset (Fin k), U.card ≤ b → Compatible (fun x i => C x (f i)) U := by
      intro U hu
      apply reindex.mpr
      exact h.smaller (Finset.image_subset_iff.mpr fun i _ => mem i)
        (lt_of_le_of_lt (Finset.card_image_le.trans hu) large)
    have total := (reindex (C := C) (f := f)).mp (loc _ _ _ data)
    apply h.1
    apply total.restrict
    intro i hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,if_pos hi⟩
  · intro bound n k C tests
    by_contra fail
    obtain ⟨U,_,h⟩ := critical_subset fail
    exact h.1 (tests U (bound n k C U h))

/-- Useful form of the omission count. If a subfamily is incompatible,
only columns in a fixed minimal obstruction can repair it by deletion. -/
lemma cover_repairs (bad : ¬ Compatible C S) (repairs : ∀ i ∈ U, Compatible C (S.erase i)) :
    ∃ W ⊆ S, Critical C W ∧ U ⊆ W := by
  obtain ⟨W,sub,h⟩ := critical_subset bad
  refine ⟨W,sub,h,?_⟩
  intro i hi
  by_contra missed
  exact h.1 ((repairs i hi).restrict (Finset.subset_erase.mpr ⟨sub,missed⟩))

/-- In a modified table, suppose omitting i works and a test of size b
already fails. Count repairs outside i. The failing test must contain i
and all these repairs. The test itself need not be minimal. -/
lemma count_other_repairs {i : Fin k} {b : ℕ} (hi : Compatible C (S.erase i))
    (outside : i ∉ U) (repairs : ∀ j ∈ U, Compatible C (S.erase j))
    (fail : ∃ W ⊆ S, W.card ≤ b ∧ ¬ Compatible C W) : U.card + 1 ≤ b := by
  obtain ⟨W,sub,small,bad⟩ := fail
  have included : insert i U ⊆ W := by
    intro j hj
    by_contra miss
    apply bad
    have ok : Compatible C (S.erase j) := by
      rcases Finset.mem_insert.mp hj with eq | h
      · exact eq.symm ▸ hi
      · exact repairs j h
    exact ok.restrict (Finset.subset_erase.mpr ⟨sub,miss⟩)
  rw [← Finset.card_insert_of_notMem outside]
  exact (Finset.card_le_card included).trans small

/-- This is just the arity consequence needed from the classification.
It is a hypothesis of the next lemma, not an axiom. -/
def FullArityAtFive : Prop :=
  ∀ (n k : ℕ) (D : Fin n → Fin k → Fin 4) (W : Finset (Fin k)), Critical D W →
    W.card = 5 → ∀ i ∈ W, ∀ a : Fin 4, ∃ x, D x i = a

/-- The sharpened count of at most three other omissions in Section 4.
The modified table has a missing label at i and fails a five-column test.
No grid classification or tree surgery is assumed implicitly. -/
lemma sharp_repair_count (arity : FullArityAtFive) {i : Fin k}
    (hi : Compatible C (S.erase i)) (missing : ∃ a, ∀ x, C x i ≠ a)
    (outside : i ∉ U) (repairs : ∀ j ∈ U, Compatible C (S.erase j))
    (fail : ∃ W ⊆ S, W.card ≤ 5 ∧ ¬ Compatible C W) : U.card ≤ 3 := by
  obtain ⟨W,sub,size,bad⟩ := fail
  obtain ⟨V,vs,h⟩ := critical_subset bad
  have iv : i ∈ V := by
    by_contra miss
    exact h.1 (hi.restrict (Finset.subset_erase.mpr ⟨vs.trans sub,miss⟩))
  have v5 : V.card ≤ 5 := (Finset.card_le_card vs).trans size
  have vne : V.card ≠ 5 := by
    intro eq
    obtain ⟨a,ha⟩ := missing
    obtain ⟨x,hx⟩ := arity n k C V h eq i iv a
    exact ha x hx
  have v4 : V.card ≤ 4 := by omega
  have count := count_other_repairs (b := 4) hi outside repairs ⟨V,vs.trans sub,v4,h.1⟩
  omega

end Reduction

end Bio.perfect_phylogeny_local_obstructions_four_states

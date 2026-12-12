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

section Leaf

open SimpleGraph

variable {m : ℕ} {T : SimpleGraph (Fin m)}

/-- Attach one new vertex, numbered zero, adjacent only to r. -/
def attachLeaf (T : SimpleGraph (Fin m)) (r : Fin m) : SimpleGraph (Fin (m+1)) :=
  T.map (Fin.succEmb m) ⊔ SimpleGraph.edge 0 r.succ

lemma attach_old {u v : Fin m} (r : Fin m) (h : T.Adj u v) :
    (attachLeaf T r).Adj u.succ v.succ :=
  Or.inl ((map_adj_apply (f := Fin.succEmb m)).mpr h)

lemma attach_new (r : Fin m) : (attachLeaf T r).Adj 0 r.succ :=
  Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩, r.succ_ne_zero.symm⟩)

lemma attach_tree (ht : T.IsTree) (r : Fin m) : (attachLeaf T r).IsTree := by
  let f : T →g attachLeaf T r := ⟨Fin.succ, fun {_ _} h => attach_old _ h⟩
  have reach (x : Fin (m+1)) : (attachLeaf T r).Reachable x r.succ := by
    cases x using Fin.cases with
    | zero => exact (attach_new r).reachable
    | succ i => exact (ht.connected.preconnected i r).map f
  have conn : (attachLeaf T r).Connected :=
    ⟨fun x y => (reach x).trans (reach y).symm⟩
  have hsize : (attachLeaf T r).edgeSet.ncard ≤ T.edgeSet.ncard + 1 := by
    unfold attachLeaf
    rw [edgeSet_sup, edgeSet_map, edgeSet_edge]
    apply (Set.ncard_union_le _ _).trans
    refine Nat.add_le_add (Set.ncard_image_le (Set.toFinite _)) ?_
    exact (Set.ncard_le_ncard Set.sdiff_subset).trans (le_of_eq (Set.ncard_singleton _))
  refine isTree_iff_connected_and_card.mpr ⟨conn,Nat.le_antisymm ?_
    conn.card_vert_le_card_edgeSet_add_one⟩
  have cnt := (isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_fin] at cnt ⊢
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hsize
  omega

lemma attach_class {P : Fin m → Prop} {Q : Fin (m+1) → Prop} {r : Fin m}
    (pc : (T.induce {z | P z}).Preconnected)
    (old : ∀ v, Q v.succ ↔ P v) (new : Q 0 → P r) :
    ((attachLeaf T r).induce {z | Q z}).Preconnected := by
  let f : (T.induce {z | P z}) →g ((attachLeaf T r).induce {z | Q z}) :=
    { toFun := fun u => ⟨u.val.succ,(old _).mpr u.property⟩
      map_rel' := fun {_ _} h => induce_adj.mpr (attach_old _ (induce_adj.mp h)) }
  have rep (u : {z | Q z}) : ∃ v : {z | P z},
      ((attachLeaf T r).induce {z | Q z}).Reachable u (f v) := by
    rcases u with ⟨u,hu⟩
    cases u using Fin.cases with
    | zero => exact ⟨⟨r,new hu⟩, (induce_adj.mpr (attach_new _)).reachable⟩
    | succ i => exact ⟨⟨i,(old i).mp hu⟩,.rfl⟩
  intro u v
  obtain ⟨x,hx⟩ := rep u
  obtain ⟨y,hy⟩ := rep v
  exact hx.trans (((pc x y).map f).trans hy.symm)

end Leaf

section Rows

variable {n k : ℕ} {C : Fin (n+1) → Fin k → Fin 4} {S : Finset (Fin k)}

/-- Discarding taxa preserves every display. -/
lemma project_rows {a b : ℕ} {D : Fin b → Fin k → Fin 4}
    (h : Compatible D S) (f : Fin a ↪ Fin b) : Compatible (fun x => D (f x)) S := by
  obtain ⟨m,T,t,L,tree,ok⟩ := h
  exact ⟨m,T,f.trans t,L,tree,fun i hi => ⟨fun x => (ok i hi).1 (f x),(ok i hi).2⟩⟩

def skipRow (x : Fin (n+1)) : Fin n ↪ Fin (n+1) := ⟨x.succAbove,Fin.succAbove_right_injective⟩

def newTaxa {m : ℕ} (x : Fin (n+1)) (t : Fin n ↪ Fin m) : Fin (n+1) ↪ Fin (m+1) where
  toFun := x.insertNth (α := fun _ => Fin (m+1)) 0 (fun i => (t i).succ)
  inj' := by
    intro a b
    cases a using Fin.succAboveCases x <;> cases b using Fin.succAboveCases x <;>
      simp [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact (Fin.succ_ne_zero _).symm

theorem restore_copy (x : Fin (n+1)) (y : Fin n)
    (eq : ∀ i ∈ S, C x i = C (x.succAbove y) i)
    (h : Compatible (fun z => C (x.succAbove z)) S) : Compatible C S := by
  obtain ⟨m,T,t,L,tree,ok⟩ := h
  let M : Fin (m+1) → Fin k → Fin 4 :=
    Fin.cases (motive := fun _ => Fin k → Fin 4) (L (t y)) L
  refine ⟨m+1,attachLeaf T (t y),newTaxa x t,M,attach_tree tree _,?_⟩
  intro i hi
  constructor
  · intro z
    change M (x.insertNth (α := fun _ => Fin (m+1)) 0 (fun j => (t j).succ) z) i = _
    cases z using Fin.succAboveCases x with
    | x =>
      rw [Fin.insertNth_apply_same]
      exact ((ok i hi).1 y).trans (eq i hi).symm
    | p j =>
      rw [Fin.insertNth_apply_succAbove]
      exact (ok i hi).1 j
  · intro a
    exact attach_class ((ok i hi).2 a) (fun v => Iff.rfl) (fun z => z)

end Rows

section Smallest

/-- An incompatible subfamily which becomes compatible on any smaller
row set. The column set is kept fixed as rows are reduced. -/
def TightRows {n k : ℕ} (D : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) : Prop :=
  ∀ (m : ℕ), m < n → ∀ e : Fin m ↪ Fin n, Compatible (fun x => D (e x)) S

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}

theorem Critical.min_rows (h : Critical C S) :
    ∃ m, ∃ e : Fin m ↪ Fin n, Critical (fun x => C (e x)) S ∧
      TightRows (fun x => C (e x)) S := by
  classical
  let P := fun m => ∃ e : Fin m ↪ Fin n, ¬ Compatible (fun x => C (e x)) S
  have ex : ∃ m, P m := ⟨n, Function.Embedding.refl _,h.1⟩
  obtain ⟨e,bad⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,e,⟨bad,fun i hi => project_rows (h.2 _ hi) e⟩,?_⟩
  intro m lt f
  by_contra fail
  exact Nat.find_min ex lt ⟨f.trans e,fail⟩

theorem TightRows.distinct (h : TightRows C S) (bad : ¬ Compatible C S) :
    Function.Injective (fun x => fun i : S => C x i) := by
  cases n with
  | zero => exact fun x => Fin.elim0 x
  | succ n =>
    intro x y eq
    by_contra ne
    obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq (Ne.symm ne)
    apply bad
    apply restore_copy x z _ (h n (Nat.lt_succ_self _) (skipRow x))
    intro i hi
    rw [hz]
    exact congrFun eq ⟨i,hi⟩

theorem TightRows.bound (h : TightRows C S) (bad : ¬ Compatible C S) :
    n ≤ 4 ^ S.card := by
  have le := Fintype.card_le_of_injective _ (h.distinct bad)
  simpa [Fintype.card_fun] using le

/-- A column whose partition is already represented can be restored by
permuting the labels of an existing column on the whole tree. -/
lemma Critical.no_relabelling (h : Critical C S) {i j : Fin k}
    (hi : i ∈ S) (hj : j ∈ S) (ne : j ≠ i) (σ : Fin 4 ≃ Fin 4) :
    ¬ ∀ x, C x i = σ (C x j) := by
  intro eq
  obtain ⟨m,T,t,L,tree,ok⟩ := h.2 i hi
  have oj := ok j (Finset.mem_erase.mpr ⟨ne,hj⟩)
  let M := fun v l => if l = i then σ (L v j) else L v l
  apply h.1
  refine ⟨m,T,t,M,tree,?_⟩
  intro l hl
  by_cases he : l = i
  · subst l
    constructor
    · intro x
      simpa [M,eq x] using congrArg σ (oj.1 x)
    · intro a
      have same : {v | M v i = a} = {v | L v j = σ.symm a} := by
        ext v
        simp only [Set.mem_ofPred_eq,M,if_pos rfl]
        exact σ.eq_symm_apply.symm
      rw [same]
      exact oj.2 _
  · have q := ok l (Finset.mem_erase.mpr ⟨he,hl⟩)
    refine ⟨fun x => (if_neg he).trans (q.1 x),fun a => ?_⟩
    have E : {v | M v l = a} = {v | L v l = a} := by
      ext v
      change (if l = i then σ (L v j) else L v l) = a ↔ _
      rw [if_neg he]
      rfl
    rw [E]
    exact q.2 a

theorem Critical.column_bound (h : Critical C S) : S.card ≤ 4 ^ n := by
  have inj : Function.Injective (fun i : S => fun x => C x i) := by
    intro i j hEq
    by_contra ne
    exact h.no_relabelling i.property j.property (fun e => ne (Subtype.ext e.symm))
      (Equiv.refl _) (fun x => congrFun hEq x)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

/-- The remaining upper bound can be tested on tables which are minimal
under deletion of either a taxon or a character. -/
def NoLargeCore : Prop :=
  ∀ (n k : ℕ) (D : Fin n → Fin k → Fin 4) (U : Finset (Fin k)),
    Critical D U → TightRows D U → 6 ≤ U.card → n ≤ 4 ^ U.card → U.card ≤ 4 ^ n → False

theorem upper_iff_noLargeCore : Locality 5 ↔ NoLargeCore := by
  rw [locality_iff_critical]
  constructor
  · intro b m l D U hc _ six _ _
    have le := b m l D U hc
    omega
  · intro core m l D U hc
    by_contra! six
    obtain ⟨j,e,crit,tight⟩ := hc.min_rows
    exact core j l (fun x => D (e x)) U crit tight six (tight.bound crit.1) crit.column_bound

end Smallest

theorem exact_iff_noLargeCore : (Locality 5 ∧ ¬ Locality 4) ↔ NoLargeCore :=
  ⟨fun h => upper_iff_noLargeCore.mp h.1, fun h => ⟨upper_iff_noLargeCore.mpr h,lower_bound⟩⟩

section Redundant

open SimpleGraph

variable {n k : ℕ} {D : Fin n → Fin k → Fin 4} {S : Finset (Fin k)} {i : Fin k}

/-- A state class containing only the new leaf causes no connectivity condition. -/
lemma onlyLeaf {m : ℕ} {Q : Fin (m+1) → Prop} (T : SimpleGraph (Fin (m+1)))
    (none : ∀ v : Fin m, ¬ Q v.succ) : (T.induce {z | Q z}).Preconnected := by
  have z (x : {v | Q v}) : x.val = 0 := by
    obtain ⟨x,hx⟩ := x
    cases x using Fin.cases with
    | zero => rfl
    | succ v => exact (none v hx).elim
  intro x y
  have e : x = y := Subtype.ext ((z x).trans (z y).symm)
  subst y
  exact .rfl

def moveTaxon {m : ℕ} (t : Fin n ↪ Fin m) (x : Fin n) : Fin n ↪ Fin (m+1) where
  toFun y := if y = x then 0 else (t y).succ
  inj' := by
    intro a b
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      simp [ha,hb]
    grind

/-- With at most one repeated label in column i, add a fresh pendant
copy of each taxon. Recolour i only on the new pendant vertices. -/
theorem restore_trivial_column (base : Compatible D (S.erase i))
    (a : Fin 4) (rare : ∀ x y, D x i = D y i → D x i ≠ a → x = y) : Compatible D S := by
  let P (U : Finset (Fin n)) := ∃ (m : ℕ) (T : SimpleGraph (Fin m))
    (t : Fin n ↪ Fin m) (L : Fin m → Fin k → Fin 4), T.IsTree ∧
    (∀ j ∈ S, ∀ b, (T.induce {v | L v j = b}).Preconnected) ∧
    (∀ j ∈ S, ∀ x, j ≠ i ∨ x ∈ U → L (t x) j = D x j) ∧
    (∀ z ∉ U, L (t z) i = a) ∧
    (∀ v, L v i = a ∨ ∃ x ∈ U, L v i = D x i)
  have build (U : Finset (Fin n)) : P U := by
    induction U using Finset.induction_on with
    | empty =>
      obtain ⟨m,T,t,L,ht,ok⟩ := base
      let M := fun v j => if j = i then a else L v j
      refine ⟨m,T,t,M,ht,?_,?_,fun _ _ => if_pos rfl,fun _ => .inl (if_pos rfl)⟩
      · intro j hj b
        by_cases he : j = i
        · subst j
          by_cases e : a = b
          · have univ : {v | M v i = b} = Set.univ := by ext; simp [M,e]
            rw [univ]
            intro x y
            let f : T →g T.induce Set.univ :=
              ⟨fun v => ⟨v,Set.mem_univ _⟩,fun {_ _} h => induce_adj.mpr h⟩
            exact (ht.connected.preconnected x.val y.val).map f
          · intro x
            exact (e ((show M x.val i = a from if_pos rfl).symm.trans x.property)).elim
        · have E : {v | M v j = b} = {v | L v j = b} := by ext; simp [M,he]
          rw [E]
          exact (ok j (Finset.mem_erase.mpr ⟨he,hj⟩)).2 b
      · intro j hj x hx
        have he : j ≠ i := hx.resolve_right (Finset.notMem_empty _)
        exact (if_neg he).trans ((ok j (Finset.mem_erase.mpr ⟨he,hj⟩)).1 x)
    | @insert x U hx ih =>
      obtain ⟨m,T,t,L,ht,pc,ok,unused,used⟩ := ih
      let M := Fin.cases (motive := fun _ : Fin (m+1) => Fin k → Fin 4) (D x) L
      refine ⟨m+1,attachLeaf T (t x),moveTaxon t x,M,attach_tree ht _,?_,?_,?_,?_⟩
      · intro j hj b
        by_cases new : D x j = b → L (t x) j = b
        · exact attach_class (pc j hj b) (fun v => Iff.rfl) new
        push Not at new
        obtain ⟨val,miss⟩ := new
        have eq : j = i := by
          by_contra ne
          exact miss ((ok j hj x (.inl ne)).trans val)
        subst j
        by_cases ha : D x i = a
        · exact (miss ((unused x hx).trans (ha.symm.trans val))).elim
        apply onlyLeaf
        intro v hv
        have hv' : L v i = D x i := (show L v i = b from hv).trans val.symm
        rcases used v with e | ⟨y,hy,e⟩
        · exact ha (hv'.symm.trans e)
        · exact hx ((rare x y (hv'.symm.trans e) ha).symm ▸ hy)
      · intro j hj y cond
        change M (if y = x then 0 else (t y).succ) j = _
        split
        · next e => subst y; rfl
        · next ne =>
          exact ok j hj y (cond.imp_right fun hy => (Finset.mem_insert.mp hy).resolve_left ne)
      · intro y hy
        have no : y ≠ x ∧ y ∉ U := by simpa using hy
        change M (if y = x then 0 else (t y).succ) i = a
        rw [if_neg no.1]
        exact unused y no.2
      · intro v
        cases v using Fin.cases with
        | zero => exact .inr ⟨x,Finset.mem_insert_self _ _,rfl⟩
        | succ v =>
          rcases used v with e | ⟨y,hy,e⟩
          · exact .inl e
          · exact .inr ⟨y,Finset.mem_insert_of_mem hy,e⟩
  obtain ⟨m,T,t,L,ht,pc,ok,_⟩ := build Finset.univ
  exact ⟨m,T,t,L,ht,fun j hj => ⟨fun x => ok j hj x (.inr (Finset.mem_univ _)),pc j hj⟩⟩


/-- Each column of a minimal obstruction has at least two nonsingleton states. -/
theorem Critical.two_large (h : Critical D S) (hi : i ∈ S) :
    ∃ x y z w, x ≠ y ∧ z ≠ w ∧ D x i = D y i ∧ D z i = D w i ∧ D x i ≠ D z i := by
  have other (a : Fin 4) : ∃ x y, D x i = D y i ∧ D x i ≠ a ∧ x ≠ y := by
    by_contra! no
    exact h.1 (restore_trivial_column (h.2 i hi) a no)
  obtain ⟨x,y,hxy,_,ne⟩ := other 0
  obtain ⟨z,w,hzw,nd,ne'⟩ := other (D x i)
  exact ⟨x,y,z,w,ne,ne',hxy,hzw,nd.symm⟩

end Redundant

section Minimal

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}

/-- Count incidences of observed states with their columns. -/
def usedLabels (C : Fin n → Fin k → Fin 4) : Finset (Fin k × Fin 4) :=
  Finset.univ.filter (fun ia => ∃ z, C z ia.1 = ia.2)

def Failure (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) : Prop :=
  ¬ Compatible C S ∧ ∀ U ⊆ S, U.card ≤ 5 → Compatible C U

/-- Columns are minimized first, then the number of rows, then the sum
of arities. The comparison at fixed S counts all ambient columns, which
is sufficient since a merger leaves the others unchanged. -/
structure First (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) : Prop where
  critical : Critical C S
  tight : TightRows C S
  large : 6 ≤ S.card
  minimal : ∀ D : Fin n → Fin k → Fin 4, Failure D S →
    (usedLabels C).card ≤ (usedLabels D).card
  lessRows : ∀ {l}, l < n → ∀ D : Fin l → Fin k → Fin 4, ¬ Failure D S

theorem first_of_failure (bad : Failure C S) :
    ∃ (m : ℕ) (D : Fin m → Fin k → Fin 4) (U : Finset (Fin k)), First D U := by
  classical
  let F := S.powerset.filter (fun U => ∃ (j : ℕ) (E : Fin j → Fin k → Fin 4), Failure E U)
  have mem : S ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (by rfl),n,C,bad⟩
  obtain ⟨U,hu,uc⟩ := Finset.exists_min_image F Finset.card ⟨S,mem⟩
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
  have er : ∃ j, ∃ E : Fin j → Fin k → Fin 4, Failure E U := (Finset.mem_filter.mp hu).2
  let m := Nat.find er
  let A (q : ℕ) := ∃ D : Fin m → Fin k → Fin 4, Failure D U ∧ (usedLabels D).card = q
  have ea : ∃ q, A q := by
    obtain ⟨D,hd⟩ := Nat.find_spec er
    exact ⟨_,D,hd,rfl⟩
  obtain ⟨D,hd,eq⟩ := Nat.find_spec ea
  refine ⟨m,D,U,⟨hd.1,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    by_contra b
    have ex : Failure D (U.erase i) :=
      ⟨b,fun W hW => hd.2 W (hW.trans (Finset.erase_subset i U))⟩
    exact (Finset.card_erase_lt_of_mem hi).not_ge (uc _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i U).trans sub),m,D,ex⟩))
  · intro j lt e
    by_contra b
    exact Nat.find_min er lt ⟨_,b,fun W hW le => project_rows (hd.2 W hW le) e⟩
  · by_contra! small
    exact hd.1 (hd.2 U (by rfl) (by omega))
  · intro E hE
    rw [eq]
    exact Nat.find_min' ea ⟨E,hE,rfl⟩
  · intro l lt E fail
    exact Nat.find_min er lt ⟨E,fail⟩

theorem locality_iff_no_first : Locality 5 ↔
    ∀ (n k : ℕ) (D : Fin n → Fin k → Fin 4) (U : Finset (Fin k)), ¬ First D U := by
  constructor
  · intro loc m l D U first
    have le := (locality_iff_critical 5).mp loc m l D U first.critical
    exact (show U.card < 6 from Nat.lt_succ_of_le le).not_ge first.large
  · intro none m l D tests
    by_contra fail
    obtain ⟨j,E,U,h⟩ := first_of_failure (S := Finset.univ) (C := D)
      ⟨fail,fun W _ => tests W⟩
    exact none j l E U h

end Minimal

section Singleton

open SimpleGraph

variable {m n k : ℕ} {T : SimpleGraph (Fin m)}
    {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}

/-- Two preconnected regions joined by an edge have preconnected union. -/
lemma join_regions {P Q R : Fin m → Prop}
    (p : (T.induce {v | P v}).Preconnected) (q : (T.induce {v | Q v}).Preconnected)
    (union : ∀ v, R v ↔ P v ∨ Q v)
    {u v : Fin m} (pu : P u) (qv : Q v) (edge : T.Adj u v) :
    (T.induce {z | R z}).Preconnected := by
  let left : T.induce {z | P z} →g T.induce {z | R z} :=
    { toFun := fun z => ⟨z.val,(union _).mpr (.inl z.property)⟩
      map_rel' := fun {_ _} h => induce_adj.mpr (induce_adj.mp h) }
  let right : T.induce {z | Q z} →g T.induce {z | R z} :=
    { toFun := fun z => ⟨z.val,(union _).mpr (.inr z.property)⟩
      map_rel' := fun {_ _} h => induce_adj.mpr (induce_adj.mp h) }
  have r (w : {z | R z}) : (T.induce {z | R z}).Reachable w (right ⟨v,qv⟩) := by
    rcases (union _).mp w.property with a | b
    · exact ((p ⟨w.val,a⟩ ⟨u,pu⟩).map left).trans (induce_adj.mpr edge).reachable
    · exact (q ⟨w.val,b⟩ ⟨v,qv⟩).map right
  exact fun x y => (r x).trans (r y).symm

/-- An unobserved label need not be used internally. Merge all vertices
of that colour into one adjacent colour if the colour occurs at all. -/
lemma remove_colour (ht : T.IsTree) (L : Fin m → Fin 4) (a : Fin 4)
    (pc : ∀ b, (T.induce {z | L z = b}).Preconnected)
    (non : ∃ v, L v ≠ a) :
    ∃ M : Fin m → Fin 4, (∀ v, L v ≠ a → M v = L v) ∧ (∀ v, M v ≠ a) ∧
      (∀ v, ∃ w, M v = L w) ∧
      ∀ b, (T.induce {z | M z = b}).Preconnected := by
  by_cases empty : ∀ v, L v ≠ a
  · exact ⟨L,fun _ _ => rfl,empty,fun v => ⟨v,rfl⟩,pc⟩
  push Not at empty
  obtain ⟨u,hu⟩ := empty
  obtain ⟨v,hv⟩ := non
  have cross : ∃ x y, L x = a ∧ L y ≠ a ∧ T.Adj x y := by
    by_contra! no
    apply hv
    apply reach_closed (ht.connected.preconnected u v) (fun z => L z = a) hu
    intro x y adj hx
    by_contra miss
    exact no x y hx miss adj
  obtain ⟨x,y,hx,hy,adj⟩ := cross
  let M := fun z => if L z = a then L y else L z
  have avoid (z : Fin m) : M z ≠ a := by
    unfold M
    split
    · exact hy
    · assumption
  refine ⟨M,fun z hz => if_neg hz,avoid,?_,?_⟩
  · intro v
    by_cases h : L v = a
    · exact ⟨y,if_pos h⟩
    · exact ⟨v,if_neg h⟩
  intro b
  by_cases eq : b = L y
  · subst b
    refine join_regions (pc a) (pc (L y)) ?_ hx rfl adj
    intro z
    by_cases h : L z = a <;> simp [M,h]
  by_cases ha : b = a
  · subst b
    exact fun z => (avoid _ z.property).elim
  have same : {z | M z = b} = {z | L z = b} := by
    ext z
    by_cases h : L z = a <;> simp [M,h,Ne.symm eq,Ne.symm ha]
  rw [same]
  exact pc _

/-- Change just one entry. -/
def alter (C : Fin n → Fin k → Fin 4) (x : Fin n) (i : Fin k) (b : Fin 4) :=
  fun z j => if z = x ∧ j = i then b else C z j

/-- The single taxon x is a state by itself at i. -/
def Alone (C : Fin n → Fin k → Fin 4) (x : Fin n) (i : Fin k) : Prop :=
  ∀ z, C z i = C x i → z = x

lemma restore_singleton {x : Fin n} {i : Fin k} {b : Fin 4}
    (hi : i ∈ S) (single : Alone C x i) (ne : b ≠ C x i)
    (h : Compatible (alter C x i b) S) : Compatible C S := by
  obtain ⟨m,T,t,L,ht,ok⟩ := h
  have occurs (z : Fin n) : L (t z) i ≠ C x i := by
    rw [(ok i hi).1]
    by_cases e : z = x
    · simpa [alter,e] using ne
    · simpa [alter,e] using (mt (single z) e)
  obtain ⟨F,old,avoid,_,pc⟩ := remove_colour ht (fun v => L v i) (C x i)
    ((ok i hi).2) ⟨t x,occurs x⟩
  let K := fun v j => if j = i then F v else L v j
  let M := Fin.cases (motive := fun _ : Fin (m+1) => Fin k → Fin 4) (C x) K
  refine ⟨m+1,attachLeaf T (t x),moveTaxon t x,M,attach_tree ht _,?_⟩
  intro j hj
  constructor
  · intro z
    change M (if z = x then 0 else (t z).succ) j = _
    split
    · next e => subst z; rfl
    · next e =>
      change K (t z) j = _
      have hz : L (t z) j = C z j := ((ok j hj).1 z).trans (if_neg (fun h => e h.1))
      by_cases ij : j = i
      · subst j
        exact (if_pos rfl).trans ((old _ (occurs z)).trans hz)
      · exact (if_neg ij).trans hz
  · intro a
    by_cases ij : j = i
    · subst j
      by_cases eq : C x i = a
      · subst a
        apply onlyLeaf
        intro v
        change K v i ≠ C x i
        simpa [K] using avoid v
      · apply attach_class (pc a)
        · intro v
          change K v i = a ↔ _
          simp [K]
        · exact fun he => (eq he).elim
    · apply attach_class ((ok j hj).2 a)
      · intro v
        change K v j = a ↔ _
        simp [K,ij]
      · intro he
        exact ((ok j hj).1 x).trans (by simpa [alter,ij] using (show C x j = a from he))

end Singleton

section Merger

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S U : Finset (Fin k)}
  {i : Fin k} {x : Fin n} {b : Fin 4}

lemma alter_saves (single : Alone C x i) (ne : b ≠ C x i) (obs : ∃ y, C y i = b) :
    usedLabels (alter C x i b) ⊂ usedLabels C ∧ ∀ z, alter C x i b z i ≠ C x i := by
  have miss (z) : alter C x i b z i ≠ C x i := by
    by_cases eq : z = x
    · simpa [alter,eq] using ne
    · simpa [alter,eq] using (mt (single z) eq)
  refine ⟨⟨?_,?_⟩,miss⟩
  · rintro ⟨j,a⟩ h
    obtain ⟨z,hz⟩ := (Finset.mem_filter.mp h).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change alter C x i b z j = a at hz
    unfold alter at hz
    split at hz
    · next he =>
      obtain ⟨y,hy⟩ := obs
      exact ⟨y,(congrArg (C y) he.2).trans (hy.trans hz)⟩
    · exact ⟨z,hz⟩
  · intro sub
    have h : (i,C x i) ∈ usedLabels C := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,x,rfl⟩
    obtain ⟨z,hz⟩ := (Finset.mem_filter.mp (sub h)).2
    exact miss z hz

lemma First.merger_test (first : First C S) (hi : i ∈ S)
    (single : Alone C x i) (ne : b ≠ C x i) (obs : ∃ y, C y i = b) :
    Compatible (alter C x i b) (S.erase i) ∧
    ∃ W ⊆ S, W.card ≤ 5 ∧ ¬ Compatible (alter C x i b) W := by
  constructor
  · obtain ⟨m,T,t,L,ht,ok⟩ := first.critical.2 i hi
    refine ⟨m,T,t,L,ht,?_⟩
    intro j hj
    refine ⟨fun z => ((ok j hj).1 z).trans ?_,(ok j hj).2⟩
    exact (if_neg (fun q => (Finset.mem_erase.mp hj).1 q.2)).symm
  · by_contra! tests
    have fail : Failure (alter C x i b) S :=
      ⟨fun h => first.critical.1 (restore_singleton hi single ne h),tests⟩
    exact (Finset.card_lt_card (alter_saves single ne obs).1).not_ge (first.minimal _ fail)

/-- A fixed merger of a singleton into an existing different state works
for at most four omissions outside the altered column. -/
theorem First.four_omissions (first : First C S) (hi : i ∈ S)
    (single : Alone C x i) (ne : b ≠ C x i) (obs : ∃ y, C y i = b)
    (outside : i ∉ U) (repairs : ∀ j ∈ U, Compatible (alter C x i b) (S.erase j)) :
    U.card ≤ 4 := by
  obtain ⟨ok,test⟩ := first.merger_test hi single ne obs
  have le := count_other_repairs ok outside repairs test
  omega

/-- If every minimal five-column obstruction has full arity, the same
merger works for at most three omissions. -/
theorem First.three_omissions (first : First C S) (arity : FullArityAtFive)
    (hi : i ∈ S) (single : Alone C x i) (ne : b ≠ C x i) (obs : ∃ y, C y i = b)
    (outside : i ∉ U) (repairs : ∀ j ∈ U, Compatible (alter C x i b) (S.erase j)) :
    U.card ≤ 3 := by
  obtain ⟨ok,test⟩ := first.merger_test hi single ne obs
  exact sharp_repair_count arity ok ⟨C x i,(alter_saves single ne obs).2⟩ outside repairs test

end Merger

theorem exact_iff_no_first : (Locality 5 ∧ ¬ Locality 4) ↔
    ∀ (n k : ℕ) (D : Fin n → Fin k → Fin 4) (U : Finset (Fin k)), ¬ First D U :=
  ⟨fun h => locality_iff_no_first.mp h.1, fun h => ⟨locality_iff_no_first.mpr h,lower_bound⟩⟩

section Helly

open SimpleGraph

variable {V ι : Type} {T : SimpleGraph V}

def Region (T : SimpleGraph V) (P : V → Prop) : Prop :=
  ∀ x y, P x → P y → (within T P).Reachable x y

lemma intersect_regions (ht : T.IsAcyclic) {P Q : V → Prop}
    (p : Region T P) (q : Region T Q) : Region T (fun v => P v ∧ Q v) :=
  fun x y u v => both ht (p x y u.1 v.1) (q x y u.2 v.2)

lemma helly_three (ht : T.IsAcyclic) {P Q R : V → Prop}
    (p : Region T P) (q : Region T Q) (r : Region T R)
    (pq : ∃ v, P v ∧ Q v) (pr : ∃ v, P v ∧ R v) (qr : ∃ v, Q v ∧ R v) :
    ∃ v, P v ∧ Q v ∧ R v := by
  obtain ⟨x,px,qx⟩ := pq
  obtain ⟨y,py,ry⟩ := pr
  obtain ⟨z,qz,rz⟩ := qr
  by_contra! no
  have a : (within T Q ⊔ within T R).Reachable x y :=
    ((q x z qx qz).mono le_sup_left).trans ((r z y rz ry).mono le_sup_right)
  have b := common_path ht (within_le T P) (sup_le (within_le T Q) (within_le T R))
    (p x y px py) a
  apply no y py _ ry
  apply reach_closed b Q qx
  intro u v e qu
  rcases e.2 with eq | er
  · exact eq.2.2
  · exact (no u e.1.2.1 qu er.2.1).elim

lemma family_region (ht : T.IsTree) (L : ι → V → Prop) (U : Finset ι)
    (pc : ∀ i ∈ U, Region T (L i)) :
    Region T (fun v => ∀ i ∈ U, L i v) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro x y _ _
    apply (ht.connected.preconnected x y).mono
    exact fun _ _ h => ⟨h,by simp,by simp⟩
  | @insert i U _ ih =>
    have c := intersect_regions ht.isAcyclic (pc i (Finset.mem_insert_self i U))
      (ih fun j hj => pc j (Finset.mem_insert_of_mem hj))
    have eq : (fun v => ∀ j ∈ insert i U, L j v) = (fun v => L i v ∧ ∀ j ∈ U, L j v) :=
      by funext v; simp
    rw [eq]
    exact c

/-- Finite Helly theorem for connected regions of a tree. A self-pair
in the hypothesis asserts that its region is nonempty. -/
theorem tree_helly (ht : T.IsTree) (L : ι → V → Prop) (U : Finset ι)
    (pc : ∀ i ∈ U, Region T (L i))
    (meet : ∀ i ∈ U, ∀ j ∈ U, ∃ v, L i v ∧ L j v) :
    ∃ v, ∀ i ∈ U, L i v := by
  classical
  revert pc meet
  refine Finset.strongInductionOn U ?_
  intro W ih pc meet
  -- local family
  have worked : ∃ v, ∀ i ∈ W, L i v := by
    by_cases he : W.Nonempty
    · obtain ⟨i,hi⟩ := he
      by_cases more : (W.erase i).Nonempty
      · obtain ⟨j,hj⟩ := more
        obtain ⟨ne,hju⟩ := Finset.mem_erase.mp hj
        have aux (l) (hl : l ∈ W) : ∃ v, ∀ k ∈ W.erase l, L k v :=
          ih _ (Finset.erase_ssubset hl) (fun k hk => pc k (Finset.mem_erase.mp hk).2)
            (fun k hk m hm => meet k (Finset.mem_erase.mp hk).2 m (Finset.mem_erase.mp hm).2)
        obtain ⟨x,hx⟩ := aux i hi
        obtain ⟨y,hy⟩ := aux j hju
        let W2 := (W.erase i).erase j
        have sub : W2 ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have rwg := family_region ht L W2 (fun l hl => pc l (sub hl))
        obtain ⟨z,zi,zj,zw⟩ := helly_three ht.isAcyclic (pc i hi) (pc j hju) rwg
          (meet i hi j hju)
          ⟨y,hy i (Finset.mem_erase.mpr ⟨ne.symm,hi⟩),
            fun l hl => hy l (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1,sub hl⟩)⟩
          ⟨x,hx j hj,fun l hl => hx l (Finset.mem_erase.mp hl).2⟩
        refine ⟨z,?_⟩
        intro l hl
        by_cases li : l = i
        · exact li.symm ▸ zi
        by_cases lj : l = j
        · exact lj.symm ▸ zj
        exact zw l (Finset.mem_erase.mpr ⟨lj,Finset.mem_erase.mpr ⟨li,hl⟩⟩)
      · obtain ⟨x,hx,_⟩ := meet i hi i hi
        refine ⟨x,?_⟩
        intro j hj
        have e : j = i := by
          by_contra ne
          exact more ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩⟩
        exact e.symm ▸ hx
    · obtain ⟨x⟩ := ht.connected.nonempty
      exact ⟨x,fun j hj => (he ⟨j,hj⟩).elim⟩

  exact worked

end Helly

section Changes

open SimpleGraph

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {x : Fin n} {i : Fin k} {b : Fin 4}

/-- A proposed row that is observed on every pair extends any display.
Move the original taxon to a new leaf at the Helly point. -/
lemma compatible_change (ok : Compatible C S)
    (observed : ∀ j ∈ S, ∀ l ∈ S, ∃ y, C y j = alter C x i b x j ∧
      C y l = alter C x i b x l) : Compatible (alter C x i b) S := by
  obtain ⟨m,T,t,L,ht,h⟩ := ok
  let P := fun j v => L v j = alter C x i b x j
  have regions (j) (hj : j ∈ S) : Region T (P j) :=
    fun _ _ u v => within_reach ((h j hj).2 _) u v
  have meet (j) (hj : j ∈ S) (l) (hl : l ∈ S) : ∃ v, P j v ∧ P l v := by
    obtain ⟨y,yj,yl⟩ := observed j hj l hl
    exact ⟨t y,((h j hj).1 y).trans yj,((h l hl).1 y).trans yl⟩
  obtain ⟨r,hr⟩ := tree_helly ht P S regions meet
  let M := Fin.cases (motive := fun _ : Fin (m+1) => Fin k → Fin 4) (L r) L
  refine ⟨m+1,attachLeaf T r,moveTaxon t x,M,attach_tree ht _,?_⟩
  intro j hj
  constructor
  · intro y
    change M (if y = x then 0 else (t y).succ) j = _
    split
    · next e => subst y; exact hr j hj
    · next e => exact ((h j hj).1 y).trans (if_neg (fun q => e q.1)).symm
  · intro a
    exact attach_class ((h j hj).2 a) (fun _ => Iff.rfl) (fun z => z)



/-- Common hypotheses for a first failure of five-locality and for a
minimal five-column obstruction with a missing label. -/
structure AnchorCore (D : Fin n → Fin k → Fin 4) (U : Finset (Fin k)) : Prop where
  critical : Critical D U
  tight : TightRows D U
  large : 5 ≤ U.card
  reject : ∀ {j}, j ∈ U → ∀ {y a}, Alone D y j → a ≠ D y j → (∃ w, D w j = a) →
    ∃ W ⊆ U, W.card < U.card ∧ ¬ Compatible (alter D y j a) W

theorem First.anchor (h : First C S) : AnchorCore C S := by
  have big := h.large
  refine ⟨h.critical,h.tight,by omega,?_⟩
  intro j hj y a lone ne present
  obtain ⟨_,W,sub,small,bad⟩ := h.merger_test hj lone ne present
  exact ⟨W,sub,by omega,bad⟩

theorem First.small_test (first : First C S) {U : Finset (Fin k)}
    (sub : U ⊆ S) (size : U.card ≤ 5) : Compatible C U :=
  first.critical.smaller sub (lt_of_le_of_lt size first.large)

/-- A singleton row cannot move into a different observed state while
preserving all the observed pairs. -/
theorem AnchorCore.singleton_gap (first : AnchorCore C S) (hi : i ∈ S)
    (single : Alone C x i) (ne : b ≠ C x i) (obs : ∃ y, C y i = b) :
    ∃ j ∈ S, j ≠ i ∧ ∀ y, C y i = b → C y j ≠ C x j := by
  by_contra! found
  obtain ⟨W,sub,size,bad⟩ := first.reject hi single ne obs
  apply bad
  apply compatible_change (first.critical.smaller sub size)
  intro j hj l hl
  by_cases ji : j = i
  · subst j
    by_cases li : l = i
    · subst l
      obtain ⟨y,hy⟩ := obs
      exact ⟨y,by simp [alter,hy],by simp [alter,hy]⟩
    obtain ⟨y,yi,yl⟩ := found l (sub hl) li
    exact ⟨y,by simp [alter,yi],by simp [alter,li,yl]⟩
  by_cases li : l = i
  · subst l
    obtain ⟨y,yi,yj⟩ := found j (sub hj) ji
    exact ⟨y,by simp [alter,ji,yj],by simp [alter,yi]⟩
  exact ⟨x,by simp [alter,ji],by simp [alter,li]⟩

theorem AnchorCore.singleton_differs_elsewhere (first : AnchorCore C S) (hi : i ∈ S)
    (single : Alone C x i) {y : Fin n} (ne : y ≠ x) :
    ∃ j ∈ S, j ≠ i ∧ C y j ≠ C x j := by
  obtain ⟨j,hj,ji,gap⟩ := first.singleton_gap hi single
    (show C y i ≠ C x i from mt (single y) ne) ⟨y,rfl⟩
  exact ⟨j,hj,ji,gap y rfl⟩

end Changes

section Normalise

open SimpleGraph

variable {n m k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i : Fin k} {x : Fin n} {b : Fin 4}

/-- Remove all unused states of one character, preserving its observed
labels. Each removal only reuses labels already on the tree. -/
lemma normalise_column {T : SimpleGraph (Fin m)} (ht : T.IsTree)
    (p : Fin n → Fin m) (x : Fin n) (L : Fin m → Fin 4)
    (pc : ∀ a, (T.induce {v | L v = a}).Preconnected) :
    ∃ M : Fin m → Fin 4, (∀ z, M (p z) = L (p z)) ∧
      (∀ v, ∃ z, M v = L (p z)) ∧ (∀ a, (T.induce {v | M v = a}).Preconnected) ∧
      ∀ v z, L v = L (p z) → M v = L v := by
  let U := Finset.univ.filter fun a => ∀ z, L (p z) ≠ a
  have aux (W : Finset (Fin 4)) (sub : W ⊆ U) :
      ∃ N : Fin m → Fin 4, (∀ z, N (p z) = L (p z)) ∧
        (∀ v, N v ∉ W) ∧ (∀ a, (T.induce {v | N v = a}).Preconnected) ∧
        ∀ v z, L v = L (p z) → N v = L v := by
    induction W using Finset.induction_on with
    | empty => exact ⟨L,fun _ => rfl,fun _ => Finset.notMem_empty _,pc,fun _ _ _ => rfl⟩
    | @insert a W _ ih =>
      obtain ⟨N,ok,avoid,reg,stay⟩ := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
      have ne (z) : N (p z) ≠ a := by
        rw [ok]
        exact (Finset.mem_filter.mp (sub (Finset.mem_insert_self a W))).2 z
      obtain ⟨F,preserve,nf,ran,rf⟩ := remove_colour ht N a reg ⟨p x,ne x⟩
      refine ⟨F,fun z => (preserve _ (ne z)).trans (ok z),?_,rf,
        fun v z eq => (preserve v (by rw [stay v z eq,eq,← ok z]; exact ne z)).trans (stay v z eq)⟩
      intro v mem
      rcases Finset.mem_insert.mp mem with eq | rest
      · exact nf v eq
      obtain ⟨w,hw⟩ := ran v
      exact avoid w (hw ▸ rest)
  obtain ⟨M,ok,avoid,reg,stay⟩ := aux U (by rfl)
  refine ⟨M,ok,?_,reg,stay⟩
  intro v
  by_contra! no
  exact avoid v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z => (no z).symm⟩)

/-- In any display a singleton state may be absorbed into some other
observed state, leaving every other observed entry unchanged. -/
lemma can_absorb (h : Compatible C S) (hi : i ∈ S)
    (single : Alone C x i) (other : ∃ y, C y i ≠ C x i) :
    ∃ b, b ≠ C x i ∧ (∃ y, C y i = b) ∧ Compatible (alter C x i b) S := by
  obtain ⟨m,T,p,L,ht,ok⟩ := h
  obtain ⟨M,mo,mr,mc,_⟩ := normalise_column ht p x (fun v => L v i) (ok i hi).2
  have data (z) : M (p z) = C z i := (mo z).trans ((ok i hi).1 z)
  obtain ⟨y,hy⟩ := other
  obtain ⟨F,preserve,avoid,ran,pc⟩ := remove_colour ht M (C x i) mc
    ⟨p y,by rw [data]; exact hy⟩
  obtain ⟨v,hv⟩ := ran (p x)
  obtain ⟨z,hz⟩ := mr v
  refine ⟨F (p x),avoid _,⟨z,((ok i hi).1 z).symm.trans (hv.trans hz).symm⟩,?_⟩
  let K := fun w j => if j = i then F w else L w j
  refine ⟨m,T,p,K,ht,?_⟩
  intro j hj
  by_cases ij : j = i
  · subst j
    constructor
    · intro u
      by_cases ux : u = x
      · subst u; simp [K,alter]
      have ne : M (p u) ≠ C x i := by rw [data]; exact mt (single u) ux
      simpa [K,alter,ux] using (preserve _ ne).trans (data u)
    · intro a
      have eq : {w | K w i = a} = {w | F w = a} := by ext; simp [K]
      rw [eq]
      exact pc a
  · constructor
    · intro u
      simpa [K,alter,ij] using (ok j hj).1 u
    · intro a
      have eq : {w | K w j = a} = {w | L w j = a} := by ext; simp [K,ij]
      rw [eq]
      exact (ok j hj).2 a

end Normalise

section Count

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i : Fin k} {x : Fin n}

/-- A covering count, allowing an omission to permit several mergers. -/
lemma First.count_destinations (first : First C S) (hi : i ∈ S) (single : Alone C x i)
    (B : Finset (Fin 4)) (lim : ℕ) (limit : lim = 4 ∨ (lim = 3 ∧ FullArityAtFive))
    (cover : ∀ j ∈ S.erase i, ∃ b ∈ B, b ≠ C x i ∧ (∃ y, C y i = b) ∧
      Compatible (alter C x i b) (S.erase j)) : S.card ≤ B.card * lim + 1 := by
  classical
  let R := fun b => (S.erase i).filter (fun j => b ≠ C x i ∧ (∃ y, C y i = b) ∧
    Compatible (alter C x i b) (S.erase j))
  have cap (b : Fin 4) : (R b).card ≤ lim := by
    by_cases ex : (R b).Nonempty
    · obtain ⟨j,hj⟩ := ex
      obtain ⟨ne,obs,_⟩ := (Finset.mem_filter.mp hj).2
      have no : i ∉ R b := fun h => Finset.notMem_erase i S (Finset.mem_filter.mp h).1
      have good : ∀ l ∈ R b, Compatible (alter C x i b) (S.erase l) :=
        fun _ h => (Finset.mem_filter.mp h).2.2.2
      rcases limit with rfl | ⟨rfl,arity⟩
      · exact first.four_omissions hi single ne obs no good
      · exact first.three_omissions arity hi single ne obs no good
    · simp [Finset.not_nonempty_iff_eq_empty.mp ex]
  have sub : S.erase i ⊆ B.biUnion R := by
    intro j hj
    obtain ⟨b,hb,ok⟩ := cover j hj
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨hj,ok⟩⟩
  have total := ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans
    (Finset.sum_le_card_nsmul B (fun b => (R b).card) lim (fun b _ => cap b))
  rw [Finset.card_erase_of_mem hi, smul_eq_mul] at total
  omega

theorem First.singleton_bound (first : First C S) (hi : i ∈ S) (single : Alone C x i) :
    S.card ≤ 13 ∧ (FullArityAtFive → S.card ≤ 10) := by
  let B := (Finset.univ : Finset (Fin 4)).erase (C x i)
  have size : B.card = 3 := by simp [B]
  have cover (j) (hj : j ∈ S.erase i) : ∃ b ∈ B, b ≠ C x i ∧ (∃ y, C y i = b) ∧
      Compatible (alter C x i b) (S.erase j) := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    obtain ⟨u,v,_,_,uv,_⟩ := first.critical.two_large hi
    have other : ∃ z, C z i ≠ C x i := by
      by_contra! all
      exact uv ((single u (all u)).trans (single v (all v)).symm)
    obtain ⟨b,nb,obs,hb⟩ := can_absorb (first.critical.2 j mem)
      (Finset.mem_erase.mpr ⟨ne.symm,hi⟩) single other
    exact ⟨b,Finset.mem_erase.mpr ⟨nb,Finset.mem_univ _⟩,nb,obs,hb⟩
  constructor
  · simpa [size] using first.count_destinations hi single B 4 (.inl rfl) cover
  · intro arity
    simpa [size] using first.count_destinations hi single B 3 (.inr ⟨rfl,arity⟩) cover

end Count

section TwoDestinations

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i : Fin k} {x y : Fin n}

/-- When x and y are both singletons, absorb x without using y as a
destination. Remove both colours in the extension, then restore y on a leaf. -/
lemma absorb_avoiding (ok : Compatible C S) (hi : i ∈ S)
    (sx : Alone C x i) (sy : Alone C y i) (xy : x ≠ y)
    (other : ∃ u, C u i ≠ C x i ∧ C u i ≠ C y i) :
    ∃ b, b ≠ C x i ∧ b ≠ C y i ∧ (∃ z, C z i = b) ∧ Compatible (alter C x i b) S := by
  obtain ⟨m,T,p,L,ht,h⟩ := ok
  obtain ⟨u,ux,uy⟩ := other
  obtain ⟨M,mo,mr,mc,_⟩ := normalise_column ht p x (fun v => L v i) (h i hi).2
  have data (z) : M (p z) = C z i := (mo z).trans ((h i hi).1 z)
  obtain ⟨N,keepY,ny,rn,pc⟩ := remove_colour ht M (C y i) mc
    ⟨p u,by rw [data]; exact uy⟩
  have nu : N (p u) = C u i := (keepY _ (by rw [data]; exact uy)).trans (data _)
  obtain ⟨F,keepX,nx,rf,fc⟩ := remove_colour ht N (C x i) pc
    ⟨p u,by rw [nu]; exact ux⟩
  have fy (v) : F v ≠ C y i := by
    obtain ⟨w,e⟩ := rf v
    exact e.symm ▸ ny w
  let b := F (p x)
  let d := F (p y)
  have obs : ∃ z, C z i = b := by
    obtain ⟨v,e⟩ := rf (p x)
    obtain ⟨w,e'⟩ := rn v
    obtain ⟨z,e''⟩ := mr w
    exact ⟨z,((h i hi).1 z).symm.trans (e.trans (e'.trans e'')).symm⟩
  refine ⟨b,nx _,fy _,obs,?_⟩
  let D := alter C x i b
  have dy : D y i = C y i := by simp [D,alter,xy.symm]
  have single : Alone D y i := by
    intro z hz
    rw [dy] at hz
    by_cases zx : z = x
    · subst z
      exact (fy (p x) (by simpa [D,alter,b] using hz)).elim
    apply sy
    simpa [D,alter,zx] using hz
  have dn : d ≠ D y i := by rw [dy]; exact fy _
  apply restore_singleton hi single dn
  let K := fun v j => if j = i then F v else L v j
  refine ⟨m,T,p,K,ht,?_⟩
  intro j hj
  by_cases ji : j = i
  · subst j
    constructor
    · intro z
      by_cases zy : z = y
      · subst z; simp [K,alter,d]
      by_cases zx : z = x
      · subst z; simp [K,D,alter,b,xy]
      have vz : N (p z) = C z i := (keepY _ (by rw [data]; exact mt (sy z) zy)).trans (data _)
      have fz := (keepX (p z) (by rw [vz]; exact mt (sx z) zx)).trans vz
      simpa [K,alter,D,zx,zy] using fz
    · intro a
      have e : {v | K v i = a} = {v | F v = a} := by ext; simp [K]
      rw [e]
      exact fc a
  · constructor
    · intro z
      simpa [K,alter,D,ji] using (h j hj).1 z
    · intro a
      have e : {v | K v j = a} = {v | L v j = a} := by ext; simp [K,ji]
      rw [e]
      exact (h j hj).2 a

/-- If a second label is unused or occurs only once, only two possible
merger destinations need to be counted. -/
theorem First.two_destinations (first : First C S) (hi : i ∈ S)
    (single : Alone C x i) {d : Fin 4} (dx : d ≠ C x i)
    (rare : ∀ u v, C u i = d → C v i = d → u = v) :
    S.card ≤ 9 ∧ (FullArityAtFive → S.card ≤ 7) := by
  let B := ((Finset.univ : Finset (Fin 4)).erase (C x i)).erase d
  have dmem : d ∈ (Finset.univ : Finset (Fin 4)).erase (C x i) :=
    Finset.mem_erase.mpr ⟨dx,Finset.mem_univ _⟩
  have size : B.card = 2 := by
    unfold B
    rw [Finset.card_erase_of_mem dmem]
    simp
  obtain ⟨u,v,_,_,uv,_,same,_⟩ := first.critical.two_large hi
  have ux : C u i ≠ C x i := fun e =>
    uv ((single u e).trans (single v (same.symm.trans e)).symm)
  have ud : C u i ≠ d := fun e => uv (rare u v e (same.symm.trans e))
  have cover (j) (hj : j ∈ S.erase i) : ∃ b ∈ B, b ≠ C x i ∧
      (∃ z, C z i = b) ∧ Compatible (alter C x i b) (S.erase j) := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    have ok := first.critical.2 j mem
    have retain := Finset.mem_erase.mpr ⟨ne.symm,hi⟩
    have good (b : Fin 4) (bx : b ≠ C x i) (bd : b ≠ d) : b ∈ B :=
      Finset.mem_erase.mpr ⟨bd,Finset.mem_erase.mpr ⟨bx,Finset.mem_univ _⟩⟩
    by_cases yes : ∃ y, C y i = d
    · obtain ⟨y,hy⟩ := yes
      have sy : Alone C y i := fun z hz => rare z y (hz.trans hy) hy
      have xy : x ≠ y := fun h => dx (hy.symm.trans (congrArg (fun z => C z i) h.symm))
      obtain ⟨b,bx,by',obs,hb⟩ := absorb_avoiding ok retain single sy xy
        ⟨u,ux,by rw [hy]; exact ud⟩
      exact ⟨b,good b bx (by rw [← hy]; exact by'),bx,obs,hb⟩
    obtain ⟨b,bx,obs,hb⟩ := can_absorb ok retain single ⟨u,ux⟩
    have bd : b ≠ d := by intro e; subst b; exact yes obs
    exact ⟨b,good b bx bd,bx,obs,hb⟩
  constructor
  · simpa [size] using first.count_destinations hi single B 4 (.inl rfl) cover
  · intro arity
    simpa [size] using first.count_destinations hi single B 3 (.inr ⟨rfl,arity⟩) cover

/-- At ten columns, or eight under full arity at five, a singleton
forces all three other labels to occur at least twice. -/
theorem First.other_labels_repeat (first : First C S) (hi : i ∈ S)
    (single : Alone C x i) (large : 10 ≤ S.card ∨ (8 ≤ S.card ∧ FullArityAtFive))
    (d : Fin 4) (ne : d ≠ C x i) : ∃ u v, C u i = d ∧ C v i = d ∧ u ≠ v := by
  by_contra! rare
  have lim := first.two_destinations hi single ne rare
  rcases large with ten | ⟨eight,arity⟩
  · exact (show S.card < 10 from Nat.lt_succ_of_le lim.1).not_ge ten
  · exact (show S.card < 8 from Nat.lt_succ_of_le (lim.2 arity)).not_ge eight

theorem First.no_singleton (first : First C S) (hi : i ∈ S)
    (large : 14 ≤ S.card ∨ (11 ≤ S.card ∧ FullArityAtFive)) : ¬ Alone C x i := by
  intro single
  have lim := first.singleton_bound hi single
  rcases large with ab | ⟨cd,arity⟩
  · exact (show S.card < 14 from Nat.lt_succ_of_le lim.1).not_ge ab
  · exact (show S.card < 11 from Nat.lt_succ_of_le (lim.2 arity)).not_ge cd

end TwoDestinations

section Suppliers

open SimpleGraph

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {x : Fin n} {i : Fin k} {b : Fin 4}

/-- A step connects two i-states by a common state of some retained
column that differs from the state in row x. -/
def Link (C : Fin n → Fin k → Fin 4) (x : Fin n) (i : Fin k) (U : Finset (Fin k))
    (a b : Fin 4) : Prop :=
  ∃ j ∈ U, j ≠ i ∧ ∃ u v, C u i = a ∧ C v i = b ∧ C u j = C v j ∧ C u j ≠ C x j

/-- No set of at most three suppliers can join x's old and proposed
labels if all the new pairs are observed. -/
theorem AnchorCore.no_short_chain (first : AnchorCore C S) (hi : i ∈ S) (ne : b ≠ C x i)
    (obs : ∀ j ∈ S, j ≠ i → ∃ y, C y i = b ∧ C y j = C x j)
    (present : ∃ y, C y i = b) (J : Finset (Fin k)) (sub : J ⊆ S.erase i) (small : J.card ≤ 3) :
    ¬ Relation.ReflTransGen (Link C x i J) (C x i) b := by
  intro chain
  let U := insert i J
  have mem : U ⊆ S := Finset.insert_subset hi (sub.trans (Finset.erase_subset i S))
  have size : U.card ≤ 4 := by
    have bound := Finset.card_insert_le i J
    unfold U
    omega
  obtain ⟨m,T,t,L,ht,ok⟩ := first.critical.smaller mem (lt_of_le_of_lt size first.large)
  have io := ok i (Finset.mem_insert_self i J)
  let P := fun v => ∀ j ∈ J, L v j = C x j
  let Q := fun v => L v i = b
  let K := fun j v => if j = i then Q v else L v j = C x j
  have old (j) (hj : j ∈ J) : K j = (fun v => L v j = C x j) := by
    funext v
    exact if_neg (Finset.mem_erase.mp (sub hj)).1
  have base : K i = Q := by funext v; exact if_pos rfl
  have pc (j) (hj : j ∈ U) : Region T (K j) := by
    rcases Finset.mem_insert.mp hj with eq | h
    · subst j
      rw [base]
      exact fun _ _ p q => within_reach (io.2 b) p q
    · rw [old j h]
      exact fun _ _ p q => within_reach ((ok j hj).2 _) p q
  have common (j) (hj : j ∈ J) : K j (t x) := by
    rw [old j hj]
    exact (ok j (Finset.mem_insert_of_mem hj)).1 x
  have pair (j) (hj : j ∈ J) : ∃ w, K i w ∧ K j w := by
    obtain ⟨dj,sj⟩ := Finset.mem_erase.mp (sub hj)
    obtain ⟨y,yb,ej⟩ := obs j sj dj
    rw [base,old j hj]
    exact ⟨t y,(io.1 y).trans yb, ((ok j (Finset.mem_insert_of_mem hj)).1 y).trans ej⟩
  have meets (j) (hj : j ∈ U) (l) (hl : l ∈ U) : ∃ w, K j w ∧ K l w := by
    rcases Finset.mem_insert.mp hj with rfl | h
    · rcases Finset.mem_insert.mp hl with rfl | g
      · obtain ⟨y,yb⟩ := present
        rw [base]
        exact ⟨t y,(io.1 y).trans yb,(io.1 y).trans yb⟩
      · exact pair l g
    rcases Finset.mem_insert.mp hl with rfl | g
    · obtain ⟨w,a,c⟩ := pair j h
      exact ⟨w,c,a⟩
    · exact ⟨t x,common j h,common l g⟩
  obtain ⟨w,hw⟩ := tree_helly ht K U pc meets
  have wb : L w i = b := by
    have q := hw i (Finset.mem_insert_self i J)
    rw [base] at q
    exact q
  have pw : P w := by
    intro j hj
    have z := hw j (Finset.mem_insert_of_mem hj)
    rw [old j hj] at z
    exact z
  have jp (j) (hj : j ∈ J) : Region T (fun v => L v j = C x j) :=
    fun _ _ p q => within_reach ((ok j (Finset.mem_insert_of_mem hj)).2 _) p q
  have route : (within T P).Reachable (t x) w :=
    family_region ht (fun j v => L v j = C x j) J jp _ _
      (fun j hj => (ok j (Finset.mem_insert_of_mem hj)).1 x) pw
  let H : SimpleGraph (Fin m) :=
    { Adj := fun u v => T.Adj u v ∧ (L u i = L v i ∨ (¬ P u ∧ ¬ P v))
      symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.imp Eq.symm And.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have keep (a) (u v) (hu : L u i = a) (hv : L v i = a) : H.Reachable u v := by
    apply (within_reach (io.2 a) hu hv).mono
    exact fun _ _ e => ⟨e.1,.inl (e.2.1.trans e.2.2.symm)⟩
  have along {a} (steps : Relation.ReflTransGen (Link C x i J) (C x i) a) :
      ∀ v, L v i = a → H.Reachable (t x) v := by
    induction steps with
    | refl => exact fun v eq => keep _ _ _ (io.1 x) eq
    | tail _ link ih =>
      obtain ⟨j,hj,_,u,v,hu,hv,eq,diff⟩ := link
      have oj := ok j (Finset.mem_insert_of_mem hj)
      have near := within_reach (oj.2 (C u j)) (oj.1 u) ((oj.1 v).trans eq.symm)
      have jump : H.Reachable (t u) (t v) := by
        apply near.mono
        intro r s e
        exact ⟨e.1,.inr ⟨fun h => diff (e.2.1.symm.trans (h j hj)),
          fun h => diff (e.2.2.symm.trans (h j hj))⟩⟩
      intro z hz
      exact ((ih _ ((io.1 u).trans hu)).trans jump).trans (keep _ _ _ ((io.1 v).trans hv) hz)
  have commonRoute := common_path ht.isAcyclic (within_le _ _) (show H ≤ T from fun _ _ e => e.1)
    route (along chain w wb)
  have last : L w i = C x i := by
    apply reach_closed commonRoute (fun v => L v i = C x i) (io.1 x)
    intro u v e h
    have same := e.2.2.resolve_right (fun q => q.1 e.1.2.1)
    exact same.symm.trans h
  exact ne (wb.symm.trans last)

/-- Pick suppliers while each additional column reaches a new state.
Four states require at most three such additions. -/
lemma compress_links :
    ∃ J ⊆ S.erase i, J.card ≤ 3 ∧
      ∀ a, Relation.ReflTransGen (Link C x i S) (C x i) a →
        Relation.ReflTransGen (Link C x i J) (C x i) a := by
  classical
  let R (J) := Finset.univ.filter
    (fun a => Relation.ReflTransGen (Link C x i J) (C x i) a)
  have mem (J a) : a ∈ R J ↔ Relation.ReflTransGen (Link C x i J) (C x i) a := by
    simp [R]
  have mono {A B} (s : A ⊆ B) : R A ⊆ R B := by
    intro a ha
    apply (mem _ _).mpr
    apply Relation.ReflTransGen.mono _ _ _ ((mem _ _).mp ha)
    rintro u v ⟨j,hj,r⟩
    exact ⟨j,s hj,r⟩
  let F := (S.erase i).powerset.filter (fun J => J.card < (R J).card)
  have z : ∅ ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩
    exact Finset.card_pos.mpr ⟨C x i,(mem _ _).mpr .refl⟩
  obtain ⟨J,hJ,maximal⟩ := Finset.exists_max_image F (fun B => (R B).card) ⟨∅,z⟩
  obtain ⟨pow,step⟩ := Finset.mem_filter.mp hJ
  have sub := Finset.mem_powerset.mp pow
  have cap : (R J).card ≤ 4 := by simpa using Finset.card_le_univ (R J)
  refine ⟨J,sub,by omega,?_⟩
  intro a path
  induction path with
  | refl => exact .refl
  | @tail u v _ e ih =>
    obtain ⟨j,hj,ne,rest⟩ := e
    let A := insert j J
    have le : J ⊆ A := Finset.subset_insert j J
    have hu := (mem A u).mp (mono le ((mem _ _).mpr ih))
    have hv : v ∈ R A := (mem _ _).mpr (hu.tail ⟨j,Finset.mem_insert_self _ _,ne,rest⟩)
    by_contra fail
    have lt := Finset.card_lt_card (show R J ⊂ R A from
      ⟨mono le,fun back => fail ((mem _ _).mp (back hv))⟩)
    have ha : A ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset (Finset.mem_erase.mpr ⟨ne,hj⟩) sub),?_⟩
      exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega)
    exact lt.not_ge (maximal A ha)

theorem AnchorCore.separated (first : AnchorCore C S) (hi : i ∈ S) (ne : b ≠ C x i)
    (obs : ∀ j ∈ S, j ≠ i → ∃ y, C y i = b ∧ C y j = C x j)
    (present : ∃ y, C y i = b) :
    ¬ Relation.ReflTransGen (Link C x i S) (C x i) b := by
  obtain ⟨J,sub,small,reach⟩ := compress_links (C := C) (S := S) (i := i) (x := x)
  exact fun p => first.no_short_chain hi ne obs present J sub (by omega) (reach b p)

/-- The states reachable from the old label give a cut. Only the
label of x can occur on both sides in any other retained column. -/
theorem AnchorCore.state_cut (first : AnchorCore C S) (hi : i ∈ S) (ne : b ≠ C x i)
    (obs : ∀ j ∈ S, j ≠ i → ∃ y, C y i = b ∧ C y j = C x j)
    (present : ∃ y, C y i = b) :
    ∃ A : Fin 4 → Prop, A (C x i) ∧ ¬ A b ∧
      ∀ j ∈ S, j ≠ i → ∀ u v, A (C u i) → ¬ A (C v i) →
        C u j = C v j → C u j = C x j := by
  refine ⟨Relation.ReflTransGen (Link C x i S) (C x i), .refl,
    first.separated hi ne obs present,?_⟩
  intro j hj ji u v hu hv eq
  by_contra diff
  exact hv (hu.tail ⟨j,hj,ji,u,v,rfl,rfl,eq,diff⟩)

end Suppliers

section Joining

open SimpleGraph

variable {a b c : ℕ} {G : SimpleGraph (Fin a)} {H : SimpleGraph (Fin b)}
    {f : Fin a ↪ Fin c} {g : Fin b ↪ Fin c} {u : Fin a} {v : Fin b}

def joined (G : SimpleGraph (Fin a)) (H : SimpleGraph (Fin b))
    (f : Fin a ↪ Fin c) (g : Fin b ↪ Fin c) (u : Fin a) (v : Fin b) : SimpleGraph (Fin c) :=
  G.map f ⊔ H.map g ⊔ SimpleGraph.edge (f u) (g v)

lemma joined_l {x y : Fin a} (e : G.Adj x y) : (joined G H f g u v).Adj (f x) (f y) :=
  .inl (.inl (map_adj_apply.mpr e))

lemma joined_r {x y : Fin b} (e : H.Adj x y) : (joined G H f g u v).Adj (g x) (g y) :=
  .inl (.inr (map_adj_apply.mpr e))

lemma joined_edge (ne : f u ≠ g v) : (joined G H f g u v).Adj (f u) (g v) :=
  .inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩)

lemma joined_tree (t : G.IsTree) (s : H.IsTree) (ne : f u ≠ g v)
    (cover : ∀ w, (∃ x, f x = w) ∨ (∃ y, g y = w)) (cnt : c = a+b) :
    (joined G H f g u v).IsTree := by
  let T := joined G H f g u v
  let F : G →g T := ⟨f,fun {_ _} e => joined_l e⟩
  let J : H →g T := ⟨g,fun {_ _} e => joined_r e⟩
  have reach (w) : T.Reachable w (f u) := by
    rcases cover w with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact (t.connected.preconnected x u).map F
    · exact ((s.connected.preconnected y v).map J).trans (joined_edge ne).symm.reachable
  have cn : T.Connected :=
    { preconnected := fun x y => (reach x).trans (reach y).symm
      nonempty := ⟨f u⟩ }
  have size : T.edgeSet.ncard ≤ G.edgeSet.ncard + H.edgeSet.ncard + 1 := by
    unfold T joined
    rw [edgeSet_sup,edgeSet_sup,edgeSet_map,edgeSet_map,edgeSet_edge]
    apply (Set.ncard_union_le _ _).trans
    refine Nat.add_le_add ((Set.ncard_union_le _ _).trans ?_) ?_
    · exact Nat.add_le_add (Set.ncard_image_le (Set.toFinite _))
        (Set.ncard_image_le (Set.toFinite _))
    · exact (Set.ncard_le_ncard Set.sdiff_subset).trans (le_of_eq (Set.ncard_singleton _))
  have ga := (isTree_iff_connected_and_card.mp t).2
  have hb := (isTree_iff_connected_and_card.mp s).2
  refine isTree_iff_connected_and_card.mpr ⟨cn,Nat.le_antisymm ?_
    cn.card_vert_le_card_edgeSet_add_one⟩
  change Nat.card T.edgeSet + 1 ≤ Nat.card (Fin c)
  rw [Nat.card_fin,Nat.card_coe_set_eq] at ga hb ⊢
  omega

/-- A class can meet both halves only if both endpoints of the new
edge are in that class. -/
lemma joined_region (ne : f u ≠ g v) (cover : ∀ w, (∃ x, f x = w) ∨ (∃ y, g y = w))
    {P : Fin a → Prop} {Q : Fin b → Prop} {R : Fin c → Prop}
    (pc : (G.induce {x | P x}).Preconnected) (qc : (H.induce {y | Q y}).Preconnected)
    (left : ∀ x, R (f x) ↔ P x) (right : ∀ y, R (g y) ↔ Q y)
    (cross : ∀ x y, P x → Q y → P u ∧ Q v) :
    ((joined G H f g u v).induce {w | R w}).Preconnected := by
  let K := (joined G H f g u v).induce {w | R w}
  let F : (G.induce {x | P x}) →g K :=
    { toFun := fun x => ⟨f x,(left _).mpr x.property⟩
      map_rel' := fun {_ _} h => induce_adj.mpr (joined_l (induce_adj.mp h)) }
  let J : (H.induce {y | Q y}) →g K :=
    { toFun := fun y => ⟨g y,(right _).mpr y.property⟩
      map_rel' := fun {_ _} h => induce_adj.mpr (joined_r (induce_adj.mp h)) }
  have side (w : {w | R w}) : (∃ x, F x = w) ∨ (∃ y, J y = w) := by
    obtain ⟨z,hz⟩ := w
    rcases cover z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact .inl ⟨⟨x,(left _).mp hz⟩,rfl⟩
    · exact .inr ⟨⟨y,(right _).mp hz⟩,rfl⟩
  have join (x y) : K.Reachable (F x) (J y) := by
    obtain ⟨pu,qv⟩ := cross x y x.property y.property
    have e : K.Adj (F ⟨u,pu⟩) (J ⟨v,qv⟩) := induce_adj.mpr (joined_edge ne)
    exact ((pc x ⟨u,pu⟩).map F).trans (e.reachable.trans ((qc ⟨v,qv⟩ y).map J))
  intro w z
  rcases side w with ⟨x,rfl⟩ | ⟨y,rfl⟩ <;> rcases side z with ⟨r,rfl⟩ | ⟨s,rfl⟩
  · exact (pc x r).map F
  · exact join x s
  · exact (join r y).symm
  · exact (qc y s).map J

end Joining

section Pieces

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}

/-- A display on a restriction, with no unused labels on internal vertices. -/
def Piece (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) (P : Fin n → Prop) :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (t : Subtype P ↪ Fin m)
      (L : Fin m → Fin k → Fin 4), T.IsTree ∧
    ∀ j ∈ S, (∀ z : Subtype P, L (t z) j = C z j) ∧
      (∀ v, ∃ z : Subtype P, L v j = C z j) ∧
      ∀ a, (T.induce {v | L v j = a}).Preconnected

lemma TightRows.piece (h : TightRows C S) {P : Fin n → Prop} {x y}
    (px : P x) (ny : ¬ P y) : Piece C S P := by
  classical
  let e := Fintype.equivFin (Subtype P)
  let p := e.symm.toEmbedding.trans (Function.Embedding.subtype P)
  have lt : Fintype.card (Subtype P) < n := by
    simpa only [Fintype.card_fin] using (Fintype.card_subtype_lt ny)
  obtain ⟨m,T,t,L,ht,ok⟩ := h _ lt p
  have norm (j : Fin k) : ∃ F : Fin m → Fin 4, j ∈ S →
      (∀ z : Subtype P, F (t (e z)) = C z j) ∧
      (∀ v, ∃ z : Subtype P, F v = C z j) ∧
      ∀ a, (T.induce {v | F v = a}).Preconnected := by
    by_cases mem : j ∈ S
    · obtain ⟨M,same,ran,pc,_⟩ := normalise_column ht t (e ⟨x,px⟩)
        (fun v => L v j) (ok j mem).2
      refine ⟨M,fun _ => ⟨?_,?_,pc⟩⟩
      · intro z
        have eq : p (e z) = z.val := congrArg Subtype.val (e.symm_apply_apply z)
        exact ((same _).trans ((ok j mem).1 _)).trans (congrArg (fun r => C r j) eq)
      · intro v
        obtain ⟨z,eq⟩ := ran v
        exact ⟨e.symm z,eq.trans ((ok j mem).1 z)⟩
    · exact ⟨fun _ => 0,fun hj => (mem hj).elim⟩
  exact ⟨m,T,e.toEmbedding.trans t,(fun v j => Classical.choose (norm j) v),ht,
    fun j hj => Classical.choose_spec (norm j) hj⟩

/-- Two restrictions that cover all taxa can be joined at copies of
a common anchor if only its labels can occur on both sides. -/
theorem glue_pieces {P Q : Fin n → Prop} {x : Fin n} (px : P x) (qx : Q x)
    (all : ∀ z, P z ∨ Q z)
    (cross : ∀ j ∈ S, ∀ z w, P z → Q w → C z j = C w j → C z j = C x j)
    (hp : Piece C S P) (hq : Piece C S Q) : Compatible C S := by
  classical
  obtain ⟨a,G,t,L,tg,ok⟩ := hp
  obtain ⟨b,H,s,M,th,good⟩ := hq
  let c := Fintype.card (Fin a ⊕ Fin b)
  let e := Fintype.equivFin (Fin a ⊕ Fin b)
  let f : Fin a ↪ Fin c := Function.Embedding.inl.trans e.toEmbedding
  let g : Fin b ↪ Fin c := Function.Embedding.inr.trans e.toEmbedding
  have dis (r w) : f r ≠ g w := fun h => Sum.inl_ne_inr (e.injective h)
  have cover (v : Fin c) : (∃ r, f r = v) ∨ (∃ w, g w = v) := by
    obtain ⟨r|w,rfl⟩ := e.surjective v
    · exact .inl ⟨r,rfl⟩
    · exact .inr ⟨w,rfl⟩
  let u := t ⟨x,px⟩
  let v := s ⟨x,qx⟩
  let K : Fin c → Fin k → Fin 4 := fun z => Sum.elim L M (e.symm z)
  have kl (r) : K (f r) = L r := by
    change Sum.elim L M (e.symm (e (.inl r))) = _
    rw [e.symm_apply_apply]; rfl
  have kr (w) : K (g w) = M w := by
    change Sum.elim L M (e.symm (e (.inr w))) = _
    rw [e.symm_apply_apply]; rfl
  let d (z : Fin n) := if h : P z then f (t ⟨z,h⟩) else g (s ⟨z,(all z).resolve_left h⟩)
  have inj : Function.Injective d := by
    intro z w h
    unfold d at h
    split at h <;> split at h
    · exact congrArg Subtype.val (t.injective (f.injective h))
    · exact (dis _ _ h).elim
    · exact (dis _ _ h.symm).elim
    · exact congrArg Subtype.val (s.injective (g.injective h))
  have cnt : c = a + b := by simp [c,Fintype.card_sum]
  refine ⟨c,joined G H f g u v,⟨d,inj⟩,K,joined_tree tg th (dis _ _) cover cnt,?_⟩
  intro j hj
  constructor
  · intro z
    change K (d z) j = _
    unfold d
    split
    · next h => rw [kl]; exact (ok j hj).1 ⟨z,h⟩
    · next h => rw [kr]; exact (good j hj).1 ⟨z,(all z).resolve_left h⟩
  · intro l
    refine joined_region (dis u v) cover ((ok j hj).2.2 l) ((good j hj).2.2 l)
      (fun r => by rw [kl]) (fun w => by rw [kr]) ?_
    intro r w lr mw
    obtain ⟨z,hz⟩ := (ok j hj).2.1 r
    obtain ⟨y,hy⟩ := (good j hj).2.1 w
    have zc := hz.symm.trans lr
    have yc := hy.symm.trans mw
    have xc := (cross j hj z y z.property y.property (zc.trans yc.symm)).symm.trans zc
    exact ⟨((ok j hj).1 ⟨x,px⟩).trans xc,((good j hj).1 ⟨x,qx⟩).trans xc⟩

end Pieces

section Anchor

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {x : Fin n} {i : Fin k} {b : Fin 4}

/-- A first failure admits no change of a single entry preserving
all observed pairs, including changes out of a nonsingleton state. -/
theorem AnchorCore.missing_pair (first : AnchorCore C S) (hi : i ∈ S) (ne : b ≠ C x i)
    (present : ∃ y, C y i = b) :
    ∃ j ∈ S, j ≠ i ∧ ∀ y, C y i = b → C y j ≠ C x j := by
  by_cases single : Alone C x i
  · exact first.singleton_gap hi single ne present
  by_contra! obs
  obtain ⟨A,ax,nb,cut⟩ := first.state_cut hi ne obs present
  unfold Alone at single
  push Not at single
  obtain ⟨z,ez,zx⟩ := single
  obtain ⟨y,ey⟩ := present
  let P := fun u => A (C u i)
  let Q := fun u => ¬ P u ∨ u = x
  have px : P x := ax
  have qx : Q x := .inr rfl
  have py : ¬ P y := by unfold P; rw [ey]; exact nb
  have pz : P z := by unfold P; rw [ez]; exact ax
  have qz : ¬ Q z := fun h => h.elim (fun h => h pz) zx
  have cover (u) : P u ∨ Q u := by
    by_cases pu : P u
    · exact .inl pu
    · exact .inr (.inl pu)
  apply first.critical.1
  refine glue_pieces px qx cover ?_ (first.tight.piece px py) (first.tight.piece qx qz)
  intro j hj u v hu hv eq
  rcases hv with nv | vx
  · by_cases ji : j = i
    · subst j
      exact (nv (show A (C v i) from eq ▸ (show A (C u i) from hu))).elim
    exact cut j hj ji u v hu nv eq
  · exact eq.trans (congrArg (fun r => C r j) vx)

/-- Every pair of different rows differs in at least two retained columns. -/
theorem AnchorCore.two_differences (first : AnchorCore C S) {y : Fin n} (ne : x ≠ y) :
    ∃ i ∈ S, ∃ j ∈ S, j ≠ i ∧ C x i ≠ C y i ∧ C x j ≠ C y j := by
  have ex : ∃ i ∈ S, C y i ≠ C x i := by
    by_contra! same
    exact ne (first.tight.distinct first.critical.1 (funext fun i => (same i i.property).symm))
  obtain ⟨i,hi,ni⟩ := ex
  obtain ⟨j,hj,ji,miss⟩ := first.missing_pair hi ni ⟨y,rfl⟩
  exact ⟨i,hi,j,hj,ji,ni.symm,(miss y rfl).symm⟩

end Anchor

section Projection

open SimpleGraph

variable {m k : ℕ} {T : SimpleGraph (Fin m)} {U : Finset (Fin m)}
    {x y : Fin m}

/-- A connected region avoiding either endpoint cannot use that edge. -/
lemma bypass {P : Fin m → Prop} (r : Region T P) (miss : ¬ P y)
    {u v : Fin m} (hu : P u) (hv : P v) :
    (T.deleteEdges {s(x,y)}).Reachable u v := by
  apply (r u v hu hv).mono
  intro a b e
  rw [deleteEdges_adj]
  refine ⟨e.1,?_⟩
  intro mem
  have eq : s(a,b) = s(x,y) := Set.mem_singleton_iff.mp mem
  rcases Sym2.eq_iff.mp eq with ⟨_,by'⟩ | ⟨ay,_⟩
  · exact miss (by' ▸ e.2.2)
  · exact miss (ay ▸ e.2.1)

/-- When we grow a connected set by an adjacent vertex y, every label
which changes across the new edge is new to the set. -/
lemma new_label (ht : T.IsAcyclic) (reg : Region T (fun w => w ∈ U))
    (hx : x ∈ U) (hy : y ∉ U) (adj : T.Adj x y)
    {P : Fin m → Prop} (col : Region T P) (py : P y) (nx : ¬ P x) :
    ∀ z ∈ U, ¬ P z := by
  intro z hz pz
  have a := bypass (x := x) reg hy hx hz
  have b := bypass (x := y) col nx pz py
  rw [Sym2.eq_swap (a := y) (b := x)] at b
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht adj) (a.trans b)

lemma grow_region (reg : Region T (fun w => w ∈ U)) (hx : x ∈ U) (adj : T.Adj x y) :
    Region T (fun w => w ∈ insert y U) := by
  let P := fun w => w ∈ insert y U
  have reach (z) (hz : P z) : (within T P).Reachable x z := by
    rcases Finset.mem_insert.mp hz with eq | old
    · subst z
      have e : (within T P).Adj x y :=
        ⟨adj,Finset.mem_insert_of_mem hx,Finset.mem_insert_self _ _⟩
      exact e.reachable
    · apply (reg x z hx old).mono
      exact fun _ _ e => ⟨e.1,Finset.mem_insert_of_mem e.2.1,Finset.mem_insert_of_mem e.2.2⟩
  exact fun u v hu hv => (reach u hu).symm.trans (reach v hv)

/-- Distinct projected tuples consume at least one previously unseen
column-state pair apiece after the first vertex. -/
lemma projection_count (ht : T.IsTree) (S : Finset (Fin k))
    (L : Fin m → Fin k → Fin 4)
    (pc : ∀ j ∈ S, ∀ b, (T.induce {v | L v j = b}).Preconnected) :
    let rows := ((Finset.univ : Finset (Fin m)).image (fun v => fun i : S => L v i)).card
    rows ≤ 3 * S.card + 1 ∧
    ((∃ j ∈ S, ∃ d, ∀ v, L v j ≠ d) → rows ≤ 3 * S.card) := by
  classical
  let tuple := fun v => fun i : S => L v i
  let pairs := fun A : Finset (Fin m) =>
    (A ×ˢ S).image (fun t => (t.2,L t.1 t.2))
  have mem (A : Finset (Fin m)) (i b) :
      (i,b) ∈ pairs A ↔ i ∈ S ∧ ∃ v ∈ A, L v i = b := by
    constructor
    · intro h
      obtain ⟨⟨z,j⟩,hz,e⟩ := Finset.mem_image.mp h
      obtain ⟨hj,hb⟩ := Prod.mk.inj e
      change j = i at hj
      subst j
      exact ⟨(Finset.mem_product.mp hz).2,z,(Finset.mem_product.mp hz).1,hb⟩
    · rintro ⟨hi,z,hz,rfl⟩
      exact Finset.mem_image.mpr ⟨(z,i),Finset.mem_product.mpr ⟨hz,hi⟩,rfl⟩
  let Good := fun A : Finset (Fin m) => A.Nonempty ∧ Region T (fun v => v ∈ A) ∧
    (A.image tuple).card + S.card ≤ (pairs A).card + 1
  let F := Finset.univ.filter Good
  obtain ⟨root⟩ := ht.connected.nonempty
  have init : {root} ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,⟨root,Finset.mem_singleton_self _⟩,?_,?_⟩
    · intro v w hv hw
      have e := (Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hw).symm
      subst w
      exact .rfl
    · have h : S.card ≤ (pairs {root}).card := by
        apply Finset.card_le_card_of_injOn (fun i => (i,L root i))
        · intro j hj
          exact (mem _ _ _).mpr ⟨hj,root,Finset.mem_singleton_self _,rfl⟩
        · intro a _ b _ eq
          exact (Prod.mk.inj eq).1
      simpa [Nat.add_comm] using Nat.add_le_add_right h 1
  obtain ⟨A,hA,best⟩ := Finset.exists_max_image F Finset.card ⟨{root},init⟩
  obtain ⟨⟨r,hr⟩,reg,cnt⟩ := (Finset.mem_filter.mp hA).2
  have step (u v) (adj : T.Adj u v) (hu : u ∈ A) : v ∈ A := by
    by_contra hv
    have inc : pairs A ⊆ pairs (insert v A) := by
      rintro ⟨i,b⟩ e
      obtain ⟨hi,z,hz,eq⟩ := (mem _ _ _).mp e
      exact (mem _ _ _).mpr ⟨hi,z,Finset.mem_insert_of_mem hz,eq⟩
    have bigger : insert v A ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v,Finset.mem_insert_self _ _⟩,
        grow_region reg hu adj,?_⟩
      rw [Finset.image_insert]
      by_cases same : tuple u = tuple v
      · rw [Finset.insert_eq_of_mem (same ▸ Finset.mem_image_of_mem tuple hu)]
        exact cnt.trans (Nat.add_le_add_right (Finset.card_le_card inc) _)
      have diff : ∃ j : S, L u j ≠ L v j := by
        by_contra! no
        exact same (funext no)
      obtain ⟨j,hj⟩ := diff
      have reg_j : Region T (fun z => L z j = L v j) :=
        fun _ _ h g => within_reach (pc j j.property (L v j)) h g
      have new := new_label ht.isAcyclic reg hu hv adj reg_j rfl hj
      have lt : (pairs A).card < (pairs (insert v A)).card := by
        apply Finset.card_lt_card
        refine ⟨inc,fun back => ?_⟩
        have old := back ((mem _ j (L v j)).mpr
          ⟨j.property,v,Finset.mem_insert_self _ _,rfl⟩)
        obtain ⟨_,z,hz,eq⟩ := (mem _ _ _).mp old
        exact new z hz eq
      have cap := Finset.card_insert_le (tuple v) (A.image tuple)
      omega
    have hle := best _ bigger
    rw [Finset.card_insert_of_notMem hv] at hle
    omega
  have all : A = Finset.univ :=
    Finset.eq_univ_of_forall (fun z => reach_closed (ht.connected.preconnected r z)
      (fun v => v ∈ A) hr step)
  have bound : pairs A ⊆ S ×ˢ (Finset.univ : Finset (Fin 4)) := by
    rintro ⟨i,b⟩ e
    exact Finset.mem_product.mpr ⟨((mem _ _ _).mp e).1,Finset.mem_univ _⟩
  have cap := Finset.card_le_card bound
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at cap
  change (Finset.univ.image tuple).card ≤ _ ∧ (_ → (Finset.univ.image tuple).card ≤ _)
  rw [← all]
  refine ⟨by omega,?_⟩
  rintro ⟨j,hj,d,miss⟩
  have strict : pairs A ⊂ S ×ˢ (Finset.univ : Finset (Fin 4)) := by
    refine ⟨bound,fun back => ?_⟩
    have e := back (show (j,d) ∈ S ×ˢ (Finset.univ : Finset (Fin 4)) from
      Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩)
    obtain ⟨_,z,_,hz⟩ := (mem _ j d).mp e
    exact miss z hz
  have lt := Finset.card_lt_card strict
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at lt
  omega

end Projection

section LinearBound

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}

theorem Compatible.row_count (ok : Compatible C S)
    (distinct : Function.Injective (fun x => fun j : S => C x j)) :
    n ≤ 3 * S.card + 1 := by
  obtain ⟨m,T,t,L,ht,h⟩ := ok
  let f := fun v => fun j : S => L v j
  have inj : Function.Injective (fun x => f (t x)) := by
    intro x y e
    apply distinct
    funext j
    exact ((h j j.property).1 x).symm.trans ((congrFun e j).trans ((h j j.property).1 y))
  have sub : Finset.univ.image (fun x => f (t x)) ⊆ Finset.univ.image f := by
    intro a ha
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨t x,Finset.mem_univ _,eq⟩
  have bound := (Finset.card_le_card sub).trans (projection_count ht S L (fun j hj => (h j hj).2)).1
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
  exact bound

theorem AnchorCore.delete_injective (first : AnchorCore C S) (l : Fin k) :
    Function.Injective (fun x => fun j : ↥(S.erase l) => C x j) := by
  intro x y h
  by_contra ne
  obtain ⟨i,hi,j,hj,ji,di,dj⟩ := first.two_differences ne
  by_cases il : i = l
  · subst l
    exact dj (congrFun h ⟨j,Finset.mem_erase.mpr ⟨ji,hj⟩⟩)
  exact di (congrFun h ⟨i,Finset.mem_erase.mpr ⟨il,hi⟩⟩)

theorem First.delete_injective (first : First C S) (l : Fin k) :
    Function.Injective (fun x => fun j : ↥(S.erase l) => C x j) :=
  first.anchor.delete_injective l

theorem First.linear_bound (first : First C S) : n + 2 ≤ 3 * S.card := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) first.large)
  have le := (first.critical.2 i hi).row_count (first.delete_injective i)
  rw [Finset.card_erase_of_mem hi] at le
  have big := first.large
  omega

/-- Above the projection bound for k − 2 columns, *every* pair of
columns has two rows differing in exactly that pair. -/
theorem First.pair_collision (first : First C S) (many : 3 * S.card < n + 5)
    {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) (ne : j ≠ i) :
    ∃ x y, C x i ≠ C y i ∧ C x j ≠ C y j ∧
      ∀ l ∈ S, l ≠ i → l ≠ j → C x l = C y l := by
  let U := (S.erase i).erase j
  have ji : j ∈ S.erase i := Finset.mem_erase.mpr ⟨ne,hj⟩
  have fail : ¬ Function.Injective (fun x => fun l : U => C x l) := by
    intro inj
    have ok : Compatible C U := (first.critical.2 i hi).restrict (Finset.erase_subset _ _)
    have le := ok.row_count inj
    have big := first.large
    unfold U at le
    rw [Finset.card_erase_of_mem ji,Finset.card_erase_of_mem hi] at le
    omega
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨x,y,eq,diff⟩ := fail
  have same (l) (hl : l ∈ S) (li : l ≠ i) (lj : l ≠ j) : C x l = C y l :=
    congrFun eq ⟨l,Finset.mem_erase.mpr ⟨lj,Finset.mem_erase.mpr ⟨li,hl⟩⟩⟩
  refine ⟨x,y,?_,?_,same⟩
  · intro e
    apply diff
    apply first.delete_injective j
    funext l
    obtain ⟨lj,hl⟩ := Finset.mem_erase.mp l.property
    by_cases li : l.val = i
    · exact (congrArg (C x) li).trans (e.trans (congrArg (C y) li).symm)
    exact same _ hl li lj
  · intro e
    apply diff
    apply first.delete_injective i
    funext l
    obtain ⟨li,hl⟩ := Finset.mem_erase.mp l.property
    by_cases lj : l.val = j
    · exact (congrArg (C x) lj).trans (e.trans (congrArg (C y) lj).symm)
    exact same _ hl li lj

end LinearBound

section LowArity

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i : Fin k} {a : Fin 4}

lemma Compatible.count_missing (ok : Compatible C S)
    (distinct : Function.Injective (fun x => fun j : S => C x j))
    (u : Fin n) (hi : i ∈ S) (miss : ∀ y, C y i ≠ a) : n ≤ 3 * S.card := by
  obtain ⟨m,T,t,L,ht,h⟩ := ok
  obtain ⟨M,fixed,ran,pc,_⟩ := normalise_column ht t u (fun v => L v i) (h i hi).2
  let K := fun v j => if j = i then M v else L v j
  have data (x) (j) (hj : j ∈ S) : K (t x) j = C x j := by
    by_cases ji : j = i
    · subst j
      exact (if_pos rfl).trans ((fixed x).trans ((h i hi).1 x))
    exact (if_neg ji).trans ((h j hj).1 x)
  have norm (j) (hj : j ∈ S) (b) : (T.induce {v | K v j = b}).Preconnected := by
    by_cases ji : j = i
    · subst j
      have eq : {v | K v i = b} = {v | M v = b} := by ext; simp [K]
      rw [eq]
      exact pc _
    · have eq : {v | K v j = b} = {v | L v j = b} := by ext; simp [K,ji]
      rw [eq]
      exact (h j hj).2 _
  have missing (v) : K v i ≠ a := by
    obtain ⟨y,hy⟩ := ran v
    have eq : K v i = C y i := (if_pos rfl).trans (hy.trans ((h i hi).1 y))
    exact fun e => miss y (eq.symm.trans e)
  let f := fun v => fun j : S => K v j
  have inj : Function.Injective (fun x => f (t x)) := by
    intro x y e
    apply distinct
    funext j
    exact (data x j j.property).symm.trans ((congrFun e j).trans (data y j j.property))
  have sub : Finset.univ.image (fun x => f (t x)) ⊆ Finset.univ.image f := by
    intro z hz
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨t x,Finset.mem_univ _,eq⟩
  have bound := (Finset.card_le_card sub).trans ((projection_count ht S K norm).2 ⟨i,hi,a,missing⟩)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
  exact bound

/-- Minimize the number of rows and then arity while retaining a particular
missing state in the five-column obstruction. -/
lemma low_arity_core (crit : Critical C S) (sz : S.card = 5)
    (miss : ∀ y, C y i ≠ a) :
    ∃ m, ∃ D : Fin m → Fin k → Fin 4, AnchorCore D S ∧ ∀ z, D z i ≠ a := by
  classical
  let P (m) := ∃ E : Fin m → Fin k → Fin 4, Critical E S ∧ ∀ z, E z i ≠ a
  have ex : ∃ m, P m := ⟨n,C,crit,miss⟩
  let m := Nat.find ex
  let A (q : ℕ) := ∃ D : Fin m → Fin k → Fin 4, Critical D S ∧
    (∀ z, D z i ≠ a) ∧ (usedLabels D).card = q
  have ea : ∃ q, A q := by
    obtain ⟨E,h,em⟩ := Nat.find_spec ex
    exact ⟨_,E,h,em,rfl⟩
  obtain ⟨D,hd,dm,eq⟩ := Nat.find_spec ea
  refine ⟨m,D,⟨hd,?_,le_of_eq sz.symm,?_⟩,dm⟩
  · intro j lt f
    by_contra bad
    exact Nat.find_min ex lt ⟨fun x => D (f x),
      ⟨bad,fun l hl => project_rows (hd.2 l hl) f⟩,fun x => dm (f x)⟩
  · intro j hj x b lone ne obs
    by_contra! small
    let E := alter D x j b
    have he : Critical E S := by
      refine ⟨fun h => hd.1 (restore_singleton hj lone ne h),?_⟩
      intro l hl
      exact small (S.erase l) (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem hl)
    have lt : usedLabels E ⊂ usedLabels D := (alter_saves lone ne obs).1
    have em (z) : E z i ≠ a := by
      intro e
      have h : (i,a) ∈ usedLabels E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,e⟩
      obtain ⟨v,hv⟩ := (Finset.mem_filter.mp (lt.1 h)).2
      exact dm v hv
    have min : Nat.find ea ≤ (usedLabels E).card := Nat.find_min' ea ⟨E,he,em,rfl⟩
    exact (Finset.card_lt_card lt).not_ge (eq.trans_le min)

/-- The arity premise needed by the improved merger bound reduces to
at most twelve rows. No computational result is used here. -/
theorem arity_reduction :
    FullArityAtFive ↔ ∀ (m : ℕ), m ≤ 12 → ∀ (l : ℕ) (D : Fin m → Fin l → Fin 4)
      (U : Finset (Fin l)), Critical D U → U.card = 5 →
        ∀ j ∈ U, ∀ b : Fin 4, ∃ y, D y j = b := by
  constructor
  · exact fun all m _ => all m
  intro finite n k C S crit sz i hi a
  by_contra! miss
  obtain ⟨m,D,core,dm⟩ := low_arity_core crit sz miss
  have room : (S.erase i).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hi,sz]; decide)
  obtain ⟨j,hj⟩ := room
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
  obtain ⟨u,_⟩ := core.critical.two_large hi
  have lim := (core.critical.2 _ mem).count_missing (core.delete_injective j) u
    (Finset.mem_erase.mpr ⟨ne.symm,hi⟩) dm
  rw [Finset.card_erase_of_mem mem,sz] at lim
  obtain ⟨v,hv⟩ := finite m lim k D S core.critical sz i hi a
  exact dm v hv

end LowArity

section FixedSize

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}

/-- Reindexing the selected characters changes no compatibility test. -/
lemma select_positive {l : ℕ} {f : Fin (l+1) → Fin k} {U : Finset (Fin (l+1))} :
    Compatible (fun x i => C x (f i)) U ↔ Compatible C (U.image f) := by
  constructor
  · rintro ⟨m,T,t,L,tree,ok⟩
    classical
    have ex (j : Fin k) (hj : j ∈ U.image f) : ∃ i ∈ U, f i = j := Finset.mem_image.mp hj
    let pick (j : Fin k) := if h : j ∈ U.image f then Classical.choose (ex j h) else (0 : Fin (l+1))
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

lemma select_five {f : Fin 5 → Fin k} {U : Finset (Fin 5)} :
    Compatible (fun x i => C x (f i)) U ↔ Compatible C (U.image f) := select_positive

lemma Critical.pad {i : Fin k} {a : Fin 4} (h : Critical C S) (hi : i ∈ S)
    (miss : ∀ y, C y i ≠ a) {m : ℕ} (le : n ≤ m) :
    ∃ D : Fin m → Fin k → Fin 4, Critical D S ∧ ∀ z, D z i ≠ a := by
  induction m, le using Nat.le_induction with
  | base => exact ⟨C,h,miss⟩
  | succ m _ ih =>
    obtain ⟨E,he,me⟩ := ih
    obtain ⟨u,_⟩ := he.two_large hi
    let D := Fin.cases (motive := fun _ : Fin (m+1) => Fin k → Fin 4) (E u) E
    have drop : (fun z => D ((0 : Fin (m+1)).succAbove z)) = E := by
      funext z
      simp [D]
    refine ⟨D,⟨?_,?_⟩,?_⟩
    · intro disp
      have ok := project_rows disp (Fin.succEmb m)
      exact he.1 ok
    · intro j hj
      apply restore_copy 0 u
      · intro r _
        simp [D]
      rw [drop]
      exact he.2 j hj
    · intro z
      cases z using Fin.cases with
      | zero => exact me u
      | succ y => exact me y

/-- One concrete finite target, including repeated rows, suffices for
full arity at five. State and column labels are fixed finite types. -/
def TwelveByFive : Prop :=
  ∀ D : Fin 12 → Fin 5 → Fin 4, Critical D Finset.univ →
    ∀ i : Fin 5, ∀ a : Fin 4, ∃ z, D z i = a

theorem arity_iff_twelve_by_five : FullArityAtFive ↔ TwelveByFive := by
  constructor
  · intro all D h i a
    exact all 12 5 D Finset.univ h (by simp) i (Finset.mem_univ _) a
  intro check
  apply arity_reduction.mpr
  intro m le l E U crit sz i hi a
  by_contra! miss
  obtain ⟨D,hd,dm⟩ := crit.pad hi miss le
  let e : Fin 5 ≃ U := (Fin.castOrderIso sz.symm).toEquiv.trans U.equivFin.symm
  let f : Fin 5 → Fin l := fun j => (e j).val
  have full : Finset.univ.image f = U := by
    ext j
    constructor
    · intro hj
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hj
      exact (e q).property
    · intro hj
      obtain ⟨q,hq⟩ := e.surjective ⟨j,hj⟩
      exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,congrArg Subtype.val hq⟩
  have c : Critical (fun x j => D x (f j)) Finset.univ := by
    constructor
    · rw [select_five,full]
      exact hd.1
    · intro j hj
      apply select_five.mpr
      apply hd.smaller
      · exact Finset.image_subset_iff.mpr fun q _ => (e q).property
      · apply lt_of_le_of_lt Finset.card_image_le
        rw [Finset.card_erase_of_mem hj,sz]
        simp
  obtain ⟨q,hq⟩ := e.surjective ⟨i,hi⟩
  obtain ⟨z,hz⟩ := check _ c q a
  have eq : f q = i := congrArg Subtype.val hq
  exact dm z ((congrArg (D z) eq).symm.trans hz)

end FixedSize

section Markers

open SimpleGraph

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)} {P : Fin n → Prop}

/-- A display with a specified common point for all states crossing a cut. -/
def Marked (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) (P : Fin n → Prop) :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (t : Fin n ↪ Fin m)
      (L : Fin m → Fin k → Fin 4) (r : Fin m), T.IsTree ∧
    ∀ j ∈ S, (∀ z, L (t z) j = C z j) ∧
      (∀ a, (T.induce {v | L v j = a}).Preconnected) ∧
      ∀ z w, P z → ¬ P w → C z j = C w j → L r j = C z j

lemma Marked.flip (h : Marked C S P) : Marked C S (fun z => ¬ P z) := by
  obtain ⟨m,T,t,L,r,ht,ok⟩ := h
  refine ⟨m,T,t,L,r,ht,?_⟩
  intro j hj
  obtain ⟨a,b,d⟩ := ok j hj
  exact ⟨a,b,fun z w hz hw eq => (d w z (not_not.mp hw) hz eq.symm).trans eq.symm⟩

/-- A display on one side of the cut. The position r is used for gluing.
No new state is allowed to persist on the internal vertices. -/
def Pointed (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) (P : Fin n → Prop) :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (t : Subtype P ↪ Fin m)
      (L : Fin m → Fin k → Fin 4) (r : Fin m), T.IsTree ∧
    ∀ j ∈ S, (∀ z : Subtype P, L (t z) j = C z j) ∧
      (∀ v, ∃ z : Subtype P, L v j = C z j) ∧
      (∀ a, (T.induce {v | L v j = a}).Preconnected) ∧
      ∀ z w, P z → ¬ P w → C z j = C w j → L r j = C z j

lemma glue_points (hp : Pointed C S P) (hq : Pointed C S (fun z => ¬ P z)) :
    Compatible C S := by
  classical
  let Q := fun z => ¬ P z
  have all (z) : P z ∨ Q z := Classical.em _
  obtain ⟨a,G,t,L,u,tg,ok⟩ := hp
  obtain ⟨b,H,s,M,v,th,good⟩ := hq
  let c := Fintype.card (Fin a ⊕ Fin b)
  let e := Fintype.equivFin (Fin a ⊕ Fin b)
  let f : Fin a ↪ Fin c := Function.Embedding.inl.trans e.toEmbedding
  let g : Fin b ↪ Fin c := Function.Embedding.inr.trans e.toEmbedding
  have dis (r w) : f r ≠ g w := fun h => Sum.inl_ne_inr (e.injective h)
  have cover (v : Fin c) : (∃ r, f r = v) ∨ (∃ w, g w = v) := by
    obtain ⟨r|w,rfl⟩ := e.surjective v
    · exact .inl ⟨r,rfl⟩
    · exact .inr ⟨w,rfl⟩
  let K : Fin c → Fin k → Fin 4 := fun z => Sum.elim L M (e.symm z)
  have kl (r) : K (f r) = L r := by
    change Sum.elim L M (e.symm (e (.inl r))) = _
    rw [e.symm_apply_apply]; rfl
  have kr (w) : K (g w) = M w := by
    change Sum.elim L M (e.symm (e (.inr w))) = _
    rw [e.symm_apply_apply]; rfl
  let d (z : Fin n) := if h : P z then f (t ⟨z,h⟩) else g (s ⟨z,(all z).resolve_left h⟩)
  have inj : Function.Injective d := by
    intro z w h
    unfold d at h
    split at h <;> split at h
    · exact congrArg Subtype.val (t.injective (f.injective h))
    · exact (dis _ _ h).elim
    · exact (dis _ _ h.symm).elim
    · exact congrArg Subtype.val (s.injective (g.injective h))
  have cnt : c = a + b := by simp [c,Fintype.card_sum]
  refine ⟨c,joined G H f g u v,⟨d,inj⟩,K,joined_tree tg th (dis _ _) cover cnt,?_⟩
  intro j hj
  constructor
  · intro z
    change K (d z) j = _
    unfold d
    split
    · next h => rw [kl]; exact (ok j hj).1 ⟨z,h⟩
    · next h => rw [kr]; exact (good j hj).1 ⟨z,(all z).resolve_left h⟩
  · intro l
    refine joined_region (dis u v) cover ((ok j hj).2.2.1 l) ((good j hj).2.2.1 l)
      (fun r => by rw [kl]) (fun w => by rw [kr]) ?_
    intro r w lr mw
    obtain ⟨z,hz⟩ := (ok j hj).2.1 r
    obtain ⟨y,hy⟩ := (good j hj).2.1 w
    have zc := hz.symm.trans lr
    have yc := hy.symm.trans mw
    have eq := zc.trans yc.symm
    exact ⟨((ok j hj).2.2.2 z y z.property y.property eq).trans zc,
      ((good j hj).2.2.2 y z y.property (not_not.mpr z.property) eq.symm).trans yc⟩

/-- A crossing state is unique because a single marking vertex carries it. -/
def Cross (C : Fin n → Fin k → Fin 4) (P : Fin n → Prop) (j : Fin k) (a : Fin 4) :=
  ∃ z w, P z ∧ ¬ P w ∧ C z j = a ∧ C w j = a

def Marker (C : Fin n → Fin k → Fin 4) (P : Fin n → Prop) (j : Fin k) (a : Fin 4) :=
  (∀ b, Cross C P j b → a = b) ∧ ((∃ z, P z ∧ C z j = a) → Cross C P j a)

lemma choose_markers {b : ℕ} (pos : 1 ≤ b) (outside : ∃ z, ¬ P z)
    (expose : ∀ U ⊆ S, U.card ≤ b → Marked C U P) :
    ∃ M : Fin k → Fin 4, ∀ j ∈ S, Marker C P j (M j) := by
  classical
  obtain ⟨w,hw⟩ := outside
  have one (j : Fin k) : ∃ a, j ∈ S → Marker C P j a := by
    by_cases hj : j ∈ S
    · obtain ⟨m,T,t,L,r,ht,ok⟩ := expose {j} (Finset.singleton_subset_iff.mpr hj) (by simpa using pos)
      have forced (a) (h : Cross C P j a) : L r j = a := by
        obtain ⟨z,u,hz,hu,ez,eu⟩ := h
        exact ((ok j (Finset.mem_singleton_self _)).2.2 z u hz hu (ez.trans eu.symm)).trans ez
      by_cases ex : ∃ a, Cross C P j a
      · obtain ⟨a,ha⟩ := ex
        exact ⟨a,fun _ => ⟨fun b hb => (forced _ ha).symm.trans (forced _ hb),fun _ => ha⟩⟩
      · refine ⟨C w j,fun _ => ⟨fun b hb => (ex ⟨b,hb⟩).elim,?_⟩⟩
        rintro ⟨z,hz,eq⟩
        exact ⟨z,w,hz,hw,eq,rfl⟩
    exact ⟨0,fun h => (hj h).elim⟩
  exact ⟨fun j => Classical.choose (one j), fun j => Classical.choose_spec (one j)⟩


/-- Extend a selected column to a marker leaf. If the marker state does
not occur on this side, clear its old interior vertices first. -/
lemma marker_column {m : ℕ} {T : SimpleGraph (Fin m)} (ht : T.IsTree)
    (L : Fin m → Fin 4) (pc : ∀ a, (T.induce {v | L v = a}).Preconnected)
    (r : Fin m) (a : Fin 4) (p : Fin n → Fin m) (u : Fin n)
    (hit : ∀ z, L (p z) = a → L r = a) :
    ∃ F : Fin (m+1) → Fin 4, F 0 = a ∧ (∀ z, F (p z).succ = L (p z)) ∧
      ∀ b, ((attachLeaf T r).induce {v | F v = b}).Preconnected := by
  by_cases eq : L r = a
  · refine ⟨Fin.cases (motive := fun _ : Fin (m+1) => Fin 4) a L,rfl,fun _ => rfl,?_⟩
    intro b
    exact attach_class (pc b) (fun _ => Iff.rfl) (fun h => eq.trans h)
  have no (z) : L (p z) ≠ a := fun h => eq (hit z h)
  obtain ⟨M,keep,miss,_,reg⟩ := remove_colour ht L a pc ⟨_,no u⟩
  refine ⟨Fin.cases (motive := fun _ : Fin (m+1) => Fin 4) a M,rfl,fun z => keep _ (no z),?_⟩
  intro b
  by_cases ab : a = b
  · subst b
    exact onlyLeaf _ miss
  exact attach_class (reg b) (fun _ => Iff.rfl) (fun h => (ab h).elim)

def sideTable {d : ℕ} (C : Fin n → Fin k → Fin 4) (p : Fin d → Fin n) (M : Fin k → Fin 4) :
    Fin (d+1) → Fin k → Fin 4 :=
  Fin.cases (motive := fun _ => Fin k → Fin 4) M (fun x => C (p x))

lemma Marked.side {d : ℕ} (h : Marked C S P) (p : Fin d ↪ Fin n) (u : Fin d)
    (inP : ∀ w, P (p w)) {M : Fin k → Fin 4}
    (mk : ∀ j ∈ S, Marker C P j (M j)) : Compatible (sideTable C p M) S := by
  classical
  obtain ⟨m,T,t,L,r,ht,ok⟩ := h
  let e : Fin (d+1) ↪ Fin (m+1) :=
    { toFun := Fin.cases (motive := fun _ => Fin (m+1)) 0 (fun z => (t (p z)).succ)
      inj' := by
        intro x y
        cases x using Fin.cases with
        | zero =>
          cases y using Fin.cases with
          | zero => exact fun _ => rfl
          | succ z => exact fun h => (Fin.succ_ne_zero _ h.symm).elim
        | succ w =>
          cases y using Fin.cases with
          | zero => exact fun h => (Fin.succ_ne_zero _ h).elim
          | succ z =>
            intro eq
            exact congrArg Fin.succ (p.injective (t.injective (Fin.succ_injective _ eq))) }
  have one (j : Fin k) : ∃ F : Fin (m+1) → Fin 4, j ∈ S →
      (∀ v, F (e v) = sideTable C p M v j) ∧
        ∀ b, ((attachLeaf T r).induce {v | F v = b}).Preconnected := by
    by_cases hj : j ∈ S
    · have hit (z) (same : L (t (p z)) j = M j) : L r j = M j := by
        have eq := ((ok j hj).1 _).symm.trans same
        obtain ⟨x,y,hx,hy,ex,ey⟩ := (mk j hj).2 ⟨p z,inP z,eq⟩
        exact ((ok j hj).2.2 x y hx hy (ex.trans ey.symm)).trans ex
      obtain ⟨F,h0,rest,pc⟩ := marker_column ht (fun v => L v j) ((ok j hj).2.1)
        r (M j) (fun z => t (p z)) u hit
      refine ⟨F,fun _ => ⟨?_,pc⟩⟩
      intro v
      cases v using Fin.cases with
      | zero => exact h0
      | succ z => exact (rest z).trans ((ok j hj).1 _)
    exact ⟨fun _ => 0,fun mem => (hj mem).elim⟩
  exact ⟨m+1,attachLeaf T r,e,(fun v j => Classical.choose (one j) v),
    attach_tree ht _,fun j => Classical.choose_spec (one j)⟩

def BigSide (P : Fin n → Prop) := ∃ x y, P x ∧ P y ∧ x ≠ y


/-- When all four labels occur on the augmented side, the marker agrees
with every actual row on the far side in that column. -/
lemma marker_forced {d : ℕ} {M : Fin k → Fin 4} {j : Fin k}
    {p : Fin d ↪ Fin n} (inside : ∀ w, P (p w))
    (mk : Marker C P j (M j)) (full : ∀ a, ∃ w, sideTable C p M w j = a)
    {y : Fin n} (out : ¬ P y) : M j = C y j := by
  obtain ⟨w,hw⟩ := full (C y j)
  cases w using Fin.cases with
  | zero => exact hw
  | succ z => exact mk.1 _ ⟨p z,y,inside z,out,hw,rfl⟩

lemma side_copy {d : ℕ} {M : Fin k → Fin 4} {p : Fin d ↪ Fin n}
    (inside : ∀ w, P (p w)) {y : Fin n} (out : ¬ P y)
    (mk : ∀ j ∈ S, Marker C P j (M j))
    (full : ∀ j ∈ S, ∀ a, ∃ w, sideTable C p M w j = a)
    (ok : Compatible C S) : Compatible (sideTable C p M) S := by
  let f : Fin (d+1) ↪ Fin n :=
    { toFun := Fin.cases (motive := fun _ => Fin n) y p
      inj' := by
        intro x z
        cases x using Fin.cases with
        | zero =>
          cases z using Fin.cases with
          | zero => exact fun _ => rfl
          | succ v =>
            change y = p v → _
            intro eq
            exact (out (eq.symm ▸ inside v)).elim
        | succ u =>
          cases z using Fin.cases with
          | zero =>
            change p u = y → _
            intro eq
            exact (out (eq ▸ inside u)).elim
          | succ v => exact fun h => congrArg Fin.succ (p.injective h) }
  obtain ⟨m,T,t,L,ht,h⟩ := project_rows ok f
  refine ⟨m,T,t,L,ht,?_⟩
  intro j hj
  refine ⟨?_,(h j hj).2⟩
  intro z
  cases z using Fin.cases with
  | zero =>
    exact ((h j hj).1 0).trans (marker_forced inside (mk j hj) (full j hj) out).symm
  | succ v => exact (h j hj).1 v.succ

/-- A smaller marked side needs only the four-column tests if the
five-column arity statement holds. A bad fifth test would copy back. -/
lemma First.side_local (first : First C S) {b d : ℕ}
    (bound : b = 5 ∨ (b = 4 ∧ FullArityAtFive))
    {M : Fin k → Fin 4} {p : Fin d ↪ Fin n} (inside : ∀ w, P (p w))
    {y : Fin n} (out : ¬ P y) (mk : ∀ j ∈ S, Marker C P j (M j))
    (small : ∀ U ⊆ S, U.card ≤ b → Compatible (sideTable C p M) U)
    (U : Finset (Fin k)) (sub : U ⊆ S) (size : U.card ≤ 5) :
    Compatible (sideTable C p M) U := by
  rcases bound with rfl | ⟨rfl,arity⟩
  · exact small U sub size
  by_contra bad
  obtain ⟨V,vs,crit⟩ := critical_subset bad
  have le := (Finset.card_le_card vs).trans size
  have big : 4 < V.card := by
    by_contra! low
    exact crit.1 (small V (vs.trans sub) low)
  have full := arity _ _ _ _ crit (by omega)
  have ok := first.critical.smaller (vs.trans sub) (lt_of_le_of_lt le first.large)
  exact crit.1 (side_copy inside out (fun j hj => mk j (sub (vs hj))) full ok)

lemma First.build_side (first : First C S) (left : BigSide P) (right : BigSide (fun z => ¬ P z))
    {b : ℕ} (bound : b = 5 ∨ (b = 4 ∧ FullArityAtFive))
    (expose : ∀ U ⊆ S, U.card ≤ b → Marked C U P) : Pointed C S P := by
  classical
  obtain ⟨x,_,hx,_⟩ := left
  obtain ⟨y,z,hy,hz,ne⟩ := right
  let d := Fintype.card (Subtype P)
  let e := Fintype.equivFin (Subtype P)
  let p := e.symm.toEmbedding.trans (Function.Embedding.subtype P)
  have big : 1 < Fintype.card {w // ¬ P w} :=
    Fintype.one_lt_card_iff_nontrivial.mpr
      ⟨⟨⟨y,hy⟩,⟨z,hz⟩,fun h => ne (congrArg Subtype.val h)⟩⟩
  rw [Fintype.card_subtype_compl,Fintype.card_fin] at big
  change 1 < n - d at big
  have lt : d + 1 < n := by omega
  obtain ⟨M,mk⟩ := choose_markers (by rcases bound with rfl | ⟨rfl,_⟩ <;> decide : 1 ≤ b) ⟨y,hy⟩ expose
  have whole : Compatible (sideTable C p M) S := by
    by_contra bad
    refine first.lessRows lt _ ⟨bad,?_⟩
    refine first.side_local bound (fun w => (e.symm w).property) hy mk ?_
    intro U sub size
    exact (expose U sub size).side p (e ⟨x,hx⟩) (fun w => (e.symm w).property)
      (fun j hj => mk j (sub hj))
  obtain ⟨m,T,t,L,ht,ok⟩ := whole
  let f := (Fin.succEmb d).trans t
  have one (j : Fin k) : ∃ F : Fin m → Fin 4, j ∈ S →
      (∀ w : Subtype P, F (f (e w)) = C w j) ∧
      (∀ v, ∃ w : Subtype P, F v = C w j) ∧
      (∀ a, (T.induce {v | F v = a}).Preconnected) ∧
      ∀ z w, P z → ¬ P w → C z j = C w j → F (t 0) = C z j := by
    by_cases hj : j ∈ S
    · have data (w : Subtype P) : L (f (e w)) j = C w j := by
        have eq : p (e w) = w.val := congrArg Subtype.val (e.symm_apply_apply w)
        exact ((ok j hj).1 (e w).succ).trans (congrArg (fun i => C i j) eq)
      obtain ⟨F,keep,ran,pc,stay⟩ := normalise_column ht f (e ⟨x,hx⟩)
        (fun v => L v j) ((ok j hj).2)
      refine ⟨F,fun _ => ⟨fun w => (keep _).trans (data w),?_,pc,?_⟩⟩
      · intro v
        obtain ⟨w,eq⟩ := ran v
        exact ⟨e.symm w,eq.trans ((ok j hj).1 w.succ)⟩
      · intro u v pu nv eq
        have me := (mk j hj).1 (C u j) ⟨u,v,pu,nv,rfl,eq.symm⟩
        have he : L (t 0) j = C u j := ((ok j hj).1 0).trans me
        exact (stay (t 0) (e ⟨u,pu⟩) (he.trans (data ⟨u,pu⟩).symm)).trans he
    exact ⟨fun _ => 0,fun h => (hj h).elim⟩
  exact ⟨m,T,e.toEmbedding.trans f,(fun v j => Classical.choose (one j) v),t 0,ht,
    fun j => Classical.choose_spec (one j)⟩




lemma Marked.restrict {U : Finset (Fin k)} (h : Marked C S P) (sub : U ⊆ S) :
    Marked C U P := by
  obtain ⟨m,T,t,L,r,ht,ok⟩ := h
  exact ⟨m,T,t,L,r,ht,fun j hj => ok j (sub hj)⟩

/-- A nontrivial split cannot have a common marking point on every small test. -/
theorem First.no_marked (first : First C S) (left : BigSide P)
    (right : BigSide (fun z => ¬ P z)) {b : ℕ}
    (bound : b = 5 ∨ (b = 4 ∧ FullArityAtFive))
    (expose : ∀ U ⊆ S, U.card ≤ b → Marked C U P) : False := by
  have ll : BigSide (fun z => ¬ ¬ P z) := by
    obtain ⟨u,v,hu,hv,d⟩ := left
    exact ⟨u,v,not_not.mpr hu,not_not.mpr hv,d⟩
  exact first.critical.1 (glue_points (first.build_side left right bound expose)
    (first.build_side right ll bound (fun U hu size => (expose U hu size).flip)))

/-- The same split can be marked after at most five distinct omissions,
or four under the five-column arity hypothesis. -/
theorem First.marked_bound (first : First C S) (left : BigSide P)
    (right : BigSide (fun z => ¬ P z)) {b : ℕ}
    (bound : b = 5 ∨ (b = 4 ∧ FullArityAtFive)) (D : Finset (Fin k))
    (expose : ∀ i ∈ D, Marked C (S.erase i) P) : D.card ≤ b := by
  by_contra! big
  apply first.no_marked left right bound
  intro U sub le
  obtain ⟨i,hi,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt le big)
  exact (expose i hi).restrict (Finset.subset_erase.mpr ⟨sub,hu⟩)

end Markers


section Cuts

open SimpleGraph

variable {m : ℕ} {T : SimpleGraph (Fin m)} {L : Fin m → Fin 4}
    {x y : Fin m} {B : Finset (Fin m)}

/-- The side containing x after deleting the edge from x to y. -/
noncomputable def shore (T : SimpleGraph (Fin m)) (x y : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun z => (T.deleteEdges {s(x,y)}).Reachable x z)

lemma mem_shore {z : Fin m} : z ∈ shore T x y ↔ (T.deleteEdges {s(x,y)}).Reachable x z := by
  classical
  simp [shore]

lemma shore_self : x ∈ shore T x y := mem_shore.mpr .rfl

lemma shore_far (ht : T.IsAcyclic) (e : T.Adj x y) : y ∉ shore T x y :=
  fun h => isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht e) (mem_shore.mp h)

lemma shore_exit (ht : T.IsAcyclic) (e : T.Adj x y)
    {z w : Fin m} (adj : T.Adj z w) (hz : z ∈ shore T x y) (hw : w ∉ shore T x y) :
    z = x ∧ w = y := by
  have eq : s(z,w) = s(x,y) := by
    by_contra ne
    have step : (T.deleteEdges {s(x,y)}).Adj z w :=
      deleteEdges_adj.mpr ⟨adj,fun mem => ne (Set.mem_singleton_iff.mp mem)⟩
    exact hw (mem_shore.mpr ((mem_shore.mp hz).trans step.reachable))
  rcases Sym2.eq_iff.mp eq with a | ⟨a,_⟩
  · exact a
  · exact (shore_far ht e (a ▸ hz)).elim

lemma colour_shore (pc : ∀ a, (T.induce {v | L v = a}).Preconnected)
    (ne : L x ≠ L y) {z : Fin m} (eq : L z = L x) : z ∈ shore T x y := by
  have reg : Region T (fun v => L v = L x) :=
    fun _ _ hu hv => within_reach (pc _) hu hv
  exact mem_shore.mpr (bypass reg (Ne.symm ne) rfl eq)

/-- A colour change strictly inside a shore yields a smaller shore if
the initial vertex has the colour of the old boundary. -/
lemma shrink_shore (ht : T.IsAcyclic) (e : T.Adj x y)
    (pc : ∀ a, (T.induce {v | L v = a}).Preconnected)
    {z w : Fin m} (adj : (T.deleteEdges {s(x,y)}).Adj z w)
    (hz : z ∈ shore T x y) (eq : L z = L x) (ne : L w ≠ L x) :
    shore T w z ⊂ shore T x y := by
  have tw := (deleteEdges_adj.mp adj).1
  have far : x ∉ shore T w z := by
    intro hx
    have zx := mem_shore.mp (colour_shore pc (show L z ≠ L w by rw [eq]; exact ne.symm) eq.symm)
    rw [Sym2.eq_swap (a := z) (b := w)] at zx
    exact shore_far ht tw.symm (mem_shore.mpr ((mem_shore.mp hx).trans zx.symm))
  refine ⟨?_,fun sub => far (sub shore_self)⟩
  intro a ha
  have hw : w ∈ shore T x y := mem_shore.mpr ((mem_shore.mp hz).trans adj.reachable)
  refine (reach_closed (mem_shore.mp ha)
    (fun v => v ∈ shore T w z ∧ v ∈ shore T x y) ⟨shore_self,hw⟩ ?_).2
  intro u v uv h
  refine ⟨mem_shore.mpr ((mem_shore.mp h.1).trans uv.reachable),?_⟩
  by_contra nv
  have ux := (shore_exit ht e (deleteEdges_adj.mp uv).1 h.2 nv).1
  exact far (ux ▸ h.1)


def Tip (T : SimpleGraph (Fin m)) (L : Fin m → Fin 4) (a : Fin 4) :=
  ∃ x y, T.Adj x y ∧ L x = a ∧ ∀ z, z ∈ shore T x y ↔ L z = a

/-- Minimize a changing edge's near side. At the minimum its entire
near side must have a single colour. -/
theorem find_tip (ht : T.IsAcyclic)
    (pc : ∀ a, (T.induce {v | L v = a}).Preconnected)
    (e : T.Adj x y) (ne : L x ≠ L y) :
    ∃ z ∈ shore T x y, Tip T L (L z) := by
  classical
  let F := (shore T x y).powerset.filter (fun U => ∃ u v, T.Adj u v ∧
    L u ≠ L v ∧ U = shore T u v)
  have mem : shore T x y ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (by rfl),x,y,e,ne,rfl⟩
  obtain ⟨U,hu,small⟩ := Finset.exists_min_image F Finset.card ⟨_,mem⟩
  obtain ⟨sub,u,v,uv,dif,rfl⟩ := Finset.mem_filter.mp hu
  have inc := Finset.mem_powerset.mp sub
  refine ⟨u,inc shore_self,u,v,uv,rfl,fun t => ⟨?_,fun eq => colour_shore pc dif eq⟩⟩
  intro h
  refine (reach_closed (mem_shore.mp h)
    (fun z => z ∈ shore T u v ∧ L z = L u) ⟨shore_self,rfl⟩ ?_).2
  intro z w adj p
  refine ⟨mem_shore.mpr ((mem_shore.mp p.1).trans adj.reachable),?_⟩
  by_contra diff
  have ss := shrink_shore ht uv pc adj p.1 p.2 diff
  apply (Finset.card_lt_card ss).not_ge
  apply small
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ss.1.trans inc),
    w,z,(deleteEdges_adj.mp adj).1.symm,fun h => diff (h.trans p.2),rfl⟩


/-- A connected state meeting both shores must pass through the near endpoint. -/
lemma touches_boundary {P : Fin m → Prop} (pc : (T.induce {v | P v}).Preconnected)
    {z w : Fin m} (hz : z ∈ shore T x y) (hw : w ∉ shore T x y)
    (pz : P z) (pw : P w) : P x := by
  by_contra no
  have reg : Region T P := fun _ _ hu hv => within_reach pc hu hv
  have zw := bypass (x := y) reg no pz pw
  rw [Sym2.eq_swap (a := y) (b := x)] at zw
  exact hw (mem_shore.mpr ((mem_shore.mp hz).trans zw))

lemma opposite_shore (ht : T.IsAcyclic) (e : T.Adj x y)
    {w : Fin m} (hw : w ∈ shore T y x) : w ∉ shore T x y := by
  intro also
  have rev := mem_shore.mp hw
  rw [Sym2.eq_swap (a := y) (b := x)] at rev
  exact shore_far ht e (mem_shore.mpr ((mem_shore.mp also).trans rev.symm))

theorem two_tips (ht : T.IsTree) (pc : ∀ a, (T.induce {v | L v = a}).Preconnected)
    (diff : L x ≠ L y) :
    ∃ a b, a ≠ b ∧ Tip T L a ∧ Tip T L b := by
  have step : ∃ u v, T.Adj u v ∧ L u ≠ L v := by
    by_contra! no
    exact diff (reach_closed (ht.connected.preconnected x y) (fun z => L x = L z)
      rfl (fun u v uv h => h.trans (no u v uv)))
  obtain ⟨u,v,e,ne⟩ := step
  obtain ⟨z,hz,p⟩ := find_tip ht.isAcyclic pc e ne
  obtain ⟨w,hw,q⟩ := find_tip ht.isAcyclic pc e.symm ne.symm
  refine ⟨L z,L w,?_,p,q⟩
  intro eq
  have a := touches_boundary (pc (L z)) hz (opposite_shore ht.isAcyclic e hw) rfl eq.symm
  have b := touches_boundary (pc (L z)) hw (opposite_shore ht.isAcyclic e.symm hz) eq.symm rfl
  exact ne (a.trans b.symm)

end Cuts

section CountTips

open SimpleGraph

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i : Fin k}

def SeenTip (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) (i : Fin k) (a : Fin 4) :=
  (∃ x, C x i = a) ∧ Marked C S (fun x => C x i = a)

theorem Compatible.two_tips (disp : Compatible C S) (hi : i ∈ S)
    {u v : Fin n} (diff : C u i ≠ C v i) :
    ∃ a b, a ≠ b ∧ SeenTip C S i a ∧ SeenTip C S i b := by
  obtain ⟨m,T,t,L,ht,ok⟩ := disp
  obtain ⟨M,keep,ran,pc,_⟩ := normalise_column ht t u (fun w => L w i) (ok i hi).2
  have data (z) : M (t z) = C z i := (keep _).trans ((ok i hi).1 z)
  have one (a) (p : Tip T M a) : SeenTip C S i a := by
    obtain ⟨x,y,_,same,cut⟩ := p
    obtain ⟨z,hz⟩ := ran x
    refine ⟨⟨z,((ok i hi).1 z).symm.trans (hz.symm.trans same)⟩,m,T,t,L,x,ht,?_⟩
    intro j hj
    refine ⟨(ok j hj).1,(ok j hj).2,?_⟩
    intro r s hr hs eq
    have near := (cut (t r)).mpr ((data r).trans hr)
    have far : t s ∉ shore T x y := fun h => hs ((data s).symm.trans ((cut _).mp h))
    exact touches_boundary (P := fun v => L v j = C r j) ((ok j hj).2 (C r j)) near far
      ((ok j hj).1 r) (((ok j hj).1 s).trans eq.symm)
  have ne : M (t u) ≠ M (t v) := by rw [data,data]; exact diff
  obtain ⟨a,b,d,p,q⟩ := Bio.perfect_phylogeny_local_obstructions_four_states.two_tips ht pc ne
  exact ⟨a,b,d,one a p,one b q⟩


/-- Every observed label has at least two rows if the column has no
singleton, and the other side always has two by criticality. -/
lemma First.tip_budget (h : First C S) (hi : i ∈ S)
    {b : ℕ} (bound : b = 5 ∨ (b = 4 ∧ FullArityAtFive))
    (a : Fin 4) (ns : ∀ x, C x i = a → ¬ Alone C x i) (D : Finset (Fin k))
    (tips : ∀ d ∈ D, SeenTip C (S.erase d) i a) : D.card ≤ b := by
  by_cases ex : D.Nonempty
  · obtain ⟨d,hd⟩ := ex
    obtain ⟨x,hx⟩ := (tips d hd).1
    have nn := ns x hx
    unfold Alone at nn
    push Not at nn
    obtain ⟨y,hy,yx⟩ := nn
    have left : BigSide (fun z => C z i = a) := ⟨y,x,hy.trans hx,hx,yx⟩
    have right : BigSide (fun z => ¬ C z i = a) := by
      obtain ⟨u,v,r,s,uv,rs,p,q,ne⟩ := h.critical.two_large hi
      by_cases eq : C u i = a
      · have diff : C r i ≠ a := fun e => ne (eq.trans e.symm)
        exact ⟨r,s,diff,fun e => diff (q.trans e),rs⟩
      exact ⟨u,v,eq,fun e => eq (p.trans e),uv⟩
    exact h.marked_bound left right bound D (fun j hj => (tips j hj).2)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ex]

/-- Count the observed end states in the deletion displays. Each deletion
retaining i contributes at least two. A separate upper bound may be used
for each label. -/
theorem First.tip_count (h : First C S) (hi : i ∈ S) (price : Fin 4 → ℕ)
    (upper : ∀ a, ∀ D ⊆ S.erase i, (∀ d ∈ D, SeenTip C (S.erase d) i a) →
      D.card ≤ price a) : (S.card - 1) * 2 ≤ ∑ a, price a := by
  classical
  let R (d : Fin k) (a : Fin 4) := SeenTip C (S.erase d) i a
  let A : Finset (Fin 4) := Finset.univ
  let D := S.erase i
  have low (d) (hd : d ∈ D) : 2 ≤ ∑ a ∈ A, if R d a then 1 else (0 : ℕ) := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
    obtain ⟨u,_,v,_,_,_,_,_,diff⟩ := h.critical.two_large hi
    obtain ⟨a,b,ab,pa,pb⟩ := (h.critical.2 d mem).two_tips
      (Finset.mem_erase.mpr ⟨ne.symm,hi⟩) diff
    rw [← Finset.card_filter]
    exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pa⟩,
      b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pb⟩,ab⟩
  have high (a) (_ : a ∈ A) : (∑ d ∈ D, if R d a then 1 else (0 : ℕ)) ≤ price a := by
    rw [← Finset.card_filter]
    exact upper a _ (fun d hd => (Finset.mem_filter.mp hd).1) (fun d hd => (Finset.mem_filter.mp hd).2)
  have cnt := Finset.sum_le_sum low
  rw [Finset.sum_comm (s := D) (t := A)] at cnt
  have bound := cnt.trans (Finset.sum_le_sum high)
  simpa [D,A,Finset.card_erase_of_mem hi] using bound

theorem First.no_singleton_bound (h : First C S) (hi : i ∈ S)
    (ns : ∀ x, ¬ Alone C x i) {b : ℕ}
    (budget : b = 5 ∨ (b = 4 ∧ FullArityAtFive)) : S.card ≤ 2*b + 1 := by
  have cnt := h.tip_count hi (fun _ => b)
    (fun a D _ => h.tip_budget hi budget a (fun x _ => ns x) D)
  simp at cnt
  omega

/-- Every first failure has 6 to 13 selected columns and at most 37 rows.
This is a bound on the size of a witness to failure of five-locality. -/
theorem First.box (h : First C S) : S.card ≤ 13 ∧ n ≤ 37 := by
  have cap : S.card ≤ 13 := by
    by_contra! big
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have limit := h.no_singleton_bound hi (fun _ => h.no_singleton hi (.inl big)) (.inl (rfl : 5 = 5))
    omega
  have rows := h.linear_bound
  exact ⟨cap,by omega⟩

theorem First.box_of_arity (h : First C S) (arity : FullArityAtFive) :
    S.card ≤ 10 ∧ n ≤ 28 := by
  have cap : S.card ≤ 10 := by
    by_contra! big
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have limit := h.no_singleton_bound hi (fun _ => h.no_singleton hi (.inr ⟨big,arity⟩))
      (.inr ⟨rfl,arity⟩)
    omega
  have rows := h.linear_bound
  exact ⟨cap,by omega⟩

end CountTips


section TestBox

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}

/-- Duplicate an existing row as often as needed. No label has to be missing. -/
lemma Critical.repeat_rows (h : Critical C S) (ne : S.Nonempty) {m : ℕ} (le : n ≤ m) :
    ∃ D : Fin m → Fin k → Fin 4, Critical D S := by
  induction m, le using Nat.le_induction with
  | base => exact ⟨C,h⟩
  | succ m _ ih =>
    obtain ⟨E,he⟩ := ih
    obtain ⟨i,hi⟩ := ne
    obtain ⟨u,_⟩ := he.two_large hi
    let D := Fin.cases (motive := fun _ : Fin (m+1) => Fin k → Fin 4) (E u) E
    have drop : (fun z => D ((0 : Fin (m+1)).succAbove z)) = E := by
      funext z
      simp [D]
    refine ⟨D,?_,?_⟩
    · intro disp
      exact he.1 (project_rows disp (Fin.succEmb m))
    intro j hj
    apply restore_copy 0 u
    · intro r _
      simp [D]
    rw [drop]
    exact he.2 j hj

lemma cover_columns (ne : S.Nonempty) {l : ℕ} (le : S.card ≤ l) :
    ∃ f : Fin l → Fin k, Finset.univ.image f = S := by
  classical
  obtain ⟨i,hi⟩ := ne
  let _ : Nonempty S := ⟨⟨i,hi⟩⟩
  let inj := S.equivFin.toEmbedding.trans (Fin.castLEEmb le)
  let g := Function.invFun inj
  have back : Function.LeftInverse g inj := Function.leftInverse_invFun inj.injective
  refine ⟨fun j => (g j).val,?_⟩
  ext j
  constructor
  · intro hj
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hj
    exact (g q).property
  · intro hj
    exact Finset.mem_image.mpr ⟨inj ⟨j,hj⟩,Finset.mem_univ _,
      congrArg Subtype.val (back ⟨j,hj⟩)⟩

/-- One rectangular test for the upper bound. Entries, rows and columns
may repeat. Compatibility still allows arbitrary finite display trees. -/
def BoxTest (r c : ℕ) : Prop :=
  ∀ D : Fin r → Fin c → Fin 4,
    (∀ U : Finset (Fin c), U.card ≤ 5 → Compatible D U) →
      Compatible D Finset.univ

lemma First.refutes_box (h : First C S) {r l : ℕ} (rows : n ≤ r) (cols : S.card ≤ l+1) :
    ¬ BoxTest r (l+1) := by
  intro test
  have big := h.large
  have ne := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨D,crit⟩ := h.critical.repeat_rows ne rows
  obtain ⟨f,eq⟩ := cover_columns ne cols
  have ok : Compatible (fun x j => D x (f j)) Finset.univ := by
    apply test
    intro U le
    apply select_positive.mpr
    apply crit.smaller
    · rw [← eq]
      exact Finset.image_mono f (Finset.subset_univ U)
    · exact lt_of_le_of_lt (Finset.card_image_le.trans le) big
  rw [select_positive,eq] at ok
  exact crit.1 ok

/-- Exact reduction of five-locality to one size, with no arity hypothesis.
The right-hand test is an outstanding obligation. -/
theorem upper_iff_37_by_13 : Locality 5 ↔ BoxTest 37 13 := by
  constructor
  · exact fun loc => loc 37 13
  intro test
  apply locality_iff_no_first.mpr
  intro m l D U h
  exact h.refutes_box h.box.2 h.box.1 test

theorem exact_iff_37_by_13 : (Locality 5 ∧ ¬ Locality 4) ↔ BoxTest 37 13 :=
  ⟨fun h => upper_iff_37_by_13.mp h.1, fun test => ⟨upper_iff_37_by_13.mpr test,lower_bound⟩⟩

/-- The smaller box requires a separate theorem about five columns. -/
theorem upper_iff_28_by_10 (arity : TwelveByFive) : Locality 5 ↔ BoxTest 28 10 := by
  constructor
  · exact fun loc => loc 28 10
  intro test
  apply locality_iff_no_first.mpr
  intro m l D U h
  obtain ⟨cols,rows⟩ := h.box_of_arity (arity_iff_twelve_by_five.mpr arity)
  exact h.refutes_box rows cols test

end TestBox


section QuotientTree

open SimpleGraph

variable {m c k : ℕ} {T : SimpleGraph (Fin m)} {f : Fin m → Fin c}
    {S : Finset (Fin k)} {L : Fin m → Fin k → Fin 4}

/-- Identify vertices with the same selected tuple, dropping loops. -/
def collapsed (T : SimpleGraph (Fin m)) (f : Fin m → Fin c) : SimpleGraph (Fin c) where
  Adj a b := a ≠ b ∧ ∃ u v, T.Adj u v ∧ f u = a ∧ f v = b
  symm := ⟨by
    rintro _ _ ⟨ne,u,v,e,hu,hv⟩
    exact ⟨ne.symm,v,u,e.symm,hv,hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma collapse_connected (ht : T.Connected) (onto : Function.Surjective f) :
    (collapsed T f).Connected := by
  obtain ⟨u⟩ := ht.nonempty
  let _ : Nonempty (Fin c) := ⟨f u⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  apply reach_closed (ht.preconnected x y)
    (fun z => (collapsed T f).Reachable (f x) (f z)) .rfl
  intro z w e h
  by_cases eq : f z = f w
  · rwa [← eq]
  have step : (collapsed T f).Adj (f z) (f w) := ⟨eq,z,w,e,rfl,rfl⟩
  exact h.trans step.reachable

lemma collapse_class (onto : Function.Surjective f)
    {P : Fin m → Prop} {Q : Fin c → Prop}
    (h : (T.induce {v | P v}).Preconnected) (eq : ∀ v, Q (f v) ↔ P v) :
    ((collapsed T f).induce {v | Q v}).Preconnected := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  let F : {v | P v} → {v | Q v} := fun z => ⟨f z.val,(eq z.val).mpr z.property⟩
  let r : {v | P v} := ⟨x,(eq x).mp ha⟩
  let s : {v | P v} := ⟨y,(eq y).mp hb⟩
  apply reach_closed (h r s)
    (fun z => ((collapsed T f).induce {v | Q v}).Reachable (F r) (F z)) .rfl
  intro z w e p
  by_cases same : f z.val = f w.val
  · have fw : F z = F w := Subtype.ext same
    rwa [← fw]
  have step : ((collapsed T f).induce {v | Q v}).Adj (F z) (F w) :=
    induce_adj.mpr ⟨same,z.val,w.val,induce_adj.mp e,rfl,rfl⟩
  exact p.trans step.reachable

/-- A state cannot occur on both sides of an edge at which this
character changes. The assertion includes unobserved internal vertices. -/
lemma shore_constant {x y z w : Fin m} {M : Fin m → Fin 4}
    (pc : ∀ a, (T.induce {v | M v = a}).Preconnected)
    (dif : M x ≠ M y) (hz : z ∈ shore T x y) (same : M z = M w) :
    w ∈ shore T x y := by
  by_contra no
  have a := touches_boundary (pc (M z)) hz no rfl same.symm
  have reg : Region T (fun v => M v = M z) :=
    fun _ _ h g => within_reach (pc _) h g
  have skip := bypass (x := x) (y := y) reg (fun e => dif (a.trans e.symm)) rfl same.symm
  exact no (mem_shore.mpr ((mem_shore.mp hz).trans skip))

/-- Every quotient edge remains a bridge. Its original cut is saturated
by tuple fibres using any one character that changes across the edge. -/
theorem collapse_tree (ht : T.IsTree) (onto : Function.Surjective f)
    (pc : ∀ j ∈ S, ∀ a, (T.induce {v | L v j = a}).Preconnected)
    (kernel : ∀ x y, f x = f y ↔ ∀ j ∈ S, L x j = L y j) :
    (collapsed T f).IsTree := by
  refine ⟨collapse_connected ht.connected onto,isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro a b edge
  obtain ⟨ne,x,y,e,rfl,rfl⟩ := edge
  have diff : ∃ j ∈ S, L x j ≠ L y j := by
    by_contra! no
    exact ne ((kernel x y).mpr no)
  obtain ⟨j,hj,dif⟩ := diff
  let P (a : Fin c) := ∃ z ∈ shore T x y, f z = a
  have sat {z} (h : P (f z)) : z ∈ shore T x y := by
    obtain ⟨w,hw,eq⟩ := h
    exact shore_constant (pc j hj) dif hw ((kernel w z).mp eq j hj)
  apply isBridge_iff.mpr
  intro path
  apply shore_far ht.isAcyclic e
  apply sat
  apply reach_closed path P ⟨x,shore_self,rfl⟩
  intro u v adj p
  obtain ⟨⟨_,z,w,zw,rfl,rfl⟩,skip⟩ := deleteEdges_adj.mp adj
  refine ⟨w,?_,rfl⟩
  by_contra hw
  obtain ⟨ex,ey⟩ := shore_exit ht.isAcyclic e zw (sat p) hw
  exact skip (Set.mem_singleton_iff.mpr (by rw [ex,ey]))


/-- A small display certificate. Different rows may point to the same
vertex. They can be made distinct by attaching pendant copies. -/
def SmallDisplay {n k : ℕ} (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) : Prop :=
  ∃ c ≤ 3 * S.card + 1, ∃ (H : SimpleGraph (Fin c)) (t : Fin n → Fin c)
    (M : Fin c → Fin k → Fin 4), H.IsTree ∧
    ∀ j ∈ S, (∀ z, M (t z) j = C z j) ∧
      ∀ a, (H.induce {v | M v j = a}).Preconnected

variable {n : ℕ} {C : Fin n → Fin k → Fin 4}

theorem Compatible.small_display (ok : Compatible C S) : SmallDisplay C S := by
  classical
  obtain ⟨d,G,t,N,ht,h⟩ := ok
  let tuple := fun v => fun j : S => N v j
  let A := Finset.univ.image tuple
  let e := A.equivFin
  let f : Fin d → Fin A.card := fun v => e ⟨tuple v,
    Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨⟨a,ha⟩,rfl⟩ := e.surjective b
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨v,rfl⟩
  have ker (x y) : f x = f y ↔ ∀ j ∈ S, N x j = N y j := by
    constructor
    · intro eq j hj
      have same : tuple x = tuple y := congrArg Subtype.val (e.injective eq)
      exact congrFun same ⟨j,hj⟩
    · intro eq
      exact congrArg e (Subtype.ext (funext (fun i => eq i i.property)))
  have pc := fun j hj => (h j hj).2
  let M := fun b => N (Function.surjInv onto b)
  have data (z) (j) (hj : j ∈ S) : M (f z) j = N z j :=
    (ker _ z).mp (Function.surjInv_eq onto (f z)) j hj
  refine ⟨A.card,(projection_count ht S N pc).1,collapsed G f,fun z => f (t z),M,
    collapse_tree ht onto pc ker,?_⟩
  intro j hj
  refine ⟨fun z => (data _ j hj).trans ((h j hj).1 z),?_⟩
  intro a
  exact collapse_class onto (pc j hj a) (fun v => by rw [data v j hj])

lemma duplicate_positions (ht : T.IsTree)
    (pc : ∀ j ∈ S, ∀ a, (T.induce {v | L v j = a}).Preconnected) (t : Fin n → Fin m) :
    ∃ d, d = m + n ∧ ∃ (H : SimpleGraph (Fin d)) (p : Fin m → Fin d)
      (q : Fin n ↪ Fin d) (N : Fin d → Fin k → Fin 4), H.IsTree ∧
      (∀ v, N (p v) = L v) ∧ (∀ z, N (q z) = L (t z)) ∧
        ∀ j ∈ S, ∀ a, (H.induce {v | N v j = a}).Preconnected := by
  induction n with
  | zero =>
    exact ⟨m,rfl,T,id,⟨Fin.elim0,fun {z} => Fin.elim0 z⟩,L,ht,fun _ => rfl,
      fun z => Fin.elim0 z,pc⟩
  | succ n ih =>
    obtain ⟨d,sz,H,p,q,N,tree,old,rows,reg⟩ := ih (fun z => t z.succ)
    let r := p (t 0)
    let K := Fin.cases (motive := fun _ : Fin (d+1) => Fin k → Fin 4) (N r) N
    refine ⟨d+1,by omega,attachLeaf H r,fun v => (p v).succ,newTaxa 0 q,K,
      attach_tree tree _,old,?_,?_⟩
    · intro z
      cases z using Fin.cases with
      | zero =>
        change K ((0 : Fin (n+1)).insertNth (α := fun _ => Fin (d+1)) 0
          (fun i => (q i).succ) 0) = _
        rw [Fin.insertNth_apply_same]
        exact old _
      | succ z =>
        have eq : newTaxa 0 q z.succ = (q z).succ := by
          change (0 : Fin (n+1)).insertNth (α := fun _ => Fin (d+1)) 0
            (fun i => (q i).succ) z.succ = _
          simp
        rw [eq]
        exact rows z
    · intro j hj a
      exact attach_class (reg j hj a) (fun _ => Iff.rfl) (fun h => h)

theorem compatible_iff_small_display : Compatible C S ↔ SmallDisplay C S := by
  refine ⟨Compatible.small_display,?_⟩
  rintro ⟨d,_,H,t,M,ht,h⟩
  obtain ⟨b,_,G,p,q,N,tree,_,rows,reg⟩ :=
    duplicate_positions ht (L := M) (S := S) (fun j hj => (h j hj).2) t
  exact ⟨b,G,q,N,tree,fun j hj => ⟨fun z => by rw [rows]; exact (h j hj).1 z,reg j hj⟩⟩

end QuotientTree


section FiniteTests

open SimpleGraph

/-- A reachability check by closed subsets, valid also on empty induced graphs. -/
def closedReach {V : Type} (G : SimpleGraph V) (x y : V) :=
  ∀ W : Finset V, x ∈ W → (∀ u v, G.Adj u v → u ∈ W → v ∈ W) → y ∈ W

lemma closedReach_iff {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) :
    closedReach G x y ↔ G.Reachable x y := by
  classical
  constructor
  · intro h
    let W := Finset.univ.filter (G.Reachable x)
    have hy := h W (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.rfl⟩)
      (fun _ _ e hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2.trans e.reachable⟩)
    exact (Finset.mem_filter.mp hy).2
  · intro h W hx step
    exact reach_closed h (fun v => v ∈ W) hx step

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def checkReach (x y : V) : Decidable (G.Reachable x y) := by
  refine @decidable_of_iff _ _ (closedReach_iff G x y) ?_
  unfold closedReach
  infer_instance

def checkPreconnected : Decidable G.Preconnected := by
  unfold Preconnected
  let _ : DecidableRel G.Reachable := checkReach G
  infer_instance

def checkTree [Nonempty V] : Decidable G.IsTree := by
  have eq : (G.Preconnected ∧ ∀ x y, G.Adj x y →
      ¬ (G.deleteEdges {s(x,y)}).Reachable x y) ↔ G.IsTree := by
    constructor
    · rintro ⟨con,ac⟩
      exact ⟨⟨con⟩,isAcyclic_iff_forall_adj_isBridge.mpr
        (fun {x y} e => isBridge_iff.mpr (ac x y e))⟩
    · intro tree
      exact ⟨tree.connected.preconnected,fun _ _ e =>
        isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic e)⟩
  refine @decidable_of_iff _ _ eq ?_
  let _ := checkPreconnected G
  refine @instDecidableAnd _ _ _ ?_
  refine @Fintype.decidableForallFintype _ _ (fun x => ?_) _
  refine @Fintype.decidableForallFintype _ _ (fun y => ?_) _
  let _ := checkReach (G.deleteEdges {s(x,y)}) x y
  infer_instance

variable {n k : ℕ} (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k))

/-- The graph is encoded by a Boolean matrix and every quantifier
in this test runs over a finite type. -/
def CodeTest : Prop :=
  ∃ d : Fin (3 * S.card + 1),
    ∃ (E : Fin (d.val+1) → Fin (d.val+1) → Bool)
      (t : Fin n → Fin (d.val+1)) (L : Fin (d.val+1) → Fin k → Fin 4),
      let H := SimpleGraph.fromRel (fun x y => E x y = true)
      H.IsTree ∧ ∀ j ∈ S, (∀ z, L (t z) j = C z j) ∧
        ∀ a, (H.induce {v | L v j = a}).Preconnected

theorem code_iff : CodeTest C S ↔ Compatible C S := by
  rw [compatible_iff_small_display]
  constructor
  · rintro ⟨d,E,t,L,h⟩
    exact ⟨d.val+1,d.isLt,SimpleGraph.fromRel (fun x y => E x y = true),t,L,h⟩
  · classical
    rintro ⟨d,le,T,t,L,ht,h⟩
    cases d with
    | zero =>
      obtain ⟨x⟩ := ht.connected.nonempty
      exact Fin.elim0 x
    | succ d =>
      let E := fun x y => decide (T.Adj x y)
      have eq : SimpleGraph.fromRel (fun x y => E x y = true) = T := by
        ext x y
        rw [SimpleGraph.fromRel_adj]
        simp only [E,decide_eq_true_eq]
        exact ⟨fun a => a.2.elim id (fun b => b.symm),fun e => ⟨e.ne,.inl e⟩⟩
      refine ⟨⟨d,le⟩,E,t,L,?_⟩
      dsimp only
      rw [eq]
      exact ⟨ht,h⟩


def decideCode : Decidable (CodeTest C S) := by
  unfold CodeTest
  refine @Fintype.decidableExistsFintype _ _ (fun d => ?_) _
  refine @Fintype.decidableExistsFintype _ _ (fun E => ?_) _
  refine @Fintype.decidableExistsFintype _ _ (fun t => ?_) _
  refine @Fintype.decidableExistsFintype _ _ (fun L => ?_) _
  let H := SimpleGraph.fromRel (fun x y => E x y = true)
  refine @instDecidableAnd _ _ (checkTree H) ?_
  refine @Fintype.decidableForallFintype _ _ (fun j => ?_) _
  let _ (a : Fin 4) : Decidable ((H.induce {v | L v j = a}).Preconnected) :=
    checkPreconnected _
  infer_instance

def decideCompatible : Decidable (Compatible C S) :=
  @decidable_of_iff _ _ (code_iff C S) (decideCode C S)


/-- Reference decision procedure. Enumerating all functions is very
expensive. This definition makes no claim about the result of the run. -/
def decideBox (r c : ℕ) : Decidable (BoxTest r c) := by
  unfold BoxTest
  refine @Fintype.decidableForallFintype _ _ (fun D => ?_) _
  let _ (U : Finset (Fin c)) := decideCompatible D U
  infer_instance

def decideUpper : Decidable (Locality 5) :=
  @decidable_of_iff _ _ upper_iff_37_by_13.symm (decideBox 37 13)

/-- A finite Boolean statement equivalent to the full conjecture. -/
def boxAnswer (r c : ℕ) : Bool := @decide (BoxTest r c) (decideBox r c)

theorem exact_iff_boxAnswer : (Locality 5 ∧ ¬ Locality 4) ↔ boxAnswer 37 13 = true := by
  let _ := decideBox 37 13
  exact exact_iff_37_by_13.trans decide_eq_true_eq.symm.to_iff

end FiniteTests


section Obstructions

open SimpleGraph

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i j : Fin k} {P : Fin n → Prop} {a : Fin 4}

/-- Any nontrivial split must have two crossing states that never occur
together. The two states can be in one column or in different columns. -/
theorem First.disjoint_crossings (h : First C S)
    (left : BigSide P) (right : BigSide (fun z => ¬ P z)) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ a b, Cross C P i a ∧ Cross C P j b ∧
      ∀ x, C x i = a → C x j ≠ b := by
  classical
  by_contra! overlap
  apply h.no_marked left right (.inl rfl)
  intro U sub size
  obtain ⟨m,T,t,L,ht,ok⟩ := h.small_test sub size
  let F := (U ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun p => Cross C P p.1 p.2)
  let A (p : Fin k × Fin 4) (v : Fin m) := L v p.1 = p.2
  have info {p} (hp : p ∈ F) : p.1 ∈ U ∧ Cross C P p.1 p.2 :=
    ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩
  have reg (p) (hp : p ∈ F) : Region T (A p) :=
    fun _ _ hx hy => within_reach ((ok p.1 (info hp).1).2 p.2) hx hy
  have meet (p) (hp : p ∈ F) (q) (hq : q ∈ F) : ∃ v, A p v ∧ A q v := by
    obtain ⟨ip,cp⟩ := info hp
    obtain ⟨iq,cq⟩ := info hq
    obtain ⟨x,hx,hy⟩ := overlap p.1 (sub ip) q.1 (sub iq) p.2 q.2 cp cq
    exact ⟨t x,((ok _ ip).1 x).trans hx,((ok _ iq).1 x).trans hy⟩
  obtain ⟨v,hv⟩ := tree_helly ht A F reg meet
  refine ⟨m,T,t,L,v,ht,?_⟩
  intro l hl
  refine ⟨(ok l hl).1,(ok l hl).2,?_⟩
  intro x y hx hy eq
  exact hv (l,C x l) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hl,Finset.mem_univ _⟩,x,y,hx,hy,rfl,eq.symm⟩)

def Blocked (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) (P : Fin n → Prop) :=
  ∃ j ∈ S, ∃ a b, a ≠ b ∧ Cross C P j a ∧ Cross C P j b

lemma Marked.unique (h : Marked C S P) (hj : j ∈ S)
    {b : Fin 4} (ha : Cross C P j a) (hb : Cross C P j b) : a = b := by
  obtain ⟨m,T,t,L,r,ht,ok⟩ := h
  have at_point (l) (hl : Cross C P j l) : L r j = l := by
    obtain ⟨x,y,hx,hy,px,py⟩ := hl
    exact ((ok _ hj).2.2 x y hx hy (px.trans py.symm)).trans px
  exact (at_point _ ha).symm.trans (at_point _ hb)

lemma Blocked.cap (block : Blocked C S P) (D : Finset (Fin k))
    (expose : ∀ d ∈ D, Marked C (S.erase d) P) : D.card ≤ 1 := by
  obtain ⟨l,hl,a,b,diff,ha,hb⟩ := block
  have must (d) (hd : d ∈ D) : d = l := by
    by_contra ne
    exact diff ((expose d hd).unique (Finset.mem_erase.mpr ⟨Ne.symm ne,hl⟩) ha hb)
  exact Finset.card_le_one.mpr (fun d hd e he => (must d hd).trans (must e he).symm)

def CellSet (C : Fin n → Fin k → Fin 4) (i : Fin k) (a : Fin 4) :=
  Finset.univ.filter (fun x => C x i = a)

lemma mem_cell {x : Fin n} : x ∈ CellSet C i a ↔ C x i = a := by
  simp [CellSet]

/-- With no singleton anywhere, a smallest used state is necessarily
blocked. Two rows in it differ somewhere, and neither of their two
distinct states there can be confined to this smaller class. -/
theorem First.minimal_blocked (h : First C S) (ns : ∀ i ∈ S, ∀ x, ¬ Alone C x i) :
    ∃ i ∈ S, ∃ a, Blocked C S (fun z => C z i = a) := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) h.large)
  obtain ⟨u,_⟩ := h.critical.two_large hi
  let F := S ×ˢ (Finset.univ : Finset (Fin n))
  let size (p : Fin k × Fin n) := (CellSet C p.1 (C p.2 p.1)).card
  have mem (l) (hl : l ∈ S) (z) : (l,z) ∈ F :=
    Finset.mem_product.mpr ⟨hl,Finset.mem_univ _⟩
  obtain ⟨⟨l,x⟩,hlx,best⟩ := Finset.exists_min_image F size ⟨_,mem i hi u⟩
  have hl : l ∈ S := (Finset.mem_product.mp hlx).1
  have dup := ns l hl x
  unfold Alone at dup
  push Not at dup
  obtain ⟨y,hy,ne⟩ := dup
  have diff : ∃ j ∈ S, C y j ≠ C x j := by
    by_contra! eq
    exact ne (h.tight.distinct h.critical.1 (funext (fun q => eq q q.property)))
  obtain ⟨j,hj,dif⟩ := diff
  have cross (z w) (hz : C z l = C x l) (hw : C w l = C x l)
      (d : C z j ≠ C w j) : Cross C (fun r => C r l = C x l) j (C z j) := by
    have outside : ∃ r, C r j = C z j ∧ C r l ≠ C x l := by
      by_contra! conf
      have ss : CellSet C j (C z j) ⊂ CellSet C l (C x l) := by
        refine ⟨fun r hr => mem_cell.mpr (conf r (mem_cell.mp hr)),?_⟩
        exact fun sub => d (mem_cell.mp (sub (mem_cell.mpr hw))).symm
      exact (Finset.card_lt_card ss).not_ge (best _ (mem j hj z))
    obtain ⟨r,eq,no⟩ := outside
    exact ⟨z,r,hz,no,rfl,eq⟩
  exact ⟨l,hl,C x l,j,hj,C y j,C x j,dif,cross y x hy rfl dif,cross x y rfl hy dif.symm⟩


/-- A blocked class accounts for at most one deletion. If the column
has no singleton, the other three classes each cost at most b. -/
theorem First.blocked_count (h : First C S) (hi : i ∈ S)
    (ns : ∀ x, ¬ Alone C x i) (block : Blocked C S (fun x => C x i = a))
    {b : ℕ} (budget : b = 5 ∨ (b = 4 ∧ FullArityAtFive)) :
    (S.card - 1) * 2 ≤ 3*b + 1 := by
  let price (z : Fin 4) := if z = a then 1 else b
  have cnt := h.tip_count hi price
  have upper (z) (D) (_ : D ⊆ S.erase i)
      (tips : ∀ d ∈ D, SeenTip C (S.erase d) i z) : D.card ≤ price z := by
    by_cases same : z = a
    · subst z
      simpa [price] using block.cap D (fun d hd => (tips d hd).2)
    simpa [price,same] using h.tip_budget hi budget z (fun x _ => ns x) D tips
  apply (cnt upper).trans
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have eq : ∑ z ∈ (Finset.univ.erase a), price z = ∑ _z ∈ (Finset.univ.erase a), b := by
    exact Finset.sum_congr rfl (fun z hz => if_neg (Finset.mem_erase.mp hz).1)
  rw [eq]
  simp [price]

theorem First.without_singletons (h : First C S)
    (ns : ∀ i ∈ S, ∀ x, ¬ Alone C x i) :
    S.card ≤ 9 ∧ (FullArityAtFive → S.card ≤ 7) := by
  obtain ⟨l,hl,a,block⟩ := h.minimal_blocked ns
  constructor
  · have le := h.blocked_count hl (ns l hl) block (.inl rfl)
    omega
  · intro arity
    have le := h.blocked_count hl (ns l hl) block (.inr ⟨rfl,arity⟩)
    omega

/-- A singleton cannot itself be blocked. -/
lemma Alone.unblocked {x : Fin n} (h : Alone C x i) :
    ¬ Blocked C S (fun y => C y i = C x i) := by
  rintro ⟨l,_,u,v,ne,⟨y,_,hy,_,ey,_⟩,⟨z,_,hz,_,ez,_⟩⟩
  exact ne (ey.symm.trans ((congrArg (fun w => C w l) ((h y hy).trans (h z hz).symm)).trans ez))

/-- If a blocked column has one singleton, count all the deletions
on that one label, one on the blocked label and b on each remaining label. -/
theorem First.blocked_singleton (h : First C S) (hi : i ∈ S)
    {x : Fin n} (single : Alone C x i) (block : Blocked C S (fun z => C z i = a))
    (large : 10 ≤ S.card ∨ (8 ≤ S.card ∧ FullArityAtFive))
    {b : ℕ} (budget : b = 5 ∨ (b = 4 ∧ FullArityAtFive)) :
    S.card ≤ 2*b + 2 := by
  let t := C x i
  have ne : a ≠ t := by
    intro eq
    rw [eq] at block
    exact single.unblocked block
  let price (z : Fin 4) := if z = t then S.card - 1 else if z = a then 1 else b
  have upper (z) (D) (sub : D ⊆ S.erase i)
      (tips : ∀ d ∈ D, SeenTip C (S.erase d) i z) : D.card ≤ price z := by
    by_cases same : z = t
    · simpa [price,same,Finset.card_erase_of_mem hi] using Finset.card_le_card sub
    by_cases az : z = a
    · subst z
      simpa [price,ne] using block.cap D (fun d hd => (tips d hd).2)
    have ns (y) (hy : C y i = z) : ¬ Alone C y i := by
      intro only
      obtain ⟨u,v,hu,hv,uv⟩ := h.other_labels_repeat hi single large z same
      exact uv ((only u (hu.trans hy.symm)).trans (only v (hv.trans hy.symm)).symm)
    simpa [price,same,az] using h.tip_budget hi budget z ns D tips
  have cnt := h.tip_count hi price upper
  let R := (Finset.univ : Finset (Fin 4)).erase t
  have ar : a ∈ R := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),← Finset.sum_erase_add _ _ ar] at cnt
  have two : (R.erase a).card = 2 := by rw [Finset.card_erase_of_mem ar]; simp [R]
  have eq : ∑ z ∈ R.erase a, price z = ∑ _z ∈ R.erase a, b := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    obtain ⟨za,zr⟩ := Finset.mem_erase.mp hz
    simp [price,za,(Finset.mem_erase.mp zr).1]
  rw [eq,Finset.sum_const,two,smul_eq_mul] at cnt
  simp only [price,ne,if_false,if_true] at cnt
  omega

/-- A thirteen-column first failure must be entirely unblocked. -/
theorem First.thirteen (h : First C S) (big : 13 ≤ S.card) (hi : i ∈ S) :
    (∃ x, Alone C x i) ∧ ∀ a, ¬ Blocked C S (fun z => C z i = a) := by
  have ex : ∃ x, Alone C x i := by
    by_contra! ns
    have le := h.no_singleton_bound hi ns (.inl rfl)
    omega
  obtain ⟨x,single⟩ := ex
  refine ⟨⟨x,single⟩,?_⟩
  intro a block
  have le := h.blocked_singleton hi single block (.inl (by omega)) (.inl rfl)
  omega

end Obstructions


section SmallPair

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i j : Fin k} {a b : Fin 4} {x y : Fin n}

def SmallestCell (C : Fin n → Fin k → Fin 4) (S : Finset (Fin k)) (i : Fin k) (a : Fin 4) :=
  i ∈ S ∧ BigSide (fun z => C z i = a) ∧
    ∀ j ∈ S, ∀ b, BigSide (fun z => C z j = b) →
      (CellSet C i a).card ≤ (CellSet C j b).card

lemma First.smallest_cell (h : First C S) : ∃ i a, SmallestCell C S i a := by
  classical
  let F := (S ×ˢ (Finset.univ : Finset (Fin 4))).filter
    (fun p => BigSide (fun z => C z p.1 = p.2))
  have mem (j) (hj : j ∈ S) (b) (big : BigSide (fun z => C z j = b)) :
      (j,b) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,big⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) h.large)
  obtain ⟨u,v,_,_,uv,_,eq,_⟩ := h.critical.two_large hi
  have ok := mem i hi (C u i) ⟨u,v,rfl,eq.symm,uv⟩
  obtain ⟨⟨j,b⟩,m,best⟩ := Finset.exists_min_image F
    (fun p => (CellSet C p.1 p.2).card) ⟨_,ok⟩
  obtain ⟨p,q⟩ := Finset.mem_filter.mp m
  exact ⟨j,b,(Finset.mem_product.mp p).1,q,fun l hl d hd => best _ (mem l hl d hd)⟩

lemma Critical.complement_big (h : Critical C S) (hi : i ∈ S) (a : Fin 4) :
    BigSide (fun z => ¬ C z i = a) := by
  obtain ⟨u,v,r,s,uv,rs,p,q,ne⟩ := h.two_large hi
  by_cases eq : C u i = a
  · have diff : C r i ≠ a := fun e => ne (eq.trans e.symm)
    exact ⟨r,s,diff,fun e => diff (q.trans e),rs⟩
  exact ⟨u,v,eq,fun e => eq (p.trans e),uv⟩

/-- A crossing state that omits a member of a smallest nontrivial
cell forces that member to be a singleton, unless the cell is blocked. -/
lemma SmallestCell.missed (minc : SmallestCell C S i a)
    (free : ¬ Blocked C S (fun z => C z i = a)) (hj : j ∈ S)
    (cross : Cross C (fun z => C z i = a) j b)
    (hx : C x i = a) (miss : C x j ≠ b) : Alone C x j := by
  intro y hy
  by_contra ne
  have big : BigSide (fun z => C z j = C x j) := ⟨y,x,hy,rfl,ne⟩
  have bound := minc.2.2 j hj _ big
  have sub : CellSet C j (C x j) ⊆ CellSet C i a := by
    intro w hw
    apply mem_cell.mpr
    by_contra out
    exact free ⟨j,hj,C x j,b,miss,⟨x,w,hx,out,rfl,mem_cell.mp hw⟩,cross⟩
  obtain ⟨z,_,hz,_,ez,_⟩ := cross
  have strict : CellSet C j (C x j) ⊂ CellSet C i a :=
    ⟨sub,fun back => miss ((mem_cell.mp (back (mem_cell.mpr hz))).symm.trans ez)⟩
  exact (Finset.card_lt_card strict).not_ge bound

lemma First.unique_single (h : First C S) (hj : j ∈ S)
    (large : 10 ≤ S.card ∨ (8 ≤ S.card ∧ FullArityAtFive))
    (sx : Alone C x j) (sy : Alone C y j) : y = x := by
  by_cases eq : C y j = C x j
  · exact sx y eq
  obtain ⟨u,v,hu,hv,ne⟩ := h.other_labels_repeat hj sx large _ eq
  exact (ne ((sy u hu).trans (sy v hv).symm)).elim

/-- If neither of two intersecting states is blocked, the part of the
second outside the first is a union of complete classes of the first column. -/
lemma Cross.whole (cross : Cross C (fun z => C z i = a) j b)
    (hi : i ∈ S) (free : ¬ Blocked C S (fun z => C z j = b))
    (miss : ∃ x, C x i = a ∧ C x j ≠ b)
    {u v : Fin n} (out : C u i ≠ a) (hu : C u j = b) (same : C v i = C u i) :
    C v j = b := by
  obtain ⟨x,hx,nx⟩ := miss
  obtain ⟨z,_,hz,_,ez,_⟩ := cross
  by_contra nv
  exact free ⟨i,hi,C u i,a,out,⟨u,v,hu,nv,rfl,same⟩,⟨z,x,ez,nx,hz,hx⟩⟩

/-- Two disjoint crossing classes through a smallest unblocked cell.
The cell consists of exactly two rows. The two other columns isolate
opposite rows. -/
theorem First.smallest_pair (h : First C S) (minc : SmallestCell C S i a)
    (large : 10 ≤ S.card ∨ (8 ≤ S.card ∧ FullArityAtFive))
    (free : ¬ Blocked C S (fun z => C z i = a)) :
    ∃ j ∈ S, ∃ l ∈ S, ∃ x y, x ≠ y ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      (∀ w, C w i = a ↔ w = x ∨ w = y) ∧ Alone C x j ∧ Alone C y l ∧
      Cross C (fun z => C z i = a) j (C y j) ∧
      Cross C (fun z => C z i = a) l (C x l) ∧
      ∀ z, C z j = C y j → C z l ≠ C x l := by
  obtain ⟨j,hj,l,hl,b,d,hb,hd,dis⟩ := h.disjoint_crossings minc.2.1
    (h.critical.complement_big minc.1 a)
  obtain ⟨y,_,hy,_,ey,_⟩ := id hb
  obtain ⟨x,_,hx,_,ex,_⟩ := id hd
  have nx : C x j ≠ b := fun e => dis x e ex
  have ny : C y l ≠ d := dis y ey
  have sx := minc.missed free hj hb hx nx
  have sy := minc.missed free hl hd hy ny
  have xy : x ≠ y := fun e => nx ((congrArg (fun z => C z j) e).trans ey)
  have ij : i ≠ j := by intro eq; subst j; exact nx (hx.trans (hy.symm.trans ey))
  have il : i ≠ l := by intro eq; subst l; exact ny (hy.trans (hx.symm.trans ex))
  have jl : j ≠ l := by
    intro eq
    subst l
    exact xy (h.unique_single hj large sy sx)
  refine ⟨j,hj,l,hl,x,y,xy,ij,il,jl,?_,sx,sy,ey.symm ▸ hb,ex.symm ▸ hd,?_⟩
  · intro w
    constructor
    · intro hw
      by_cases hit : C w j = b
      · exact .inr (h.unique_single hl large sy (minc.missed free hl hd hw (dis w hit)))
      exact .inl (h.unique_single hj large sx (minc.missed free hj hb hw hit))
    · rintro (rfl|rfl)
      · exact hx
      · exact hy
  · intro w hw ew
    exact dis w (hw.trans ey) (ew.trans ex)

end SmallPair


section ExtendRegion

open SimpleGraph

variable {m : ℕ} {T : SimpleGraph (Fin m)} {P Q : Fin m → Prop}

lemma Region.induced (h : Region T P) : (T.induce {v | P v}).Preconnected := by
  intro u v
  let R := fun w => ∃ hw : P w, (T.induce {z | P z}).Reachable u ⟨w,hw⟩
  have r := h u.val v.val u.property v.property
  have s : R v.val := by
    apply reach_closed r R ⟨u.property,.rfl⟩
    rintro x y e ⟨hx,path⟩
    have step : (T.induce {z | P z}).Adj ⟨x,hx⟩ ⟨y,e.2.2⟩ := induce_adj.mpr e.1
    exact ⟨e.2.2,path.trans step.reachable⟩
  obtain ⟨_,done⟩ := s
  exact done

lemma Region.union (p : Region T P) (q : Region T Q) {z} (pz : P z) (qz : Q z) :
    Region T (fun v => P v ∨ Q v) := by
  let R := fun v => P v ∨ Q v
  have go (v) (hv : R v) : (within T R).Reachable z v := by
    rcases hv with l | r
    · apply (p _ _ pz l).mono
      exact fun _ _ e => ⟨e.1,.inl e.2.1,.inl e.2.2⟩
    · apply (q _ _ qz r).mono
      exact fun _ _ e => ⟨e.1,.inr e.2.1,.inr e.2.2⟩
  exact fun x y hx hy => (go x hx).symm.trans (go y hy)

/-- A disjoint family of connected partial state assignments can be
extended without modifying any prescribed vertex. -/
theorem extend_partial (ht : T.IsTree) (R : Fin 4 → Fin m → Prop)
    (reg : ∀ a, Region T (R a))
    (dis : ∀ a b z, R a z → R b z → a = b) (start : ∃ a z, R a z) :
    ∃ L : Fin m → Fin 4, (∀ a z, R a z → L z = a) ∧
      ∀ a, (T.induce {v | L v = a}).Preconnected := by
  classical
  let A := fun a => Finset.univ.filter (R a)
  let union := fun (B : Fin 4 → Finset (Fin m)) => Finset.univ.filter (fun v => ∃ a, v ∈ B a)
  let good := fun B : Fin 4 → Finset (Fin m) => (∀ a z, R a z → z ∈ B a) ∧
    (∀ a, Region T (fun v => v ∈ B a)) ∧ ∀ a b z, z ∈ B a → z ∈ B b → a = b
  have init : good A := by
    unfold good
    simpa [A] using And.intro (fun a z => id (α := R a z)) (And.intro reg dis)
  let F := Finset.univ.filter good
  have first : A ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,init⟩
  obtain ⟨B,hB,best⟩ := Finset.exists_max_image F (fun B => (union B).card) ⟨_,first⟩
  obtain ⟨inc,pc,unique⟩ := (Finset.mem_filter.mp hB).2
  have step (x y) (adj : T.Adj x y) (hx : ∃ a, x ∈ B a) : ∃ b, y ∈ B b := by
    obtain ⟨a,ha⟩ := hx
    by_contra! out
    let D := fun b => if b = a then insert y (B b) else B b
    have mem (b) (v) : v ∈ D b ↔ (v = y ∧ b = a) ∨ v ∈ B b := by
      by_cases e : b = a <;> simp [D,e]
    have gd : good D := by
      refine ⟨fun b z hz => (mem b z).mpr (.inr (inc b z hz)),?_,?_⟩
      · intro b
        by_cases e : b = a
        · subst b
          simpa [D] using grow_region (pc a) ha adj
        simpa [D,e] using pc b
      · intro b c z hb hc
        rcases (mem b z).mp hb with ⟨rfl,rfl⟩ | old
        · exact ((mem c z).mp hc).elim (fun h => h.2.symm) (fun h => (out _ h).elim)
        rcases (mem c z).mp hc with ⟨rfl,_⟩ | other
        · exact (out _ old).elim
        exact unique _ _ _ old other
    have ss : union B ⊂ union D := by
      constructor
      · intro v hv
        obtain ⟨h,b,hb⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨h,b,(mem b v).mpr (.inr hb)⟩
      · intro back
        have yy : y ∈ union D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,(mem a y).mpr (.inl ⟨rfl,rfl⟩)⟩
        obtain ⟨b,hb⟩ := (Finset.mem_filter.mp (back yy)).2
        exact out b hb
    exact (Finset.card_lt_card ss).not_ge (best D (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gd⟩))
  obtain ⟨a,z,hz⟩ := start
  have cover (v) : ∃ b, v ∈ B b :=
    reach_closed (ht.connected.preconnected z v) (fun u => ∃ b, u ∈ B b) ⟨a,inc _ _ hz⟩ step
  let L := fun v => Classical.choose (cover v)
  have inB (v) : v ∈ B (L v) := Classical.choose_spec (cover v)
  refine ⟨L,fun b v hv => unique _ _ _ (inB v) (inc b v hv),?_⟩
  intro b
  have same : {v | L v = b} = {v | v ∈ B b} := by
    ext v
    exact ⟨fun eq => (show L v = b from eq) ▸ inB v,fun h => unique _ _ _ (inB v) h⟩
  rw [same]
  exact (pc b).induced

end ExtendRegion


section Mixing

open SimpleGraph

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i j : Fin k} {a : Fin 4} {x y : Fin n}

/-- If every remaining j-class is confined to a single i-class,
join the class of y to the two-row class of i. Keep each other class
inside its prescribed i-class and extend the partial colouring. -/
lemma Compatible.merge_pair (ok : Compatible C S) (hi : i ∈ S) (hj : j ∈ S)
    (pair : ∀ w, C w i = a ↔ w = x ∨ w = y) (sx : Alone C x j)
    {g : Fin 4 → Fin 4} (off : ∀ c, g c ≠ a)
    (into : ∀ z, C z j ≠ C y j → C z j ≠ C x j → C z i = g (C z j)) :
    Compatible (alter C x j (C y j)) S := by
  obtain ⟨m,T,t,L,ht,h⟩ := ok
  let b := C y j
  let R := fun c v => if c = b then L v i = a ∨ L v j = b
    else L v j = c ∧ L v i = g c
  have r (l) (hl : l ∈ S) (c) : Region T (fun v => L v l = c) :=
    fun _ _ u v => within_reach ((h l hl).2 c) u v
  have yi : L (t y) i = a := ((h _ hi).1 y).trans ((pair y).mpr (.inr rfl))
  have yj : L (t y) j = b := (h _ hj).1 y
  have reg (c) : Region T (R c) := by
    by_cases eq : c = b
    · subst c
      simpa [R] using (r i hi a).union (r j hj b) yi yj
    simpa [R,eq] using intersect_regions ht.isAcyclic (r j hj c) (r i hi (g c))
  have avoid (c v) (ne : c ≠ b) (hv : R c v) : ¬ R b v := by
    simp only [R,ne,if_false,if_true] at hv ⊢
    rintro (e|e)
    · exact off c (hv.2.symm.trans e)
    · exact ne (hv.1.symm.trans e)
  have dis (c d v) (hc : R c v) (hd : R d v) : c = d := by
    by_cases cb : c = b
    · subst c
      by_contra ne
      exact avoid d v (Ne.symm ne) hd hc
    by_cases db : d = b
    · subst d
      exact (avoid c v cb hc hd).elim
    simp only [R,cb,db,if_false] at hc hd
    exact hc.1.symm.trans hd.1
  have hit : R b (t y) := by simp [R,yi]
  obtain ⟨M,kept,pc⟩ := extend_partial ht R reg dis ⟨b,t y,hit⟩
  let K (v) (l) := if l = j then M v else L v l
  refine ⟨m,T,t,K,ht,?_⟩
  intro l hl
  by_cases lj : l = j
  · subst l
    constructor
    case right =>
      intro c
      have eq : {v | K v j = c} = {v | M v = c} := by ext; simp [K]
      rw [eq]
      exact pc c
    intro z
    by_cases zx : z = x
    · subst z
      have xi := ((h _ hi).1 x).trans ((pair x).mpr (.inl rfl))
      have eq := kept b (t x) (by simp [R,xi])
      simpa [K,alter,b] using eq
    have rz : R (C z j) (t z) := by
      have lab := (h j hj).1 z
      by_cases same : C z j = b
      · simp [R,lab,same]
      have nx : C z j ≠ C x j := fun he => zx (sx z he)
      simp [R,lab,same,(h i hi).1 z,into z same nx]
    simpa [K,alter,zx] using kept (C z j) (t z) rz
  refine ⟨fun z => by simpa [K,alter,lj] using (h l hl).1 z,?_⟩
  intro c
  have eq : {v | K v l = c} = {v | L v l = c} := by ext; simp [K,lj]
  rw [eq]
  exact (h l hl).2 c

/-- A first failure with seven or more columns forces a different
j-class to mix two outside i-classes. -/
theorem First.must_mix (h : First C S) (big : 7 ≤ S.card) (hi : i ∈ S) (hj : j ∈ S)
    (ij : i ≠ j) (xy : x ≠ y)
    (pair : ∀ w, C w i = a ↔ w = x ∨ w = y) (sx : Alone C x j) :
    ∃ u v, C u j ≠ C y j ∧ C u j ≠ C x j ∧ C u j = C v j ∧ C u i ≠ C v i := by
  classical
  by_contra! no
  obtain ⟨r,_,nr,_⟩ := h.critical.complement_big hi a
  have one (c : Fin 4) : ∃ d, d ≠ a ∧
      ∀ z, C z j ≠ C y j → C z j ≠ C x j → C z j = c → C z i = d := by
    by_cases ex : ∃ u, C u j ≠ C y j ∧ C u j ≠ C x j ∧ C u j = c
    · obtain ⟨u,yu,xu,eu⟩ := ex
      refine ⟨C u i,?_,fun z hy hx eq => no z u hy hx (eq.trans eu.symm)⟩
      intro eq
      rcases (pair u).mp eq with rfl | rfl
      · exact xu rfl
      · exact yu rfl
    exact ⟨C r i,nr,fun z hy hx eq => (ex ⟨z,hy,hx,eq⟩).elim⟩
  let g (c) := Classical.choose (one c)
  have off (c) : g c ≠ a := (Classical.choose_spec (one c)).1
  have into (z) (hy : C z j ≠ C y j) (hx : C z j ≠ C x j) : C z i = g (C z j) :=
    (Classical.choose_spec (one (C z j))).2 z hy hx rfl
  let D := (S.erase i).erase j
  have fix (d) (hd : d ∈ D) : Compatible (alter C x j (C y j)) (S.erase d) := by
    obtain ⟨dj,mem⟩ := Finset.mem_erase.mp hd
    obtain ⟨di,ds⟩ := Finset.mem_erase.mp mem
    exact (h.critical.2 d ds).merge_pair (Finset.mem_erase.mpr ⟨di.symm,hi⟩)
      (Finset.mem_erase.mpr ⟨dj.symm,hj⟩) pair sx off into
  have lim := h.four_omissions hj sx (fun e => xy (sx y e).symm)
    ⟨y,rfl⟩ (Finset.notMem_erase j _) fix
  have ji : j ∈ S.erase i := Finset.mem_erase.mpr ⟨ij.symm,hj⟩
  rw [Finset.card_erase_of_mem ji,Finset.card_erase_of_mem hi] at lim
  omega

end Mixing


section Separate

open SimpleGraph

variable {n k m : ℕ} {C : Fin n → Fin k → Fin 4} {U : Finset (Fin k)}
    {P : Fin n → Prop} {T : SimpleGraph (Fin m)} {t : Fin n ↪ Fin m}
    {L : Fin m → Fin k → Fin 4}

/-- Disjoint connected covers of opposite sides suffice for marking. -/
lemma mark_regions (ht : T.IsTree)
    (ok : ∀ i ∈ U, (∀ x, L (t x) i = C x i) ∧
      ∀ a, (T.induce {v | L v i = a}).Preconnected)
    {B D : Fin m → Prop} (left : Region T B) (right : Region T D)
    (dis : ∀ v, B v → D v → False) (inside : ∀ z, P z → B (t z))
    (outside : ∀ z, ¬ P z → D (t z)) : Marked C U P := by
  classical
  let F := (U ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun p => Cross C P p.1 p.2)
  let A (p : Fin k × Fin 4) (v : Fin m) := L v p.1 = p.2
  have info {p} (hp : p ∈ F) : p.1 ∈ U ∧ Cross C P p.1 p.2 :=
    ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩
  have reg (p) (hp : p ∈ F) : Region T (A p) :=
    fun _ _ hx hy => within_reach ((ok p.1 (info hp).1).2 p.2) hx hy
  have meet (p) (hp : p ∈ F) (q) (hq : q ∈ F) : ∃ v, A p v ∧ A q v := by
    obtain ⟨ip,cp⟩ := info hp
    obtain ⟨iq,cq⟩ := info hq
    obtain ⟨x,y,px,ny,xp,yp⟩ := cp
    obtain ⟨z,w,pz,nw,zq,wq⟩ := cq
    have a : A p (t x) := ((ok _ ip).1 x).trans xp
    have b : A p (t y) := ((ok _ ip).1 y).trans yp
    have c : A q (t z) := ((ok _ iq).1 z).trans zq
    have d : A q (t w) := ((ok _ iq).1 w).trans wq
    by_contra! no
    exact no_rectangle ht.isAcyclic (left _ _ (inside x px) (inside z pz))
      (right _ _ (outside y ny) (outside w nw)) (reg p hp _ _ a b) (reg q hq _ _ c d)
      (inside x px) (outside y ny) dis no
  obtain ⟨v,hv⟩ := tree_helly ht A F reg meet
  refine ⟨m,T,t,L,v,ht,?_⟩
  intro l hl
  refine ⟨(ok l hl).1,(ok l hl).2,?_⟩
  intro x y hx hy eq
  exact hv (l,C x l) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hl,Finset.mem_univ _⟩,x,y,hx,hy,rfl,eq.symm⟩)

end Separate


section Pattern

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i j l : Fin k} {a b c d : Fin 4} {x y : Fin n}

lemma four_cover (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) (r : Fin 4) : r = a ∨ r = b ∨ r = c ∨ r = d := by
  have size : ({a,b,c,d} : Finset (Fin 4)).card = 4 := by
    simp [ab,ac,ad,bc,bd,cd]
  have eq := Finset.eq_univ_of_card _ (size.trans (Fintype.card_fin 4).symm)
  have mem : r ∈ ({a,b,c,d} : Finset (Fin 4)) := eq.symm ▸ Finset.mem_univ r
  simpa using mem

lemma fourth (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ d : Fin 4, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  have lt : ({a,b,c} : Finset (Fin 4)).card < Finset.univ.card (α := Fin 4) := by
    simp [ab,ac,bc]
  obtain ⟨d,_,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
  exact ⟨d,Ne.symm miss.1,Ne.symm miss.2.1,Ne.symm miss.2.2⟩

/-- The two rows that witness mixing must come from the two remaining
classes of i. This fixes their order up to swapping them. -/
lemma First.mix_two (h : First C S) (big : 7 ≤ S.card) (hi : i ∈ S) (hj : j ∈ S)
    (ij : i ≠ j) (xy : x ≠ y)
    (pair : ∀ w, C w i = a ↔ w = x ∨ w = y) (sx : Alone C x j)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (whole : ∀ w, C w i = b → C w j = C y j) :
    ∃ v z, C v i = c ∧ C z i = d ∧ C v j = C z j ∧ C z j ≠ C y j ∧ C z j ≠ C x j := by
  obtain ⟨u,v,ny,nx,eq,diff⟩ := h.must_mix big hi hj ij xy pair sx
  have either (r) (e : C r j = C u j) : C r i = c ∨ C r i = d := by
    rcases four_cover ab ac ad bc bd cd (C r i) with ra | rb | rest
    · rcases (pair r).mp ra with rx | ry
      · exact (nx (e.symm.trans (congrArg (fun w => C w j) rx))).elim
      · exact (ny (e.symm.trans (congrArg (fun w => C w j) ry))).elim
    · exact (ny (e.symm.trans (whole r rb))).elim
    exact rest
  rcases either u rfl with uc | ud
  · have vd := (either v eq.symm).resolve_left (fun vc => diff (uc.trans vc.symm))
    exact ⟨u,v,uc,vd,eq,fun e => ny (eq.trans e),fun e => nx (eq.trans e)⟩
  have vc := (either v eq.symm).resolve_right (fun vd => diff (ud.trans vd.symm))
  exact ⟨v,u,vc,ud,eq.symm,ny,nx⟩

/-- A fourth state of l whose rows all lie in fixed i- and j-classes.
The other side is connected through the three witnessed overlaps. -/
structure Forced (C : Fin n → Fin k → Fin 4) (i j l : Fin k)
    (x y u z : Fin n) : Prop where
  off : C z i ≠ C x i
  away : C z j ≠ C y j
  kdiff : C z l ≠ C x l
  fdiff : C z l ≠ C u l
  xy : C y i = C x i
  yu : C u j = C y j
  inside : ∀ r, C r l = C z l → C r i = C z i ∧ C r j = C z j
  outside : ∀ r, C r l ≠ C z l → C r i = C x i ∨ C r l = C x l ∨ C r l = C u l

lemma Forced.mark {u z : Fin n} (f : Forced C i j l x y u z)
    (disp : Compatible C S) (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S) :
    Marked C S (fun r => C r l = C z l) := by
  obtain ⟨m,T,t,L,ht,h⟩ := disp
  have reg (q) (hq : q ∈ S) (e) : Region T (fun v => L v q = e) :=
    fun _ _ ha hb => within_reach ((h q hq).2 e) ha hb
  have data (q) (hq : q ∈ S) (r) : L (t r) q = C r q := (h q hq).1 r
  have left := intersect_regions ht.isAcyclic (reg l hl (C z l))
    (intersect_regions ht.isAcyclic (reg i hi (C z i)) (reg j hj (C z j)))
  have ak := (reg i hi (C x i)).union (reg l hl (C x l)) (data i hi x) (data l hl x)
  have hf := (reg j hj (C y j)).union (reg l hl (C u l))
    ((data j hj u).trans f.yu) (data l hl u)
  have right := ak.union hf (z := t y) (.inl ((data i hi y).trans f.xy)) (.inl (data j hj y))
  refine mark_regions ht h left right ?_ ?_ ?_
  · rintro v ⟨a,b,c⟩ ((p|q)|(r|s))
    · exact f.off (b.symm.trans p)
    · exact f.kdiff (a.symm.trans q)
    · exact f.away (c.symm.trans r)
    · exact f.fdiff (a.symm.trans s)
  · intro r hr
    exact ⟨(data _ hl r).trans hr,(data _ hi r).trans (f.inside r hr).1,
      (data _ hj r).trans (f.inside r hr).2⟩
  · intro r hr
    rcases f.outside r hr with a | b | c
    · exact .inl (.inl ((data _ hi r).trans a))
    · exact .inl (.inr ((data _ hl r).trans b))
    · exact .inr (.inr ((data _ hl r).trans c))

lemma First.no_forced (h : First C S) (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S)
    {u z : Fin n} (f : Forced C i j l x y u z) (sy : Alone C y l)
    (large : 10 ≤ S.card ∨ (8 ≤ S.card ∧ FullArityAtFive)) :
    False := by
  have zy : C z l ≠ C y l := fun e =>
    f.off ((congrArg (fun r => C r i) (sy z e)).trans f.xy)
  obtain ⟨v,w,hv,hw,vw⟩ := h.other_labels_repeat hl sy large _ zy
  have left : BigSide (fun r => C r l = C z l) := ⟨v,w,hv,hw,vw⟩
  have right := h.critical.complement_big hl (C z l)
  let D := ((S.erase i).erase j).erase l
  have low : S.card ≤ D.card + 3 := by
    have remove (U : Finset (Fin k)) (q : Fin k) : U.card ≤ (U.erase q).card + 1 := by
      by_cases e : q ∈ U
      · rw [Finset.card_erase_of_mem e]; omega
      rw [Finset.erase_eq_of_notMem e]; omega
    have p := remove S i
    have q := remove (S.erase i) j
    have r := remove ((S.erase i).erase j) l
    unfold D
    omega
  have expose (d) (hd : d ∈ D) : Marked C (S.erase d) (fun r => C r l = C z l) := by
    obtain ⟨dl,m⟩ := Finset.mem_erase.mp hd
    obtain ⟨dj,nj⟩ := Finset.mem_erase.mp m
    obtain ⟨di,ds⟩ := Finset.mem_erase.mp nj
    exact f.mark (h.critical.2 d ds) (Finset.mem_erase.mpr ⟨di.symm,hi⟩)
      (Finset.mem_erase.mpr ⟨dj.symm,hj⟩) (Finset.mem_erase.mpr ⟨dl.symm,hl⟩)
  rcases large with ten | ⟨eight,arity⟩
  · have bound := h.marked_bound left right (.inl rfl) D expose
    omega
  · have bound := h.marked_bound left right (.inr ⟨rfl,arity⟩) D expose
    omega


/-- A large first failure has a blocked state. Start with a smallest
repeated class. Two disjoint crossing states isolate opposite rows of
that class. Mixing forces a fourth class in an outside column whose
split is marked whenever the three indicated columns are retained. -/
theorem First.exists_blocked (h : First C S)
    (large : 10 ≤ S.card ∨ (8 ≤ S.card ∧ FullArityAtFive)) :
    ∃ i ∈ S, ∃ a, Blocked C S (fun r => C r i = a) := by
  by_contra! free
  have big : 7 ≤ S.card := by rcases large with h1 | ⟨h2,_⟩ <;> omega
  obtain ⟨i,a,minc⟩ := h.smallest_cell
  have hi := minc.1
  obtain ⟨j,hj,l,hl,x,y,xy,ij,il,_,pair,sx,sy,H,K,dis⟩ :=
    h.smallest_pair minc large (free i hi a)
  have xa := (pair x).mpr (.inl rfl)
  have ya := (pair y).mpr (.inr rfl)
  have xj : C x j ≠ C y j := fun e => xy (sx y e.symm).symm
  have yl : C y l ≠ C x l := fun e => xy (sy x e.symm)
  obtain ⟨_,p,_,pa,_,ph⟩ := id H
  obtain ⟨_,q,_,qa,_,qk⟩ := id K
  let b := C p i
  let c := C q i
  have ab : a ≠ b := Ne.symm pa
  have ac : a ≠ c := Ne.symm qa
  have wholeH (r) (e : C r i = b) : C r j = C y j :=
    H.whole hi (free j hj _) ⟨x,xa,xj⟩ pa ph e
  have wholeK (r) (e : C r i = c) : C r l = C x l :=
    K.whole hi (free l hl _) ⟨y,ya,yl⟩ qa qk e
  have bc : b ≠ c := fun e => dis p ph (wholeK p e)
  obtain ⟨d,ad,bd,cd⟩ := fourth ab ac bc
  obtain ⟨v,z,vc,zd,vz,zh,zx⟩ :=
    h.mix_two big hi hj ij xy pair sx ab ac ad bc bd cd wholeH
  have flip (r) : C r i = a ↔ r = y ∨ r = x := (pair r).trans or_comm
  obtain ⟨u,w,ub,wd,uw,wk,_⟩ :=
    h.mix_two big hi hl il xy.symm flip sy ac ab ad bc.symm cd bd wholeK
  have uh := wholeH u ub
  have vk := wholeK v vc
  have uk : C u l ≠ C x l := dis u uh
  have zk : C z l ≠ C x l := by
    intro e
    exact wk (K.whole hi (free l hl _) ⟨y,ya,yl⟩ (fun ea => ad (ea.symm.trans zd))
      e (wd.trans zd.symm))
  have kcross : Cross C (fun r => C r j = C z j) l (C x l) :=
    ⟨v,x,vz,Ne.symm zx,vk,rfl⟩
  have zf : C z l ≠ C u l := by
    intro eq
    have uz : C u j ≠ C z j := fun e => zh (e.symm.trans uh)
    exact free j hj (C z j) ⟨l,hl,C u l,C x l,uk,⟨z,u,rfl,uz,eq,rfl⟩,kcross⟩
  have zy : C z l ≠ C y l := fun e =>
    ad (ya.symm.trans ((congrArg (fun r => C r i) (sy z e).symm).trans zd))
  have inside (r) (hr : C r l = C z l) : C r i = C z i ∧ C r j = C z j := by
    have rz : C r j = C z j := by
      by_contra miss
      exact free j hj (C z j) ⟨l,hl,C z l,C x l,zk,⟨z,r,rfl,miss,rfl,hr⟩,kcross⟩
    refine ⟨?_,rz⟩
    rcases four_cover ab ac ad bc bd cd (C r i) with ra|rb|rc|rd
    · rcases (pair r).mp ra with rx|ry
      · exact (zx (rz.symm.trans (congrArg (fun t => C t j) rx))).elim
      · exact (zh (rz.symm.trans (congrArg (fun t => C t j) ry))).elim
    · exact (zh (rz.symm.trans (wholeH r rb))).elim
    · exact (zk (hr.symm.trans (wholeK r rc))).elim
    exact rd.trans zd.symm
  have uy : C u l ≠ C y l := fun e =>
    ab (ya.symm.trans ((congrArg (fun r => C r i) (sy u e).symm).trans ub))
  have outside (r) (hr : C r l ≠ C z l) :
      C r i = C x i ∨ C r l = C x l ∨ C r l = C u l := by
    rcases four_cover zy zk zf yl uy.symm uk.symm (C r l) with rz|ry|rx|ru
    · exact (hr rz).elim
    · exact .inl ((congrArg (fun t => C t i) (sy r ry)).trans (ya.trans xa.symm))
    · exact .inr (.inl rx)
    exact .inr (.inr ru)
  have force : Forced C i j l x y u z :=
    ⟨fun e => ad (xa.symm.trans (e.symm.trans zd)),zh,zk,zf,ya.trans xa.symm,uh,inside,outside⟩
  exact h.no_forced hi hj hl force sy large

/-- Combining the blocked-state count with the exclusion of the
unblocked case improves the unconditional witness bound. -/
theorem First.smaller_box (h : First C S) : S.card ≤ 12 ∧ n ≤ 34 := by
  have cap : S.card ≤ 12 := by
    by_contra! big
    obtain ⟨l,hl,b,block⟩ := h.exists_blocked (.inl (by omega))
    exact (h.thirteen big hl).2 b block
  have rows := h.linear_bound
  exact ⟨cap,by omega⟩

theorem upper_iff_34_by_12 : Locality 5 ↔ BoxTest 34 12 := by
  constructor
  · exact fun loc => loc 34 12
  intro test
  apply locality_iff_no_first.mpr
  intro m l D U h
  exact h.refutes_box h.smaller_box.2 h.smaller_box.1 test

theorem exact_iff_34_by_12 : (Locality 5 ∧ ¬ Locality 4) ↔ BoxTest 34 12 :=
  ⟨fun h => upper_iff_34_by_12.mp h.1,fun test => ⟨upper_iff_34_by_12.mpr test,lower_bound⟩⟩

end Pattern


section Escape

open SimpleGraph

variable {n k m : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i j : Fin k} {a : Fin 4} {x : Fin n}
    {T : SimpleGraph (Fin m)} {t : Fin n ↪ Fin m} {L : Fin m → Fin k → Fin 4}

/-- An attempted merger into a is feasible if every other repeated
state of x meets the a-region in this display. Singleton states can be
moved to a pendant copy without keeping the old colour at the vertex. -/
lemma merger_of_contacts (ht : T.IsTree)
    (ok : ∀ j ∈ S, (∀ z, L (t z) j = C z j) ∧
      ∀ b, (T.induce {v | L v j = b}).Preconnected)
    (hi : i ∈ S) {y : Fin n} (ya : C y i = a) (ax : a ≠ C x i)
    (meet : ∀ j ∈ S, j ≠ i → ¬ Alone C x j → ∃ v, L v i = a ∧ L v j = C x j) :
    Compatible (alter C x i a) S := by
  classical
  let U := S.filter (fun j => j = i ∨ ¬ Alone C x j)
  let D := alter C x i a
  let P := fun j v => L v j = D x j
  have reg (j) (hj : j ∈ U) : Region T (P j) :=
    fun _ _ h g => within_reach ((ok j (Finset.mem_filter.mp hj).1).2 _) h g
  have self : D x i = a := by simp [D,alter]
  have rest (j) (ji : j ≠ i) : D x j = C x j := by simp [D,alter,ji]
  have touch (j) (hj : j ∈ U) : ∃ v, P i v ∧ P j v := by
    obtain ⟨mem,cond⟩ := Finset.mem_filter.mp hj
    by_cases eq : j = i
    · subst j
      have e : P i (t y) := ((ok _ hi).1 y).trans (ya.trans self.symm)
      exact ⟨_,e,e⟩
    obtain ⟨v,u,w⟩ := meet j mem eq (cond.resolve_left eq)
    exact ⟨v,u.trans self.symm,w.trans (rest j eq).symm⟩
  have all (j) (hj : j ∈ U) (l) (hl : l ∈ U) : ∃ v, P j v ∧ P l v := by
    by_cases ji : j = i
    · subst j; exact touch l hl
    by_cases li : l = i
    · subst l
      obtain ⟨v,u,w⟩ := touch j hj
      exact ⟨v,w,u⟩
    exact ⟨t x,((ok _ (Finset.mem_filter.mp hj).1).1 x).trans (rest _ ji).symm,
      ((ok _ (Finset.mem_filter.mp hl).1).1 x).trans (rest _ li).symm⟩
  obtain ⟨r,hr⟩ := tree_helly ht P U reg all
  have xy : y ≠ x := fun eq => ax (ya.symm.trans (congrArg (fun v => C v i) eq))
  let f := fun z => if z = x then y else z
  have nx (z) : f z ≠ x := by by_cases e : z = x <;> simp [f,e,xy]
  have one (j) : ∃ F : Fin (m+1) → Fin 4, j ∈ S →
      (∀ z, F (moveTaxon t x z) = D z j) ∧
      ∀ b, ((attachLeaf T r).induce {v | F v = b}).Preconnected := by
    by_cases hj : j ∈ S
    · have hit (z) (hz : L (t (f z)) j = D x j) : L r j = D x j := by
        apply hr j
        apply Finset.mem_filter.mpr
        refine ⟨hj,or_iff_not_imp_left.mpr ?_⟩
        intro ne single
        exact nx z (single _ (((ok j hj).1 _).symm.trans (hz.trans (rest _ ne))))
      obtain ⟨F,h0,old,pc⟩ := marker_column ht (fun v => L v j) (ok _ hj).2
        r (D x j) (fun z => t (f z)) y hit
      refine ⟨F,fun _ => ⟨?_,pc⟩⟩
      intro z
      change F (if z = x then 0 else (t z).succ) = _
      by_cases e : z = x
      · subst z; simpa using h0
      have eq : f z = z := if_neg e
      have keep := old z
      rw [eq] at keep
      simpa [D,alter,e] using keep.trans ((ok j hj).1 z)
    exact ⟨fun _ => 0,fun h => (hj h).elim⟩
  exact ⟨m+1,attachLeaf T r,moveTaxon t x,(fun v j => Classical.choose (one j) v),
    attach_tree ht _,fun j => Classical.choose_spec (one j)⟩

/-- Choose the deletion before choosing the disjoint state. Keep a
specified blocker j and a display on which the merger is impossible. -/
lemma First.missed_merger (h : First C S) (big : 7 ≤ S.card)
    (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (sx : Alone C x i) (ax : a ≠ C x i) (obs : ∃ y, C y i = a) :
    ∃ U ⊆ S, i ∈ U ∧ j ∈ U ∧ Compatible C U ∧ ¬ Compatible (alter C x i a) U := by
  by_contra! all
  let D := (S.erase j).erase i
  have fix (d) (hd : d ∈ D) : Compatible (alter C x i a) (S.erase d) := by
    obtain ⟨di,mem⟩ := Finset.mem_erase.mp hd
    obtain ⟨dj,ds⟩ := Finset.mem_erase.mp mem
    exact all _ (Finset.erase_subset _ _) (Finset.mem_erase.mpr ⟨di.symm,hi⟩)
      (Finset.mem_erase.mpr ⟨dj.symm,hj⟩) (h.critical.2 d ds)
  have lim := h.four_omissions hi sx ax obs (Finset.notMem_erase _ _) fix
  have im : i ∈ S.erase j := Finset.mem_erase.mpr ⟨ij,hi⟩
  rw [Finset.card_erase_of_mem im,Finset.card_erase_of_mem hj] at lim
  omega


variable {g : Fin k} {b c p q : Fin 4} {y : Fin n}

/-- If a disjoint connected cover contains all the rows beyond the
blocked class A, it and A would separate the two crossing states. -/
lemma blocked_cover (ht : T.IsTree)
    (ok : ∀ j ∈ S, (∀ z, L (t z) j = C z j) ∧
      ∀ d, (T.induce {v | L v j = d}).Preconnected)
    (hj : j ∈ S) (ne : p ≠ q)
    (hp : Cross C (fun r => C r i = a) j p) (hq : Cross C (fun r => C r i = a) j q)
    {A B : Fin m → Prop} (ra : Region T A) (rb : Region T B)
    (ab : ∀ v, A v → B v → False)
    (inside : ∀ r, C r i = a → A (t r)) (outside : ∀ r, C r i ≠ a → B (t r)) :
    False := by
  obtain ⟨u,v,hu,hv,pu,pv⟩ := hp
  obtain ⟨w,z,hw,hz,qw,qz⟩ := hq
  have reg (d) : Region T (fun s => L s j = d) :=
    fun _ _ h e => within_reach ((ok _ hj).2 d) h e
  exact no_rectangle ht.isAcyclic (ra _ _ (inside u hu) (inside w hw))
    (rb _ _ (outside v hv) (outside z hz))
    (reg p _ _ (((ok _ hj).1 u).trans pu) (((ok _ hj).1 v).trans pv))
    (reg q _ _ (((ok _ hj).1 w).trans qw) (((ok _ hj).1 z).trans qz))
    (inside u hu) (outside v hv) ab (fun _ ep eq => ne (ep.symm.trans eq))

/-- The blocking column has a crossing class that avoids any given
other i-class. Two classes reaching both would form a rectangle. -/
lemma blocker_link (ht : T.IsTree)
    (ok : ∀ j ∈ S, (∀ z, L (t z) j = C z j) ∧
      ∀ d, (T.induce {v | L v j = d}).Preconnected)
    (hi : i ∈ S) (hj : j ∈ S) (ne : p ≠ q) (ac : a ≠ c)
    (hp : Cross C (fun r => C r i = a) j p) (hq : Cross C (fun r => C r i = a) j q) :
    ∃ d, Cross C (fun r => C r i = a) j d ∧ ∀ v, L v j = d → L v i ≠ c := by
  by_contra! touch
  obtain ⟨v,pv,cv⟩ := touch p hp
  obtain ⟨z,qz,cz⟩ := touch q hq
  obtain ⟨u,_,hu,_,pu,_⟩ := hp
  obtain ⟨w,_,hw,_,qw,_⟩ := hq
  have reg (l) (hl : l ∈ S) (d) : Region T (fun s => L s l = d) :=
    fun _ _ h e => within_reach ((ok _ hl).2 d) h e
  have data (l) (hl : l ∈ S) := (ok l hl).1
  exact no_rectangle ht.isAcyclic
    (reg i hi a _ _ ((data _ hi u).trans hu) ((data _ hi w).trans hw))
    (reg i hi c _ _ cv cz)
    (reg j hj p _ _ ((data _ hj u).trans pu) pv)
    (reg j hj q _ _ ((data _ hj w).trans qw) qz)
    ((data _ hi u).trans hu) cv (fun _ ea ec => ac (ea.symm.trans ec))
    (fun _ ep eq => ne (ep.symm.trans eq))

/-- A disjoint state through x can meet just one of the two remaining
classes. The proof chooses a display only for finding this data pattern. -/
theorem First.escape_pattern (h : First C S) (big : 7 ≤ S.card)
    (hi : i ∈ S) (hj : j ∈ S) (sx : Alone C x i) (ax : a ≠ C x i)
    (ne : p ≠ q)
    (hp : Cross C (fun r => C r i = a) j p) (hq : Cross C (fun r => C r i = a) j q) :
    ∃ g ∈ S, ∃ y c, C y g = C x g ∧ C y i ≠ a ∧ C y i ≠ C x i ∧
      a ≠ c ∧ C x i ≠ c ∧ C y i ≠ c ∧
      (∀ z, C z i = a → C z g ≠ C x g) ∧ (∀ z, C z i = c → C z g ≠ C x g) := by
  obtain ⟨u,v,hu,hv,pu,pv⟩ := id hp
  have ij : i ≠ j := by
    intro e
    subst j
    exact hv (pv.trans (pu.symm.trans hu))
  obtain ⟨U,sub,ii,jj,⟨m,T,t,L,ht,ok⟩,bad⟩ :=
    h.missed_merger big hi hj ij sx ax ⟨u,hu⟩
  have ex : ∃ g ∈ U, g ≠ i ∧ ¬ Alone C x g ∧ ∀ v, L v i = a → L v g ≠ C x g := by
    by_contra! meet
    exact bad (merger_of_contacts ht ok ii hu ax meet)
  obtain ⟨g,hg,_,ns,avoid⟩ := ex
  unfold Alone at ns
  push Not at ns
  obtain ⟨y,yg,yx⟩ := ns
  have data (l) (hl : l ∈ U) := (ok l hl).1
  have no (z) (e : C z i = a) : C z g ≠ C x g :=
    fun ez => avoid _ ((data _ ii z).trans e) ((data _ hg z).trans ez)
  have ya : C y i ≠ a := fun e => no y e yg
  have diff : C y i ≠ C x i := fun e => yx (sx y e)
  obtain ⟨c,ac,xc,yc⟩ := fourth ax ya.symm diff.symm
  refine ⟨g,sub hg,y,c,yg,ya,diff,ac,xc,yc,no,?_⟩
  intro z zc zg
  have reg (l) (hl : l ∈ U) (d) : Region T (fun r => L r l = d) :=
    fun _ _ e f => within_reach ((ok _ hl).2 d) e f
  have left := (reg g hg (C x g)).union (reg i ii (C y i))
    ((data _ hg y).trans yg) (data _ ii y)
  have rest := left.union (reg i ii c) (z := t z) (.inl ((data _ hg z).trans zg))
    ((data _ ii z).trans zc)
  refine blocked_cover ht ok jj ne hp hq (reg i ii a) rest ?_
    (fun r e => (data _ ii r).trans e) ?_
  · rintro r ra ((e | f) | d)
    · exact avoid r ra e
    · exact ya (f.symm.trans ra)
    · exact ac (ra.symm.trans d)
  · intro r nr
    rcases four_cover ax ya.symm ac diff.symm xc yc (C r i) with ra|rx|ry|rc
    · exact (nr ra).elim
    · have eq := sx r rx
      subst r
      exact .inl (.inl (data _ hg x))
    · exact .inl (.inr ((data _ ii r).trans ry))
    · exact .inr ((data _ ii r).trans rc)


/-- Reuse only the observed pattern from the chosen tree. In a new tree
the g-class through x may meet the full c-region. If so, all observed
c-rows have one common g-label, so trim their region to that label. -/
lemma trimmed_region (ht : T.IsTree)
    (ok : ∀ j ∈ S, (∀ z, L (t z) j = C z j) ∧
      ∀ d, (T.induce {v | L v j = d}).Preconnected)
    (hi : i ∈ S) (hj : j ∈ S) (hg : g ∈ S) (sx : Alone C x i)
    (ne : p ≠ q)
    (hp : Cross C (fun r => C r i = a) j p) (hq : Cross C (fun r => C r i = a) j q)
    (ax : a ≠ C x i) (yg : C y g = C x g) (ya : C y i ≠ a) (yx : C y i ≠ C x i)
    (ac : a ≠ c) (xc : C x i ≠ c) (yc : C y i ≠ c)
    (na : ∀ z, C z i = a → C z g ≠ C x g) (nc : ∀ z, C z i = c → C z g ≠ C x g)
    {w : Fin n} (wc : C w i = c) :
    ∃ B : Fin m → Prop, Region T B ∧ (∀ r, C r i = c → B (t r)) ∧
      ∀ v, B v → L v i = c ∧ L v g ≠ C x g := by
  have reg (l) (hl : l ∈ S) (d) : Region T (fun r => L r l = d) :=
    fun _ _ e f => within_reach ((ok _ hl).2 d) e f
  have data (l) (hl : l ∈ S) := (ok l hl).1
  by_cases free : ∀ v, L v i = c → L v g ≠ C x g
  · exact ⟨_,reg i hi c,fun r e => (data _ hi r).trans e,fun v h => ⟨h,free v h⟩⟩
  push Not at free
  obtain ⟨s,sc,sg⟩ := free
  have left := (reg g hg (C x g)).union (reg i hi (C y i))
    ((data _ hg y).trans yg) (data _ hi y)
  have rest := left.union (reg i hi c) (z := s) (.inl sg) sc
  let R := fun v => (L v g = C x g ∨ L v i = C y i) ∨ L v i = c
  have cover (r) (nr : C r i ≠ a) : R (t r) := by
    rcases four_cover ax ya.symm ac yx.symm xc yc (C r i) with ra|rx|ry|rc
    · exact (nr ra).elim
    · have eq := sx r rx
      subst r
      exact .inl (.inl (data _ hg x))
    · exact .inl (.inr ((data _ hi r).trans ry))
    · exact .inr ((data _ hi r).trans rc)
  have touch : ∃ v, L v i = a ∧ L v g = C x g := by
    by_contra! miss
    refine blocked_cover ht ok hj ne hp hq (reg i hi a) rest ?_
      (fun r e => (data _ hi r).trans e) cover
    rintro v va ((e|f)|d)
    · exact miss v va e
    · exact ya (f.symm.trans va)
    · exact ac (va.symm.trans d)
  obtain ⟨v,va,vg⟩ := touch
  obtain ⟨u,_,ua,_⟩ := id hp
  have many : ∃ r, C r i = a ∧ C r g ≠ C u g := by
    by_contra! one
    have small := intersect_regions ht.isAcyclic (reg i hi a) (reg g hg (C u g))
    refine blocked_cover ht ok hj ne hp hq small rest ?_
      (fun r e => ⟨(data _ hi r).trans e,(data _ hg r).trans (one r e)⟩) cover
    rintro r ⟨ra,rg⟩ ((e|f)|d)
    · exact na u ua (rg.symm.trans e)
    · exact ya (f.symm.trans ra)
    · exact ac (ra.symm.trans d)
  obtain ⟨r,ra,ru⟩ := many
  have separate (e f) (ea : C e i = a) (fc : C f i = c) : C e g ≠ C f g := by
    intro same
    exact no_rectangle ht.isAcyclic
      (reg i hi a _ _ va ((data _ hi e).trans ea))
      (reg i hi c _ _ sc ((data _ hi f).trans fc))
      (reg g hg (C x g) _ _ vg sg)
      (reg g hg (C e g) _ _ (data _ hg e) ((data _ hg f).trans same.symm))
      va sc (fun _ h l => ac (h.symm.trans l))
      (fun _ h l => na e ea (l.symm.trans h))
  have one (z) (zc : C z i = c) : C z g = C w g := by
    rcases four_cover (na r ra) ru (separate r w ra wc) (na u ua).symm (nc w wc).symm
      (separate u w ua wc) (C z g) with er|ex|eu|ew
    · exact (separate r z ra zc er.symm).elim
    · exact (nc z zc ex).elim
    · exact (separate u z ua zc eu.symm).elim
    exact ew
  refine ⟨_,intersect_regions ht.isAcyclic (reg i hi c) (reg g hg (C w g)),
    fun z zc => ⟨(data _ hi z).trans zc,(data _ hg z).trans (one z zc)⟩,?_⟩
  exact fun z h => ⟨h.1,fun e => nc w wc (h.2.symm.trans e)⟩

/-- The same nontrivial cut is marked in every display retaining i,j,g.
No disjointness of interior vertices is transferred between displays. -/
theorem forced_by_block (disp : Compatible C S)
    (hi : i ∈ S) (hj : j ∈ S) (hg : g ∈ S) (sx : Alone C x i)
    (ne : p ≠ q)
    (hp : Cross C (fun r => C r i = a) j p) (hq : Cross C (fun r => C r i = a) j q)
    (ax : a ≠ C x i) (yg : C y g = C x g) (ya : C y i ≠ a) (yx : C y i ≠ C x i)
    (ac : a ≠ c) (xc : C x i ≠ c) (yc : C y i ≠ c)
    (na : ∀ z, C z i = a → C z g ≠ C x g) (nc : ∀ z, C z i = c → C z g ≠ C x g)
    {w : Fin n} (wc : C w i = c) : Marked C S (fun r => C r i = c) := by
  obtain ⟨m,T,t,L,ht,ok⟩ := disp
  obtain ⟨B,rb,cover,avoid⟩ := trimmed_region ht ok hi hj hg sx ne hp hq
    ax yg ya yx ac xc yc na nc wc
  obtain ⟨d,⟨u,v,ua,va,du,dv⟩,miss⟩ := blocker_link ht ok hi hj ne ac hp hq
  have reg (l) (hl : l ∈ S) (e) : Region T (fun r => L r l = e) :=
    fun _ _ h f => within_reach ((ok _ hl).2 e) h f
  have data (l) (hl : l ∈ S) := (ok l hl).1
  have link := (reg i hi a).union (reg j hj d)
    ((data _ hi u).trans ua) ((data _ hj u).trans du)
  have other := (reg g hg (C x g)).union (reg i hi (C y i))
    ((data _ hg y).trans yg) (data _ hi y)
  have far (r) (en : C r i ≠ a) (ec : C r i ≠ c) :
      L (t r) g = C x g ∨ L (t r) i = C y i := by
    rcases four_cover ax ya.symm ac yx.symm xc yc (C r i) with ra|rx|ry|rc
    · exact (en ra).elim
    · have eq := sx r rx
      subst r
      exact .inl (data _ hg x)
    · exact .inr ((data _ hi r).trans ry)
    · exact (ec rc).elim
  have vd := (data _ hj v).trans dv
  have vc : C v i ≠ c := fun e => miss _ vd ((data _ hi v).trans e)
  have right := link.union other (z := t v) (.inr vd) (far v va vc)
  refine mark_regions ht ok rb right ?_ cover ?_
  · rintro s bs ((e|f)|(g1|y1))
    obtain ⟨sc,ng⟩ := avoid s bs
    · exact ac (e.symm.trans sc)
    · exact miss _ f (avoid s bs).1
    · exact (avoid s bs).2 g1
    · exact yc (y1.symm.trans (avoid s bs).1)
  · intro r rc
    by_cases ra : C r i = a
    · exact .inl (.inl ((data _ hi r).trans ra))
    · exact .inr (far r ra rc)


/-- A large first failure cannot contain a blocked class. This is
incompatible with the conclusion of the smallest-cell argument. -/
theorem First.no_blocked (h : First C S)
    (large : 10 ≤ S.card ∨ (8 ≤ S.card ∧ FullArityAtFive))
    (hi : i ∈ S) (block : Blocked C S (fun z => C z i = a)) : False := by
  have ex : ∃ x, Alone C x i := by
    by_contra! ns
    rcases large with ten | ⟨eight,arity⟩
    · have le := h.blocked_count hi ns block (.inl rfl)
      omega
    · have le := h.blocked_count hi ns block (.inr ⟨rfl,arity⟩)
      omega
  obtain ⟨x,sx⟩ := ex
  have ax : a ≠ C x i := by
    intro eq
    rw [eq] at block
    exact sx.unblocked block
  obtain ⟨j,hj,p,q,ne,hp,hq⟩ := block
  have big : 7 ≤ S.card := by rcases large with t | ⟨e,_⟩ <;> omega
  obtain ⟨g,hg,y,c,yg,ya,yx,ac,xc,yc,na,nc⟩ :=
    h.escape_pattern big hi hj sx ax ne hp hq
  obtain ⟨w,r,wc,rc,wr⟩ := h.other_labels_repeat hi sx large c xc.symm
  have left : BigSide (fun z => C z i = c) := ⟨w,r,wc,rc,wr⟩
  have right := h.critical.complement_big hi c
  let D := ((S.erase i).erase j).erase g
  have low : S.card ≤ D.card + 3 := by
    have remove (U : Finset (Fin k)) (q : Fin k) : U.card ≤ (U.erase q).card + 1 := by
      by_cases e : q ∈ U
      · rw [Finset.card_erase_of_mem e]; omega
      rw [Finset.erase_eq_of_notMem e]; omega
    have p := remove S i
    have q := remove (S.erase i) j
    have r := remove ((S.erase i).erase j) g
    unfold D
    omega
  have expose (d) (hd : d ∈ D) : Marked C (S.erase d) (fun z => C z i = c) := by
    obtain ⟨dg,m⟩ := Finset.mem_erase.mp hd
    obtain ⟨dj,nj⟩ := Finset.mem_erase.mp m
    obtain ⟨di,ds⟩ := Finset.mem_erase.mp nj
    exact forced_by_block (h.critical.2 d ds) (Finset.mem_erase.mpr ⟨di.symm,hi⟩)
      (Finset.mem_erase.mpr ⟨dj.symm,hj⟩) (Finset.mem_erase.mpr ⟨dg.symm,hg⟩)
      sx ne hp hq ax yg ya yx ac xc yc na nc wc
  rcases large with ten | ⟨eight,arity⟩
  · have bound := h.marked_bound left right (.inl rfl) D expose
    omega
  · have bound := h.marked_bound left right (.inr ⟨rfl,arity⟩) D expose
    omega

/-- No arity hypothesis is required for the first pair of bounds. -/
theorem First.nine (h : First C S) : S.card ≤ 9 ∧ n ≤ 25 := by
  have limit : S.card ≤ 9 := by
    by_contra! ten
    obtain ⟨j,hj,b,block⟩ := h.exists_blocked (.inl ten)
    exact h.no_blocked (.inl ten) hj block
  have rows := h.linear_bound
  exact ⟨limit,by omega⟩

/-- Under the five-column arity hypothesis only sizes six and seven remain. -/
theorem First.seven (h : First C S) (arity : FullArityAtFive) :
    S.card ≤ 7 ∧ n ≤ 19 := by
  have limit : S.card ≤ 7 := by
    by_contra! eight
    obtain ⟨j,hj,b,block⟩ := h.exists_blocked (.inr ⟨eight,arity⟩)
    exact h.no_blocked (.inr ⟨eight,arity⟩) hj block
  have rows := h.linear_bound
  exact ⟨limit,by omega⟩

end Escape

/-- Unconditional finite reduction, with padding by existing rows and
columns. A proof of the box test is still required. -/
theorem upper_iff_25_by_9 : Locality 5 ↔ BoxTest 25 9 := by
  constructor
  · exact fun loc => loc 25 9
  intro test
  apply locality_iff_no_first.mpr
  intro m l D U h
  exact h.refutes_box h.nine.2 h.nine.1 test

theorem exact_iff_25_by_9 : (Locality 5 ∧ ¬ Locality 4) ↔ BoxTest 25 9 :=
  ⟨fun h => upper_iff_25_by_9.mp h.1,fun test => ⟨upper_iff_25_by_9.mpr test,lower_bound⟩⟩

/-- Smaller alternative with a second finite obligation on arity. -/
theorem upper_iff_19_by_7 (arity : TwelveByFive) : Locality 5 ↔ BoxTest 19 7 := by
  constructor
  · exact fun loc => loc 19 7
  intro test
  apply locality_iff_no_first.mpr
  intro m l D U h
  obtain ⟨cols,rows⟩ := h.seven (arity_iff_twelve_by_five.mpr arity)
  exact h.refutes_box rows cols test

theorem exact_iff_finite_answer : (Locality 5 ∧ ¬ Locality 4) ↔ boxAnswer 25 9 = true := by
  let _ := decideBox 25 9
  exact exact_iff_25_by_9.trans decide_eq_true_eq.symm.to_iff


section Slack

open SimpleGraph

variable {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    {i d : Fin k} {x : Fin n} {b : Fin 4}

/-- If the small display bound is tight, every vertex carries a distinct
observed row. A leaf then exhibits a singleton in some selected column. -/
lemma Compatible.tight_leaf (ok : Compatible C S)
    (inj : Function.Injective (fun z => fun j : S => C z j))
    (tight : 3 * S.card + 1 ≤ n) (two : 2 ≤ n) :
    ∃ i ∈ S, ∃ x, Alone C x i := by
  classical
  obtain ⟨m,le,T,t,L,tree,data⟩ := ok.small_display
  have ti : Function.Injective t := by
    intro r s eq
    apply inj
    funext j
    exact ((data _ j.property).1 r).symm.trans
      ((congrArg (fun v => L v j) eq).trans ((data _ j.property).1 s))
  have low := Fintype.card_le_of_injective _ ti
  rw [Fintype.card_fin,Fintype.card_fin] at low
  have onto := ((Fintype.bijective_iff_injective_and_card t).mpr
    ⟨ti,by rw [Fintype.card_fin,Fintype.card_fin]; omega⟩).2
  let _ : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨u,hu⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨v,e,only⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  obtain ⟨r,rfl⟩ := onto u
  obtain ⟨s,rfl⟩ := onto v
  have diff : ∃ j ∈ S, C r j ≠ C s j := by
    by_contra! same
    exact e.ne (congrArg t (inj (funext (fun j => same _ j.property))))
  obtain ⟨j,hj,ne⟩ := diff
  refine ⟨j,hj,r,?_⟩
  intro z hz
  have reach := within_reach ((data _ hj).2 (C r j))
    ((data _ hj).1 r) (((data _ hj).1 z).trans hz)
  apply ti
  apply reach_closed reach (fun w => w = t r) rfl
  intro a w adj eq
  subst a
  have ew := only w adj.1
  have same : L w j = C r j := adj.2.2
  rw [ew,(data _ hj).1 s] at same
  exact (ne same.symm).elim

/-- A missing pair prevents the changed row from coinciding with any
other row, provided both relevant columns survive the deletion. -/
lemma First.alter_distinct (h : First C S) (hi : i ∈ S.erase d)
    {l : Fin k} (hl : l ∈ S.erase d) (li : l ≠ i)
    (miss : ∀ z, C z i = b → C z l ≠ C x l) :
    Function.Injective (fun z => fun j : ↥(S.erase d) => alter C x i b z j) := by
  have sep (z) (nz : z ≠ x)
      (eq : ∀ j ∈ S.erase d, alter C x i b z j = alter C x i b x j) : False := by
    have zi : C z i = b := by simpa [alter,nz] using eq i hi
    have zl : C z l = C x l := by simpa [alter,nz,li] using eq l hl
    exact miss z zi zl
  intro u v eq
  have rel (j) (hj : j ∈ S.erase d) : alter C x i b u j = alter C x i b v j :=
    congrFun eq ⟨j,hj⟩
  by_cases ux : u = x
  · subst u
    by_contra ne
    exact sep v (Ne.symm ne) (fun j hj => (rel j hj).symm)
  by_cases vx : v = x
  · subst v
    exact (sep u ux rel).elim
  apply h.delete_injective d
  funext j
  simpa [alter,ux,vx] using rel j j.property

/-- For each possible destination select one missing pair. Some deletion
retains the singleton column and all selected witnesses. A feasible
merger then saves one label without identifying projected rows. -/
theorem First.singleton_slack (h : First C S) (hi : i ∈ S) (sx : Alone C x i) :
    n + 3 ≤ 3 * S.card := by
  classical
  have one (b : Fin 4) : ∃ l : Fin k, b ≠ C x i → (∃ y, C y i = b) →
      l ∈ S ∧ l ≠ i ∧ ∀ z, C z i = b → C z l ≠ C x l := by
    by_cases good : b ≠ C x i ∧ ∃ y, C y i = b
    · obtain ⟨l,hl,li,miss⟩ := h.anchor.missing_pair hi good.1 good.2
      exact ⟨l,fun _ _ => ⟨hl,li,miss⟩⟩
    exact ⟨i,fun a b => (good ⟨a,b⟩).elim⟩
  let f (a : Fin 4) := Classical.choose (one a)
  have cap : (Finset.univ.image f).card ≤ 4 := by
    simpa using (Finset.card_image_le (f := f) (s := Finset.univ))
  have big := h.large
  have size : (Finset.univ.image f).card < (S.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨d,hd,no⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  obtain ⟨di,ds⟩ := Finset.mem_erase.mp hd
  have keep := Finset.mem_erase.mpr ⟨di.symm,hi⟩
  obtain ⟨r,_,nr,_⟩ := h.critical.complement_big hi (C x i)
  obtain ⟨a,ne,obs,ok⟩ := can_absorb (h.critical.2 d ds) keep sx ⟨r,nr⟩
  obtain ⟨hl,li,miss⟩ := Classical.choose_spec (one a) ne obs
  have fd : f a ≠ d := fun e => no (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,e⟩)
  have inj := h.alter_distinct keep (Finset.mem_erase.mpr ⟨fd,hl⟩) li miss
  have count := ok.count_missing inj x keep (alter_saves sx ne obs).2
  rw [Finset.card_erase_of_mem ds] at count
  omega

theorem First.row_bound (h : First C S) : n + 3 ≤ 3 * S.card := by
  by_contra! small
  have big := h.large
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have tight : 3 * (S.erase d).card + 1 ≤ n := by
    rw [Finset.card_erase_of_mem hd]
    omega
  obtain ⟨j,hj,x,sx⟩ := (h.critical.2 d hd).tight_leaf
    (h.delete_injective d) tight (by omega)
  exact small.not_ge (h.singleton_slack (Finset.mem_erase.mp hj).2 sx)

end Slack


section FinalReduction

/-- One obstruction size. Rows can be padded by repetition, and each
one-column deletion must admit a display. -/
def ExcludeSize (c : ℕ) : Prop :=
  ∀ C : Fin (3*c-3) → Fin c → Fin 4, ¬ Critical C Finset.univ

lemma exclude_of_upper (loc : Locality 5) {c : ℕ} (big : 6 ≤ c) : ExcludeSize c := by
  intro C crit
  have le := (locality_iff_critical 5).mp loc _ _ _ _ crit
  rw [Finset.card_univ,Fintype.card_fin] at le
  omega

lemma First.obstruction {n k : ℕ} {C : Fin n → Fin k → Fin 4} {S : Finset (Fin k)}
    (h : First C S) {l : ℕ} (sz : S.card = l+1) : ¬ ExcludeSize (l+1) := by
  intro test
  have ne := Finset.card_pos.mp (show 0 < S.card by omega)
  have rows : n ≤ 3*(l+1)-3 := by have le := h.row_bound; omega
  obtain ⟨D,crit⟩ := h.critical.repeat_rows ne rows
  obtain ⟨f,eq⟩ := cover_columns ne sz.le
  apply test (fun x j => D x (f j))
  constructor
  · rw [select_positive,eq]
    exact crit.1
  · intro j hj
    apply select_positive.mpr
    apply crit.smaller
    · rw [← eq]
      exact Finset.image_mono f (Finset.subset_univ _)
    apply lt_of_le_of_lt Finset.card_image_le
    rw [Finset.card_erase_of_mem hj,Finset.card_univ,Fintype.card_fin,sz]
    omega

/-- These four tests are individually necessary and jointly sufficient.
Each tests criticality, so larger obstructions do not duplicate smaller ones. -/
theorem upper_iff_four_sizes : Locality 5 ↔
    ExcludeSize 6 ∧ ExcludeSize 7 ∧ ExcludeSize 8 ∧ ExcludeSize 9 := by
  constructor
  · intro loc
    exact ⟨exclude_of_upper loc (by decide),exclude_of_upper loc (by decide),
      exclude_of_upper loc (by decide),exclude_of_upper loc (by decide)⟩
  rintro ⟨six,seven,eight,nine⟩
  apply locality_iff_no_first.mpr
  intro n k C S h
  have lower := h.large
  have high := h.nine.1
  rcases (show S.card = 6 ∨ S.card = 7 ∨ S.card = 8 ∨ S.card = 9 by omega) with e|e|e|e
  · exact h.obstruction (l := 5) e six
  · exact h.obstruction (l := 6) e seven
  · exact h.obstruction (l := 7) e eight
  · exact h.obstruction (l := 8) e nine

theorem upper_iff_two_sizes (arity : TwelveByFive) :
    Locality 5 ↔ ExcludeSize 6 ∧ ExcludeSize 7 := by
  constructor
  · intro loc
    exact ⟨exclude_of_upper loc (by decide),exclude_of_upper loc (by decide)⟩
  rintro ⟨six,seven⟩
  apply locality_iff_no_first.mpr
  intro n k C S h
  have lower := h.large
  have high := (h.seven (arity_iff_twelve_by_five.mpr arity)).1
  rcases (show S.card = 6 ∨ S.card = 7 by omega) with e|e
  · exact h.obstruction (l := 5) e six
  · exact h.obstruction (l := 6) e seven

/-- A single fixed test size, still without any classification hypothesis. -/
theorem upper_iff_24_by_9 : Locality 5 ↔ BoxTest 24 9 := by
  constructor
  · exact fun loc => loc 24 9
  intro test
  apply locality_iff_no_first.mpr
  intro n k C S h
  have cols := h.nine.1
  have rows := h.row_bound
  exact h.refutes_box (by omega : n ≤ 24) (l := 8) cols test

theorem upper_iff_18_by_7 (arity : TwelveByFive) : Locality 5 ↔ BoxTest 18 7 := by
  constructor
  · exact fun loc => loc 18 7
  intro test
  apply locality_iff_no_first.mpr
  intro n k C S h
  have cols := (h.seven (arity_iff_twelve_by_five.mpr arity)).1
  have rows := h.row_bound
  exact h.refutes_box (by omega : n ≤ 18) (l := 6) cols test

theorem exact_iff_24_by_9 : (Locality 5 ∧ ¬ Locality 4) ↔ boxAnswer 24 9 = true := by
  let _ := decideBox 24 9
  exact (show (Locality 5 ∧ ¬ Locality 4) ↔ BoxTest 24 9 from
    ⟨fun h => upper_iff_24_by_9.mp h.1,fun test => ⟨upper_iff_24_by_9.mpr test,lower_bound⟩⟩).trans
      decide_eq_true_eq.symm.to_iff

end FinalReduction

end Bio.perfect_phylogeny_local_obstructions_four_states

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

end Bio.perfect_phylogeny_local_obstructions_four_states

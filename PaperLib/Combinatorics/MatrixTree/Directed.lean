/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree

/-!
# Directed Multigraphs and In-Arborescences

Develops directed multigraphs (`DirectedMultigraph`), loop and degree APIs (`IsLoop`, `IsLoopless`,
`outEdges`, `inEdges`, `outdeg`, `indeg`), edge deletion (`deleteEdge`), vertex contraction
(`contractVertex`), underlying undirected multigraphs (`toGraph`, `restrictGraph`), directed
reachability (`ReachesIn`), and in-arborescences (`IsInArborescence`) together with their
characterizations via out-degree counts, reachability, cycle absence, acyclic outgoing edge
choices (`IsAcyclicChoice`, `inArborescenceEquivAcyclicChoice`), and `Graph.IsTree`.

## Main declarations

- `DirectedMultigraph`, `DirectedMultigraph.IsLoop`, `DirectedMultigraph.IsLoopless`,
  `DirectedMultigraph.outEdges`, `DirectedMultigraph.inEdges`, `DirectedMultigraph.outdeg`,
  `DirectedMultigraph.indeg`, `DirectedMultigraph.sum_outdeg_eq_card`,
  `DirectedMultigraph.sum_indeg_eq_card`, `DirectedMultigraph.exists_indeg_le_outdeg`,
  `DirectedMultigraph.exists_outdeg_le_indeg`, `DirectedMultigraph.exists_indeg_lt_outdeg_of_lt`,
  `DirectedMultigraph.exists_outdeg_lt_indeg_of_lt`,
  `DirectedMultigraph.exists_outdeg_pos_and_indeg_le_outdeg`,
  `DirectedMultigraph.deleteEdge`, `DirectedMultigraph.contractVertex`,
  `DirectedMultigraph.toGraph`, `DirectedMultigraph.restrictGraph`
- `DirectedMultigraph.ReachesIn`, `DirectedMultigraph.DirectedWalk`,
  `DirectedMultigraph.reachesIn_iff_nonempty_directedWalk`,
  `DirectedMultigraph.IsInArborescence`, `DirectedMultigraph.IsAcyclicChoice`,
  `DirectedMultigraph.isInArborescence_iff_card`,
  `DirectedMultigraph.IsInArborescence.card_eq_card_sub_one`,
  `DirectedMultigraph.isInArborescence_iff_card_and_reaches`,
  `DirectedMultigraph.isInArborescence_iff_no_cycle`,
  `DirectedMultigraph.inArborescenceEquivAcyclicChoice`,
  `DirectedMultigraph.isInArborescence_iff_isTree_and_outdeg`,
  `DirectedMultigraph.isInArborescence_iff_unique_directedWalk`,
  `DirectedMultigraph.isInArborescence_iff_isTree_and_reaches`,
  `DirectedMultigraph.exists_indeg_eq_zero_of_isInArborescence`

## References

* Erich Cavalcanti, *Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0*,
  arXiv:2105.14425 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Graph

/-- A directed multigraph (quiver) on vertex type `V` and edge type `E`, specified by source and
target maps `src, tgt : E → V`. -/
@[ext]
structure DirectedMultigraph (V E : Type*) where
  /-- Source vertex of a directed edge. -/
  src : E → V
  /-- Target vertex of a directed edge. -/
  tgt : E → V

namespace DirectedMultigraph

/-! ### Loops, Degrees, Edge Deletion, Vertex Contraction, and Underlying Multigraph -/

section Basic

variable {V E : Type*}

/-- An edge `e` of `G` is a loop if its source equals its target. -/
def IsLoop (G : DirectedMultigraph V E) (e : E) : Prop :=
  G.src e = G.tgt e

/-- Definitional expansion of `DirectedMultigraph.IsLoop`. -/
theorem isLoop_def (G : DirectedMultigraph V E) (e : E) :
    G.IsLoop e ↔ G.src e = G.tgt e := Iff.rfl

@[simp, grind =]
theorem isLoop_iff (G : DirectedMultigraph V E) (e : E) :
    G.IsLoop e ↔ G.src e = G.tgt e := Iff.rfl

/-- A directed multigraph is loopless if no edge has equal source and target. -/
def IsLoopless (G : DirectedMultigraph V E) : Prop :=
  ∀ e, G.src e ≠ G.tgt e

/-- Definitional expansion of `DirectedMultigraph.IsLoopless`. -/
theorem isLoopless_def (G : DirectedMultigraph V E) :
    G.IsLoopless ↔ ∀ e, G.src e ≠ G.tgt e := Iff.rfl

/-- Characterization of `DirectedMultigraph.IsLoopless` as absence of loops. -/
theorem isLoopless_iff (G : DirectedMultigraph V E) :
    G.IsLoopless ↔ ∀ e, ¬ G.IsLoop e := Iff.rfl

/-- Finset of edges leaving vertex `v` in `G`. -/
def outEdges [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.src e = v

/-- Finset of edges entering vertex `v` in `G`. -/
def inEdges [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.tgt e = v

/-- Out-degree of vertex `v` in `G`. -/
def outdeg [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) : ℕ :=
  (G.outEdges v).card

/-- In-degree of vertex `v` in `G`. -/
def indeg [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) : ℕ :=
  (G.inEdges v).card

/-- Definitional expansion of `DirectedMultigraph.outEdges`. -/
theorem outEdges_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.outEdges v = Finset.univ.filter fun e ↦ G.src e = v := rfl

/-- Definitional expansion of `DirectedMultigraph.inEdges`. -/
theorem inEdges_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.inEdges v = Finset.univ.filter fun e ↦ G.tgt e = v := rfl

/-- Definitional expansion of `DirectedMultigraph.outdeg`. -/
theorem outdeg_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.outdeg v = (G.outEdges v).card := rfl

/-- Definitional expansion of `DirectedMultigraph.indeg`. -/
theorem indeg_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.indeg v = (G.inEdges v).card := rfl

@[simp, grind =]
theorem mem_outEdges [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) (e : E) :
    e ∈ G.outEdges v ↔ G.src e = v := by simp [outEdges]

@[simp, grind =]
theorem mem_inEdges [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) (e : E) :
    e ∈ G.inEdges v ↔ G.tgt e = v := by simp [inEdges]

/-- The sum of all out-degrees equals the total number of edges. -/
theorem sum_outdeg_eq_card [Fintype V] [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    ∑ v : V, G.outdeg v = Fintype.card E := by
  simpa [outdeg, outEdges] using
    (Finset.card_eq_sum_card_fiberwise (f := G.src) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

/-- The sum of all in-degrees equals the total number of edges. -/
theorem sum_indeg_eq_card [Fintype V] [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    ∑ v : V, G.indeg v = Fintype.card E := by
  simpa [indeg, inEdges] using
    (Finset.card_eq_sum_card_fiberwise (f := G.tgt) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

private theorem sum_outdeg_eq_card_of_subset [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {S : Finset V} (hS : ∀ e : E, G.src e ∈ S) :
    ∑ v ∈ S, G.outdeg v = Fintype.card E := by
  simpa [outdeg, outEdges] using
    (Finset.card_eq_sum_card_fiberwise (f := G.src) (s := Finset.univ) (t := S)
      (fun e _ ↦ hS e)).symm

private theorem sum_indeg_eq_card_of_subset [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {S : Finset V} (hS : ∀ e : E, G.tgt e ∈ S) :
    ∑ v ∈ S, G.indeg v = Fintype.card E := by
  simpa [indeg, inEdges] using
    (Finset.card_eq_sum_card_fiberwise (f := G.tgt) (s := Finset.univ) (t := S)
      (fun e _ ↦ hS e)).symm

/-- Every directed multigraph on a nonempty vertex type with finitely many edges has a vertex `v`
with `indeg v ≤ outdeg v`. -/
theorem exists_indeg_le_outdeg [Fintype E] [DecidableEq V] [Nonempty V]
    (G : DirectedMultigraph V E) :
    ∃ v : V, G.indeg v ≤ G.outdeg v := by
  let S : Finset V :=
    insert (Classical.arbitrary V) (Finset.univ.image G.src ∪ Finset.univ.image G.tgt)
  have hsum_out : ∑ v ∈ S, G.outdeg v = Fintype.card E :=
    G.sum_outdeg_eq_card_of_subset fun e ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hsum_in : ∑ v ∈ S, G.indeg v = Fintype.card E :=
    G.sum_indeg_eq_card_of_subset fun e ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  by_contra h
  push Not at h
  have hlt : ∑ v ∈ S, G.outdeg v < ∑ v ∈ S, G.indeg v :=
    Finset.sum_lt_sum_of_nonempty (Finset.insert_nonempty _ _) (fun v _ ↦ h v)
  rw [hsum_out, hsum_in] at hlt
  exact lt_irrefl _ hlt

/-- Every directed multigraph on a nonempty vertex type with finitely many edges has a vertex `u`
with `outdeg u ≤ indeg u`. -/
theorem exists_outdeg_le_indeg [Fintype E] [DecidableEq V] [Nonempty V]
    (G : DirectedMultigraph V E) :
    ∃ u : V, G.outdeg u ≤ G.indeg u := by
  let S : Finset V :=
    insert (Classical.arbitrary V) (Finset.univ.image G.src ∪ Finset.univ.image G.tgt)
  have hsum_out : ∑ u ∈ S, G.outdeg u = Fintype.card E :=
    G.sum_outdeg_eq_card_of_subset fun e ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hsum_in : ∑ u ∈ S, G.indeg u = Fintype.card E :=
    G.sum_indeg_eq_card_of_subset fun e ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  by_contra h
  push Not at h
  have hlt : ∑ u ∈ S, G.indeg u < ∑ u ∈ S, G.outdeg u :=
    Finset.sum_lt_sum_of_nonempty (Finset.insert_nonempty _ _) (fun u _ ↦ h u)
  rw [hsum_in, hsum_out] at hlt
  exact lt_irrefl _ hlt

/-- If a vertex `r` in a directed multigraph with finitely many edges satisfies
`outdeg r < indeg r`, then there exists another vertex `v ≠ r` with `indeg v < outdeg v`. -/
theorem exists_indeg_lt_outdeg_of_lt [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {r : V} (hr : G.outdeg r < G.indeg r) :
    ∃ v : V, v ≠ r ∧ G.indeg v < G.outdeg v := by
  let S : Finset V := insert r (Finset.univ.image G.src ∪ Finset.univ.image G.tgt)
  have hsum_out : ∑ v ∈ S, G.outdeg v = Fintype.card E :=
    G.sum_outdeg_eq_card_of_subset fun e ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hsum_in : ∑ v ∈ S, G.indeg v = Fintype.card E :=
    G.sum_indeg_eq_card_of_subset fun e ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hsum : ∑ v ∈ S, G.outdeg v = ∑ v ∈ S, G.indeg v := hsum_out.trans hsum_in.symm
  rw [← Finset.add_sum_erase S _ (Finset.mem_insert_self r _),
    ← Finset.add_sum_erase S _ (Finset.mem_insert_self r _)] at hsum
  by_contra h
  push Not at h
  have hle : ∑ v ∈ S.erase r, G.outdeg v ≤ ∑ v ∈ S.erase r, G.indeg v :=
    Finset.sum_le_sum fun v hv ↦ h v (Finset.mem_erase.mp hv).1
  omega

/-- If a vertex `r` in a directed multigraph with finitely many edges satisfies
`indeg r < outdeg r`, then there exists another vertex `u ≠ r` with `outdeg u < indeg u`. -/
theorem exists_outdeg_lt_indeg_of_lt [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {r : V} (hr : G.indeg r < G.outdeg r) :
    ∃ u : V, u ≠ r ∧ G.outdeg u < G.indeg u := by
  let S : Finset V := insert r (Finset.univ.image G.src ∪ Finset.univ.image G.tgt)
  have hsum_out : ∑ u ∈ S, G.outdeg u = Fintype.card E :=
    G.sum_outdeg_eq_card_of_subset fun e ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hsum_in : ∑ u ∈ S, G.indeg u = Fintype.card E :=
    G.sum_indeg_eq_card_of_subset fun e ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hsum : ∑ u ∈ S, G.outdeg u = ∑ u ∈ S, G.indeg u := hsum_out.trans hsum_in.symm
  rw [← Finset.add_sum_erase S _ (Finset.mem_insert_self r _),
    ← Finset.add_sum_erase S _ (Finset.mem_insert_self r _)] at hsum
  by_contra h
  push Not at h
  have hle : ∑ u ∈ S.erase r, G.indeg u ≤ ∑ u ∈ S.erase r, G.outdeg u :=
    Finset.sum_le_sum fun u hu ↦ h u (Finset.mem_erase.mp hu).1
  omega

/-- Every directed multigraph with finitely many, nonempty edges has a vertex `u` of positive
out-degree satisfying `indeg u ≤ outdeg u`. -/
theorem exists_outdeg_pos_and_indeg_le_outdeg [Fintype E] [DecidableEq V] [Nonempty E]
    (G : DirectedMultigraph V E) :
    ∃ u : V, 0 < G.outdeg u ∧ G.indeg u ≤ G.outdeg u := by
  let S : Finset V := Finset.univ.image G.src ∪ Finset.univ.image G.tgt
  have hsum_out : ∑ v ∈ S, G.outdeg v = Fintype.card E := by
    simpa [outdeg, outEdges] using
      (Finset.card_eq_sum_card_fiberwise (f := G.src) (s := Finset.univ) (t := S)
        (fun e _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))).symm
  have hsum_in : ∑ v ∈ S, G.indeg v = Fintype.card E := by
    simpa [indeg, inEdges] using
      (Finset.card_eq_sum_card_fiberwise (f := G.tgt) (s := Finset.univ) (t := S)
        (fun e _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))).symm
  by_contra h
  push Not at h
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hmem0 : G.src e₀ ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e₀))
  have hpos : 0 < G.outdeg (G.src e₀) :=
    Finset.card_pos.mpr ⟨e₀, (G.mem_outEdges (G.src e₀) e₀).mpr rfl⟩
  have hle : ∀ u ∈ S, G.outdeg u ≤ G.indeg u := fun u _ ↦ by
    by_cases hu : 0 < G.outdeg u
    · exact (h u hu).le
    · rw [Nat.eq_zero_of_not_pos hu]; exact Nat.zero_le _
  have hsum : ∑ u ∈ S, G.outdeg u < ∑ u ∈ S, G.indeg u :=
    Finset.sum_lt_sum hle ⟨G.src e₀, hmem0, h (G.src e₀) hpos⟩
  rw [hsum_out, hsum_in] at hsum
  exact lt_irrefl _ hsum

/-- Delete a single edge `e` from `G`. -/
def deleteEdge (G : DirectedMultigraph V E) (e : E) :
    DirectedMultigraph V {a : E // a ≠ e} where
  src a := G.src a.val
  tgt a := G.tgt a.val

@[simp, grind =]
theorem deleteEdge_src (G : DirectedMultigraph V E) (e : E) (a : {a : E // a ≠ e}) :
    (G.deleteEdge e).src a = G.src a.val := rfl

@[simp, grind =]
theorem deleteEdge_tgt (G : DirectedMultigraph V E) (e : E) (a : {a : E // a ≠ e}) :
    (G.deleteEdge e).tgt a = G.tgt a.val := rfl

/-- Delete vertex `p` and all edges leaving `p`, and redirect every remaining edge targeting `p`
to `q`. -/
def contractVertex [DecidableEq V] (G : DirectedMultigraph V E) (p q : V) (hpq : p ≠ q) :
    DirectedMultigraph {v : V // v ≠ p} {e : E // G.src e ≠ p} where
  src e := ⟨G.src e.val, e.property⟩
  tgt e := if h : G.tgt e.val = p then ⟨q, hpq.symm⟩ else ⟨G.tgt e.val, h⟩

@[simp, grind =]
theorem contractVertex_src [DecidableEq V] (G : DirectedMultigraph V E) (p q : V) (hpq : p ≠ q)
    (e : {e : E // G.src e ≠ p}) :
    (G.contractVertex p q hpq).src e = ⟨G.src e.val, e.property⟩ := rfl

@[simp, grind =]
theorem contractVertex_tgt_eq [DecidableEq V] (G : DirectedMultigraph V E) (p q : V) (hpq : p ≠ q)
    {e : {e : E // G.src e ≠ p}} (h : G.tgt e.val = p) :
    (G.contractVertex p q hpq).tgt e = ⟨q, hpq.symm⟩ := by simp [contractVertex, h]

@[simp, grind =]
theorem contractVertex_tgt_ne [DecidableEq V] (G : DirectedMultigraph V E) (p q : V) (hpq : p ≠ q)
    {e : {e : E // G.src e ≠ p}} (h : G.tgt e.val ≠ p) :
    (G.contractVertex p q hpq).tgt e = ⟨G.tgt e.val, h⟩ := by simp [contractVertex, h]

@[simp]
theorem contractVertex_tgt_val [DecidableEq V] (G : DirectedMultigraph V E) (p q : V)
    (hpq : p ≠ q) (e : {e : E // G.src e ≠ p}) :
    ((G.contractVertex p q hpq).tgt e).val = if G.tgt e.val = p then q else G.tgt e.val := by
  by_cases h : G.tgt e.val = p <;> simp [h]

/-- Canonical underlying undirected multigraph `Graph V E` on `Set.univ` with edge set
`Set.univ`. -/
def toGraph (G : DirectedMultigraph V E) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨G.src e, G.tgt e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp, grind =]
theorem toGraph_vertexSet (G : DirectedMultigraph V E) : V(G.toGraph) = Set.univ := rfl

@[simp, grind =]
theorem toGraph_edgeSet (G : DirectedMultigraph V E) : E(G.toGraph) = Set.univ := rfl

@[simp, grind =]
theorem toGraph_isLink (G : DirectedMultigraph V E) (e : E) (x y : V) :
    G.toGraph.IsLink e x y ↔ (G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x) :=
  Iff.rfl

/-- Underlying undirected multigraph restricted to the edge finset `T`. -/
def restrictGraph (G : DirectedMultigraph V E) (T : Finset E) : Graph V E :=
  G.toGraph.restrict (T : Set E)

@[simp, grind =]
theorem restrictGraph_vertexSet (G : DirectedMultigraph V E) (T : Finset E) :
    V(G.restrictGraph T) = Set.univ := rfl

@[simp, grind =]
theorem restrictGraph_edgeSet (G : DirectedMultigraph V E) (T : Finset E) :
    E(G.restrictGraph T) = (T : Set E) := by simp [restrictGraph]

@[simp, grind =]
theorem restrictGraph_isLink (G : DirectedMultigraph V E) (T : Finset E) (e : E) (x y : V) :
    (G.restrictGraph T).IsLink e x y ↔
      e ∈ T ∧ ((G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x)) := by
  simp [restrictGraph]

end Basic

/-! ### In-Arborescences and Acyclic Outgoing Choices -/

section InArborescence

variable {V E : Type*}

/-- Directed reachability from `u` to `v` using only edges in `T`. -/
def ReachesIn (G : DirectedMultigraph V E) (T : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) u v

/-- Definitional expansion of `DirectedMultigraph.ReachesIn`. -/
theorem reachesIn_def (G : DirectedMultigraph V E) (T : Finset E) (u v : V) :
    G.ReachesIn T u v ↔
      Relation.ReflTransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) u v := Iff.rfl

/-- Reflexivity of `DirectedMultigraph.ReachesIn`. -/
@[refl]
theorem ReachesIn.refl (G : DirectedMultigraph V E) (T : Finset E) (u : V) :
    G.ReachesIn T u u := Relation.ReflTransGen.refl

/-- One directed step along `e ∈ T` witnesses `DirectedMultigraph.ReachesIn`. -/
theorem ReachesIn.single {G : DirectedMultigraph V E} {T : Finset E} {e : E} (he : e ∈ T) :
    G.ReachesIn T (G.src e) (G.tgt e) := Relation.ReflTransGen.single ⟨e, he, rfl, rfl⟩

/-- Transitivity of `DirectedMultigraph.ReachesIn`. -/
theorem ReachesIn.trans {G : DirectedMultigraph V E} {T : Finset E} {u v w : V}
    (huv : G.ReachesIn T u v) (hvw : G.ReachesIn T v w) :
    G.ReachesIn T u w := Relation.ReflTransGen.trans huv hvw

/-- A directed walk from `u` to `v` in `G` using only edges in `T`. -/
inductive DirectedWalk (G : DirectedMultigraph V E) (T : Finset E) : V → V → Type _
  /-- Empty directed walk of length `0` at vertex `u`. -/
  | nil (u : V) : DirectedWalk G T u u
  /-- Prepend an edge `e ∈ T` from `u` to `v` onto a directed walk from `v` to `w`. -/
  | cons {u v w : V} (e : E) (he : e ∈ T) (hs : G.src e = u) (ht : G.tgt e = v) :
      DirectedWalk G T v w → DirectedWalk G T u w

/-- Number of edges in a directed walk. -/
def DirectedWalk.length {G : DirectedMultigraph V E} {T : Finset E} {u v : V} :
    G.DirectedWalk T u v → ℕ
  | .nil _ => 0
  | .cons _ _ _ _ p => p.length + 1

/-- The empty directed walk has length `0`. -/
@[simp]
theorem DirectedWalk.length_nil {G : DirectedMultigraph V E} {T : Finset E} (u : V) :
    (DirectedWalk.nil (G := G) (T := T) u).length = 0 := rfl

/-- Prepending an edge to a directed walk increases its length by `1`. -/
@[simp]
theorem DirectedWalk.length_cons {G : DirectedMultigraph V E} {T : Finset E} {u v w : V}
    (e : E) (he : e ∈ T) (hs : G.src e = u) (ht : G.tgt e = v) (p : G.DirectedWalk T v w) :
    (DirectedWalk.cons e he hs ht p).length = p.length + 1 := rfl

/-- Concatenation of two directed walks in `T`. -/
def DirectedWalk.append {G : DirectedMultigraph V E} {T : Finset E} {u v w : V} :
    G.DirectedWalk T u v → G.DirectedWalk T v w → G.DirectedWalk T u w
  | .nil _, q => q
  | .cons e he hs ht p, q => .cons e he hs ht (p.append q)

/-- Appending onto the empty directed walk returns the right walk. -/
@[simp]
theorem DirectedWalk.nil_append {G : DirectedMultigraph V E} {T : Finset E} {u w : V}
    (q : G.DirectedWalk T u w) :
    (DirectedWalk.nil u).append q = q := rfl

/-- Appending onto a nonempty directed walk commutes with `DirectedWalk.cons`. -/
@[simp]
theorem DirectedWalk.cons_append {G : DirectedMultigraph V E} {T : Finset E} {u v x w : V}
    (e : E) (he : e ∈ T) (hs : G.src e = u) (ht : G.tgt e = v)
    (p : G.DirectedWalk T v x) (q : G.DirectedWalk T x w) :
    (DirectedWalk.cons e he hs ht p).append q = DirectedWalk.cons e he hs ht (p.append q) := rfl

/-- Appending the empty directed walk on the right leaves a walk unchanged. -/
@[simp]
theorem DirectedWalk.append_nil {G : DirectedMultigraph V E} {T : Finset E} {u v : V}
    (p : G.DirectedWalk T u v) : p.append (DirectedWalk.nil v) = p := by
  induction p with
  | nil _ => rfl
  | cons e he hs ht p ih => simp [ih]

/-- Concatenating two directed walks adds their lengths. -/
@[simp]
theorem DirectedWalk.length_append {G : DirectedMultigraph V E} {T : Finset E} {u v w : V}
    (p : G.DirectedWalk T u v) (q : G.DirectedWalk T v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp
  | cons e he hs ht p ih => simp [ih, Nat.add_right_comm]

/-- Directed reachability `G.ReachesIn T u v` holds if and only if there exists a directed walk
`G.DirectedWalk T u v`. -/
theorem reachesIn_iff_nonempty_directedWalk (G : DirectedMultigraph V E) (T : Finset E)
    (u v : V) :
    G.ReachesIn T u v ↔ Nonempty (G.DirectedWalk T u v) := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨DirectedWalk.nil v⟩
    | @head a b hstep _ ih =>
      rcases hstep with ⟨e, he, hs, ht⟩
      obtain ⟨w⟩ := ih
      exact ⟨DirectedWalk.cons e he hs ht w⟩
  · rintro ⟨w⟩
    induction w with
    | nil x => exact ReachesIn.refl G T x
    | cons e he hs ht _ ih => exact (hs ▸ ht ▸ ReachesIn.single he).trans ih

/-- An edge set `T` is an `r`-rooted in-arborescence of `G` if `r` has no outgoing edges in `T`,
every vertex `v ≠ r` has a unique outgoing edge in `T`, and every vertex reaches `r` along `T`. -/
def IsInArborescence (G : DirectedMultigraph V E) (r : V) (T : Finset E) : Prop :=
  (∀ e ∈ T, G.src e ≠ r) ∧
    (∀ v, v ≠ r → ∃! e ∈ T, G.src e = v) ∧
    ∀ v : V, G.ReachesIn T v r

/-- Definitional expansion of `DirectedMultigraph.IsInArborescence`. -/
theorem isInArborescence_def (G : DirectedMultigraph V E) (r : V) (T : Finset E) :
    G.IsInArborescence r T ↔
      (∀ e ∈ T, G.src e ≠ r) ∧
      (∀ v, v ≠ r → ∃! e ∈ T, G.src e = v) ∧
      ∀ v : V, G.ReachesIn T v r := Iff.rfl

/-- An outgoing choice `φ : {v : V // v ≠ r} → E` is an acyclic choice rooted at `r` if each
`φ v` leaves `v.1` and repeated application from every `v ≠ r` reaches `r`. -/
def IsAcyclicChoice (G : DirectedMultigraph V E) (r : V) (φ : {v : V // v ≠ r} → E) : Prop :=
  (∀ v, G.src (φ v) = v.val) ∧
    ∀ v : {v : V // v ≠ r},
      Relation.ReflTransGen (fun x y ↦ ∃ hv : x ≠ r, G.tgt (φ ⟨x, hv⟩) = y) v.val r

/-- Definitional expansion of `DirectedMultigraph.IsAcyclicChoice`. -/
theorem isAcyclicChoice_def (G : DirectedMultigraph V E) (r : V) (φ : {v : V // v ≠ r} → E) :
    G.IsAcyclicChoice r φ ↔
      (∀ v, G.src (φ v) = v.val) ∧
      ∀ v : {v : V // v ≠ r},
        Relation.ReflTransGen (fun x y ↦ ∃ hv : x ≠ r, G.tgt (φ ⟨x, hv⟩) = y) v.val r := Iff.rfl

/-- Cardinality characterization of `DirectedMultigraph.IsInArborescence`. -/
theorem isInArborescence_iff_card [DecidableEq V] (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsInArborescence r T ↔
      (T.filter (fun e ↦ G.src e = r)).card = 0 ∧
      (∀ v, v ≠ r → (T.filter (fun e ↦ G.src e = v)).card = 1) ∧
      ∀ v : V, G.ReachesIn T v r := by
  simp only [isInArborescence_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.card_eq_one]
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun v _ ↦ ?_) Iff.rfl)
  constructor
  · rintro ⟨e, ⟨he, hsrc⟩, huniq⟩
    exact ⟨e, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨he, hsrc⟩, fun e' he' ↦
        huniq e' (Finset.mem_filter.mp he')⟩⟩
  · rintro ⟨e, heq⟩
    have hmem : e ∈ T.filter (fun e' ↦ G.src e' = v) := heq ▸ Finset.mem_singleton_self e
    exact ⟨e, Finset.mem_filter.mp hmem, fun e' he' ↦
      Finset.mem_singleton.mp (heq ▸ Finset.mem_filter.mpr he')⟩

/-- Every `r`-rooted in-arborescence on a finite vertex type has `|V| - 1` edges. -/
theorem IsInArborescence.card_eq_card_sub_one [Fintype V] {G : DirectedMultigraph V E}
    {r : V} {T : Finset E} (hT : G.IsInArborescence r T) :
    T.card + 1 = Fintype.card V := by
  classical
  have hbij : T.card = (Finset.univ : Finset {v : V // v ≠ r}).card := by
    refine Finset.card_bij (fun e he ↦ ⟨G.src e, hT.1 e he⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun v _ ↦ ?_)
    · have hv : G.src e₁ = G.src e₂ := congrArg Subtype.val heq
      obtain ⟨e, -, huniq⟩ := hT.2.1 (G.src e₂) (hT.1 e₂ he₂)
      exact (huniq e₁ ⟨he₁, hv⟩).trans (huniq e₂ ⟨he₂, rfl⟩).symm
    · obtain ⟨e, ⟨he, hsrc⟩, -⟩ := hT.2.1 v.val v.property
      exact ⟨e, he, Subtype.ext hsrc⟩
  have h1 : Fintype.card {x : V // x = r} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨r, rfl⟩, fun x ↦ Subtype.ext x.property⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [hbij, Finset.card_univ, Fintype.card_subtype_compl, h1]
  omega

/-- On a finite vertex type, `T` is an `r`-rooted in-arborescence of `G` if and only if
`T.card + 1 = Fintype.card V` and every vertex reaches `r` along `T`. -/
theorem isInArborescence_iff_card_and_reaches [Fintype V] (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsInArborescence r T ↔ T.card + 1 = Fintype.card V ∧ ∀ v : V, G.ReachesIn T v r := by
  classical
  refine ⟨fun hT ↦ ⟨hT.card_eq_card_sub_one, hT.2.2⟩, fun ⟨hcard, hreach⟩ ↦ ?_⟩
  rw [isInArborescence_iff_card]
  have hge1 : ∀ v ∈ Finset.univ.erase r, 1 ≤ (T.filter (fun e ↦ G.src e = v)).card := by
    intro v hv
    have hne : v ≠ r := (Finset.mem_erase.mp hv).1
    rcases Relation.ReflTransGen.cases_head (hreach v) with hvr | ⟨w, ⟨e, he, hsrc, _⟩, _⟩
    · exact absurd hvr hne
    · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsrc⟩⟩
  have hsum : ∑ v : V, (T.filter (fun e ↦ G.src e = v)).card = T.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := G.src) (s := T) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hsum
  have hsum_ge : (Finset.univ.erase r).card ≤
      ∑ v ∈ Finset.univ.erase r, (T.filter (fun e ↦ G.src e = v)).card := by
    simpa using Finset.sum_le_sum hge1
  have herase_card : (Finset.univ.erase r).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hr0 : (T.filter (fun e ↦ G.src e = r)).card = 0 := by omega
  have hsum_eq : ∑ v ∈ Finset.univ.erase r, (T.filter (fun e ↦ G.src e = v)).card =
      ∑ _v ∈ Finset.univ.erase r, 1 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]; omega
  refine ⟨hr0, fun v hv ↦ ?_, hreach⟩
  have hmem : v ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
  by_contra hne1
  have hgt : 1 < (T.filter (fun e ↦ G.src e = v)).card :=
    lt_of_le_of_ne (hge1 v hmem) (Ne.symm hne1)
  have hlt := Finset.sum_lt_sum (f := fun _ ↦ 1) (fun u hu ↦ hge1 u hu) ⟨v, hmem, hgt⟩
  omega

private theorem finite_of_unique_outEdge {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (h2 : ∀ v, v ≠ r → ∃! e ∈ T, G.src e = v) : Finite V := by
  classical
  let f : V → Option T := fun v ↦
    if hv : v = r then none
    else some ⟨Classical.choose (h2 v hv).exists,
      (Classical.choose_spec (h2 v hv).exists).1⟩
  refine Finite.of_injective f fun u v huv ↦ ?_
  by_cases hu : u = r <;> by_cases hv : v = r
  · exact hu.trans hv.symm
  · simp [f, hu, hv] at huv
  · simp [f, hu, hv] at huv
  · simp only [f, hu, hv, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at huv
    rw [← (Classical.choose_spec (h2 u hu).exists).2,
      ← (Classical.choose_spec (h2 v hv).exists).2, huv]

private theorem transGen_step_preserve {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (h1 : ∀ e ∈ T, G.src e ≠ r) (h2 : ∀ v, v ≠ r → ∃! e ∈ T, G.src e = v) {v w : V}
    (hcyc : Relation.TransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) v v)
    (hreach : G.ReachesIn T v w) :
    Relation.TransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) w w := by
  induction hreach with
  | refl => exact hcyc
  | @tail b c _ hbc ih =>
    obtain ⟨z, hbz, hzb⟩ := Relation.TransGen.head'_iff.mp ih
    rcases hbc with ⟨e₁, he₁, hs₁, ht₁⟩
    rcases hbz with ⟨e₂, he₂, hs₂, ht₂⟩
    obtain ⟨e₀, -, huniq⟩ := h2 b (hs₁ ▸ h1 e₁ he₁)
    have heq : e₁ = e₂ := (huniq e₁ ⟨he₁, hs₁⟩).trans (huniq e₂ ⟨he₂, hs₂⟩).symm
    have hzc : z = c := ht₂ ▸ ht₁ ▸ congrArg G.tgt heq.symm
    subst hzc
    exact Relation.TransGen.tail' hzb ⟨e₁, he₁, hs₁, ht₁⟩

/-- An edge set `T` with out-degree `0` at `r` and `1` away from `r` is an `r`-rooted
in-arborescence if and only if `T` contains no directed cycle. -/
theorem isInArborescence_iff_no_cycle (G : DirectedMultigraph V E) (r : V) (T : Finset E) :
    G.IsInArborescence r T ↔
      (∀ e ∈ T, G.src e ≠ r) ∧
      (∀ v, v ≠ r → ∃! e ∈ T, G.src e = v) ∧
      ∀ v : V, ¬ Relation.TransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) v v := by
  classical
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun v hcyc ↦ ?_⟩, fun ⟨h1, h2, hnocyc⟩ ↦ ⟨h1, h2, fun v ↦ ?_⟩⟩
  · obtain ⟨z, ⟨e, he, hsr, -⟩, -⟩ :=
      Relation.TransGen.head'_iff.mp (transGen_step_preserve h1 h2 hcyc (h3 v))
    exact h1 e he hsr
  · have := finite_of_unique_outEdge h2
    let _ : Fintype V := Fintype.ofFinite V
    let step : V → V → Prop := fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y
    let next : V → V := fun x ↦
      if hx : x = r then r else G.tgt (Classical.choose (h2 x hx).exists)
    have hstep_next : ∀ x, x ≠ r → step x (next x) := fun x hx ↦ by
      have hspec := Classical.choose_spec (h2 x hx).exists
      exact ⟨_, hspec.1, hspec.2, by simp [next, hx]⟩
    have hreach_iter : ∀ k, next^[k] v ≠ r → G.ReachesIn T v (next^[k] v) := fun k ↦ by
      induction k with
      | zero => intro _; exact ReachesIn.refl G T v
      | succ k ih =>
        intro hk1
        by_cases hk : next^[k] v = r
        · exfalso; apply hk1; rw [Function.iterate_succ_apply', hk]; simp [next]
        · rw [Function.iterate_succ_apply']
          exact (ih hk).trans (Relation.ReflTransGen.single (hstep_next _ hk))
    by_cases hex : ∃ k ≤ Fintype.card V, next^[k] v = r
    · have ⟨k, hk⟩ : ∃ k, next^[k] v = r := let ⟨k, _, hk⟩ := hex; ⟨k, hk⟩
      induction k with
      | zero => simpa [ReachesIn] using hk ▸ ReachesIn.refl G T r
      | succ k ih =>
        by_cases hk0 : next^[k] v = r
        · exact ih hk0
        · rw [← hk, Function.iterate_succ_apply']
          exact (hreach_iter k hk0).trans (Relation.ReflTransGen.single (hstep_next _ hk0))
    · push Not at hex
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (Fintype.card V + 1) ↦ next^[i.val] v) (by simp)
      have hcyc_of : ∀ {a b : ℕ}, a < b → b ≤ Fintype.card V → next^[a] v = next^[b] v →
          False := fun {a b} hlt hble hab ↦ by
        obtain ⟨k, hkpos, hjk⟩ : ∃ k, 0 < k ∧ a + k = b :=
          ⟨b - a, Nat.sub_pos_of_lt hlt, Nat.add_sub_cancel' hlt.le⟩
        have htrans : ∀ m, 0 < m → m ≤ k →
            Relation.TransGen step (next^[a] v) (next^[a + m] v) := by
          intro m hmpos hmk
          induction m with
          | zero => omega
          | succ m ih =>
            have hle : a + m ≤ Fintype.card V := by omega
            have hstep : step (next^[a + m] v) (next^[a + m + 1] v) := by
              rw [Function.iterate_succ_apply']; exact hstep_next _ (hex _ hle)
            rcases Nat.eq_zero_or_pos m with rfl | hm'
            · exact Relation.TransGen.single hstep
            · exact Relation.TransGen.tail' (ih hm' (Nat.le_of_succ_le hmk)).to_reflTransGen hstep
        have hcyc := htrans k hkpos le_rfl
        rw [hjk, ← hab] at hcyc
        exact absurd hcyc (hnocyc _)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact (hcyc_of hlt (Nat.le_of_lt_succ j.isLt) heq).elim
      · exact (hcyc_of hlt (Nat.le_of_lt_succ i.isLt) heq.symm).elim

/-- Equivalence between `r`-rooted in-arborescences of `G` and acyclic outgoing choices rooted
at `r`. -/
noncomputable def inArborescenceEquivAcyclicChoice [Fintype V] (G : DirectedMultigraph V E)
    (r : V) :
    {T : Finset E // G.IsInArborescence r T} ≃
      {φ : {v : V // v ≠ r} → E // G.IsAcyclicChoice r φ} := by
  classical
  refine
    { toFun := fun T ↦
        ⟨fun v ↦ Classical.choose (T.property.2.1 v.val v.property).exists,
          fun v ↦ (Classical.choose_spec (T.property.2.1 v.val v.property).exists).2,
          fun v ↦ ?_⟩
      invFun := fun φ ↦ ⟨Finset.univ.image φ.val, ?_, ?_, ?_⟩
      left_inv := fun T ↦ Subtype.ext ?_
      right_inv := fun φ ↦ Subtype.ext ?_ }
  · have hrec : ∀ {u x : V}, G.ReachesIn T.val u x →
        Relation.ReflTransGen (fun a b ↦ ∃ hv : a ≠ r,
          G.tgt (Classical.choose (T.property.2.1 a hv).exists) = b) u x := fun h ↦ by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨e, he, hs, ht⟩
        have hb : b ≠ r := hs ▸ T.property.1 e he
        have heq : Classical.choose (T.property.2.1 b hb).exists = e :=
          (T.property.2.1 b hb).unique (Classical.choose_spec (T.property.2.1 b hb).exists) ⟨he, hs⟩
        exact ih.tail ⟨hb, by rw [heq, ht]⟩
    exact hrec (T.property.2.2 v.val)
  · intro e he
    rcases Finset.mem_image.mp he with ⟨v, -, rfl⟩
    rw [φ.property.1 v]; exact v.property
  · intro v hv
    refine ⟨φ.val ⟨v, hv⟩, ⟨Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩, φ.property.1
        ⟨v, hv⟩⟩,
      fun e' ⟨he', hs'⟩ ↦ ?_⟩
    rcases Finset.mem_image.mp he' with ⟨w, -, rfl⟩
    exact congrArg φ.val (Subtype.ext ((φ.property.1 w).symm.trans hs'))
  · intro v
    by_cases hv : v = r
    · subst hv; exact ReachesIn.refl G _ _
    · have hrec : ∀ {u x : V},
          Relation.ReflTransGen (fun a b ↦ ∃ hv : a ≠ r, G.tgt (φ.val ⟨a, hv⟩) = b) u x →
          G.ReachesIn (Finset.univ.image φ.val) u x := fun h ↦ by
        induction h with
        | refl => exact ReachesIn.refl G _ _
        | @tail b c _ hbc ih =>
          rcases hbc with ⟨hb, htgt⟩
          exact ih.tail ⟨φ.val ⟨b, hb⟩, Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩,
            φ.property.1 ⟨b, hb⟩, htgt⟩
      exact hrec (φ.property.2 ⟨v, hv⟩)
  · ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩; exact (Classical.choose_spec (T.property.2.1 v.val v.property).exists).1
    · intro he
      have hsrc : G.src e ≠ r := T.property.1 e he
      refine ⟨⟨G.src e, hsrc⟩, ?_⟩
      exact (T.property.2.1 (G.src e) hsrc).unique
        (Classical.choose_spec (T.property.2.1 (G.src e) hsrc).exists) ⟨he, rfl⟩
  · ext v
    have hmem : φ.val v ∈ Finset.univ.image φ.val :=
        Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    have hchoose := Classical.choose_spec
      (show ∃ e ∈ Finset.univ.image φ.val, G.src e = v.val from ⟨φ.val v, hmem, φ.property.1 v⟩)
    rcases Finset.mem_image.mp hchoose.1 with ⟨w, -, heq⟩
    have hw : w = v := Subtype.ext ((φ.property.1 w).symm.trans (heq.symm ▸ hchoose.2))
    dsimp only
    rw [← heq, hw]

@[simp]
theorem inArborescenceEquivAcyclicChoice_apply_mem [Fintype V] (G : DirectedMultigraph V E)
    (r : V) (T : {T : Finset E // G.IsInArborescence r T}) (v : {v : V // v ≠ r}) :
    (G.inArborescenceEquivAcyclicChoice r T).val v ∈ T.val :=
  (Classical.choose_spec (T.property.2.1 v.val v.property).exists).1

@[simp]
theorem inArborescenceEquivAcyclicChoice_apply_src [Fintype V] (G : DirectedMultigraph V E)
    (r : V) (T : {T : Finset E // G.IsInArborescence r T}) (v : {v : V // v ≠ r}) :
    G.src ((G.inArborescenceEquivAcyclicChoice r T).val v) = v.val :=
  (Classical.choose_spec (T.property.2.1 v.val v.property).exists).2

@[simp]
theorem mem_inArborescenceEquivAcyclicChoice_symm [Fintype V] (G : DirectedMultigraph V E)
    (r : V) (φ : {φ : {v : V // v ≠ r} → E // G.IsAcyclicChoice r φ}) (e : E) :
    e ∈ ((G.inArborescenceEquivAcyclicChoice r).symm φ).val ↔ ∃ v, φ.val v = e := by
  classical
  change e ∈ @Finset.image _ _ (Classical.decEq E) φ.val Finset.univ ↔ _
  simp

/-- The underlying edge finset of the arborescence corresponding to an acyclic outgoing choice
`φ` is the image of `φ.1` over `Finset.univ`. -/
theorem inArborescenceEquivAcyclicChoice_symm_coe [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (r : V)
    (φ : {φ : {v : V // v ≠ r} → E // G.IsAcyclicChoice r φ}) :
    ((G.inArborescenceEquivAcyclicChoice r).symm φ).val = Finset.univ.image φ.val := by
  ext e; simp

private theorem reachesIn_reachable_restrictGraph {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (h : G.ReachesIn T u v) :
    (G.restrictGraph T).Reachable u v := by
  induction h with
  | refl => exact Graph.Reachable.refl (Set.mem_univ _)
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨e, he, hs, ht⟩
    have hlink : (G.restrictGraph T).IsLink e b c :=
      (G.restrictGraph_isLink T e b c).mpr ⟨he, Or.inl ⟨hs, ht⟩⟩
    exact ih.trans (Graph.IsLink.reachable hlink)

private theorem not_transGen_of_isForest {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (hF : (G.restrictGraph T).IsForest) (h1 : ∀ e ∈ T, G.src e ≠ r)
    (h2 : ∀ v, v ≠ r → ∃! e ∈ T, G.src e = v) (v : V) :
    ¬ Relation.TransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) v v := by
  classical
  have := finite_of_unique_outEdge h2
  let _ : Fintype V := Fintype.ofFinite V
  intro hcyc
  let step : V → V → Prop := fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y
  let C : Finset V := Finset.univ.filter fun u ↦ Relation.TransGen step u u
  have hvC : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc⟩
  have hne_r : ∀ u ∈ C, u ≠ r := fun u hu hur ↦ by
    subst hur
    obtain ⟨z, ⟨e, he, hsr, -⟩, -⟩ := Relation.TransGen.head'_iff.mp (Finset.mem_filter.mp hu).2
    exact h1 e he hsr
  let TC : Finset E := T.filter fun e ↦ G.src e ∈ C
  have hTC_tgt : ∀ e ∈ TC, G.tgt e ∈ C := fun e he ↦ by
    have he' := Finset.mem_filter.mp he
    have hcyc_src := (Finset.mem_filter.mp he'.2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      transGen_step_preserve h1 h2 hcyc_src (ReachesIn.single he'.1)⟩
  let K : Graph V E :=
    { vertexSet := (C : Set V)
      edgeSet := (TC : Set E)
      IsLink := fun e x y ↦ e ∈ TC ∧ ((G.src e = x ∧ G.tgt e = y) ∨ (G.src e = y ∧ G.tgt e = x))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
        rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h₂.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun he ↦ ⟨G.src e, G.tgt e, he, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
      left_mem_of_isLink := fun e x y h ↦ by
        rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Finset.mem_filter.mp h.1).2
        · exact hTC_tgt e h.1 }
  have hKle : K ≤ G.restrictGraph T :=
    { vertexSet_mono := Set.subset_univ _
      isLink_mono := fun e x y h ↦ (G.restrictGraph_isLink T e x y).mpr
        ⟨(Finset.mem_filter.mp h.1).1, h.2⟩ }
  have hKF : K.IsForest := hF.anti hKle
  have hcard : TC.card = C.card := by
    refine Finset.card_bij (fun e _ ↦ G.src e) (fun _ he ↦ (Finset.mem_filter.mp he).2)
      (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun u hu ↦ ?_)
    · have h1' := Finset.mem_filter.mp he₁
      have h2' := Finset.mem_filter.mp he₂
      exact (h2 (G.src e₂) (hne_r _ h2'.2)).unique ⟨h1'.1, heq⟩ ⟨h2'.1, rfl⟩
    · obtain ⟨e, ⟨he, hsrc⟩, -⟩ := h2 u (hne_r u hu)
      exact ⟨e, Finset.mem_filter.mpr ⟨he, hsrc.symm ▸ hu⟩, hsrc⟩
  have hVK : Finite V(K) := C.finite_toSet
  have hid := hKF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have hpos : 0 < K.componentCount := by
    rw [Graph.componentCount_eq_natCard_toSimpleGraph, Nat.card_pos_iff]
    exact ⟨⟨K.toSimpleGraph.connectedComponentMk ⟨v, hvC⟩⟩,
      Finite.of_surjective _ (fun c ↦ c.exists_rep)⟩
  have hVC : V(K).ncard = C.card := Set.ncard_coe_finset C
  have hEC : E(K).ncard = TC.card := Set.ncard_coe_finset TC
  omega

/-- An edge set `T` is an `r`-rooted in-arborescence of `G` if and only if its underlying
undirected graph `G.restrictGraph T` is a tree, `r` has no outgoing edges in `T`, and every
vertex `v ≠ r` has a unique outgoing edge in `T`. -/
theorem isInArborescence_iff_isTree_and_outdeg (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsInArborescence r T ↔
      (G.restrictGraph T).IsTree ∧
      (∀ e ∈ T, G.src e ≠ r) ∧
      (∀ v, v ≠ r → ∃! e ∈ T, G.src e = v) := by
  constructor
  · intro hT
    refine ⟨?_, hT.1, hT.2.1⟩
    have := finite_of_unique_outEdge hT.2.1
    let _ : Fintype V := Fintype.ofFinite V
    let H := G.restrictGraph T
    have hV : Finite V(H) := by rw [G.restrictGraph_vertexSet]; exact Set.finite_univ
    have hE : Finite E(H) := by rw [G.restrictGraph_edgeSet]; exact T.finite_toSet
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨?_, ?_⟩
    · rw [Graph.connected_iff_forall_reachable]
      refine ⟨⟨r, trivial⟩, fun u v _ _ ↦ ?_⟩
      exact (reachesIn_reachable_restrictGraph (hT.2.2 u)).trans
        (reachesIn_reachable_restrictGraph (hT.2.2 v)).symm
    · rw [G.restrictGraph_vertexSet, G.restrictGraph_edgeSet, Set.ncard_univ,
        Nat.card_eq_fintype_card, Set.ncard_coe_finset, hT.card_eq_card_sub_one]
  · rintro ⟨hTree, h1, h2⟩
    rw [isInArborescence_iff_no_cycle]
    exact ⟨h1, h2, not_transGen_of_isForest hTree.isForest h1 h2⟩

private theorem directedWalk_eq_of_isInArborescence {G : DirectedMultigraph V E} {r : V}
    {T : Finset E} (hT : G.IsInArborescence r T) {u v : V}
    (w₁ w₂ : G.DirectedWalk T u v) (hv : v = r) : w₁ = w₂ := by
  induction w₁ with
  | nil u =>
    subst hv
    cases w₂ with
    | nil _ => rfl
    | cons e he hs _ _ => exact absurd hs (hT.1 e he)
  | @cons u v₁ _ e₁ he₁ hs₁ ht₁ w₁ ih =>
    have hu : u ≠ r := hs₁ ▸ hT.1 e₁ he₁
    cases w₂ with
    | nil _ => exact absurd hv hu
    | @cons _ v₂ _ e₂ he₂ hs₂ ht₂ w₂ =>
      have heq : e₁ = e₂ := (hT.2.1 u hu).unique ⟨he₁, hs₁⟩ ⟨he₂, hs₂⟩
      subst heq
      have hv12 : v₁ = v₂ := ht₁.symm.trans ht₂
      subst hv12
      exact congrArg (DirectedWalk.cons e₁ he₁ hs₁ ht₁) (ih w₂ hv)

/-- An edge set `T` is an `r`-rooted in-arborescence of `G` if and only if every vertex `v` has
a unique directed walk to `r` in `T`. -/
theorem isInArborescence_iff_unique_directedWalk (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsInArborescence r T ↔ ∀ v : V, Nonempty (Unique (G.DirectedWalk T v r)) := by
  constructor
  · intro hT v
    obtain ⟨w₀⟩ := (reachesIn_iff_nonempty_directedWalk G T v r).mp (hT.2.2 v)
    exact ⟨⟨⟨w₀⟩, fun w ↦ directedWalk_eq_of_isInArborescence hT w w₀ rfl⟩⟩
  · intro huniq
    refine ⟨fun e he hs ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨wr⟩ := huniq r
      obtain ⟨wt⟩ := huniq (G.tgt e)
      have heq : DirectedWalk.nil (G := G) (T := T) r =
          DirectedWalk.cons e he hs rfl wt.default :=
        (wr.uniq _).trans (wr.uniq _).symm
      have hlen := congrArg DirectedWalk.length heq
      simp at hlen
    · obtain ⟨wv⟩ := huniq v
      have hwu := wv.uniq
      generalize wv.default = w₀ at hwu
      cases w₀ with
      | nil => exact absurd rfl hv
      | @cons _ v₁ _ e he hs ht w' =>
        refine ⟨e, ⟨he, hs⟩, fun e' ⟨he', hs'⟩ ↦ ?_⟩
        obtain ⟨wt'⟩ := huniq (G.tgt e')
        have heq : DirectedWalk.cons e' he' hs' rfl wt'.default =
            DirectedWalk.cons e he hs ht w' :=
          (hwu _).trans (hwu _).symm
        cases heq
        rfl
    · obtain ⟨wv⟩ := huniq v
      exact (reachesIn_iff_nonempty_directedWalk G T v r).mpr ⟨wv.default⟩

/-- An edge set `T` is an `r`-rooted in-arborescence of `G` if and only if its underlying
undirected graph `G.restrictGraph T` is a tree and every vertex reaches `r` along `T`. -/
theorem isInArborescence_iff_isTree_and_reaches (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsInArborescence r T ↔ (G.restrictGraph T).IsTree ∧ ∀ v : V, G.ReachesIn T v r := by
  constructor
  · intro hT
    exact ⟨((G.isInArborescence_iff_isTree_and_outdeg r T).mp hT).1, hT.2.2⟩
  · rintro ⟨hTree, hreach⟩
    classical
    have hVfin : Finite V := by
      have hsub : (Set.univ : Set V) ⊆ ↑(insert r (T.image G.src)) := fun v _ ↦ by
        rcases Relation.ReflTransGen.cases_head (hreach v) with rfl | ⟨_, ⟨e, he, hsrc, _⟩, _⟩
        · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨e, he, hsrc⟩))
      exact Set.finite_univ_iff.mp ((insert r (T.image G.src)).finite_toSet.subset hsub)
    let _ : Fintype V := Fintype.ofFinite V
    rw [isInArborescence_iff_card_and_reaches]
    have hV : Finite V(G.restrictGraph T) := by
      rw [G.restrictGraph_vertexSet]; exact Set.finite_univ
    have hcard := hTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [G.restrictGraph_vertexSet, G.restrictGraph_edgeSet, Set.ncard_univ,
      Nat.card_eq_fintype_card, Set.ncard_coe_finset] at hcard
    exact ⟨hcard.symm, hreach⟩

/-- For any `r`-rooted in-arborescence `T` on a finite vertex type with `2 ≤ Fintype.card V`,
the root `r` has at least one incoming edge in `T` and there exists a leaf vertex `v ≠ r` with no
incoming edges in `T`. -/
theorem exists_indeg_eq_zero_of_isInArborescence [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (hV : 2 ≤ Fintype.card V) (hT : G.IsInArborescence r T) :
    1 ≤ (T.filter (fun e ↦ G.tgt e = r)).card ∧
      ∃ v : V, v ≠ r ∧ (T.filter (fun e ↦ G.tgt e = v)).card = 0 := by
  let GT : DirectedMultigraph V T := ⟨fun e ↦ G.src e.val, fun e ↦ G.tgt e.val⟩
  have hout (u : V) : GT.outdeg u = (T.filter (fun e ↦ G.src e = u)).card := by
    refine Finset.card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨e.property, (GT.mem_outEdges u e).mp he⟩
    · rcases Finset.mem_filter.mp he with ⟨heT, hsrc⟩
      exact ⟨⟨e, heT⟩, (GT.mem_outEdges u ⟨e, heT⟩).mpr hsrc, rfl⟩
  have hin (u : V) : GT.indeg u = (T.filter (fun e ↦ G.tgt e = u)).card := by
    refine Finset.card_bij (fun e _ ↦ e.val) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨e.property, (GT.mem_inEdges u e).mp he⟩
    · rcases Finset.mem_filter.mp he with ⟨heT, htgt⟩
      exact ⟨⟨e, heT⟩, (GT.mem_inEdges u ⟨e, heT⟩).mpr htgt, rfl⟩
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) r
  have hr_ge : 1 ≤ (T.filter (fun e ↦ G.tgt e = r)).card := by
    rcases Relation.ReflTransGen.cases_tail (hT.2.2 w) with hwr | ⟨b, -, e, he, -, htgt⟩
    · exact absurd hwr.symm hw
    · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, htgt⟩⟩
  obtain ⟨hr0, hv1, -⟩ := (isInArborescence_iff_card G r T).mp hT
  obtain ⟨v, hvr, hvlt⟩ :=
    GT.exists_indeg_lt_outdeg_of_lt (r := r) (by rw [hout r, hin r, hr0]; omega)
  rw [hin v, hout v, hv1 v hvr] at hvlt
  exact ⟨hr_ge, v, hvr, by omega⟩

end InArborescence

end DirectedMultigraph

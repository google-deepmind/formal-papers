module

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.Network.MinimumCut.Symmetric
import Mathlib.Tactic.FinCases

/-!
# Edge Deletion, Connectivity, Cuts, Terminal Cuts, and `k`-Partitions in Multi-Hypergraphs

This module develops hyperedge deletion (`MultiHypergraph.deleteEdges`), vertex adjacency and
reachability (`MultiHypergraph.Adj`, `MultiHypergraph.VertReachable`), connected components
(`MultiHypergraph.componentOf`, `MultiHypergraph.components`, `MultiHypergraph.componentCount`,
`MultiHypergraph.IsConnected`), hypergraph cuts (`MultiHypergraph.cutEdges`,
`MultiHypergraph.cutVal`, `MultiHypergraph.cutCard`), submodularity and posimodularity on
`H.verts`, terminal minimum cuts via `TauCeti.TerminalCut`, `k`-partitions and `k`-cut-sets,
component characterizations, `SimpleGraph.toMultiHypergraph`, and finite `Fin 3` witnesses.

## Main declarations

- `MultiHypergraph.deleteEdges`, `MultiHypergraph.isSubhypergraph_deleteEdges`,
  `MultiHypergraph.deleteEdges_deleteEdges`
- `MultiHypergraph.Adj`, `MultiHypergraph.VertReachable`, `MultiHypergraph.componentOf`,
  `MultiHypergraph.components`, `MultiHypergraph.componentCount`, `MultiHypergraph.IsConnected`,
  `MultiHypergraph.isConnected_iff_componentCount_eq_one`
- `MultiHypergraph.cutEdges`, `MultiHypergraph.cutVal`, `MultiHypergraph.cutCard`,
  `MultiHypergraph.cutVal_union_add_cutVal_inter_le`,
  `MultiHypergraph.cutVal_sdiff_add_cutVal_sdiff_le`, `MultiHypergraph.subCutVal`,
  `MultiHypergraph.isSymmSubmodular_subCutVal`
- `MultiHypergraph.IsTerminalCut`, `MultiHypergraph.IsMinTerminalCut`,
  `MultiHypergraph.sourceMinimalMinTerminalCut`, `MultiHypergraph.sourceLargestMinTerminalCut`,
  `MultiHypergraph.sdiff_verts_sourceMinimalMinTerminalCut_eq_sourceLargest`
- `MultiHypergraph.IsKPartition`, `MultiHypergraph.partitionCutEdges`,
  `MultiHypergraph.partitionCutVal`, `MultiHypergraph.partitionCutCard`,
  `MultiHypergraph.partitionMaxCutVal`, `MultiHypergraph.IsOptKCutPartition`,
  `MultiHypergraph.IsOptMinMaxPartition`, `MultiHypergraph.IsKCutSet`,
  `MultiHypergraph.IsMinKCutSet`, `MultiHypergraph.IsMinMaxKCutSet`,
  `MultiHypergraph.optKCutVal`, `MultiHypergraph.optMinMaxVal`,
  `MultiHypergraph.le_componentCount_deleteEdges_partitionCutEdges`,
  `MultiHypergraph.exists_isKPartition_of_le_componentCount_deleteEdges`,
  `MultiHypergraph.isMinKCutSet_cutEdges_of_le_componentCount`
- `SimpleGraph.toMultiHypergraph`, `SimpleGraph.cutEdges_toMultiHypergraph_eq`,
  `SimpleGraph.cutCard_toMultiHypergraph_eq_sum`
- `MultiHypergraph.discThreeWitness`, `MultiHypergraph.pathThreeWitness`,
  `MultiHypergraph.exists_cut_and_component_witnesses`

## References

* Lars Gottesbüren, Michael Hamann, Sebastian Schlag, Dorothea Wagner, *Advanced Flow-Based
  Multilevel Hypergraph Partitioning*, arXiv:2003.12110 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Finset

namespace MultiHypergraph

/-! ### Edge deletion -/

section DeleteEdges

variable {V E : Type*}

/-- Delete a finite set `F` of hyperedge indices from `H`, keeping `H.verts` unchanged. -/
noncomputable def deleteEdges (H : MultiHypergraph V E) (F : Finset E) :
    MultiHypergraph V E where
  verts := H.verts
  edges := @Finset.filter E (fun e ↦ e ∉ F) (Classical.decPred _) H.edges
  inc e := @ite _ (e ∈ F) (Classical.dec _) ∅ (H.inc e)
  inc_subset_verts e he := by
    classical
    have he' := (@Finset.mem_filter E (fun e ↦ e ∉ F) (Classical.decPred _) H.edges e).mp he
    rw [Subsingleton.elim (Classical.dec (e ∈ F)) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ False.elim (he'.2 h)]
    exact H.inc_subset_verts he'.1
  inc_eq_empty_of_notMem e he := by
    classical
    rw [Subsingleton.elim (Classical.dec (e ∈ F)) inferInstance]
    by_cases heF : e ∈ F
    · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h heF)
    · have heH : e ∉ H.edges := fun h ↦
        he ((@Finset.mem_filter E (fun e ↦ e ∉ F) (Classical.decPred _) H.edges e).mpr ⟨h, heF⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (heF h), H.inc_eq_empty_of_notMem heH]

lemma deleteEdges_def (H : MultiHypergraph V E) (F : Finset E) :
    (H.deleteEdges F).verts = H.verts ∧
      (H.deleteEdges F).edges = @Finset.filter E (fun e ↦ e ∉ F) (Classical.decPred _) H.edges ∧
      ∀ e : E, (H.deleteEdges F).inc e = @ite _ (e ∈ F) (Classical.dec _) ∅ (H.inc e) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma deleteEdges_verts (H : MultiHypergraph V E) (F : Finset E) :
    (H.deleteEdges F).verts = H.verts := rfl

@[simp, grind =] lemma mem_deleteEdges_edges_iff {H : MultiHypergraph V E} {F : Finset E}
    {e : E} : e ∈ (H.deleteEdges F).edges ↔ e ∈ H.edges ∧ e ∉ F :=
  @Finset.mem_filter E (fun e ↦ e ∉ F) (Classical.decPred _) H.edges e

/-- Under `[DecidableEq E]`, `(H.deleteEdges F).edges` equals `H.edges \ F`. -/
theorem deleteEdges_edges_eq_sdiff [DecidableEq E] (H : MultiHypergraph V E) (F : Finset E) :
    (H.deleteEdges F).edges = H.edges \ F := by
  ext e; simp [mem_deleteEdges_edges_iff, Finset.mem_sdiff]

@[simp, grind =] lemma deleteEdges_inc_of_mem {H : MultiHypergraph V E} {F : Finset E} {e : E}
    (he : e ∈ F) : (H.deleteEdges F).inc e = ∅ := by
  classical
  change @ite _ (e ∈ F) (Classical.dec _) ∅ (H.inc e) = ∅
  rw [Subsingleton.elim (Classical.dec (e ∈ F)) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h he)

@[simp, grind =] lemma deleteEdges_inc_of_notMem {H : MultiHypergraph V E} {F : Finset E} {e : E}
    (he : e ∉ F) : (H.deleteEdges F).inc e = H.inc e := by
  classical
  change @ite _ (e ∈ F) (Classical.dec _) ∅ (H.inc e) = H.inc e
  rw [Subsingleton.elim (Classical.dec (e ∈ F)) inferInstance]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (he h)

lemma deleteEdges_inc_of_mem_edges {H : MultiHypergraph V E} {F : Finset E} {e : E}
    (he : e ∈ (H.deleteEdges F).edges) : (H.deleteEdges F).inc e = H.inc e :=
  deleteEdges_inc_of_notMem (mem_deleteEdges_edges_iff.mp he).2

/-- `H.deleteEdges F` is a subhypergraph of `H`. -/
theorem isSubhypergraph_deleteEdges (H : MultiHypergraph V E) (F : Finset E) :
    (H.deleteEdges F).IsSubhypergraph H :=
  ⟨Finset.Subset.refl _, fun _ he ↦ (mem_deleteEdges_edges_iff.mp he).1,
    fun _ he ↦ deleteEdges_inc_of_mem_edges he⟩

/-- Deleting no hyperedges leaves `H` unchanged. -/
@[simp] theorem deleteEdges_empty (H : MultiHypergraph V E) : H.deleteEdges ∅ = H :=
  IsSubhypergraph.antisymm (H.isSubhypergraph_deleteEdges ∅)
    ⟨Finset.Subset.refl _, fun _ he ↦ mem_deleteEdges_edges_iff.mpr ⟨he, Finset.notMem_empty _⟩,
      fun _ _ ↦ (deleteEdges_inc_of_notMem (Finset.notMem_empty _)).symm⟩

/-- Sequential hyperedge deletions combine via set union. -/
theorem deleteEdges_deleteEdges [DecidableEq E] (H : MultiHypergraph V E) (F₁ F₂ : Finset E) :
    (H.deleteEdges F₁).deleteEdges F₂ = H.deleteEdges (F₁ ∪ F₂) := by
  refine MultiHypergraph.ext rfl (by ext e; simp [mem_deleteEdges_edges_iff, not_or, and_assoc])
    ?_
  ext e v
  by_cases h₂ : e ∈ F₂
  · simp [h₂]
  · by_cases h₁ : e ∈ F₁ <;> simp [h₁, h₂]

end DeleteEdges

/-! ### Vertex adjacency, reachability, connected components, and connectedness -/

section Connectivity

variable {V E : Type*}

/-- Two vertices `u` and `v` are *adjacent* in `H` if they share an active hyperedge. -/
def Adj (H : MultiHypergraph V E) (u v : V) : Prop :=
  ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e

lemma adj_def (H : MultiHypergraph V E) (u v : V) :
    H.Adj u v ↔ ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e := Iff.rfl

@[symm] theorem Adj.symm {H : MultiHypergraph V E} {u v : V} (h : H.Adj u v) : H.Adj v u :=
  let ⟨e, he, hu, hv⟩ := h; ⟨e, he, hv, hu⟩

lemma adj_comm (H : MultiHypergraph V E) (u v : V) : H.Adj u v ↔ H.Adj v u := ⟨Adj.symm, Adj.symm⟩

theorem Adj.mem_verts_left {H : MultiHypergraph V E} {u v : V} (h : H.Adj u v) : u ∈ H.verts :=
  let ⟨_, he, hu, _⟩ := h; H.inc_subset_verts he hu

theorem Adj.mem_verts_right {H : MultiHypergraph V E} {u v : V} (h : H.Adj u v) : v ∈ H.verts :=
  h.symm.mem_verts_left

/-- Two vertices `u` and `v` are *reachable* in `H` if both lie in `H.verts` and `(u, v)` belongs
to the reflexive-transitive closure of `H.Adj`. -/
def VertReachable (H : MultiHypergraph V E) (u v : V) : Prop :=
  u ∈ H.verts ∧ v ∈ H.verts ∧ Relation.ReflTransGen H.Adj u v

lemma vertReachable_def (H : MultiHypergraph V E) (u v : V) :
    H.VertReachable u v ↔ u ∈ H.verts ∧ v ∈ H.verts ∧ Relation.ReflTransGen H.Adj u v :=
  Iff.rfl

theorem VertReachable.refl {H : MultiHypergraph V E} {u : V} (hu : u ∈ H.verts) :
    H.VertReachable u u := ⟨hu, hu, .refl⟩

private lemma reflTransGen_adj_symm {H : MultiHypergraph V E} {u v : V}
    (hrel : Relation.ReflTransGen H.Adj u v) : Relation.ReflTransGen H.Adj v u := by
  induction hrel with
  | refl => exact .refl
  | tail _ ha ih => exact (Relation.ReflTransGen.single ha.symm).trans ih

@[symm] theorem VertReachable.symm {H : MultiHypergraph V E} {u v : V}
    (h : H.VertReachable u v) : H.VertReachable v u :=
  ⟨h.2.1, h.1, reflTransGen_adj_symm h.2.2⟩

@[trans] theorem VertReachable.trans {H : MultiHypergraph V E} {u v w : V}
    (huv : H.VertReachable u v) (hvw : H.VertReachable v w) : H.VertReachable u w :=
  ⟨huv.1, hvw.2.1, huv.2.2.trans hvw.2.2⟩

theorem VertReachable.of_adj {H : MultiHypergraph V E} {u v : V} (h : H.Adj u v) :
    H.VertReachable u v := ⟨h.mem_verts_left, h.mem_verts_right, .single h⟩

theorem VertReachable.of_mem_inc {H : MultiHypergraph V E} {e : E} (he : e ∈ H.edges)
    {u v : V} (hu : u ∈ H.inc e) (hv : v ∈ H.inc e) : H.VertReachable u v :=
  VertReachable.of_adj ⟨e, he, hu, hv⟩

/-- Subhypergraphs preserve vertex reachability. -/
theorem VertReachable.of_isSubhypergraph {H₁ H₂ : MultiHypergraph V E}
    (hsub : H₁.IsSubhypergraph H₂) {u v : V} (h : H₁.VertReachable u v) :
    H₂.VertReachable u v := by
  refine ⟨hsub.1 h.1, hsub.1 h.2.1, ?_⟩
  have hrel := h.2.2
  clear h
  induction hrel with
  | refl => exact .refl
  | tail _ ha ih =>
    rcases ha with ⟨e, he, hx, hy⟩
    exact ih.tail ⟨e, hsub.2.1 he, hsub.2.2 he ▸ hx, hsub.2.2 he ▸ hy⟩

@[simp, grind =] theorem vertReachable_self_iff {H : MultiHypergraph V E} {u : V} :
    H.VertReachable u u ↔ u ∈ H.verts := ⟨fun h ↦ h.1, VertReachable.refl⟩

/-- The *connected component* `{v ∈ H.verts | H.VertReachable u v}` of `u` in `H`. -/
noncomputable def componentOf (H : MultiHypergraph V E) (u : V) : Finset V :=
  @Finset.filter V (fun v ↦ H.VertReachable u v) (Classical.decPred _) H.verts

lemma componentOf_def (H : MultiHypergraph V E) (u : V) :
    H.componentOf u =
      @Finset.filter V (fun v ↦ H.VertReachable u v) (Classical.decPred _) H.verts := rfl

@[simp, grind =] theorem mem_componentOf_iff {H : MultiHypergraph V E} {u v : V} :
    v ∈ H.componentOf u ↔ H.VertReachable u v := by
  rw [componentOf_def, @Finset.mem_filter V _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

theorem componentOf_subset_verts (H : MultiHypergraph V E) (u : V) : H.componentOf u ⊆ H.verts :=
  @Finset.filter_subset V (fun v ↦ H.VertReachable u v) (Classical.decPred _) H.verts

theorem mem_componentOf_self {H : MultiHypergraph V E} {u : V} (hu : u ∈ H.verts) :
    u ∈ H.componentOf u := mem_componentOf_iff.mpr (VertReachable.refl hu)

theorem componentOf_eq_componentOf_iff {H : MultiHypergraph V E} {u v : V} (hu : u ∈ H.verts) :
    H.componentOf u = H.componentOf v ↔ H.VertReachable u v := by
  refine ⟨fun heq ↦ (mem_componentOf_iff.mp (heq ▸ H.mem_componentOf_self hu)).symm, fun huv ↦ ?_⟩
  ext w; simp only [mem_componentOf_iff]
  exact ⟨fun huw ↦ huv.symm.trans huw, fun hvw ↦ huv.trans hvw⟩

/-- Any two vertex components are either disjoint or equal. -/
theorem disjoint_or_eq_componentOf (H : MultiHypergraph V E) (u v : V) :
    Disjoint (H.componentOf u) (H.componentOf v) ∨ H.componentOf u = H.componentOf v := by
  by_cases hdisj : Disjoint (H.componentOf u) (H.componentOf v)
  · exact Or.inl hdisj
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨w, hwu, hwv⟩
    rw [mem_componentOf_iff] at hwu hwv
    exact Or.inr ((H.componentOf_eq_componentOf_iff hwu.1).mpr (hwu.trans hwv.symm))

theorem inc_subset_componentOf {H : MultiHypergraph V E} {e : E} (he : e ∈ H.edges) {u : V}
    (hu : u ∈ H.inc e) : H.inc e ⊆ H.componentOf u :=
  fun _ hv ↦ mem_componentOf_iff.mpr (VertReachable.of_mem_inc he hu hv)

/-- The finite set of connected components of `H`. -/
noncomputable def components (H : MultiHypergraph V E) : Finset (Finset V) :=
  @Finset.image V (Finset V) (Classical.decEq _) H.componentOf H.verts

lemma components_def (H : MultiHypergraph V E) :
    H.components = @Finset.image V (Finset V) (Classical.decEq _) H.componentOf H.verts := rfl

@[simp, grind =] theorem mem_components_iff {H : MultiHypergraph V E} {C : Finset V} :
    C ∈ H.components ↔ ∃ u ∈ H.verts, H.componentOf u = C :=
  @Finset.mem_image V (Finset V) (Classical.decEq _) H.componentOf H.verts C

theorem nonempty_of_mem_components {H : MultiHypergraph V E} {C : Finset V}
    (hC : C ∈ H.components) : C.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := mem_components_iff.mp hC; exact ⟨u, H.mem_componentOf_self hu⟩

theorem subset_verts_of_mem_components {H : MultiHypergraph V E} {C : Finset V}
    (hC : C ∈ H.components) : C ⊆ H.verts := by
  obtain ⟨u, _, rfl⟩ := mem_components_iff.mp hC; exact H.componentOf_subset_verts u

theorem componentOf_eq_of_mem_components {H : MultiHypergraph V E} {C : Finset V}
    (hC : C ∈ H.components) {u : V} (hu : u ∈ C) : H.componentOf u = C := by
  obtain ⟨v, hv, rfl⟩ := mem_components_iff.mp hC
  exact ((H.componentOf_eq_componentOf_iff hv).mpr (mem_componentOf_iff.mp hu)).symm

/-- Distinct connected components of `H` are pairwise disjoint. -/
theorem pairwiseDisjoint_components (H : MultiHypergraph V E) :
    (H.components : Set (Finset V)).PairwiseDisjoint id := by
  rintro _ h₁ _ h₂ hne
  obtain ⟨u, _, rfl⟩ := mem_components_iff.mp h₁
  obtain ⟨v, _, rfl⟩ := mem_components_iff.mp h₂
  exact (H.disjoint_or_eq_componentOf u v).resolve_right hne

/-- The union of all connected components of `H` equals `H.verts`. -/
@[simp] theorem biUnion_components (H : MultiHypergraph V E) :
    @Finset.biUnion (Finset V) V (Classical.decEq V) H.components id = H.verts := by
  classical
  ext v
  rw [Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion]
  refine ⟨fun ⟨C, hC, hv⟩ ↦ H.subset_verts_of_mem_components hC hv,
    fun hv ↦ ⟨H.componentOf v, mem_components_iff.mpr ⟨v, hv, rfl⟩, H.mem_componentOf_self hv⟩⟩

/-- The number of connected components of `H`. -/
noncomputable def componentCount (H : MultiHypergraph V E) : ℕ := #H.components

lemma componentCount_def (H : MultiHypergraph V E) : H.componentCount = #H.components := rfl

/-- `H` is *connected* if `H.verts` is nonempty and all vertices in `H.verts` are reachable. -/
def IsConnected (H : MultiHypergraph V E) : Prop :=
  H.verts.Nonempty ∧ ∀ ⦃u⦄, u ∈ H.verts → ∀ ⦃v⦄, v ∈ H.verts → H.VertReachable u v

lemma isConnected_def (H : MultiHypergraph V E) :
    H.IsConnected ↔
      H.verts.Nonempty ∧ ∀ ⦃u⦄, u ∈ H.verts → ∀ ⦃v⦄, v ∈ H.verts → H.VertReachable u v := Iff.rfl

/-- `H` is connected if and only if `H.componentCount = 1`. -/
theorem isConnected_iff_componentCount_eq_one (H : MultiHypergraph V E) :
    H.IsConnected ↔ H.componentCount = 1 := by
  rw [isConnected_def, componentCount_def, Finset.card_eq_one]
  constructor
  · rintro ⟨⟨u₀, hu₀⟩, hreach⟩
    refine ⟨H.verts, ?_⟩
    ext C; simp only [mem_components_iff, Finset.mem_singleton]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ Finset.Subset.antisymm (H.componentOf_subset_verts u)
        fun v hv ↦ mem_componentOf_iff.mpr (hreach hu hv),
      fun hC ↦ ⟨u₀, hu₀, hC ▸ Finset.Subset.antisymm (H.componentOf_subset_verts u₀)
        fun v hv ↦ mem_componentOf_iff.mpr (hreach hu₀ hv)⟩⟩
  · rintro ⟨C, hC⟩
    have hne : H.verts.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
      have : H.components = ∅ := by simp [components_def, hemp]
      rw [hC] at this; exact (Finset.singleton_nonempty C).ne_empty this
    refine ⟨hne, fun u hu v hv ↦ (H.componentOf_eq_componentOf_iff hu).mp ?_⟩
    have huC : H.componentOf u = C :=
      Finset.mem_singleton.mp (hC ▸ mem_components_iff.mpr ⟨u, hu, rfl⟩)
    have hvC : H.componentOf v = C :=
      Finset.mem_singleton.mp (hC ▸ mem_components_iff.mpr ⟨v, hv, rfl⟩)
    exact huC.trans hvC.symm

end Connectivity

/-! ### Hypergraph cuts, submodularity, posimodularity, and `TauCeti.IsSymmSubmodular` -/

section Cuts

variable {V E K : Type*}

/-- The cut boundary `δ_H(U)` of hyperedges of `H` meeting both `U` and `Uᶜ`. -/
noncomputable def cutEdges (H : MultiHypergraph V E) (U : Finset V) : Finset E :=
  @Finset.filter E (fun e ↦ (∃ u ∈ H.inc e, u ∈ U) ∧ ∃ v ∈ H.inc e, v ∉ U)
    (Classical.decPred _) H.edges

lemma cutEdges_def (H : MultiHypergraph V E) (U : Finset V) :
    H.cutEdges U =
      @Finset.filter E (fun e ↦ (∃ u ∈ H.inc e, u ∈ U) ∧ ∃ v ∈ H.inc e, v ∉ U)
        (Classical.decPred _) H.edges := rfl

@[simp, grind =] theorem mem_cutEdges_iff {H : MultiHypergraph V E} {U : Finset V} {e : E} :
    e ∈ H.cutEdges U ↔ e ∈ H.edges ∧ (∃ u ∈ H.inc e, u ∈ U) ∧ ∃ v ∈ H.inc e, v ∉ U :=
  @Finset.mem_filter E _ (Classical.decPred _) H.edges e

theorem cutEdges_subset_edges (H : MultiHypergraph V E) (U : Finset V) :
    H.cutEdges U ⊆ H.edges := @Finset.filter_subset E _ (Classical.decPred _) H.edges

/-- Complementing `U` within `H.verts` preserves the cut edge set. -/
theorem cutEdges_sdiff_verts [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) :
    H.cutEdges (H.verts \ U) = H.cutEdges U := by
  ext e; simp only [mem_cutEdges_iff, Finset.mem_sdiff]
  exact ⟨fun ⟨he, ⟨u, hu, _, huU⟩, ⟨v, hv, hvnot⟩⟩ ↦
      ⟨he, ⟨v, hv, by_contra fun hvU ↦ hvnot ⟨H.inc_subset_verts he hv, hvU⟩⟩, ⟨u, hu, huU⟩⟩,
    fun ⟨he, ⟨u, hu, huU⟩, ⟨v, hv, hvU⟩⟩ ↦
      ⟨he, ⟨v, hv, H.inc_subset_verts he hv, hvU⟩, ⟨u, hu, fun h ↦ h.2 huU⟩⟩⟩

/-- Intersecting `U` with `H.verts` preserves the cut edge set. -/
theorem cutEdges_inter_verts [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) :
    H.cutEdges (U ∩ H.verts) = H.cutEdges U := by
  ext e; simp only [mem_cutEdges_iff, Finset.mem_inter]
  exact ⟨fun ⟨he, ⟨u, hu, huU, _⟩, ⟨v, hv, hvnot⟩⟩ ↦
      ⟨he, ⟨u, hu, huU⟩, ⟨v, hv, fun hvU ↦ hvnot ⟨hvU, H.inc_subset_verts he hv⟩⟩⟩,
    fun ⟨he, ⟨u, hu, huU⟩, ⟨v, hv, hvU⟩⟩ ↦
      ⟨he, ⟨u, hu, huU, H.inc_subset_verts he hu⟩, ⟨v, hv, fun h ↦ hvU h.1⟩⟩⟩

@[simp] theorem cutEdges_empty (H : MultiHypergraph V E) : H.cutEdges ∅ = ∅ := by ext e; simp

@[simp] theorem cutEdges_verts (H : MultiHypergraph V E) : H.cutEdges H.verts = ∅ := by
  ext e; simp only [mem_cutEdges_iff, Finset.notMem_empty, iff_false, not_and]
  rintro he _ ⟨v, hv, hvnot⟩; exact hvnot (H.inc_subset_verts he hv)

theorem cutEdges_compl [Fintype V] [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) :
    H.cutEdges Uᶜ = H.cutEdges U := by
  ext e; simp only [mem_cutEdges_iff, Finset.mem_compl, not_not]
  exact and_congr_right fun _ ↦ and_comm

/-- The weighted cut value `∑ e ∈ H.cutEdges U, c e` of a vertex subset `U`. -/
noncomputable def cutVal (H : MultiHypergraph V E) [AddCommMonoid K] (c : E → K)
    (U : Finset V) : K := ∑ e ∈ H.cutEdges U, c e

lemma cutVal_def (H : MultiHypergraph V E) [AddCommMonoid K] (c : E → K) (U : Finset V) :
    H.cutVal c U = ∑ e ∈ H.cutEdges U, c e := rfl

/-- The cardinality `#(H.cutEdges U)` of hyperedges crossing `U`. -/
noncomputable def cutCard (H : MultiHypergraph V E) (U : Finset V) : ℕ := #(H.cutEdges U)

lemma cutCard_def (H : MultiHypergraph V E) (U : Finset V) : H.cutCard U = #(H.cutEdges U) := rfl

@[simp] theorem cutVal_one_eq_cutCard (H : MultiHypergraph V E) (U : Finset V) :
    H.cutVal (fun _ ↦ 1) U = H.cutCard U := by simp [cutVal_def, cutCard_def]

theorem cutVal_sdiff_verts [DecidableEq V] [AddCommMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (U : Finset V) : H.cutVal c (H.verts \ U) = H.cutVal c U := by
  simp only [cutVal_def, cutEdges_sdiff_verts]

theorem cutVal_inter_verts [DecidableEq V] [AddCommMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (U : Finset V) : H.cutVal c (U ∩ H.verts) = H.cutVal c U := by
  simp only [cutVal_def, cutEdges_inter_verts]

@[simp] theorem cutVal_empty [AddCommMonoid K] (H : MultiHypergraph V E) (c : E → K) :
    H.cutVal c ∅ = 0 := by simp [cutVal_def]

@[simp] theorem cutVal_verts [AddCommMonoid K] (H : MultiHypergraph V E) (c : E → K) :
    H.cutVal c H.verts = 0 := by simp [cutVal_def]

theorem cutCard_sdiff_verts [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) :
    H.cutCard (H.verts \ U) = H.cutCard U := by simp only [cutCard_def, cutEdges_sdiff_verts]

theorem cutCard_inter_verts [DecidableEq V] (H : MultiHypergraph V E) (U : Finset V) :
    H.cutCard (U ∩ H.verts) = H.cutCard U := by simp only [cutCard_def, cutEdges_inter_verts]

@[simp] theorem cutCard_empty (H : MultiHypergraph V E) : H.cutCard ∅ = 0 := by simp [cutCard_def]

@[simp] theorem cutCard_verts (H : MultiHypergraph V E) : H.cutCard H.verts = 0 := by
  simp [cutCard_def]

private lemma cutVal_eq_sum_edges_ite [AddCommMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (U : Finset V) :
    H.cutVal c U = ∑ e ∈ H.edges, @ite _ (e ∈ H.cutEdges U) (Classical.dec _) (c e) 0 := by
  classical
  have hsub : H.edges.filter (· ∈ H.cutEdges U) = H.cutEdges U := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (H.cutEdges_subset_edges U)]
  rw [cutVal_def, ← hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Subsingleton.elim (Classical.dec _) inferInstance]
  simp only [Finset.mem_filter, and_iff_right_of_imp (fun h ↦ H.cutEdges_subset_edges U h)]

private lemma cutEdges_union_imp [DecidableEq V] {H : MultiHypergraph V E} {e : E} {U W : Finset V}
    (h : e ∈ H.cutEdges (U ∪ W)) : e ∈ H.cutEdges U ∨ e ∈ H.cutEdges W := by
  simp only [mem_cutEdges_iff] at h ⊢
  rcases h with ⟨he, ⟨u, hu, huUW⟩, ⟨v, hv, hvUW⟩⟩
  rcases Finset.mem_union.mp huUW with huU | huW
  · exact Or.inl ⟨he, ⟨u, hu, huU⟩, ⟨v, hv, fun h ↦ hvUW (Finset.mem_union_left W h)⟩⟩
  · exact Or.inr ⟨he, ⟨u, hu, huW⟩, ⟨v, hv, fun h ↦ hvUW (Finset.mem_union_right U h)⟩⟩

private lemma cutEdges_inter_imp [DecidableEq V] {H : MultiHypergraph V E} {e : E} {U W : Finset V}
    (h : e ∈ H.cutEdges (U ∩ W)) : e ∈ H.cutEdges U ∨ e ∈ H.cutEdges W := by
  simp only [mem_cutEdges_iff] at h ⊢
  rcases h with ⟨he, ⟨u, hu, huUW⟩, ⟨v, hv, hvUW⟩⟩
  rcases Finset.mem_inter.mp huUW with ⟨huU, huW⟩
  by_cases hvU : v ∈ U
  · exact Or.inr ⟨he, ⟨u, hu, huW⟩, ⟨v, hv, fun hvW ↦ hvUW (Finset.mem_inter.mpr ⟨hvU, hvW⟩)⟩⟩
  · exact Or.inl ⟨he, ⟨u, hu, huU⟩, ⟨v, hv, hvU⟩⟩

private lemma cutEdges_union_and_inter_imp [DecidableEq V] {H : MultiHypergraph V E} {e : E}
    {U W : Finset V} (h1 : e ∈ H.cutEdges (U ∪ W)) (h2 : e ∈ H.cutEdges (U ∩ W)) :
    e ∈ H.cutEdges U ∧ e ∈ H.cutEdges W := by
  simp only [mem_cutEdges_iff] at h1 h2 ⊢
  rcases h1 with ⟨he, _, ⟨v₁, hv₁, hv₁UW⟩⟩; rcases h2 with ⟨_, ⟨u₂, hu₂, hu₂UW⟩, _⟩
  rcases Finset.mem_inter.mp hu₂UW with ⟨huU, huW⟩
  exact ⟨⟨he, ⟨u₂, hu₂, huU⟩, ⟨v₁, hv₁, fun h ↦ hv₁UW (Finset.mem_union_left W h)⟩⟩,
    ⟨he, ⟨u₂, hu₂, huW⟩, ⟨v₁, hv₁, fun h ↦ hv₁UW (Finset.mem_union_right U h)⟩⟩⟩

private lemma ite_cutEdges_union_add_inter_le [DecidableEq V] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] {H : MultiHypergraph V E} {c : E → K} {e : E} (hc : 0 ≤ c e)
    (U W : Finset V) :
    (@ite _ (e ∈ H.cutEdges (U ∪ W)) (Classical.dec _) (c e) 0) +
        (@ite _ (e ∈ H.cutEdges (U ∩ W)) (Classical.dec _) (c e) 0) ≤
      (@ite _ (e ∈ H.cutEdges U) (Classical.dec _) (c e) 0) +
        (@ite _ (e ∈ H.cutEdges W) (Classical.dec _) (c e) 0) := by
  classical
  rw [Subsingleton.elim (Classical.dec (e ∈ H.cutEdges (U ∪ W))) inferInstance,
    Subsingleton.elim (Classical.dec (e ∈ H.cutEdges (U ∩ W))) inferInstance,
    Subsingleton.elim (Classical.dec (e ∈ H.cutEdges U)) inferInstance,
    Subsingleton.elim (Classical.dec (e ∈ H.cutEdges W)) inferInstance]
  by_cases hU : e ∈ H.cutEdges U <;> by_cases hW : e ∈ H.cutEdges W <;>
    by_cases h1 : e ∈ H.cutEdges (U ∪ W) <;> by_cases h2 : e ∈ H.cutEdges (U ∩ W) <;>
    simp only [hU, hW, h1, h2, ↓reduceIte, add_zero, zero_add, le_refl]
  all_goals first
    | exact le_add_of_nonneg_left hc | exact add_nonneg hc hc | exact hc
    | exact False.elim (by rcases cutEdges_union_and_inter_imp h1 h2 with ⟨hU', hW'⟩; contradiction)
    | exact False.elim (by rcases cutEdges_union_imp h1 with h' | h' <;> contradiction)
    | exact False.elim (by rcases cutEdges_inter_imp h2 with h' | h' <;> contradiction)

/-- **Submodularity** of nonnegative hypergraph cut values. -/
theorem cutVal_union_add_cutVal_inter_le [DecidableEq V] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] (H : MultiHypergraph V E) {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) (U W : Finset V) :
    H.cutVal c (U ∪ W) + H.cutVal c (U ∩ W) ≤ H.cutVal c U + H.cutVal c W := by
  simp_rw [cutVal_eq_sum_edges_ite, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e he ↦ ite_cutEdges_union_add_inter_le (hc e he) U W

/-- **Posimodularity** of nonnegative hypergraph cut values. -/
theorem cutVal_sdiff_add_cutVal_sdiff_le [DecidableEq V] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] (H : MultiHypergraph V E) {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) (U W : Finset V) :
    H.cutVal c (U \ W) + H.cutVal c (W \ U) ≤ H.cutVal c U + H.cutVal c W := by
  have h1 : H.verts \ ((U ∩ H.verts) ∪ (H.verts \ W)) = (W \ U) ∩ H.verts := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  have h2 : (U ∩ H.verts) ∩ (H.verts \ W) = (U \ W) ∩ H.verts := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hsub := H.cutVal_union_add_cutVal_inter_le hc (U ∩ H.verts) (H.verts \ W)
  rw [← H.cutVal_sdiff_verts c ((U ∩ H.verts) ∪ (H.verts \ W)), h1, h2,
    H.cutVal_inter_verts, H.cutVal_inter_verts, H.cutVal_inter_verts,
    H.cutVal_sdiff_verts, add_comm] at hsub
  exact hsub

/-- **Submodularity** of hypergraph cut cardinalities. -/
theorem cutCard_union_add_cutCard_inter_le [DecidableEq V] (H : MultiHypergraph V E)
    (U W : Finset V) : H.cutCard (U ∪ W) + H.cutCard (U ∩ W) ≤ H.cutCard U + H.cutCard W := by
  simp only [← cutVal_one_eq_cutCard]
  exact H.cutVal_union_add_cutVal_inter_le (fun _ _ ↦ Nat.zero_le _) U W

/-- **Posimodularity** of hypergraph cut cardinalities. -/
theorem cutCard_sdiff_add_cutCard_sdiff_le [DecidableEq V] (H : MultiHypergraph V E)
    (U W : Finset V) : H.cutCard (U \ W) + H.cutCard (W \ U) ≤ H.cutCard U + H.cutCard W := by
  simp only [← cutVal_one_eq_cutCard]
  exact H.cutVal_sdiff_add_cutVal_sdiff_le (fun _ _ ↦ Nat.zero_le _) U W

/-- Embed a subtype finset `S : Finset H.verts` into `Finset V`. -/
def toVertFinset (H : MultiHypergraph V E) (S : Finset H.verts) : Finset V :=
  S.map (Function.Embedding.subtype fun v ↦ v ∈ H.verts)

lemma toVertFinset_def (H : MultiHypergraph V E) (S : Finset H.verts) :
    H.toVertFinset S = S.map (Function.Embedding.subtype fun v ↦ v ∈ H.verts) := rfl

@[simp, grind =] lemma mem_toVertFinset_iff {H : MultiHypergraph V E} {S : Finset H.verts}
    {v : V} : v ∈ H.toVertFinset S ↔ ∃ hv : v ∈ H.verts, ⟨v, hv⟩ ∈ S := by
  simp only [toVertFinset_def, Finset.mem_map]
  exact ⟨fun ⟨⟨_, hx⟩, hS, rfl⟩ ↦ ⟨hx, hS⟩, fun ⟨hx, hS⟩ ↦ ⟨⟨v, hx⟩, hS, rfl⟩⟩

theorem toVertFinset_subset_verts (H : MultiHypergraph V E) (S : Finset H.verts) :
    H.toVertFinset S ⊆ H.verts := fun _ h ↦ (mem_toVertFinset_iff.mp h).1

/-- Restrict a vertex finset `U : Finset V` to `Finset H.verts`. -/
noncomputable def toSubFinset (H : MultiHypergraph V E) (U : Finset V) : Finset H.verts :=
  @Finset.subtype V (fun v ↦ v ∈ H.verts) (Classical.decPred _) U

lemma toSubFinset_def (H : MultiHypergraph V E) (U : Finset V) :
    H.toSubFinset U = @Finset.subtype V (fun v ↦ v ∈ H.verts) (Classical.decPred _) U := rfl

@[simp, grind =] lemma mem_toSubFinset_iff {H : MultiHypergraph V E} {U : Finset V}
    {v : H.verts} : v ∈ H.toSubFinset U ↔ (v : V) ∈ U :=
  @Finset.mem_subtype V (fun v ↦ v ∈ H.verts) (Classical.decPred _) U v

@[simp] theorem toVertFinset_toSubFinset {H : MultiHypergraph V E} {U : Finset V}
    (hU : U ⊆ H.verts) : H.toVertFinset (H.toSubFinset U) = U := by
  ext v; simp only [mem_toVertFinset_iff, mem_toSubFinset_iff]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hU hv, hv⟩⟩

@[simp] theorem toSubFinset_toVertFinset (H : MultiHypergraph V E) (S : Finset H.verts) :
    H.toSubFinset (H.toVertFinset S) = S := by
  ext ⟨v, hv⟩; rw [mem_toSubFinset_iff, mem_toVertFinset_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hv, h⟩⟩

private lemma toVertFinset_union [DecidableEq V] (H : MultiHypergraph V E)
    (S T : Finset H.verts) : H.toVertFinset (S ∪ T) = H.toVertFinset S ∪ H.toVertFinset T := by
  ext v; simp [mem_toVertFinset_iff, exists_or]

private lemma toVertFinset_inter [DecidableEq V] (H : MultiHypergraph V E)
    (S T : Finset H.verts) : H.toVertFinset (S ∩ T) = H.toVertFinset S ∩ H.toVertFinset T := by
  ext v; simp only [mem_toVertFinset_iff, Finset.mem_inter]
  exact ⟨fun ⟨hv, hS, hT⟩ ↦ ⟨⟨hv, hS⟩, ⟨hv, hT⟩⟩, fun ⟨⟨hv, hS⟩, ⟨_, hT⟩⟩ ↦ ⟨hv, hS, hT⟩⟩

private lemma toVertFinset_compl [DecidableEq V] (H : MultiHypergraph V E)
    (S : Finset H.verts) : H.toVertFinset Sᶜ = H.verts \ H.toVertFinset S := by
  ext v; simp only [mem_toVertFinset_iff, Finset.mem_compl, Finset.mem_sdiff]
  exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, fun ⟨_, hS⟩ ↦ h hS⟩, fun ⟨hv, h⟩ ↦ ⟨hv, fun hS ↦ h ⟨hv, hS⟩⟩⟩

/-- The weighted cut value function lifted to `Finset H.verts`. -/
noncomputable def subCutVal (H : MultiHypergraph V E) [AddCommMonoid K] (c : E → K)
    (S : Finset H.verts) : K := H.cutVal c (H.toVertFinset S)

lemma subCutVal_def (H : MultiHypergraph V E) [AddCommMonoid K] (c : E → K)
    (S : Finset H.verts) : H.subCutVal c S = H.cutVal c (H.toVertFinset S) := rfl

/-- For nonnegative edge weights, `H.subCutVal c` is symmetric submodular on `Finset H.verts`. -/
theorem isSymmSubmodular_subCutVal [DecidableEq V] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] (H : MultiHypergraph V E) {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) : TauCeti.IsSymmSubmodular (H.subCutVal c) := by
  refine ⟨fun S ↦ ?_, (TauCeti.isSubmodular_def _).mpr fun S T ↦ ?_⟩
  · simp only [subCutVal_def, toVertFinset_compl, cutVal_sdiff_verts]
  · simp only [subCutVal_def, toVertFinset_union, toVertFinset_inter]
    exact H.cutVal_union_add_cutVal_inter_le hc _ _

end Cuts

/-! ### Hypergraph terminal cuts and extremal minimum terminal cuts -/

section TerminalCuts

variable {V E K : Type*}

/-- `A` is an *(S, T)-terminal cut* in `H` if `A ⊆ H.verts`, `S ⊆ A`, and `Disjoint A T`. -/
def IsTerminalCut (H : MultiHypergraph V E) (S T A : Finset V) : Prop :=
  A ⊆ H.verts ∧ S ⊆ A ∧ Disjoint A T

lemma isTerminalCut_iff (H : MultiHypergraph V E) (S T A : Finset V) :
    H.IsTerminalCut S T A ↔ A ⊆ H.verts ∧ S ⊆ A ∧ Disjoint A T := Iff.rfl

theorem IsTerminalCut.sdiff_verts [DecidableEq V] {H : MultiHypergraph V E} {S T A : Finset V}
    (hA : H.IsTerminalCut S T A) (hT : T ⊆ H.verts) : H.IsTerminalCut T S (H.verts \ A) :=
  ⟨Finset.sdiff_subset, fun _ hx ↦ Finset.mem_sdiff.mpr ⟨hT hx, Finset.disjoint_right.mp hA.2.2 hx⟩,
    Finset.disjoint_left.mpr fun _ hx hxS ↦ (Finset.mem_sdiff.mp hx).2 (hA.2.1 hxS)⟩

theorem IsTerminalCut.union [DecidableEq V] {H : MultiHypergraph V E} {S T A B : Finset V}
    (hA : H.IsTerminalCut S T A) (hB : H.IsTerminalCut S T B) : H.IsTerminalCut S T (A ∪ B) :=
  ⟨Finset.union_subset hA.1 hB.1, hA.2.1.trans Finset.subset_union_left,
    Finset.disjoint_union_left.mpr ⟨hA.2.2, hB.2.2⟩⟩

theorem IsTerminalCut.inter [DecidableEq V] {H : MultiHypergraph V E} {S T A B : Finset V}
    (hA : H.IsTerminalCut S T A) (hB : H.IsTerminalCut S T B) : H.IsTerminalCut S T (A ∩ B) :=
  ⟨Finset.inter_subset_left.trans hA.1, Finset.subset_inter hA.2.1 hB.2.1,
    hA.2.2.mono_left Finset.inter_subset_left⟩

/-- `A` is a *minimum `(S, T)`-terminal cut* in `H` under edge weights `c`. -/
def IsMinTerminalCut (H : MultiHypergraph V E) [AddCommMonoid K] [Preorder K] (c : E → K)
    (S T A : Finset V) : Prop :=
  H.IsTerminalCut S T A ∧ ∀ B, H.IsTerminalCut S T B → H.cutVal c A ≤ H.cutVal c B

lemma isMinTerminalCut_iff (H : MultiHypergraph V E) [AddCommMonoid K] [Preorder K] (c : E → K)
    (S T A : Finset V) :
    H.IsMinTerminalCut c S T A ↔
      H.IsTerminalCut S T A ∧ ∀ B, H.IsTerminalCut S T B → H.cutVal c A ≤ H.cutVal c B :=
  Iff.rfl

theorem IsMinTerminalCut.le [AddCommMonoid K] [Preorder K] {H : MultiHypergraph V E} {c : E → K}
    {S T A B : Finset V} (hA : H.IsMinTerminalCut c S T A) (hB : H.IsTerminalCut S T B) :
    H.cutVal c A ≤ H.cutVal c B := hA.2 B hB

theorem IsMinTerminalCut.val_eq [AddCommMonoid K] [PartialOrder K] {H : MultiHypergraph V E}
    {c : E → K} {S T A B : Finset V} (hA : H.IsMinTerminalCut c S T A)
    (hB : H.IsMinTerminalCut c S T B) : H.cutVal c A = H.cutVal c B :=
  le_antisymm (hA.le hB.1) (hB.le hA.1)

theorem IsMinTerminalCut.sdiff_verts [DecidableEq V] [AddCommMonoid K] [Preorder K]
    {H : MultiHypergraph V E} {c : E → K} {S T A : Finset V} (hA : H.IsMinTerminalCut c S T A)
    (hT : T ⊆ H.verts) : H.IsMinTerminalCut c T S (H.verts \ A) := by
  refine ⟨hA.1.sdiff_verts hT, fun B hB ↦ ?_⟩
  rw [H.cutVal_sdiff_verts c A, ← H.cutVal_sdiff_verts c B]
  exact hA.le (hB.sdiff_verts (hA.1.2.1.trans hA.1.1))

/-- Minimum `(S, T)`-terminal cuts are closed under union for nonnegative weights. -/
theorem IsMinTerminalCut.union [DecidableEq V] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedCancelAddMonoid K] {H : MultiHypergraph V E} {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T A B : Finset V} (hA : H.IsMinTerminalCut c S T A)
    (hB : H.IsMinTerminalCut c S T B) : H.IsMinTerminalCut c S T (A ∪ B) := by
  refine ⟨hA.1.union hB.1, fun C hC ↦ ?_⟩
  have h1 : H.cutVal c (A ∪ B) + H.cutVal c A ≤ H.cutVal c B + H.cutVal c A := by
    rw [add_comm (H.cutVal c B)]
    exact (add_le_add le_rfl (hA.le (hA.1.inter hB.1))).trans
      (H.cutVal_union_add_cutVal_inter_le hc A B)
  exact (le_of_add_le_add_right h1).trans (hB.le hC)

/-- Minimum `(S, T)`-terminal cuts are closed under intersection for nonnegative weights. -/
theorem IsMinTerminalCut.inter [DecidableEq V] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedCancelAddMonoid K] {H : MultiHypergraph V E} {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T A B : Finset V} (hA : H.IsMinTerminalCut c S T A)
    (hB : H.IsMinTerminalCut c S T B) : H.IsMinTerminalCut c S T (A ∩ B) := by
  refine ⟨hA.1.inter hB.1, fun C hC ↦ ?_⟩
  have h1 : H.cutVal c B + H.cutVal c (A ∩ B) ≤ H.cutVal c B + H.cutVal c A := by
    rw [add_comm (H.cutVal c B) (H.cutVal c A)]
    exact (add_le_add (hB.le (hA.1.union hB.1)) le_rfl).trans
      (H.cutVal_union_add_cutVal_inter_le hc A B)
  exact (le_of_add_le_add_left h1).trans (hA.le hC)

/-- Every disjoint pair `S ⊆ H.verts`, `T` admits a minimum `(S, T)`-terminal cut. -/
theorem exists_isMinTerminalCut [AddCommMonoid K] [LinearOrder K] (H : MultiHypergraph V E)
    (c : E → K) {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    ∃ A, H.IsMinTerminalCut c S T A := by
  classical
  let F := H.verts.powerset.filter fun A ↦ H.IsTerminalCut S T A
  obtain ⟨A, hAF, hmin⟩ := F.exists_min_image (H.cutVal c) ⟨S,
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hS, Finset.Subset.rfl, hST⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hAF
  exact ⟨A, hAF.2, fun B hB ↦ hmin B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1, hB⟩)⟩

private lemma isTerminalCut_iff_tauCeti {H : MultiHypergraph V E} {S T A : Finset V}
    (hS : S ⊆ H.verts) : H.IsTerminalCut S T A ↔ A ⊆ H.verts ∧
      TauCeti.TerminalCut.IsAdmissible (H.toSubFinset S) (H.toSubFinset T) (H.toSubFinset A) := by
  rw [isTerminalCut_iff, TauCeti.TerminalCut.isAdmissible_iff]
  refine ⟨fun ⟨hA, hSA, hAT⟩ ↦ ⟨hA,
      fun x hx ↦ mem_toSubFinset_iff.mpr (hSA (mem_toSubFinset_iff.mp hx)),
      Finset.disjoint_left.mpr fun x hxA hxT ↦
        Finset.disjoint_left.mp hAT (mem_toSubFinset_iff.mp hxA) (mem_toSubFinset_iff.mp hxT)⟩,
    fun ⟨hA, hSA, hAT⟩ ↦ ⟨hA, fun v hvS ↦ mem_toSubFinset_iff.mp
        (hSA (mem_toSubFinset_iff.mpr (by exact hvS : (⟨v, hS hvS⟩ : H.verts).val ∈ S))),
      Finset.disjoint_left.mpr fun v hvA hvT ↦ Finset.disjoint_left.mp hAT
        (mem_toSubFinset_iff.mpr (by exact hvA : (⟨v, hA hvA⟩ : H.verts).val ∈ A))
        (mem_toSubFinset_iff.mpr (by exact hvT : (⟨v, hA hvA⟩ : H.verts).val ∈ T))⟩⟩

/-- Equivalence between `H.IsMinTerminalCut` and `TauCeti.TerminalCut.IsMinimum` on `H.verts`. -/
theorem isMinTerminalCut_iff_tauCeti [AddCommMonoid K] [Preorder K] {H : MultiHypergraph V E}
    {c : E → K} {S T A : Finset V} (hS : S ⊆ H.verts) : H.IsMinTerminalCut c S T A ↔
      A ⊆ H.verts ∧ TauCeti.TerminalCut.IsMinimum (H.subCutVal c)
        (H.toSubFinset S) (H.toSubFinset T) (H.toSubFinset A) := by
  rw [isMinTerminalCut_iff, isTerminalCut_iff_tauCeti hS, TauCeti.TerminalCut.isMinimum_iff]
  refine ⟨fun ⟨⟨hA, hadm⟩, hmin⟩ ↦ ⟨hA, hadm, fun B' hB' ↦ ?_⟩,
    fun ⟨hA, hadm, hmin⟩ ↦ ⟨⟨hA, hadm⟩, fun B hB ↦ ?_⟩⟩
  · have hB := (isTerminalCut_iff_tauCeti hS).mpr
      ⟨H.toVertFinset_subset_verts B', by simpa only [toSubFinset_toVertFinset] using hB'⟩
    simpa only [subCutVal_def, toVertFinset_toSubFinset hA] using hmin (H.toVertFinset B') hB
  · simpa only [subCutVal_def, toVertFinset_toSubFinset hA, toVertFinset_toSubFinset hB.1] using
      hmin (H.toSubFinset B) ((isTerminalCut_iff_tauCeti hS).mp hB).2

lemma disjoint_toSubFinset {H : MultiHypergraph V E} {S T : Finset V} (hST : Disjoint S T) :
    Disjoint (H.toSubFinset S) (H.toSubFinset T) :=
  Finset.disjoint_left.mpr fun _ hxS hxT ↦
    Finset.disjoint_left.mp hST (mem_toSubFinset_iff.mp hxS) (mem_toSubFinset_iff.mp hxT)

/-- The source-minimal minimum `(S, T)`-terminal cut in `H`. -/
noncomputable def sourceMinimalMinTerminalCut [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T : Finset V} (hST : Disjoint S T) : Finset V :=
  H.toVertFinset (TauCeti.TerminalCut.smallest (H.isSymmSubmodular_subCutVal hc).submodular
    (disjoint_toSubFinset hST))

/-- The source-largest minimum `(S, T)`-terminal cut in `H`. -/
noncomputable def sourceLargestMinTerminalCut [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T : Finset V} (hST : Disjoint S T) : Finset V :=
  H.toVertFinset (TauCeti.TerminalCut.largest (H.isSymmSubmodular_subCutVal hc).submodular
    (disjoint_toSubFinset hST))

theorem isMinTerminalCut_sourceMinimalMinTerminalCut [DecidableEq V] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    H.IsMinTerminalCut c S T (H.sourceMinimalMinTerminalCut c hc hST) := by
  rw [sourceMinimalMinTerminalCut, isMinTerminalCut_iff_tauCeti hS, toSubFinset_toVertFinset]
  exact ⟨H.toVertFinset_subset_verts _, (TauCeti.TerminalCut.isLeast_smallest
    (H.isSymmSubmodular_subCutVal hc).submodular (disjoint_toSubFinset hST)).1⟩

theorem sourceMinimalMinTerminalCut_subset [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] {H : MultiHypergraph V E} {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T A : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T)
    (hA : H.IsMinTerminalCut c S T A) : H.sourceMinimalMinTerminalCut c hc hST ⊆ A := by
  have hsub := (TauCeti.TerminalCut.isLeast_smallest (H.isSymmSubmodular_subCutVal hc).submodular
    (disjoint_toSubFinset hST)).2 ((isMinTerminalCut_iff_tauCeti hS).mp hA).2
  rw [sourceMinimalMinTerminalCut, ← H.toVertFinset_toSubFinset hA.1.1, toVertFinset_def,
    toVertFinset_def]
  exact Finset.map_subset_map.mpr hsub

theorem sourceMinimalMinTerminalCut_eq_iff [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] {H : MultiHypergraph V E} {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T A : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    H.sourceMinimalMinTerminalCut c hc hST = A ↔ IsLeast {B | H.IsMinTerminalCut c S T B} A :=
  ⟨fun h ↦ h ▸ ⟨H.isMinTerminalCut_sourceMinimalMinTerminalCut c hc hS hST,
    fun _ hB ↦ H.sourceMinimalMinTerminalCut_subset hc hS hST hB⟩,
   fun h ↦ Finset.Subset.antisymm (H.sourceMinimalMinTerminalCut_subset hc hS hST h.1)
    (h.2 (H.isMinTerminalCut_sourceMinimalMinTerminalCut c hc hS hST))⟩

theorem isMinTerminalCut_sourceLargestMinTerminalCut [DecidableEq V] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    H.IsMinTerminalCut c S T (H.sourceLargestMinTerminalCut c hc hST) := by
  rw [sourceLargestMinTerminalCut, isMinTerminalCut_iff_tauCeti hS, toSubFinset_toVertFinset]
  exact ⟨H.toVertFinset_subset_verts _, (TauCeti.TerminalCut.isGreatest_largest
    (H.isSymmSubmodular_subCutVal hc).submodular (disjoint_toSubFinset hST)).1⟩

theorem subset_sourceLargestMinTerminalCut [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] {H : MultiHypergraph V E} {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T A : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T)
    (hA : H.IsMinTerminalCut c S T A) : A ⊆ H.sourceLargestMinTerminalCut c hc hST := by
  have hsub := (TauCeti.TerminalCut.isGreatest_largest (H.isSymmSubmodular_subCutVal hc).submodular
    (disjoint_toSubFinset hST)).2 ((isMinTerminalCut_iff_tauCeti hS).mp hA).2
  rw [sourceLargestMinTerminalCut, ← H.toVertFinset_toSubFinset hA.1.1, toVertFinset_def,
    toVertFinset_def]
  exact Finset.map_subset_map.mpr hsub

theorem existsUnique_isMinTerminalCut_iff [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    (∃! A, H.IsMinTerminalCut c S T A) ↔
      H.sourceMinimalMinTerminalCut c hc hST = H.sourceLargestMinTerminalCut c hc hST := by
  constructor
  · rintro ⟨_, _, huniq⟩
    exact (huniq _ (H.isMinTerminalCut_sourceMinimalMinTerminalCut c hc hS hST)).trans
      (huniq _ (H.isMinTerminalCut_sourceLargestMinTerminalCut c hc hS hST)).symm
  · intro heq; refine ⟨H.sourceMinimalMinTerminalCut c hc hST,
      H.isMinTerminalCut_sourceMinimalMinTerminalCut c hc hS hST, fun B hB ↦
        Finset.Subset.antisymm (heq ▸ H.subset_sourceLargestMinTerminalCut hc hS hST hB)
          (H.sourceMinimalMinTerminalCut_subset hc hS hST hB)⟩

/-- Complement duality: `H.verts \ sourceMinimalMinTerminalCut c S T` equals
`sourceLargestMinTerminalCut c T S`. -/
theorem sdiff_verts_sourceMinimalMinTerminalCut_eq_sourceLargest [DecidableEq V] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {S T : Finset V} (hST : Disjoint S T) :
    H.verts \ H.sourceMinimalMinTerminalCut c hc hST =
      H.sourceLargestMinTerminalCut c hc hST.symm := by
  have htau := (H.isSymmSubmodular_subCutVal hc).largest_symm_eq_compl_smallest
    (disjoint_toSubFinset hST)
  simpa only [sourceMinimalMinTerminalCut, sourceLargestMinTerminalCut, toVertFinset_compl] using
    (congrArg H.toVertFinset htau).symm

end TerminalCuts

/-! ### `k`-partitions, `k`-cut-sets, optimization, and component-count characterization -/

section KPartitions

variable {V E K : Type*}

/-- `P : Fin k → Finset V` is an ordered *`k`-partition* of `H.verts`. -/
def IsKPartition (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) : Prop :=
  (∀ i, (P i).Nonempty) ∧ Pairwise (Function.onFun Disjoint P) ∧
    @Finset.biUnion (Fin k) V (Classical.decEq V) Finset.univ P = H.verts

lemma isKPartition_iff (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) :
    H.IsKPartition P ↔
      (∀ i, (P i).Nonempty) ∧ Pairwise (Function.onFun Disjoint P) ∧
        @Finset.biUnion (Fin k) V (Classical.decEq V) Finset.univ P = H.verts := Iff.rfl

theorem IsKPartition.subset_verts {H : MultiHypergraph V E} {k : ℕ} {P : Fin k → Finset V}
    (hP : H.IsKPartition P) (i : Fin k) : P i ⊆ H.verts := by
  classical
  rw [← hP.2.2, Subsingleton.elim (Classical.decEq V) inferInstance]
  exact Finset.subset_biUnion_of_mem P (Finset.mem_univ i)

theorem IsKPartition.card_le_verts {H : MultiHypergraph V E} {k : ℕ} {P : Fin k → Finset V}
    (hP : H.IsKPartition P) : k ≤ #H.verts := by
  classical
  have hcard : #H.verts = ∑ i : Fin k, #(P i) := by
    rw [← hP.2.2, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.card_biUnion]
    intro i _ j _ hij; exact hP.2.1 hij
  calc k = ∑ _ : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, #(P i) := Finset.sum_le_sum fun i _ ↦ (hP.1 i).card_pos
    _ = #H.verts := hcard.symm

private lemma exists_isKPartition_from_finset_partition {H : MultiHypergraph V E} {k : ℕ}
    (hk0 : 0 < k) (S : Finset (Finset V)) (hk : k ≤ #S)
    (hne : ∀ C ∈ S, C.Nonempty) (hdisj : (S : Set (Finset V)).PairwiseDisjoint id)
    (hcov : @Finset.biUnion (Finset V) V (Classical.decEq V) S id = H.verts) :
    ∃ P : Fin k → Finset V, H.IsKPartition P ∧ ∀ C ∈ S, ∃ i : Fin k, C ⊆ P i := by
  classical
  let e : Fin #S ≃ S := S.equivFin.symm
  let idx : Fin #S → Fin k :=
    fun j ↦ if hj : j.val + 1 < k then ⟨j.val, by omega⟩ else ⟨k - 1, by omega⟩
  let P : Fin k → Finset V := fun i ↦
    (Finset.univ.filter fun j : Fin #S ↦ idx j = i).biUnion fun j ↦ (e j : Finset V)
  have hidx_surj : ∀ i : Fin k, ∃ j : Fin #S, idx j = i := fun i ↦ by
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    by_cases hi : i.val + 1 < k
    · simp [idx, hi]
    · refine (dite_eq_right_iff.mpr fun h ↦ absurd h hi).trans (Fin.ext ?_); dsimp; omega
  have hP : H.IsKPartition P := by
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hij ↦ ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := hidx_surj i
      exact Finset.biUnion_nonempty.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hne _ (e j).property⟩
    · dsimp only [Function.onFun, P]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
      rw [Finset.mem_biUnion] at hv₁ hv₂
      rcases hv₁ with ⟨j₁, hj₁, hv₁⟩; rcases hv₂ with ⟨j₂, hj₂, hv₂⟩
      rw [Finset.mem_filter] at hj₁ hj₂
      have hne_j : j₁ ≠ j₂ := fun h ↦ hij (hj₁.2.symm.trans (congrArg idx h |>.trans hj₂.2))
      exact Finset.disjoint_left.mp (hdisj (e j₁).property (e j₂).property
        fun h ↦ hne_j (e.injective (Subtype.ext h))) hv₁ hv₂
    · ext v; rw [Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion]
      refine ⟨fun ⟨i, _, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
      · rw [Finset.mem_biUnion] at hv; rcases hv with ⟨j, _, hvj⟩
        rw [← hcov, Subsingleton.elim (Classical.decEq V) inferInstance]
        exact Finset.mem_biUnion.mpr ⟨_, (e j).property, hvj⟩
      · rw [← hcov, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion] at hv
        rcases hv with ⟨C, hC, hvC⟩; let j := e.symm ⟨C, hC⟩
        refine ⟨idx j, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩⟩
        simpa [j, congrArg Subtype.val (e.apply_symm_apply ⟨C, hC⟩)] using hvC
  refine ⟨P, hP, fun C hC ↦ ?_⟩
  let j₀ := e.symm ⟨C, hC⟩
  exact ⟨idx j₀, fun x hx ↦ Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    rfl⟩, by rwa [congrArg Subtype.val (e.apply_symm_apply ⟨C, hC⟩)]⟩⟩

/-- Every `1 ≤ k ≤ #H.verts` admits an ordered `k`-partition of `H.verts`. -/
theorem exists_isKPartition_of_le (H : MultiHypergraph V E) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ #H.verts) : ∃ P : Fin k → Finset V, H.IsKPartition P := by
  classical
  let S : Finset (Finset V) := H.verts.image ({·})
  have hcov : @Finset.biUnion (Finset V) V (Classical.decEq V) S id = H.verts := by
    ext v; rw [Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion]
    exact ⟨fun ⟨C, hC, hv⟩ ↦ by
      obtain ⟨_, hu, rfl⟩ := Finset.mem_image.mp hC; rwa [Finset.mem_singleton.mp hv],
      fun hv ↦ ⟨{v}, Finset.mem_image_of_mem _ hv, Finset.mem_singleton_self v⟩⟩
  obtain ⟨P, hP, _⟩ := exists_isKPartition_from_finset_partition hk1 S
    ((Finset.card_image_of_injective H.verts Finset.singleton_injective).symm ▸ hk)
    (fun C hC ↦ by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC; exact Finset.singleton_nonempty v)
    (fun C₁ h₁ C₂ h₂ hne' ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h₂
      exact Finset.disjoint_singleton.mpr fun h ↦ hne' (by rw [h])) hcov
  exact ⟨P, hP⟩

theorem isKPartition_two_iff [DecidableEq V] {H : MultiHypergraph V E} {P : Fin 2 → Finset V} :
    H.IsKPartition P ↔
      (P 0).Nonempty ∧ (P 1).Nonempty ∧ P 0 ⊂ H.verts ∧ P 1 = H.verts \ P 0 := by
  rw [isKPartition_iff, Fin.forall_fin_two]
  have hbi : @Finset.biUnion (Fin 2) V (Classical.decEq V) Finset.univ P = P 0 ∪ P 1 := by
    rw [Subsingleton.elim (Classical.decEq V) inferInstance, Fin.univ_succ]; simp
  have hpair : Pairwise (Function.onFun Disjoint P) ↔ Disjoint (P 0) (P 1) := by
    refine ⟨fun h ↦ h (by decide), fun h i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm
  rw [hbi, hpair]
  refine ⟨fun ⟨⟨h0, h1⟩, hdisj, hunion⟩ ↦ ?_, fun ⟨h0, h1, hsub, hP1⟩ ↦ ?_⟩
  · have hP1 : P 1 = H.verts \ P 0 := by rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
    exact ⟨h0, h1, Finset.ssubset_iff_subset_ne.mpr ⟨hunion ▸ Finset.subset_union_left,
      fun heq ↦ by rw [heq, Finset.sdiff_self] at hP1; exact h1.ne_empty hP1⟩, hP1⟩
  · rw [hP1] at h1 ⊢
    exact ⟨⟨h0, h1⟩, disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub.subset⟩

/-- The crossing hyperedge set `δ_H(P)` of `P : Fin k → Finset V`. -/
noncomputable def partitionCutEdges (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) :
    Finset E :=
  @Finset.filter E
    (fun e ↦ ∃ i j : Fin k, i ≠ j ∧ (∃ u ∈ H.inc e, u ∈ P i) ∧ ∃ v ∈ H.inc e, v ∈ P j)
    (Classical.decPred _) H.edges

@[simp, grind =] theorem mem_partitionCutEdges_iff {H : MultiHypergraph V E} {k : ℕ}
    {P : Fin k → Finset V} {e : E} :
    e ∈ H.partitionCutEdges P ↔
      e ∈ H.edges ∧ ∃ i j : Fin k, i ≠ j ∧ (∃ u ∈ H.inc e, u ∈ P i) ∧ ∃ v ∈ H.inc e, v ∈ P j :=
  @Finset.mem_filter E _ (Classical.decPred _) H.edges e

theorem partitionCutEdges_subset_edges (H : MultiHypergraph V E) {k : ℕ}
    (P : Fin k → Finset V) : H.partitionCutEdges P ⊆ H.edges :=
  @Finset.filter_subset E _ (Classical.decPred _) H.edges

theorem mem_partitionCutEdges_iff_exists_mem_cutEdges {H : MultiHypergraph V E} {k : ℕ}
    {P : Fin k → Finset V} (hP : H.IsKPartition P) {e : E} :
    e ∈ H.partitionCutEdges P ↔ ∃ i : Fin k, e ∈ H.cutEdges (P i) := by
  classical
  rw [mem_partitionCutEdges_iff]; constructor
  · rintro ⟨he, i, j, hij, hu, v, hv, hvj⟩
    exact ⟨i, mem_cutEdges_iff.mpr
      ⟨he, hu, v, hv, fun hvi ↦ Finset.disjoint_left.mp (hP.2.1 hij) hvi hvj⟩⟩
  · rintro ⟨i, he⟩; rw [mem_cutEdges_iff] at he; rcases he with ⟨he, hu, v, hv, hvi⟩
    have hvV : v ∈ H.verts := H.inc_subset_verts he hv
    rw [← hP.2.2, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion] at hvV
    rcases hvV with ⟨j, _, hvj⟩
    exact ⟨he, i, j, fun h ↦ hvi (h ▸ hvj), hu, v, hv, hvj⟩

theorem partitionCutEdges_two_eq_cutEdges {H : MultiHypergraph V E} {P : Fin 2 → Finset V}
    (hP : H.IsKPartition P) : H.partitionCutEdges P = H.cutEdges (P 0) := by
  classical
  have hP1 := ((isKPartition_two_iff).mp hP).2.2.2
  ext e
  rw [mem_partitionCutEdges_iff_exists_mem_cutEdges hP, Fin.exists_fin_two, hP1,
    H.cutEdges_sdiff_verts (P 0), or_self]

/-- The weighted `k`-cut value `∑ e ∈ H.partitionCutEdges P, c e` of `P`. -/
noncomputable def partitionCutVal (H : MultiHypergraph V E) [AddCommMonoid K] (c : E → K) {k : ℕ}
    (P : Fin k → Finset V) : K := ∑ e ∈ H.partitionCutEdges P, c e

lemma partitionCutVal_def (H : MultiHypergraph V E) [AddCommMonoid K] (c : E → K) {k : ℕ}
    (P : Fin k → Finset V) : H.partitionCutVal c P = ∑ e ∈ H.partitionCutEdges P, c e := rfl

/-- The cardinality `#(H.partitionCutEdges P)` of hyperedges crossing a `k`-partition `P`. -/
noncomputable def partitionCutCard (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) : ℕ :=
  #(H.partitionCutEdges P)

lemma partitionCutCard_def (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) :
    H.partitionCutCard P = #(H.partitionCutEdges P) := rfl

@[simp] theorem partitionCutVal_one_eq_partitionCutCard (H : MultiHypergraph V E) {k : ℕ}
    (P : Fin k → Finset V) : H.partitionCutVal (fun _ ↦ 1) P = H.partitionCutCard P := by
  simp [partitionCutVal_def, partitionCutCard_def]

theorem partitionCutVal_two_eq_cutVal {H : MultiHypergraph V E} [AddCommMonoid K] (c : E → K)
    {P : Fin 2 → Finset V} (hP : H.IsKPartition P) : H.partitionCutVal c P = H.cutVal c (P 0) := by
  rw [partitionCutVal_def, partitionCutEdges_two_eq_cutEdges hP, cutVal_def]

/-- The maximum part-cut value `max_i H.cutVal c (P i)` of `P` for `0 < k`. -/
noncomputable def partitionMaxCutVal (H : MultiHypergraph V E) [AddCommMonoid K] [LinearOrder K]
    (c : E → K) {k : ℕ} (hk : 0 < k) (P : Fin k → Finset V) : K :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
    fun i ↦ H.cutVal c (P i)

lemma partitionMaxCutVal_def (H : MultiHypergraph V E) [AddCommMonoid K] [LinearOrder K]
    (c : E → K) {k : ℕ} (hk : 0 < k) (P : Fin k → Finset V) :
    H.partitionMaxCutVal c hk P =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        fun i ↦ H.cutVal c (P i) := rfl

theorem le_partitionMaxCutVal (H : MultiHypergraph V E) [AddCommMonoid K] [LinearOrder K]
    (c : E → K) {k : ℕ} (hk : 0 < k) (P : Fin k → Finset V) (i : Fin k) :
    H.cutVal c (P i) ≤ H.partitionMaxCutVal c hk P :=
  Finset.le_sup' (fun j ↦ H.cutVal c (P j)) (Finset.mem_univ i)

theorem partitionMaxCutVal_le_iff (H : MultiHypergraph V E) [AddCommMonoid K] [LinearOrder K]
    (c : E → K) {k : ℕ} (hk : 0 < k) (P : Fin k → Finset V) {x : K} :
    H.partitionMaxCutVal c hk P ≤ x ↔ ∀ i : Fin k, H.cutVal c (P i) ≤ x := by
  simp only [partitionMaxCutVal, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

theorem partitionMaxCutVal_two_eq_cutVal {H : MultiHypergraph V E} [AddCommMonoid K]
    [LinearOrder K] (c : E → K) {P : Fin 2 → Finset V} (hP : H.IsKPartition P) :
    H.partitionMaxCutVal c (by decide : 0 < 2) P = H.cutVal c (P 0) := by
  classical
  have h1 : H.cutVal c (P 1) = H.cutVal c (P 0) := by
    rw [((isKPartition_two_iff).mp hP).2.2.2, H.cutVal_sdiff_verts]
  refine le_antisymm ((H.partitionMaxCutVal_le_iff c (by decide) P).mpr fun i ↦ ?_)
    (H.le_partitionMaxCutVal c (by decide) P 0)
  fin_cases i <;> [exact le_rfl; exact h1.le]

/-- `P` is a min-sum optimal `k`-partition of `H` under edge weights `c`. -/
def IsOptKCutPartition (H : MultiHypergraph V E) [AddCommMonoid K] [Preorder K] (c : E → K)
    {k : ℕ} (P : Fin k → Finset V) : Prop :=
  H.IsKPartition P ∧ ∀ Q : Fin k → Finset V, H.IsKPartition Q →
    H.partitionCutVal c P ≤ H.partitionCutVal c Q

lemma isOptKCutPartition_iff (H : MultiHypergraph V E) [AddCommMonoid K] [Preorder K] (c : E → K)
    {k : ℕ} (P : Fin k → Finset V) :
    H.IsOptKCutPartition c P ↔
      H.IsKPartition P ∧ ∀ Q : Fin k → Finset V, H.IsKPartition Q →
        H.partitionCutVal c P ≤ H.partitionCutVal c Q := Iff.rfl

/-- `P` is a min-max optimal `k`-partition of `H` under edge weights `c`. -/
def IsOptMinMaxPartition (H : MultiHypergraph V E) [AddCommMonoid K] [LinearOrder K] (c : E → K)
    {k : ℕ} (hk : 0 < k) (P : Fin k → Finset V) : Prop :=
  H.IsKPartition P ∧ ∀ Q : Fin k → Finset V, H.IsKPartition Q →
    H.partitionMaxCutVal c hk P ≤ H.partitionMaxCutVal c hk Q

lemma isOptMinMaxPartition_iff (H : MultiHypergraph V E) [AddCommMonoid K] [LinearOrder K]
    (c : E → K) {k : ℕ} (hk : 0 < k) (P : Fin k → Finset V) :
    H.IsOptMinMaxPartition c hk P ↔
      H.IsKPartition P ∧ ∀ Q : Fin k → Finset V, H.IsKPartition Q →
        H.partitionMaxCutVal c hk P ≤ H.partitionMaxCutVal c hk Q := Iff.rfl

/-- `F` is a *`k`-cut-set* of `H` if `F = H.partitionCutEdges P` for some `k`-partition `P`. -/
def IsKCutSet (H : MultiHypergraph V E) (k : ℕ) (F : Finset E) : Prop :=
  ∃ P : Fin k → Finset V, H.IsKPartition P ∧ F = H.partitionCutEdges P

lemma isKCutSet_iff (H : MultiHypergraph V E) (k : ℕ) (F : Finset E) :
    H.IsKCutSet k F ↔ ∃ P : Fin k → Finset V, H.IsKPartition P ∧ F = H.partitionCutEdges P :=
  Iff.rfl

/-- `F` is a *min-`k`-cut-set* of `H` under `c`. -/
def IsMinKCutSet (H : MultiHypergraph V E) [AddCommMonoid K] [Preorder K] (c : E → K) (k : ℕ)
    (F : Finset E) : Prop :=
  ∃ P : Fin k → Finset V, H.IsOptKCutPartition c P ∧ F = H.partitionCutEdges P

lemma isMinKCutSet_iff (H : MultiHypergraph V E) [AddCommMonoid K] [Preorder K] (c : E → K)
    (k : ℕ) (F : Finset E) :
    H.IsMinKCutSet c k F ↔
      ∃ P : Fin k → Finset V, H.IsOptKCutPartition c P ∧ F = H.partitionCutEdges P := Iff.rfl

/-- `F` is a *minmax-`k`-cut-set* of `H` under `c`. -/
def IsMinMaxKCutSet (H : MultiHypergraph V E) [AddCommMonoid K] [LinearOrder K] (c : E → K)
    {k : ℕ} (hk : 0 < k) (F : Finset E) : Prop :=
  ∃ P : Fin k → Finset V, H.IsOptMinMaxPartition c hk P ∧ F = H.partitionCutEdges P

lemma isMinMaxKCutSet_iff (H : MultiHypergraph V E) [AddCommMonoid K] [LinearOrder K] (c : E → K)
    {k : ℕ} (hk : 0 < k) (F : Finset E) :
    H.IsMinMaxKCutSet c hk F ↔
      ∃ P : Fin k → Finset V, H.IsOptMinMaxPartition c hk P ∧ F = H.partitionCutEdges P := Iff.rfl

theorem IsKCutSet.subset_edges {H : MultiHypergraph V E} {k : ℕ} {F : Finset E}
    (hF : H.IsKCutSet k F) : F ⊆ H.edges := by
  rcases hF with ⟨P, _, rfl⟩; exact H.partitionCutEdges_subset_edges P

theorem IsMinKCutSet.isKCutSet [AddCommMonoid K] [Preorder K] {H : MultiHypergraph V E}
    {c : E → K} {k : ℕ} {F : Finset E} (hF : H.IsMinKCutSet c k F) : H.IsKCutSet k F := by
  rcases hF with ⟨P, hP, rfl⟩; exact ⟨P, hP.1, rfl⟩

theorem IsMinMaxKCutSet.isKCutSet [AddCommMonoid K] [LinearOrder K] {H : MultiHypergraph V E}
    {c : E → K} {k : ℕ} {hk : 0 < k} {F : Finset E} (hF : H.IsMinMaxKCutSet c hk F) :
    H.IsKCutSet k F := by rcases hF with ⟨P, hP, rfl⟩; exact ⟨P, hP.1, rfl⟩

/-- The optimal `k`-cut value over all `k`-partitions of `H.verts`. -/
noncomputable def optKCutVal (H : MultiHypergraph V E) [AddCommMonoid K]
    [ConditionallyCompleteLinearOrder K] (c : E → K) (k : ℕ) : K :=
  sInf ((H.partitionCutVal c) '' {P : Fin k → Finset V | H.IsKPartition P})

lemma optKCutVal_def (H : MultiHypergraph V E) [AddCommMonoid K]
    [ConditionallyCompleteLinearOrder K] (c : E → K) (k : ℕ) :
    H.optKCutVal c k =
      sInf ((H.partitionCutVal c) '' {P : Fin k → Finset V | H.IsKPartition P}) := rfl

/-- The optimal min-max `k`-partition value over all `k`-partitions of `H.verts`. -/
noncomputable def optMinMaxVal (H : MultiHypergraph V E) [AddCommMonoid K]
    [ConditionallyCompleteLinearOrder K] (c : E → K) {k : ℕ} (hk : 0 < k) : K :=
  sInf ((H.partitionMaxCutVal c hk) '' {P : Fin k → Finset V | H.IsKPartition P})

lemma optMinMaxVal_def (H : MultiHypergraph V E) [AddCommMonoid K]
    [ConditionallyCompleteLinearOrder K] (c : E → K) {k : ℕ} (hk : 0 < k) :
    H.optMinMaxVal c hk =
      sInf ((H.partitionMaxCutVal c hk) '' {P : Fin k → Finset V | H.IsKPartition P}) := rfl

private lemma finite_isKPartition (H : MultiHypergraph V E) (k : ℕ) :
    {P : Fin k → Finset V | H.IsKPartition P}.Finite := by
  let f : (Fin k → H.verts.powerset) → (Fin k → Finset V) := fun Q i ↦ (Q i : Finset V)
  exact (Set.finite_range f).subset fun P hP ↦
    ⟨fun i ↦ ⟨P i, Finset.mem_powerset.mpr (hP.subset_verts i)⟩, rfl⟩

theorem optKCutVal_le_partitionCutVal [AddCommMonoid K] [ConditionallyCompleteLinearOrder K]
    (H : MultiHypergraph V E) (c : E → K) {k : ℕ} {P : Fin k → Finset V} (hP : H.IsKPartition P) :
    H.optKCutVal c k ≤ H.partitionCutVal c P :=
  csInf_le ((H.finite_isKPartition k).image _).bddBelow ⟨P, hP, rfl⟩

theorem optMinMaxVal_le_partitionMaxCutVal [AddCommMonoid K] [ConditionallyCompleteLinearOrder K]
    (H : MultiHypergraph V E) (c : E → K) {k : ℕ} (hk : 0 < k) {P : Fin k → Finset V}
    (hP : H.IsKPartition P) : H.optMinMaxVal c hk ≤ H.partitionMaxCutVal c hk P :=
  csInf_le ((H.finite_isKPartition k).image _).bddBelow ⟨P, hP, rfl⟩

/-- When `1 ≤ k ≤ #H.verts`, an optimal `k`-cut partition exists. -/
theorem exists_isOptKCutPartition [AddCommMonoid K] [LinearOrder K] (H : MultiHypergraph V E)
    (c : E → K) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #H.verts) :
    ∃ P : Fin k → Finset V, H.IsOptKCutPartition c P := by
  obtain ⟨P₀, hP₀⟩ := H.exists_isKPartition_of_le hk1 hk
  exact Set.exists_min_image {P | H.IsKPartition P} (H.partitionCutVal c)
    (H.finite_isKPartition k) ⟨P₀, hP₀⟩

/-- When `1 ≤ k ≤ #H.verts`, an optimal min-max `k`-partition exists. -/
theorem exists_isOptMinMaxPartition [AddCommMonoid K] [LinearOrder K] (H : MultiHypergraph V E)
    (c : E → K) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #H.verts) :
    ∃ P : Fin k → Finset V, H.IsOptMinMaxPartition c hk1 P := by
  obtain ⟨P₀, hP₀⟩ := H.exists_isKPartition_of_le hk1 hk
  exact Set.exists_min_image {P | H.IsKPartition P} (H.partitionMaxCutVal c hk1)
    (H.finite_isKPartition k) ⟨P₀, hP₀⟩

theorem isOptKCutPartition_iff_partitionCutVal_eq_optKCutVal [AddCommMonoid K]
    [ConditionallyCompleteLinearOrder K] {H : MultiHypergraph V E} {c : E → K} {k : ℕ}
    {P : Fin k → Finset V} :
    H.IsOptKCutPartition c P ↔ H.IsKPartition P ∧ H.partitionCutVal c P = H.optKCutVal c k := by
  refine ⟨fun ⟨hP, hmin⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, heq⟩ ↦ ⟨hP, fun Q hQ ↦ ?_⟩⟩
  · symm; exact IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, fun _ ⟨Q, hQ, hx⟩ ↦ hx ▸ hmin Q hQ⟩
  · rw [heq]; exact H.optKCutVal_le_partitionCutVal c hQ

/-- Deleting `H.partitionCutEdges P` leaves at least `k` connected components. -/
theorem le_componentCount_deleteEdges_partitionCutEdges {H : MultiHypergraph V E} {k : ℕ}
    {P : Fin k → Finset V} (hP : H.IsKPartition P) :
    k ≤ (H.deleteEdges (H.partitionCutEdges P)).componentCount := by
  classical
  let H' := H.deleteEdges (H.partitionCutEdges P)
  have hsub : ∀ i : Fin k, ∀ u ∈ P i, H'.componentOf u ⊆ P i := fun i u hu v hv ↦ by
    have hreach := (mem_componentOf_iff.mp hv).2.2; clear hv
    induction hreach with
    | refl => exact hu
    | @tail x y _ hadj ih =>
      rcases hadj with ⟨e, he', hx', hy'⟩
      have heH : e ∈ H.edges := (mem_deleteEdges_edges_iff.mp he').1
      have heNot : e ∉ H.partitionCutEdges P := (mem_deleteEdges_edges_iff.mp he').2
      rw [deleteEdges_inc_of_mem_edges he'] at hx' hy'
      have hyV : y ∈ H.verts := H.inc_subset_verts heH hy'
      rw [← hP.2.2, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion] at hyV
      rcases hyV with ⟨j, _, hyj⟩
      by_cases hij : i = j
      · exact hij ▸ hyj
      · exact False.elim (heNot (mem_partitionCutEdges_iff.mpr
          ⟨heH, i, j, hij, ⟨x, hx', ih⟩, ⟨y, hy', hyj⟩⟩))
  let rep : Fin k → V := fun i ↦ (hP.1 i).choose
  have hrep : ∀ i, rep i ∈ P i := fun i ↦ (hP.1 i).choose_spec
  let f : Fin k → Finset V := fun i ↦ H'.componentOf (rep i)
  have hinj : Function.Injective f := fun i j hij ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (hP.2.1 hne) (hsub i (rep i) (hrep i) (by
      rw [show H'.componentOf (rep i) = f i from rfl, hij]
      exact H'.mem_componentOf_self (by rw [deleteEdges_verts]; exact hP.subset_verts j (hrep j))))
      (hrep j)
  have hf_mem : ∀ i, f i ∈ H'.components := fun i ↦
    mem_components_iff.mpr ⟨rep i, by rw [deleteEdges_verts]; exact hP.subset_verts i (hrep i), rfl⟩
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ #H'.components := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card_of_injOn f (fun i _ ↦ hf_mem i) fun _ _ _ _ h ↦ hinj h

/-- If deleting `F` leaves at least `k` connected components (`1 ≤ k`), then there exists a
`k`-partition `P` of `H` with `H.partitionCutEdges P ⊆ F`. -/
theorem exists_isKPartition_of_le_componentCount_deleteEdges {H : MultiHypergraph V E}
    {F : Finset E} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ (H.deleteEdges F).componentCount) :
    ∃ P : Fin k → Finset V, H.IsKPartition P ∧ H.partitionCutEdges P ⊆ F := by
  let H' := H.deleteEdges F
  have hcov : @Finset.biUnion (Finset V) V (Classical.decEq V) H'.components id = H.verts := by
    rw [H'.biUnion_components, deleteEdges_verts]
  obtain ⟨P, hP, hsub⟩ := exists_isKPartition_from_finset_partition hk1 H'.components hk
    (fun _ hC ↦ H'.nonempty_of_mem_components hC) H'.pairwiseDisjoint_components hcov
  refine ⟨P, hP, fun ed hed ↦ ?_⟩
  rw [mem_partitionCutEdges_iff] at hed
  rcases hed with ⟨hedH, i, j, hij, ⟨u, hu, hui⟩, ⟨v, hv, hvj⟩⟩
  by_contra hedF
  have hed' : ed ∈ H'.edges := mem_deleteEdges_edges_iff.mpr ⟨hedH, hedF⟩
  have hreach : H'.VertReachable u v := VertReachable.of_mem_inc hed'
    (by rwa [deleteEdges_inc_of_mem_edges hed']) (by rwa [deleteEdges_inc_of_mem_edges hed'])
  let C := H'.componentOf u
  have hC : C ∈ H'.components :=
    mem_components_iff.mpr ⟨u, by rw [deleteEdges_verts]; exact H.inc_subset_verts hedH hu, rfl⟩
  have huC : u ∈ C :=
    H'.mem_componentOf_self (by rw [deleteEdges_verts]; exact H.inc_subset_verts hedH hu)
  obtain ⟨i₀, hi₀⟩ := hsub C hC
  have hii₀ : i = i₀ := by_contra fun hne ↦ Finset.disjoint_left.mp (hP.2.1 hne) hui (hi₀ huC)
  have hji₀ : j = i₀ := by_contra fun hne ↦
    Finset.disjoint_left.mp (hP.2.1 hne) hvj (hi₀ (mem_componentOf_iff.mpr hreach))
  exact hij (hii₀.trans hji₀.symm)

/-- Component-count optimality criterion: if `H.cutEdges A` separates `H` into at least `k`
components (`0 < k`), edge weights are strictly positive, and `H.cutVal c A` bounds every
`k`-partition cut from below, then `H.cutEdges A` is a min-`k`-cut-set. -/
theorem isMinKCutSet_cutEdges_of_le_componentCount [AddCommMonoid K] [PartialOrder K]
    [IsOrderedCancelAddMonoid K] {H : MultiHypergraph V E} {c : E → K} {A : Finset V} {k : ℕ}
    (hk : 0 < k) (hcomp : k ≤ (H.deleteEdges (H.cutEdges A)).componentCount)
    (hc : ∀ e ∈ H.edges, 0 < c e)
    (hopt : ∀ Q : Fin k → Finset V, H.IsKPartition Q → H.cutVal c A ≤ H.partitionCutVal c Q) :
    H.IsMinKCutSet c k (H.cutEdges A) := by
  classical
  obtain ⟨P, hP, hsub⟩ := H.exists_isKPartition_of_le_componentCount_deleteEdges hk hcomp
  have hle : H.partitionCutVal c P ≤ H.cutVal c A := Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun e he _ ↦ (hc e (H.cutEdges_subset_edges A he)).le
  have heq_val : H.partitionCutVal c P = H.cutVal c A := le_antisymm hle (hopt P hP)
  have hdiff : H.cutEdges A \ H.partitionCutEdges P = ∅ := by
    by_contra hne
    have hpos : 0 < ∑ e ∈ H.cutEdges A \ H.partitionCutEdges P, c e := Finset.sum_pos
      (fun e he ↦ hc e (H.cutEdges_subset_edges A (Finset.sdiff_subset he)))
      (Finset.ne_empty_iff_nonempty.mp hne)
    have hlt : H.partitionCutVal c P < H.cutVal c A := by
      calc H.partitionCutVal c P = H.partitionCutVal c P + 0 := (add_zero _).symm
        _ < H.partitionCutVal c P + ∑ e ∈ H.cutEdges A \ H.partitionCutEdges P, c e :=
          add_lt_add_right hpos _
        _ = H.cutVal c A := (add_comm _ _).trans (Finset.sum_sdiff hsub)
    exact hlt.ne heq_val
  exact ⟨P, ⟨hP, fun Q hQ ↦ heq_val.symm ▸ hopt Q hQ⟩,
    (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hdiff)).symm⟩

end KPartitions

end MultiHypergraph

/-! ### Bridge from `SimpleGraph` to `MultiHypergraph` -/

namespace SimpleGraph

variable {V : Type*}

/-- View a finite simple graph `G` as a `2`-uniform `MultiHypergraph V (Sym2 V)`. -/
def toMultiHypergraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    MultiHypergraph V (Sym2 V) where
  verts := Finset.univ
  edges := G.edgeFinset
  inc e := if e ∈ G.edgeFinset then e.toFinset else ∅
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ he := ite_eq_right_iff.mpr fun h ↦ False.elim (he h)

@[simp, grind =] lemma toMultiHypergraph_verts [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.toMultiHypergraph.verts = Finset.univ := rfl

@[simp, grind =] lemma toMultiHypergraph_edges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.toMultiHypergraph.edges = G.edgeFinset := rfl

lemma toMultiHypergraph_inc_of_mem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    G.toMultiHypergraph.inc e = e.toFinset :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h he)

/-- `G.toMultiHypergraph` is `2`-uniform. -/
theorem isUniform_toMultiHypergraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.toMultiHypergraph.IsUniform 2 := fun e he ↦ by
  rw [toMultiHypergraph_edges] at he; rw [toMultiHypergraph_inc_of_mem G he]
  exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he))

/-- The hypergraph cut edges of `U` in `G.toMultiHypergraph` are the unordered pairs crossing
`U` to `Uᶜ`. -/
theorem cutEdges_toMultiHypergraph_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    G.toMultiHypergraph.cutEdges U =
      ((U ×ˢ Uᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2).image fun p ↦ s(p.1, p.2) := by
  ext e; rw [MultiHypergraph.mem_cutEdges_iff, Finset.mem_image]; constructor
  · rintro ⟨he, ⟨u, hu, huU⟩, ⟨v, hv, hvU⟩⟩
    rw [toMultiHypergraph_edges] at he
    rw [toMultiHypergraph_inc_of_mem G he, Sym2.mem_toFinset] at hu hv
    have huv_ne : u ≠ v := fun h ↦ hvU (h ▸ huU)
    have he_eq : e = s(u, v) := by
      induction e using Sym2.inductionOn with | _ a b =>
        simp only [Sym2.mem_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact False.elim (huv_ne rfl) | rfl | exact Sym2.eq_swap
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he |> fun h ↦ by rwa [he_eq] at h
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU, Finset.mem_compl.mpr hvU⟩,
      hadj⟩, he_eq.symm⟩
  · rintro ⟨⟨u, v⟩, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hp.2
    refine ⟨he, ⟨u, ?_, hp.1.1⟩, ⟨v, ?_, hp.1.2⟩⟩
    · rw [toMultiHypergraph_inc_of_mem G he, Sym2.mem_toFinset]; exact Sym2.mem_mk_left u v
    · rw [toMultiHypergraph_inc_of_mem G he, Sym2.mem_toFinset]; exact Sym2.mem_mk_right u v

/-- The hypergraph cut cardinality of `U` in `G.toMultiHypergraph` equals the sum of cross-cut
degrees out of `U`. -/
theorem cutCard_toMultiHypergraph_eq_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    G.toMultiHypergraph.cutCard U = ∑ u ∈ U, #(Uᶜ.filter (G.Adj u)) := by
  rw [MultiHypergraph.cutCard_def, cutEdges_toMultiHypergraph_eq]
  have hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2))
      ↑((U ×ˢ Uᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_compl] at h₁ h₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact False.elim (h₁.1.2 h₂.1.1)]
  rw [Finset.card_image_of_injOn hinj]
  have hsplit : (U ×ˢ Uᶜ).filter (fun p : V × V ↦ G.Adj p.1 p.2) =
      U.biUnion fun u ↦
        (Uᶜ.filter (G.Adj u)).map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
      Finset.mem_biUnion, Finset.mem_map]
    exact ⟨fun ⟨⟨hu, hv⟩, hadj⟩ ↦ ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩,
      fun ⟨_, hu', _, ⟨hv', hadj⟩, h⟩ ↦ by cases h; exact ⟨⟨hu', hv'⟩, hadj⟩⟩
  rw [hsplit, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun u _ ↦ Finset.card_map _
  · intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩; rcases Finset.mem_map.mp hp₂ with ⟨_, _, h⟩
    exact hne ((Prod.mk.inj h).1.symm)

end SimpleGraph

/-! ### Concrete finite `[Nontrivial]` witnesses on `Fin 3` -/

namespace MultiHypergraph

section Witnesses

/-- Concrete disconnected `3`-vertex multi-hypergraph on `Fin 3` with one edge `{0, 1}`. -/
def discThreeWitness : MultiHypergraph (Fin 3) (Fin 1) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := {0, 1}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

lemma discThreeWitness_def :
    discThreeWitness.verts = Finset.univ ∧ discThreeWitness.edges = Finset.univ ∧
      discThreeWitness.inc 0 = {0, 1} := ⟨rfl, rfl, rfl⟩

/-- Concrete connected `3`-vertex path multi-hypergraph on `Fin 3` with edges `{0, 1}`, `{1, 2}`.
-/
def pathThreeWitness : MultiHypergraph (Fin 3) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {1, 2}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

lemma pathThreeWitness_def :
    pathThreeWitness.verts = Finset.univ ∧ pathThreeWitness.edges = Finset.univ ∧
      pathThreeWitness.inc 0 = {0, 1} ∧ pathThreeWitness.inc 1 = {1, 2} := ⟨rfl, rfl, rfl, rfl⟩

private lemma cutEdges_eq_of_iff {E V : Type*} {H : MultiHypergraph V E} {U : Finset V}
    {S : Finset E} (h : ∀ e, (e ∈ H.edges ∧ (∃ v ∈ H.inc e, v ∈ U) ∧ ∃ v ∈ H.inc e, v ∉ U) ↔
      e ∈ S) : H.cutEdges U = S :=
  Finset.ext fun e ↦ mem_cutEdges_iff.trans (h e)

/-- Positive and negative `[Nontrivial]` witnesses on `Fin 3` validating connectedness,
component count, `optKCutVal`, `IsMinKCutSet`, terminal cuts, and uniqueness vs non-uniqueness
of minimum terminal cuts. -/
theorem exists_cut_and_component_witnesses :
    ¬ discThreeWitness.IsConnected ∧
      discThreeWitness.componentCount = 2 ∧
      discThreeWitness.optKCutVal (fun _ ↦ (1 : ℕ)) 2 = 0 ∧
      discThreeWitness.IsMinKCutSet (fun _ ↦ (1 : ℕ)) 2 ∅ ∧
      pathThreeWitness.IsConnected ∧
      pathThreeWitness.componentCount = 1 ∧
      pathThreeWitness.optKCutVal (fun _ ↦ (1 : ℕ)) 2 = 1 ∧
      pathThreeWitness.IsTerminalCut {0} {2} {0} ∧
      ¬ pathThreeWitness.IsTerminalCut {0} {2} {0, 2} ∧
      ¬ (∃! A, pathThreeWitness.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) {0} {2} A) ∧
      (∃! A, pathThreeWitness.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) {0} {1, 2} A) := by
  have hdisc_not_reach : ¬ discThreeWitness.VertReachable 0 2 := fun h ↦ by
    have hstay : ∀ x y : Fin 3, Relation.ReflTransGen discThreeWitness.Adj x y →
        x ∈ ({0, 1} : Finset (Fin 3)) → y ∈ ({0, 1} : Finset (Fin 3)) := fun x y hr hx ↦ by
      induction hr with
      | refl => exact hx
      | @tail _ _ _ hadj _ => rcases hadj with ⟨_, _, _, hb⟩; simpa [discThreeWitness] using hb
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hstay 0 2 h.2.2 (by decide)
    revert h2; decide
  have hdisc_01 : discThreeWitness.VertReachable 0 1 :=
    VertReachable.of_mem_inc (e := 0) (Finset.mem_univ _) (by decide) (by decide)
  have hc0 : discThreeWitness.componentOf 0 = {0, 1} := by
    ext v; rw [mem_componentOf_iff]; constructor
    · intro h; fin_cases v <;> [decide; decide; exact False.elim (hdisc_not_reach h)]
    · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> [exact VertReachable.refl (Finset.mem_univ _); exact hdisc_01]
  have hc1 : discThreeWitness.componentOf 1 = {0, 1} :=
    ((discThreeWitness.componentOf_eq_componentOf_iff (Finset.mem_univ 0)).mpr hdisc_01).symm.trans
      hc0
  have hc2 : discThreeWitness.componentOf 2 = {2} := by
    ext v; rw [mem_componentOf_iff]; constructor
    · intro h; fin_cases v
      · exact False.elim (hdisc_not_reach h.symm)
      · dsimp at h; exact False.elim (hdisc_not_reach (hdisc_01.trans h.symm))
      · decide
    · intro hv
      rw [Finset.mem_singleton] at hv; subst hv; exact VertReachable.refl (Finset.mem_univ _)
  have hdisc_comps : discThreeWitness.components = {{0, 1}, {2}} := by
    ext C; rw [mem_components_iff]; constructor
    · rintro ⟨u, _, rfl⟩; fin_cases u <;> simp [hc0, hc1, hc2]
    · intro hC; rcases Finset.mem_insert.mp hC with rfl | hC
      · exact ⟨0, Finset.mem_univ _, hc0⟩
      · rw [Finset.mem_singleton] at hC; subst hC; exact ⟨2, Finset.mem_univ _, hc2⟩
  have hdisc_cc : discThreeWitness.componentCount = 2 := by
    rw [componentCount_def, hdisc_comps]; decide
  have hdisc_not_conn : ¬ discThreeWitness.IsConnected :=
    fun ⟨_, h⟩ ↦ hdisc_not_reach (h (Finset.mem_univ 0) (Finset.mem_univ 2))
  let P2 : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {2}
  have hP2 : discThreeWitness.IsKPartition P2 :=
    isKPartition_two_iff.mpr ⟨by decide, by decide, by decide, by decide⟩
  have hcutP2 : discThreeWitness.partitionCutEdges P2 = ∅ := by
    rw [partitionCutEdges_two_eq_cutEdges hP2]
    exact cutEdges_eq_of_iff fun e ↦ by fin_cases e; decide
  have hoptP2 : discThreeWitness.IsOptKCutPartition (fun _ ↦ (1 : ℕ)) P2 :=
    ⟨hP2, fun Q _ ↦ by simp [partitionCutVal_def, hcutP2]⟩
  have hopt2 : discThreeWitness.optKCutVal (fun _ ↦ (1 : ℕ)) 2 = 0 := by
    simpa [partitionCutVal_def, hcutP2] using
      (isOptKCutPartition_iff_partitionCutVal_eq_optKCutVal.mp hoptP2).2.symm
  have hmin2 : discThreeWitness.IsMinKCutSet (fun _ ↦ (1 : ℕ)) 2 ∅ := ⟨P2, hoptP2, hcutP2.symm⟩
  have hpath_01 : pathThreeWitness.VertReachable 0 1 :=
    VertReachable.of_mem_inc (e := 0) (Finset.mem_univ _) (by decide) (by decide)
  have hpath_12 : pathThreeWitness.VertReachable 1 2 :=
    VertReachable.of_mem_inc (e := 1) (Finset.mem_univ _) (by decide) (by decide)
  have hpath_conn : pathThreeWitness.IsConnected := by
    refine ⟨⟨0, Finset.mem_univ _⟩, fun u _ v _ ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> first
      | exact VertReachable.refl (Finset.mem_univ _) | exact hpath_01 | exact hpath_12
      | exact hpath_01.symm | exact hpath_12.symm | exact hpath_01.trans hpath_12
      | exact (hpath_01.trans hpath_12).symm
  have hpath_cc : pathThreeWitness.componentCount = 1 :=
    (isConnected_iff_componentCount_eq_one pathThreeWitness).mp hpath_conn
  have hpath_cut_ge : ∀ B : Finset (Fin 3), (0 : Fin 3) ∈ B → (2 : Fin 3) ∉ B →
      1 ≤ pathThreeWitness.cutVal (fun _ ↦ (1 : ℕ)) B := fun B h0 h2 ↦ by
    rw [cutVal_one_eq_cutCard, cutCard_def, Finset.one_le_card]
    by_cases h1 : (1 : Fin 3) ∈ B
    · exact ⟨1, mem_cutEdges_iff.mpr ⟨Finset.mem_univ _, ⟨1, by decide, h1⟩, ⟨2, by decide, h2⟩⟩⟩
    · exact ⟨0, mem_cutEdges_iff.mpr ⟨Finset.mem_univ _, ⟨0, by decide, h0⟩, ⟨1, by decide, h1⟩⟩⟩
  let Q2 : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0} else {1, 2}
  have hQ2 : pathThreeWitness.IsKPartition Q2 :=
    isKPartition_two_iff.mpr ⟨by decide, by decide, by decide, by decide⟩
  have hcutQ2 : pathThreeWitness.partitionCutEdges Q2 = {0} := by
    rw [partitionCutEdges_two_eq_cutEdges hQ2]
    exact cutEdges_eq_of_iff fun e ↦ by fin_cases e <;> decide
  have hpath_opt2 : pathThreeWitness.optKCutVal (fun _ ↦ (1 : ℕ)) 2 = 1 := by
    obtain ⟨Q, hQ_opt⟩ := pathThreeWitness.exists_isOptKCutPartition (fun _ ↦ (1 : ℕ)) (k := 2)
      (by decide) (by decide)
    have hval := (isOptKCutPartition_iff_partitionCutVal_eq_optKCutVal.mp hQ_opt).2
    refine le_antisymm ?_ ?_
    · simpa [partitionCutVal_def, hcutQ2] using
        pathThreeWitness.optKCutVal_le_partitionCutVal (fun _ ↦ (1 : ℕ)) hQ2
    · rw [← hval, partitionCutVal_one_eq_partitionCutCard, partitionCutCard_def, Finset.one_le_card]
      by_contra hemp
      have hc := pathThreeWitness.le_componentCount_deleteEdges_partitionCutEdges hQ_opt.1
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, deleteEdges_empty, hpath_cc] at hc; omega
  have hcut0 : pathThreeWitness.cutEdges {0} = {0} :=
    cutEdges_eq_of_iff fun e ↦ by fin_cases e <;> decide
  have hcut01 : pathThreeWitness.cutEdges {0, 1} = {1} :=
    cutEdges_eq_of_iff fun e ↦ by fin_cases e <;> decide
  have hmin_ge : ∀ {T A : Finset (Fin 3)}, pathThreeWitness.IsTerminalCut {0} T A →
      (2 : Fin 3) ∈ T → pathThreeWitness.cutVal (fun _ ↦ (1 : ℕ)) A = 1 →
      pathThreeWitness.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) {0} T A := fun hA h2 hval ↦
    ⟨hA, fun B hB ↦ hval.symm ▸ hpath_cut_ge B
      (hB.2.1 (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3))))
      (Finset.disjoint_right.mp hB.2.2 h2)⟩
  have hmin0 := hmin_ge (T := {2}) (A := {0}) ⟨by decide, by decide, by decide⟩ (by decide)
    (by simp [cutVal_one_eq_cutCard, cutCard_def, hcut0])
  have hmin01 := hmin_ge (T := {2}) (A := {0, 1}) ⟨by decide, by decide, by decide⟩ (by decide)
    (by simp [cutVal_one_eq_cutCard, cutCard_def, hcut01])
  have hnot_uniq : ¬ (∃! A, pathThreeWitness.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) {0} {2} A) := by
    rintro ⟨_, _, huniq⟩
    exact (by decide : ({0} : Finset (Fin 3)) ≠ {0, 1})
      ((huniq {0} hmin0).trans (huniq {0, 1} hmin01).symm)
  have huniq : ∃! A, pathThreeWitness.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) {0} {1, 2} A := by
    refine ⟨{0}, hmin_ge ⟨by decide, by decide, by decide⟩ (by decide)
      (by simp [cutVal_one_eq_cutCard, cutCard_def, hcut0]), fun B hB ↦ ?_⟩
    have h0 := hB.1.2.1 (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)))
    have h1 := Finset.disjoint_right.mp hB.1.2.2 (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset _))
    have h2 := Finset.disjoint_right.mp hB.1.2.2 (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset _))
    ext x; fin_cases x <;> simp [h0, h1, h2]
  exact ⟨hdisc_not_conn, hdisc_cc, hopt2, hmin2, hpath_conn, hpath_cc, hpath_opt2,
    ⟨by decide, by decide, by decide⟩,
    fun h ↦ (by decide : ¬ Disjoint ({0, 2} : Finset (Fin 3)) {2}) h.2.2, hnot_uniq, huniq⟩

end Witnesses

end MultiHypergraph

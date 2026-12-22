module

public import PaperLib.Dynamics.Topological.DeaconuRenault.Shift
public import PaperLib.Dynamics.Topological.DeaconuRenault.Ultragraph
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.Data.PNat.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Directed Graphs, Edge Shifts, and Graph Metrics

Directed graphs realized as singleton-range ultragraphs (`PaperLib.Dynamics.DirectedGraph`,
`toUltragraph`), finiteness conditions (`IsRowFinite`, `IsLocallyFinite`, `IsFinite`), subgraphs
(`Subgraph`), row-finite edge shifts (`memSetAlg_iff_finite_nonempty`,
`not_isInfEmitter_of_isRowFinite`, `not_isFin_of_isRowFinite`, `infPathEquiv`, `edgeCylinder`,
`shiftPointHomeomorphEdgeShift` onto `SymbolicDynamics.FullShift.oneSidedEdgeShift`, and the
global `shiftMap` bridge), and equivalence of `stdEdgeDist` (`stdEdgeMetricSpace`,
`isUltrametricDist_stdEdgeMetricSpace`) and `gurevichDist` (`gurevichMetricSpace`) with the
cylinder topology.

## Main declarations

* `PaperLib.Dynamics.DirectedGraph`, `toUltragraph`, `IsSink`, `HasNoSinks`, `IsRowFinite`,
  `IsLocallyFinite`, `IsFinite`, `IsFinite.isLocallyFinite`, `IsLocallyFinite.isRowFinite`,
  `Subgraph`, `Subgraph.toDirectedGraph`, `Subgraph.IsFinite`, `Subgraph.ofFinset`.
* `memSetAlg_iff_finite_nonempty`, `not_isInfEmitter_of_isRowFinite`,
  `not_isMinInfEmitter_of_isRowFinite`, `satisfiesRFUM_of_isRowFinite`, `not_isFin_of_isRowFinite`,
  `infPathEquiv`, `edgeAt`, `edgeCylinder`, `cylinder_pos_eq_edgeCylinder`,
  `isTopologicalBasis_edgeCylinder`, `shiftPointHomeomorphEdgeShift`,
  `shiftMap_dom_eq_univ_of_isRowFinite`, `shiftMap_iterDom_eq_univ_of_isRowFinite`,
  `shiftMap_toFun_eq_infPathShift`, `edgeAt_shiftFun_of_isRowFinite`,
  `shiftPointHomeomorphEdgeShift_oneSidedShift`, `compactSpace_of_isFinite`,
  `nonempty_shiftPoint_of_hasNoSinks`.
* `stdEdgeDist`, `stdEdgeDist_triangle_max`, `stdEdgeDist_eq_zero_iff`, `stdEdgeMetricSpace`,
  `isUltrametricDist_stdEdgeMetricSpace`, `gurevichDist`, `gurevichDist_triangle`,
  `gurevichDist_eq_zero_iff`, `gurevichMetricSpace`.

## References

* B. P. Kitchens, *Symbolic Dynamics: One-sided, Two-sided and Countable State Markov Shifts*,
  Universitext, Springer, 1998, DOI: `10.1007/978-3-642-58822-8`.
* O. M. Sarig, *Thermodynamic formalism for countable Markov shifts*,
  Ergodic Theory and Dynamical Systems (1999), DOI: `10.1017/s0143385799146820`.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, DOI: `10.1017/9781108899727`.
* Daniel Gonçalves, Danilo Royer, Felipe Augusto Tasca, *Entropy of local homeomorphisms with
  applications to infinite alphabet shift spaces*, arXiv:2301.09238 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace Topology

namespace PaperLib.Dynamics

/-! ### 1. Directed Graphs, Ultragraph Embedding, Finiteness Conditions, and Subgraphs -/

/-- A *directed graph* `(V, E, source, range)` with vertex type `V` and edge type `E`. -/
@[ext] structure DirectedGraph (V E : Type*) where
  /-- The source vertex of an edge. -/ source : E → V
  /-- The range vertex of an edge. -/ range : E → V

namespace DirectedGraph
section Basic
variable {V E : Type*}

/-- Realize a directed graph `G` as an ultragraph with singleton edge ranges `{G.range e}`. -/
@[expose] def toUltragraph (G : DirectedGraph V E) : Ultragraph V E :=
  ⟨G.source, fun e ↦ {G.range e}, fun _ ↦ singleton_nonempty _⟩

theorem toUltragraph_def (G : DirectedGraph V E) :
    G.toUltragraph = ⟨G.source, fun e ↦ {G.range e}, fun _ ↦ singleton_nonempty _⟩ := rfl

@[simp, grind =] theorem toUltragraph_source (G : DirectedGraph V E) :
    G.toUltragraph.source = G.source := rfl

@[simp, grind =] theorem toUltragraph_range (G : DirectedGraph V E) (e : E) :
    G.toUltragraph.range e = {G.range e} := rfl

theorem mem_toUltragraph_emitted (G : DirectedGraph V E) {A : Set V} {e : E} :
    e ∈ G.toUltragraph.emitted A ↔ G.source e ∈ A := Iff.rfl

theorem toUltragraph_isPath_iff (G : DirectedGraph V E) {l : List E} :
    G.toUltragraph.IsPath l ↔ ∀ i (hi : i + 1 < l.length), G.source l[i + 1] = G.range l[i] := by
  simp [Ultragraph.isPath_def]

@[simp, grind =] theorem toUltragraph_pathRange (G : DirectedGraph V E) {l : List E}
    (hne : l ≠ []) : G.toUltragraph.pathRange l hne = {G.range (l.getLast hne)} := by
  simp [Ultragraph.pathRange_def]

@[simp, grind =] theorem toUltragraph_pathSource (G : DirectedGraph V E) {l : List E}
    (hne : l ≠ []) : G.toUltragraph.pathSource l hne = G.source (l.head hne) := by
  simp [Ultragraph.pathSource_def]

/-- A vertex `v` in `G` is a *sink* if no edge has source `v`. -/
@[expose] def IsSink (G : DirectedGraph V E) (v : V) : Prop := ∀ e : E, G.source e ≠ v

theorem isSink_def (G : DirectedGraph V E) (v : V) :
    G.IsSink v ↔ ∀ e : E, G.source e ≠ v := Iff.rfl

theorem isSink_iff_toUltragraph (G : DirectedGraph V E) (v : V) :
    G.IsSink v ↔ G.toUltragraph.IsSink v := by simp [IsSink, Ultragraph.isSink_iff]

/-- A directed graph `G` *has no sinks* if every vertex is the source of at least one edge. -/
@[expose] def HasNoSinks (G : DirectedGraph V E) : Prop := ∀ v : V, ∃ e : E, G.source e = v

theorem hasNoSinks_def (G : DirectedGraph V E) :
    G.HasNoSinks ↔ ∀ v : V, ∃ e : E, G.source e = v := Iff.rfl

theorem hasNoSinks_iff_toUltragraph (G : DirectedGraph V E) :
    G.HasNoSinks ↔ G.toUltragraph.HasNoSinks := by
  rw [hasNoSinks_def, Ultragraph.hasNoSinks_def]
  simp only [Set.Nonempty, mem_toUltragraph_emitted, mem_singleton_iff]

theorem hasNoSinks_iff_not_isSink (G : DirectedGraph V E) :
    G.HasNoSinks ↔ ∀ v : V, ¬ G.IsSink v := by simp [HasNoSinks, IsSink]

/-- A directed graph `G` is *row-finite* if every vertex emits only finitely many edges. -/
@[expose] def IsRowFinite (G : DirectedGraph V E) : Prop := ∀ v : V, {e : E | G.source e = v}.Finite

theorem isRowFinite_def (G : DirectedGraph V E) :
    G.IsRowFinite ↔ ∀ v : V, {e : E | G.source e = v}.Finite := Iff.rfl

theorem isRowFinite_iff_emitted_finite (G : DirectedGraph V E) :
    G.IsRowFinite ↔ ∀ v : V, (G.toUltragraph.emitted {v}).Finite :=
  forall_congr' fun v ↦
    (show G.toUltragraph.emitted {v} = {e : E | G.source e = v} by ext; simp) ▸ Iff.rfl

/-- A directed graph `G` is *locally finite* if it is row-finite and every vertex receives only
finitely many edges. -/
@[expose] def IsLocallyFinite (G : DirectedGraph V E) : Prop :=
  G.IsRowFinite ∧ ∀ v : V, {e : E | G.range e = v}.Finite

theorem isLocallyFinite_def (G : DirectedGraph V E) :
    G.IsLocallyFinite ↔ G.IsRowFinite ∧ ∀ v : V, {e : E | G.range e = v}.Finite := Iff.rfl

/-- Every locally finite directed graph is row-finite. -/
theorem IsLocallyFinite.isRowFinite {G : DirectedGraph V E} (h : G.IsLocallyFinite) :
    G.IsRowFinite := h.1

/-- A directed graph `G` is *finite* if both its vertex type and edge type are finite. -/
@[expose] def IsFinite (_G : DirectedGraph V E) : Prop := Finite V ∧ Finite E

theorem isFinite_def (G : DirectedGraph V E) : G.IsFinite ↔ Finite V ∧ Finite E := Iff.rfl

/-- Every finite directed graph is locally finite. -/
theorem IsFinite.isLocallyFinite {G : DirectedGraph V E} (h : G.IsFinite) : G.IsLocallyFinite :=
  have := h.2; ⟨fun _ ↦ Set.toFinite _, fun _ ↦ Set.toFinite _⟩

/-- Every finite directed graph is row-finite. -/
theorem IsFinite.isRowFinite {G : DirectedGraph V E} (h : G.IsFinite) : G.IsRowFinite :=
  h.isLocallyFinite.isRowFinite

/-- Witness separating row-finite directed graphs from locally finite directed graphs. -/
theorem exists_isRowFinite_not_isLocallyFinite :
    ∃ G : DirectedGraph ℕ ℕ, G.IsRowFinite ∧ ¬ G.IsLocallyFinite :=
  ⟨⟨id, fun _ ↦ 0⟩, fun v ↦ (Set.finite_singleton v).subset fun _ he ↦ he, fun h ↦
    Set.infinite_univ ((by ext; simp : (Set.univ : Set ℕ) = {_e : ℕ | (0 : ℕ) = 0}) ▸ h.2 0)⟩

/-- Witness separating locally finite directed graphs from finite directed graphs. -/
theorem exists_isLocallyFinite_not_isFinite :
    ∃ G : DirectedGraph ℕ ℕ, G.IsLocallyFinite ∧ ¬ G.IsFinite :=
  ⟨⟨id, id⟩, ⟨fun v ↦ (Set.finite_singleton v).subset fun _ he ↦ he, fun v ↦
    (Set.finite_singleton v).subset fun _ he ↦ he⟩, fun h ↦ have := h.1; _root_.not_finite ℕ⟩

/-- Non-vacuity witness for finite directed graphs on `Bool`. -/
theorem exists_isFinite : ∃ G : DirectedGraph Bool Bool, G.IsFinite :=
  ⟨⟨id, id⟩, inferInstance, inferInstance⟩

/-- Intended-domain witness for infinite row-finite directed graphs without sinks. -/
theorem exists_isRowFinite_hasNoSinks_not_isFinite :
    ∃ G : DirectedGraph ℕ ℕ, G.IsRowFinite ∧ G.HasNoSinks ∧ ¬ G.IsFinite :=
  ⟨⟨id, Nat.succ⟩, fun v ↦ (Set.finite_singleton v).subset fun _ he ↦ he,
    fun v ↦ ⟨v, rfl⟩, fun h ↦ have := h.1; _root_.not_finite ℕ⟩

/-- A *subgraph* of a directed graph `G` consists of vertex and edge subsets closed under source
and range. -/
@[ext] structure Subgraph (G : DirectedGraph V E) where
  /-- The subset of vertices of the subgraph. -/ verts : Set V
  /-- The subset of edges of the subgraph. -/ edges : Set E
  /-- Every edge in `edges` has its source in `verts`. -/
  source_mem : ∀ {e}, e ∈ edges → G.source e ∈ verts
  /-- Every edge in `edges` has its range in `verts`. -/
  range_mem : ∀ {e}, e ∈ edges → G.range e ∈ verts

namespace Subgraph
/-- View a subgraph `H` of `G` as a directed graph on `H.verts` and `H.edges`. -/
@[expose] def toDirectedGraph {G : DirectedGraph V E} (H : G.Subgraph) :
    DirectedGraph H.verts H.edges where
  source e := ⟨G.source e.val, H.source_mem e.property⟩
  range e := ⟨G.range e.val, H.range_mem e.property⟩

@[simp, grind =] theorem toDirectedGraph_source {G : DirectedGraph V E} (H : G.Subgraph)
    (e : H.edges) : ((H.toDirectedGraph.source e : H.verts) : V) = G.source e.val := rfl

@[simp, grind =] theorem toDirectedGraph_range {G : DirectedGraph V E} (H : G.Subgraph)
    (e : H.edges) : ((H.toDirectedGraph.range e : H.verts) : V) = G.range e.val := rfl

/-- A subgraph `H` is *finite* if both its vertex set and its edge set are finite. -/
@[expose] def IsFinite {G : DirectedGraph V E} (H : G.Subgraph) : Prop :=
  H.verts.Finite ∧ H.edges.Finite

theorem isFinite_def {G : DirectedGraph V E} (H : G.Subgraph) :
    H.IsFinite ↔ H.verts.Finite ∧ H.edges.Finite := Iff.rfl

/-- A finite subgraph determines a finite directed graph on its vertex and edge subtypes. -/
theorem IsFinite.toDirectedGraph_isFinite {G : DirectedGraph V E} {H : G.Subgraph}
    (h : H.IsFinite) : H.toDirectedGraph.IsFinite := ⟨h.1.to_subtype, h.2.to_subtype⟩

/-- The finite subgraph generated by a `Finset` of edges `F`. -/
@[expose] def ofFinset (G : DirectedGraph V E) (F : Finset E) : G.Subgraph where
  verts := (G.source '' (F : Set E)) ∪ (G.range '' (F : Set E))
  edges := (F : Set E)
  source_mem {e} he := Or.inl ⟨e, he, rfl⟩
  range_mem {e} he := Or.inr ⟨e, he, rfl⟩

@[simp, grind =] theorem ofFinset_edges (G : DirectedGraph V E) (F : Finset E) :
    (ofFinset G F).edges = F := rfl

@[simp, grind =] theorem ofFinset_verts (G : DirectedGraph V E) (F : Finset E) :
    (ofFinset G F).verts = (G.source '' (F : Set E)) ∪ (G.range '' (F : Set E)) := rfl

/-- Every subgraph generated by a `Finset` of edges is finite. -/
theorem ofFinset_isFinite (G : DirectedGraph V E) (F : Finset E) : (ofFinset G F).IsFinite :=
  ⟨(F.finite_toSet.image G.source).union (F.finite_toSet.image G.range), F.finite_toSet⟩
end Subgraph
end Basic

/-! ### 2. Row-Finite Edge Shifts -/

section RowFiniteShift
variable {V E : Type*} (G : DirectedGraph V E)

/-- For any directed graph `G`, `G.toUltragraph.MemSetAlg` consists precisely of the finite
nonempty subsets of `V`. -/
theorem memSetAlg_iff_finite_nonempty {A : Set V} :
    G.toUltragraph.MemSetAlg A ↔ A.Finite ∧ A.Nonempty := by
  classical
  refine ⟨fun hA ↦ ?_, fun ⟨hfin, hne⟩ ↦ ?_⟩
  · induction hA with
    | singleton v => exact ⟨Set.finite_singleton v, Set.singleton_nonempty v⟩
    | range e => exact G.toUltragraph_range e ▸ ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩
    | union _ _ ihA ihB => exact ⟨ihA.1.union ihB.1, ihA.2.mono subset_union_left⟩
    | inter _ _ hne ihA _ => exact ⟨ihA.1.subset inter_subset_left, hne⟩
  · have hsne : hfin.toFinset.Nonempty := let ⟨v, hv⟩ := hne; ⟨v, hfin.mem_toFinset.mpr hv⟩
    have hEq : (⋃ v ∈ hfin.toFinset, ({v} : Set V)) = A := by ext v; simp [hfin.mem_toFinset]
    rw [← hEq]; exact Ultragraph.MemSetAlg.biUnion_finset hsne fun v _ ↦ .singleton v

variable {G}

/-- A row-finite directed graph has no infinite emitters in `G.toUltragraph`. -/
theorem not_isInfEmitter_of_isRowFinite (hrf : G.IsRowFinite) (A : Set V) :
    ¬ G.toUltragraph.IsInfEmitter A := by
  intro h; rw [Ultragraph.isInfEmitter_def] at h
  have hAfin : A.Finite := ((G.memSetAlg_iff_finite_nonempty).mp h.1).1
  have hEmit : G.toUltragraph.emitted A = ⋃ v ∈ A, {e : E | G.source e = v} := by ext; simp
  exact h.2 (hEmit ▸ hAfin.biUnion fun v _ ↦ hrf v)

/-- A row-finite directed graph has no minimal infinite emitters in `G.toUltragraph`. -/
theorem not_isMinInfEmitter_of_isRowFinite (hrf : G.IsRowFinite) (A : Set V) :
    ¬ G.toUltragraph.IsMinInfEmitter A := by
  intro h; rw [Ultragraph.isMinInfEmitter_def] at h; exact not_isInfEmitter_of_isRowFinite hrf A h.1

/-- Every row-finite directed graph satisfies Condition (RFUM). -/
theorem satisfiesRFUM_of_isRowFinite (hrf : G.IsRowFinite) : G.toUltragraph.SatisfiesRFUM := by
  rw [Ultragraph.satisfiesRFUM_def]; intro e
  refine ⟨{G.range e}, ∅, fun v hv ↦ ?_, fun M hM ↦ by simp at hM, by simp⟩
  rw [Finset.mem_singleton.mp hv]; exact (G.isRowFinite_iff_emitted_finite.mp hrf) (G.range e)

/-- In a row-finite directed graph, the shift space has no finite boundary paths. -/
theorem not_isFin_of_isRowFinite (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint) :
    ¬ x.IsFin := by
  cases x with
  | inf _ => simp
  | finZero A hA => exact False.elim (not_isMinInfEmitter_of_isRowFinite hrf A hA)
  | finPos _ _ _ A hA _ => exact False.elim (not_isMinInfEmitter_of_isRowFinite hrf A hA)

variable (G)

/-- Canonical bijection between `G.toUltragraph.ShiftPoint` and `G.toUltragraph.InfPath` when `G`
is row-finite. -/
@[expose] def infPathEquiv (hrf : G.IsRowFinite) :
    G.toUltragraph.ShiftPoint ≃ G.toUltragraph.InfPath where
  toFun
    | .inf γ => γ
    | .finZero A hA => False.elim (not_isMinInfEmitter_of_isRowFinite hrf A hA)
    | .finPos _ _ _ A hA _ => False.elim (not_isMinInfEmitter_of_isRowFinite hrf A hA)
  invFun := Ultragraph.ShiftPoint.inf
  left_inv x := by cases x with
    | inf _ => rfl
    | finZero A hA => exact False.elim (not_isMinInfEmitter_of_isRowFinite hrf A hA)
    | finPos _ _ _ A hA _ => exact False.elim (not_isMinInfEmitter_of_isRowFinite hrf A hA)
  right_inv _ := rfl

@[simp, grind =] theorem infPathEquiv_inf (hrf : G.IsRowFinite) (γ : G.toUltragraph.InfPath) :
    G.infPathEquiv hrf (.inf γ) = γ := rfl

@[simp, grind =] theorem infPathEquiv_symm_apply (hrf : G.IsRowFinite)
    (γ : G.toUltragraph.InfPath) : (G.infPathEquiv hrf).symm γ = .inf γ := rfl

/-- Every shift point of a row-finite directed graph is `.inf (G.infPathEquiv hrf x)`. -/
theorem eq_inf_infPathEquiv (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint) :
    x = .inf (G.infPathEquiv hrf x) := ((G.infPathEquiv hrf).symm_apply_apply x).symm

/-- The `i`-th edge of a shift point `x` in a row-finite directed graph. -/
@[expose] def edgeAt (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint) (i : ℕ) : E :=
  (G.infPathEquiv hrf x).val i

theorem edgeAt_def (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint) (i : ℕ) :
    G.edgeAt hrf x i = (G.infPathEquiv hrf x).val i := rfl

@[simp, grind =] theorem edgeAt_inf (hrf : G.IsRowFinite) (γ : G.toUltragraph.InfPath) (i : ℕ) :
    G.edgeAt hrf (.inf γ) i = γ.val i := rfl

theorem edgeAt?_eq_some_edgeAt (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint) (i : ℕ) :
    x.edgeAt? i = some (G.edgeAt hrf x i) := by rw [G.eq_inf_infPathEquiv hrf x]; simp

theorem prefixList_eq_ofFn_edgeAt (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint) (n : ℕ) :
    x.prefixList n = List.ofFn fun i : Fin n ↦ G.edgeAt hrf x i := by
  rw [G.eq_inf_infPathEquiv hrf x]; simp

/-- Consecutive edges of a shift point satisfy the directed-graph adjacency relation. -/
theorem edgeAt_step (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint) (i : ℕ) :
    G.source (G.edgeAt hrf x (i + 1)) = G.range (G.edgeAt hrf x i) := by
  simpa [edgeAt_def] using (G.infPathEquiv hrf x).property i

/-- Two shift points of a row-finite directed graph with identical edges at all coordinates are
equal. -/
theorem edgeAt_ext (hrf : G.IsRowFinite) {x y : G.toUltragraph.ShiftPoint}
    (h : ∀ i : ℕ, G.edgeAt hrf x i = G.edgeAt hrf y i) : x = y :=
  (G.infPathEquiv hrf).injective (Subtype.ext (funext h))

/-- The edge cylinder `C_β = {x | x₀ ⋯ x_{|β|-1} = β}` associated to a finite edge word `β`. -/
@[expose] def edgeCylinder (β : List E) : Set G.toUltragraph.ShiftPoint :=
  {x | x.prefixList β.length = β}

theorem edgeCylinder_def (β : List E) :
    G.edgeCylinder β = {x | x.prefixList β.length = β} := rfl

@[simp, grind =] theorem mem_edgeCylinder {β : List E} {x : G.toUltragraph.ShiftPoint} :
    x ∈ G.edgeCylinder β ↔ x.prefixList β.length = β := Iff.rfl

theorem mem_edgeCylinder_iff_edgeAt (hrf : G.IsRowFinite) {β : List E}
    {x : G.toUltragraph.ShiftPoint} :
    x ∈ G.edgeCylinder β ↔ ∀ (i : ℕ) (hi : i < β.length), G.edgeAt hrf x i = β[i] := by
  rw [mem_edgeCylinder, G.prefixList_eq_ofFn_edgeAt hrf x β.length]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_⟩
  · have hget := congrArg (fun l : List E ↦ l[i]?) h
    simp only [List.getElem?_ofFn, hi, ↓reduceDIte, List.getElem?_eq_getElem hi] at hget
    exact Option.some.inj hget
  · simpa only [List.getElem_ofFn] using h i hi₂

/-- Every positive-length ultrapath cylinder in a directed graph coincides with the edge
cylinder of its underlying edge list. -/
theorem cylinder_pos_eq_edgeCylinder (β : List E) (hne : β ≠ [])
    (hpath : G.toUltragraph.IsPath β) (B : Set V) (hB : G.toUltragraph.MemSetAlg B)
    (hsub : B ⊆ G.toUltragraph.pathRange β hne) :
    G.toUltragraph.cylinder (.pos β hne hpath B hB hsub) = G.edgeCylinder β := by
  obtain ⟨v, hv⟩ := hB.nonempty
  have hBeq : B = {G.range (β.getLast hne)} := Subset.antisymm (by simpa using hsub)
    (singleton_subset_iff.mpr ((by simpa using hsub hv : v = G.range (β.getLast hne)) ▸ hv))
  ext x; rw [mem_edgeCylinder]
  refine ⟨fun hx ↦ (G.toUltragraph.mem_cylinder_length_le hx).2, fun hpre ↦ ?_⟩
  have hpos : 0 < β.length := List.length_pos_of_ne_nil hne
  cases x with
  | inf γ =>
    rw [Ultragraph.mem_cylinder_pos_inf]; refine ⟨by simpa using hpre, ?_⟩
    have hget := congrArg (fun l : List E ↦ l[β.length - 1]?) hpre
    simp only [Ultragraph.ShiftPoint.prefixList_inf, List.getElem?_ofFn,
      Nat.sub_lt hpos zero_lt_one, ↓reduceDIte,
      List.getElem?_eq_getElem (Nat.sub_lt hpos zero_lt_one)] at hget
    have hlast : γ.val (β.length - 1) = β.getLast hne := by
      rw [List.getLast_eq_getElem]; exact Option.some.inj hget
    have hstep := γ.property (β.length - 1)
    rw [Nat.sub_add_cancel hpos, G.toUltragraph_range, hlast] at hstep; simpa [hBeq] using hstep
  | finZero _ _ =>
    simp only [Ultragraph.ShiftPoint.prefixList_finZero] at hpre; exact absurd hpre.symm hne
  | finPos α hneα hpathα A hA hsubα =>
    rw [Ultragraph.mem_cylinder_pos_finPos]
    simp only [Ultragraph.ShiftPoint.prefixList_finPos] at hpre
    rcases Nat.eq_or_lt_of_le (by simpa using congrArg List.length hpre : β.length ≤ α.length) with
      heq | hlt
    · have hαβ : α = β := by rw [← List.take_length (l := α), ← heq, hpre]
      exact Or.inl ⟨hαβ, by simpa [hαβ, hBeq] using hsubα⟩
    · refine Or.inr ⟨hlt, hpre, hlt, ?_⟩
      have hget := congrArg (fun l : List E ↦ l[β.length - 1]?) hpre
      rw [List.getElem?_take_of_lt (Nat.sub_lt hpos zero_lt_one),
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
      have hlast : α[β.length - 1]'(by omega) = β.getLast hne := by
        rw [List.getLast_eq_getElem]; exact Option.some.inj hget
      have hidx : α[β.length - 1 + 1]'(by omega) = α[β.length]'(by omega) := by congr 1; omega
      have hstep := hpathα (β.length - 1) (by omega)
      rw [hidx, hlast] at hstep; simpa [hBeq] using hstep

/-- Every edge cylinder of a nonempty finite path is clopen in `G.toUltragraph.ShiftPoint`. -/
theorem isClopen_edgeCylinder_of_isPath {β : List E} (hne : β ≠ [])
    (hpath : G.toUltragraph.IsPath β) : IsClopen (G.edgeCylinder β) := by
  rw [← G.cylinder_pos_eq_edgeCylinder β hne hpath {G.range (β.getLast hne)} (.singleton _)
    (by simp)]
  exact G.toUltragraph.isClopen_cylinder _

/-- Every edge cylinder `G.edgeCylinder β` is clopen in `G.toUltragraph.ShiftPoint`. -/
theorem isClopen_edgeCylinder (β : List E) : IsClopen (G.edgeCylinder β) := by
  rcases eq_or_ne β [] with rfl | hne
  · convert isClopen_univ; ext; simp
  · by_cases hpath : G.toUltragraph.IsPath β
    · exact G.isClopen_edgeCylinder_of_isPath hne hpath
    · convert isClopen_empty; ext x
      simp only [mem_edgeCylinder, mem_empty_iff_false, iff_false]
      exact fun hpre ↦ hpath (hpre ▸ x.prefixList_isPath β.length)

/-- Every edge cylinder `G.edgeCylinder β` is open in `G.toUltragraph.ShiftPoint`. -/
theorem isOpen_edgeCylinder (β : List E) : IsOpen (G.edgeCylinder β) :=
  (G.isClopen_edgeCylinder β).isOpen

/-- Every edge cylinder `G.edgeCylinder β` is closed in `G.toUltragraph.ShiftPoint`. -/
theorem isClosed_edgeCylinder (β : List E) : IsClosed (G.edgeCylinder β) :=
  (G.isClopen_edgeCylinder β).isClosed

/-- In a row-finite directed graph, the nonempty-path edge cylinders form a basis for the
cylinder topology on `G.toUltragraph.ShiftPoint`. -/
theorem isTopologicalBasis_edgeCylinder (hrf : G.IsRowFinite) :
    IsTopologicalBasis {U : Set G.toUltragraph.ShiftPoint |
      ∃ β : List E, β ≠ [] ∧ G.toUltragraph.IsPath β ∧ U = G.edgeCylinder β} := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨β, hne, hpath, rfl⟩; exact (G.isClopen_edgeCylinder_of_isPath hne hpath).isOpen)
    fun x u hx hu ↦ ?_
  obtain ⟨γ, rfl⟩ := (G.infPathEquiv hrf).symm.surjective x
  obtain ⟨n, -, hn⟩ := (G.toUltragraph.hasBasis_nhds_inf γ).mem_iff.mp (hu.mem_nhds hx)
  have hlt : (n : ℕ∞) < (Ultragraph.ShiftPoint.inf γ).length := ENat.natCast_lt_top n
  let β := (Ultragraph.ShiftPoint.inf γ).prefixList (n + 1)
  have hne : β ≠ [] := fun hemp ↦ by have := congrArg List.length hemp; simp [β] at this
  refine ⟨G.edgeCylinder β, ⟨β, hne, (Ultragraph.ShiftPoint.inf γ).prefixList_isPath (n + 1), rfl⟩,
    by simp [β], fun y hy ↦ hn ?_⟩
  rw [G.toUltragraph.mem_cylinder_prefixPath_iff hlt]; simpa [β] using hy

/-- Canonical homeomorphism between `G.toUltragraph.ShiftPoint` (for row-finite `G`) and the
one-sided edge shift `SymbolicDynamics.FullShift.oneSidedEdgeShift G.source G.range`. -/
@[expose] noncomputable def shiftPointHomeomorphEdgeShift [TopologicalSpace E] [DiscreteTopology E]
    (hrf : G.IsRowFinite) :
    G.toUltragraph.ShiftPoint ≃ₜ
      ↥(SymbolicDynamics.FullShift.oneSidedEdgeShift G.source G.range) where
  toFun x := ⟨fun i ↦ G.edgeAt hrf x i,
    SymbolicDynamics.FullShift.mem_oneSidedEdgeShift_iff.mpr fun i ↦
      (G.edgeAt_step hrf x i).symm⟩
  invFun y := Ultragraph.ShiftPoint.inf ⟨y.val, fun i ↦ by
    have hi := SymbolicDynamics.FullShift.mem_oneSidedEdgeShift_iff.mp y.property i
    simpa [G.toUltragraph_range] using hi.symm⟩
  left_inv x := (G.eq_inf_infPathEquiv hrf x).symm
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun i ↦
      continuous_discrete_rng.mpr fun e ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_)
    let β : List E := List.ofFn fun j : Fin (i + 1) ↦ G.edgeAt hrf x j
    refine ⟨G.edgeCylinder β, fun y hy ↦ ?_, G.isOpen_edgeCylinder β, by
      rw [mem_edgeCylinder, List.length_ofFn, G.prefixList_eq_ofFn_edgeAt hrf x]⟩
    have hy' := (G.mem_edgeCylinder_iff_edgeAt hrf).mp hy i (by simp [β])
    simp only [β, List.getElem_ofFn] at hy'; exact hy'.trans hx
  continuous_invFun := by
    rw [continuous_iff_continuousAt]; intro y₀
    let γ₀ : G.toUltragraph.InfPath := ⟨y₀.val, fun i ↦ by
      have hi := SymbolicDynamics.FullShift.mem_oneSidedEdgeShift_iff.mp y₀.property i
      simpa [G.toUltragraph_range] using hi.symm⟩
    refine (G.toUltragraph.hasBasis_nhds_inf γ₀).tendsto_right_iff.mpr fun n _ ↦ ?_
    refine mem_nhds_iff.mpr
      ⟨Subtype.val ⁻¹' SymbolicDynamics.FullShift.cylinder (Finset.range (n + 1)) y₀.val,
      fun y hy ↦ ?_, (SymbolicDynamics.FullShift.isOpen_cylinder (Finset.range (n + 1))
        y₀.val).preimage continuous_subtypeVal, by simp [SymbolicDynamics.FullShift.mem_cylinder]⟩
    dsimp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hlt : (n : ℕ∞) < (Ultragraph.ShiftPoint.inf γ₀).length := by simp
    rw [G.toUltragraph.mem_cylinder_prefixPath_iff hlt]
    simp only [Ultragraph.ShiftPoint.prefixList_inf]
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp only [List.getElem_ofFn]; exact hy i (Finset.mem_range.mpr (by simpa using hi₁))

@[simp, grind =] theorem shiftPointHomeomorphEdgeShift_apply [TopologicalSpace E]
    [DiscreteTopology E] (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint) (i : ℕ) :
    (G.shiftPointHomeomorphEdgeShift hrf x).val i = G.edgeAt hrf x i := rfl

@[simp, grind =] theorem edgeAt_shiftPointHomeomorphEdgeShift_symm [TopologicalSpace E]
    [DiscreteTopology E] (hrf : G.IsRowFinite)
    (y : ↥(SymbolicDynamics.FullShift.oneSidedEdgeShift G.source G.range)) (i : ℕ) :
    G.edgeAt hrf ((G.shiftPointHomeomorphEdgeShift hrf).symm y) i = y.val i := rfl

/-- For a row-finite directed graph without sinks, the shift map is globally defined on
`G.toUltragraph.ShiftPoint`. -/
theorem shiftMap_dom_eq_univ_of_isRowFinite (hns : G.toUltragraph.HasNoSinks)
    (hrf : G.IsRowFinite) :
    (G.toUltragraph.shiftMap hns (satisfiesRFUM_of_isRowFinite hrf)).dom = Set.univ := by
  ext x
  simp only [Ultragraph.shiftMap_dom, Ultragraph.mem_shiftDom_iff, mem_univ, iff_true]
  rw [G.eq_inf_infPathEquiv hrf x, Ultragraph.ShiftPoint.length_inf]
  exact le_top

/-- For a row-finite directed graph without sinks, every iterated domain of the shift map equals
`Set.univ`. -/
theorem shiftMap_iterDom_eq_univ_of_isRowFinite (hns : G.toUltragraph.HasNoSinks)
    (hrf : G.IsRowFinite) (n : ℕ) :
    (G.toUltragraph.shiftMap hns (satisfiesRFUM_of_isRowFinite hrf)).iterDom n = Set.univ := by
  ext x
  simp only [Ultragraph.shiftMap_iterDom, mem_ofPred_eq, mem_univ, iff_true]
  rw [G.eq_inf_infPathEquiv hrf x, Ultragraph.ShiftPoint.length_inf]
  exact le_top

/-- On infinite paths, `G.toUltragraph.shiftMap` acts by `Ultragraph.infPathShift`. -/
theorem shiftMap_toFun_eq_infPathShift (hns : G.toUltragraph.HasNoSinks)
    (hrf : G.IsRowFinite) (γ : G.toUltragraph.InfPath) :
    (G.toUltragraph.shiftMap hns (satisfiesRFUM_of_isRowFinite hrf)).toFun (.inf γ) =
      .inf (G.toUltragraph.infPathShift γ) := rfl

/-- Shifting a shift point of a row-finite directed graph shifts its edge coordinates by one. -/
theorem edgeAt_shiftFun_of_isRowFinite (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint)
    (i : ℕ) : G.edgeAt hrf (G.toUltragraph.shiftFun x) i = G.edgeAt hrf x (i + 1) := by
  rw [G.eq_inf_infPathEquiv hrf x]
  rfl

/-- `G.shiftPointHomeomorphEdgeShift` intertwines `G.toUltragraph.shiftFun` with the one-sided
left shift `SymbolicDynamics.FullShift.shift (1 : ℕ)`. -/
theorem shiftPointHomeomorphEdgeShift_oneSidedShift [TopologicalSpace E] [DiscreteTopology E]
    (hrf : G.IsRowFinite) (x : G.toUltragraph.ShiftPoint) :
    (G.shiftPointHomeomorphEdgeShift hrf (G.toUltragraph.shiftFun x)).val =
      SymbolicDynamics.FullShift.shift (1 : ℕ) (G.shiftPointHomeomorphEdgeShift hrf x).val := by
  ext i
  simp [SymbolicDynamics.FullShift.shift_apply, edgeAt_shiftFun_of_isRowFinite, add_comm]

/-- When `G` is finite, its shift space `G.toUltragraph.ShiftPoint` is compact. -/
theorem compactSpace_of_isFinite (hfin : G.IsFinite) :
    CompactSpace G.toUltragraph.ShiftPoint := by
  let : TopologicalSpace E := ⊥; have : DiscreteTopology E := ⟨rfl⟩; have : Finite E := hfin.2
  exact (G.shiftPointHomeomorphEdgeShift hfin.isRowFinite).symm.compactSpace

/-- A directed graph without sinks on a nonempty vertex type has a nonempty shift space. -/
theorem nonempty_shiftPoint_of_hasNoSinks [Nonempty V] {G : DirectedGraph V E}
    (hns : G.HasNoSinks) : Nonempty G.toUltragraph.ShiftPoint := by
  classical
  let e : ℕ → E := Nat.rec (Classical.choose (hns (Classical.arbitrary V)))
    fun _ prev ↦ Classical.choose (hns (G.range prev))
  exact ⟨.inf ⟨e, fun i ↦ by
    rw [G.toUltragraph_source, G.toUltragraph_range, mem_singleton_iff]
    exact Classical.choose_spec (hns (G.range (e i)))⟩⟩

end RowFiniteShift

/-! ### 3. Standard Edge-Shift Ultrametric and Gurevich Metric -/

section Metrics
variable {V E : Type*} (G : DirectedGraph V E)

/-- The *standard edge-shift ultrametric* `d_std` on `G.toUltragraph.ShiftPoint`: `0` on the
diagonal and `2 ^ (-(i + 1))` at the first differing 0-indexed coordinate `i`. -/
@[expose] noncomputable def stdEdgeDist (x y : G.toUltragraph.ShiftPoint) : ℝ := by
  classical exact if h : ∃ i : ℕ, x.edgeAt? i ≠ y.edgeAt? i then
    (1 / 2 : ℝ) ^ (Nat.find h + 1) else 0

theorem stdEdgeDist_def (x y : G.toUltragraph.ShiftPoint) :
    G.stdEdgeDist x y = by
      classical exact if h : ∃ i : ℕ, x.edgeAt? i ≠ y.edgeAt? i then
        (1 / 2 : ℝ) ^ (Nat.find h + 1) else 0 := rfl

/-- Reflexivity (`stdEdgeDist x x = 0`) of the standard edge-shift ultrametric. -/
@[simp] theorem stdEdgeDist_self (x : G.toUltragraph.ShiftPoint) : G.stdEdgeDist x x = 0 := by
  classical
  unfold stdEdgeDist; simp

/-- Symmetry of the standard edge-shift ultrametric. -/
theorem stdEdgeDist_comm (x y : G.toUltragraph.ShiftPoint) :
    G.stdEdgeDist x y = G.stdEdgeDist y x := by
  classical
  unfold stdEdgeDist
  by_cases h : ∃ i : ℕ, x.edgeAt? i ≠ y.edgeAt? i
  · have h' : ∃ i : ℕ, y.edgeAt? i ≠ x.edgeAt? i := let ⟨i, hi⟩ := h; ⟨i, hi.symm⟩
    have hfind : Nat.find h = Nat.find h' :=
      le_antisymm (Nat.find_le (Nat.find_spec h').symm) (Nat.find_le (Nat.find_spec h).symm)
    simp [h, h', hfind]
  · have h' : ¬ ∃ i : ℕ, y.edgeAt? i ≠ x.edgeAt? i := fun ⟨i, hi⟩ ↦ h ⟨i, hi.symm⟩
    simp [h, h']

/-- Nonnegativity of the standard edge-shift ultrametric. -/
theorem stdEdgeDist_nonneg (x y : G.toUltragraph.ShiftPoint) : 0 ≤ G.stdEdgeDist x y := by
  classical
  unfold stdEdgeDist; split_ifs <;> positivity

/-- Strong triangle (ultrametric) inequality for `stdEdgeDist`. -/
theorem stdEdgeDist_triangle_max (x y z : G.toUltragraph.ShiftPoint) :
    G.stdEdgeDist x z ≤ max (G.stdEdgeDist x y) (G.stdEdgeDist y z) := by
  classical
  unfold stdEdgeDist
  by_cases hxz : ∃ i : ℕ, x.edgeAt? i ≠ z.edgeAt? i
  · let k := Nat.find hxz
    have hk : x.edgeAt? k ≠ z.edgeAt? k := Nat.find_spec hxz
    simp only [hxz, ↓reduceDIte]
    by_cases hxy : x.edgeAt? k = y.edgeAt? k
    · have hyz : ∃ i : ℕ, y.edgeAt? i ≠ z.edgeAt? i := ⟨k, hxy ▸ hk⟩
      refine le_max_of_le_right ?_; simp only [hyz, ↓reduceDIte]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.add_le_add_right (Nat.find_le (hxy ▸ hk)) 1)
    · have hxy' : ∃ i : ℕ, x.edgeAt? i ≠ y.edgeAt? i := ⟨k, hxy⟩
      refine le_max_of_le_left ?_; simp only [hxy', ↓reduceDIte]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.add_le_add_right (Nat.find_le hxy) 1)
  · simp only [hxz, ↓reduceDIte]; refine le_max_of_le_left ?_; split_ifs <;> positivity

/-- Triangle inequality for `stdEdgeDist`. -/
theorem stdEdgeDist_triangle (x y z : G.toUltragraph.ShiftPoint) :
    G.stdEdgeDist x z ≤ G.stdEdgeDist x y + G.stdEdgeDist y z :=
  (G.stdEdgeDist_triangle_max x y z).trans (max_le
    (le_add_of_nonneg_right (G.stdEdgeDist_nonneg y z))
    (le_add_of_nonneg_left (G.stdEdgeDist_nonneg x y)))

variable {G}

/-- For row-finite `G`, `G.stdEdgeDist x y = 0` if and only if `x = y`. -/
theorem stdEdgeDist_eq_zero_iff (hrf : G.IsRowFinite) {x y : G.toUltragraph.ShiftPoint} :
    G.stdEdgeDist x y = 0 ↔ x = y := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ G.stdEdgeDist_self x⟩
  by_contra hne
  have hex : ∃ i : ℕ, x.edgeAt? i ≠ y.edgeAt? i := by
    by_contra hall; push Not at hall
    refine hne (G.edgeAt_ext hrf fun i ↦ Option.some.inj ?_)
    simpa only [G.edgeAt?_eq_some_edgeAt hrf] using hall i
  unfold stdEdgeDist at h0; simp only [hex, ↓reduceDIte] at h0; exact absurd h0 (by positivity)

private lemma prefixList_eq_iff_edgeAt (hrf : G.IsRowFinite)
    {x y : G.toUltragraph.ShiftPoint} (n : ℕ) :
    y.prefixList n = x.prefixList n ↔ ∀ i < n, G.edgeAt hrf y i = G.edgeAt hrf x i := by
  rw [G.prefixList_eq_ofFn_edgeAt hrf y, G.prefixList_eq_ofFn_edgeAt hrf x]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_⟩
  · have hget := congrArg (fun l : List E ↦ l[i]?) h
    simp only [List.getElem?_ofFn, hi, ↓reduceDIte] at hget; exact Option.some.inj hget
  · simpa only [List.getElem_ofFn] using h i (by simpa using hi₁)

/-- Distance `stdEdgeDist x y` is strictly below `2 ^ (-n)` iff `x` and `y` share an `n`-edge
prefix. -/
theorem stdEdgeDist_lt_pow_iff (hrf : G.IsRowFinite) {x y : G.toUltragraph.ShiftPoint} (n : ℕ) :
    G.stdEdgeDist x y < (1 / 2 : ℝ) ^ n ↔ y.prefixList n = x.prefixList n := by
  classical
  cases n with
  | zero =>
    simp only [pow_zero, Ultragraph.ShiftPoint.prefixList_zero, iff_true]; unfold stdEdgeDist
    split_ifs
    · exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
    · norm_num
  | succ k =>
    rw [prefixList_eq_iff_edgeAt hrf (k + 1)]; unfold stdEdgeDist
    by_cases hex : ∃ i : ℕ, x.edgeAt? i ≠ y.edgeAt? i
    · simp only [hex, ↓reduceDIte]
      rw [pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num),
        Nat.add_lt_add_iff_right]
      refine ⟨fun hk i hi ↦ Option.some.inj ?_, fun hall ↦ by_contra fun hle ↦ Nat.find_spec hex ?_⟩
      · simpa only [G.edgeAt?_eq_some_edgeAt hrf] using
          (not_not.mp (Nat.find_min hex (by omega))).symm
      · simpa only [G.edgeAt?_eq_some_edgeAt hrf] using
          congrArg some (hall (Nat.find hex) (by omega)).symm
    · simp only [hex, ↓reduceDIte]
      refine iff_of_true (by positivity) fun i _ ↦ Option.some.inj ?_
      simpa only [G.edgeAt?_eq_some_edgeAt hrf] using (not_not.mp fun hne ↦ hex ⟨i, hne⟩).symm

/-- Open sets in `G.toUltragraph.ShiftPoint` are characterized by open `stdEdgeDist`-balls. -/
theorem stdEdgeDist_isOpen_iff (hrf : G.IsRowFinite) (s : Set G.toUltragraph.ShiftPoint) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, G.stdEdgeDist x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
  · obtain ⟨γ, rfl⟩ := (G.infPathEquiv hrf).symm.surjective x
    obtain ⟨k, -, hk⟩ := (G.toUltragraph.hasBasis_nhds_inf γ).mem_iff.mp (hs.mem_nhds hx)
    refine ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity, fun y hy ↦ hk ?_⟩
    rw [G.toUltragraph.mem_cylinder_prefixPath_iff (ENat.natCast_lt_top k)]
    exact (stdEdgeDist_lt_pow_iff hrf (k + 1)).mp hy
  · obtain ⟨γ, rfl⟩ := (G.infPathEquiv hrf).symm.surjective x
    obtain ⟨ε, hε, hball⟩ := h (.inf γ) hx
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hlt : (k : ℕ∞) < (Ultragraph.ShiftPoint.inf γ).length := ENat.natCast_lt_top k
    refine ⟨G.toUltragraph.cylinder (G.toUltragraph.prefixPath (.inf γ) k hlt),
      fun y hy ↦ hball y ?_, G.toUltragraph.isOpen_cylinder _,
      (G.toUltragraph.mem_cylinder_prefixPath_iff hlt).mpr rfl⟩
    exact lt_trans ((stdEdgeDist_lt_pow_iff hrf (k + 1)).mpr
      ((G.toUltragraph.mem_cylinder_prefixPath_iff hlt).mp hy))
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt hk)

variable (G)

/-- The `MetricSpace` on `G.toUltragraph.ShiftPoint` induced by `stdEdgeDist` and generating the
cylinder topology `G.toUltragraph.instTopologicalSpaceShiftPoint`. -/
@[expose, instance_reducible]
noncomputable def stdEdgeMetricSpace (hrf : G.IsRowFinite) :
    MetricSpace G.toUltragraph.ShiftPoint :=
  let m₀ : MetricSpace G.toUltragraph.ShiftPoint :=
    { dist := G.stdEdgeDist, dist_self := G.stdEdgeDist_self, dist_comm := G.stdEdgeDist_comm,
      dist_triangle := G.stdEdgeDist_triangle,
      eq_of_dist_eq_zero := (stdEdgeDist_eq_zero_iff hrf).mp }
  m₀.replaceTopology <| TopologicalSpace.ext_iff.mpr fun s ↦ by
    rw [stdEdgeDist_isOpen_iff hrf s, @Metric.isOpen_iff _ m₀.toPseudoMetricSpace s]
    simp only [Set.subset_def, @Metric.mem_ball _ m₀.toPseudoMetricSpace]
    exact forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
      forall_congr' fun y ↦ by rw [m₀.dist_comm]; rfl

@[simp] theorem stdEdgeMetricSpace_dist (hrf : G.IsRowFinite) (x y : G.toUltragraph.ShiftPoint) :
    @dist _ (G.stdEdgeMetricSpace hrf).toDist x y = G.stdEdgeDist x y := rfl

/-- The topology induced by `stdEdgeMetricSpace` agrees definitionally with
`G.toUltragraph.instTopologicalSpaceShiftPoint`. -/
theorem stdEdgeMetricSpace_toTopologicalSpace (hrf : G.IsRowFinite) :
    (G.stdEdgeMetricSpace hrf).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      G.toUltragraph.instTopologicalSpaceShiftPoint := rfl

/-- The standard edge-shift metric `stdEdgeMetricSpace` satisfies the ultrametric inequality. -/
theorem isUltrametricDist_stdEdgeMetricSpace (hrf : G.IsRowFinite) :
    @IsUltrametricDist G.toUltragraph.ShiftPoint (G.stdEdgeMetricSpace hrf).toDist :=
  @IsUltrametricDist.mk _ (G.stdEdgeMetricSpace hrf).toDist G.stdEdgeDist_triangle_max

/-- The *Gurevich metric* `d_G` on `G.toUltragraph.ShiftPoint` associated to an edge numbering
`h : E ↪ ℕ+`. -/
@[expose] noncomputable def gurevichDist (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    (x y : G.toUltragraph.ShiftPoint) : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
    |(1 : ℝ) / ((h (G.edgeAt hrf x i) : ℕ) : ℝ) - 1 / ((h (G.edgeAt hrf y i) : ℕ) : ℝ)|

theorem gurevichDist_def (hrf : G.IsRowFinite) (h : E ↪ ℕ+) (x y : G.toUltragraph.ShiftPoint) :
    G.gurevichDist hrf h x y = ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
      |(1 : ℝ) / ((h (G.edgeAt hrf x i) : ℕ) : ℝ) - 1 / ((h (G.edgeAt hrf y i) : ℕ) : ℝ)| := rfl

private lemma abs_inv_sub_inv_le_one (a b : ℕ+) :
    |(1 : ℝ) / ((a : ℕ) : ℝ) - 1 / ((b : ℕ) : ℝ)| ≤ 1 := by
  have hmem (c : ℕ+) : (0 : ℝ) < 1 / ((c : ℕ) : ℝ) ∧ 1 / ((c : ℕ) : ℝ) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (Nat.one_le_cast.mpr c.pos) (by positivity)⟩
  exact abs_le.mpr ⟨by linarith [hmem a, hmem b], by linarith [hmem a, hmem b]⟩

private lemma summable_half_pow_succ : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
  simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
  have h : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
    simpa [pow_succ'] using summable_geometric_two.tsum_mul_left (1 / 2 : ℝ)
  rw [h, tsum_geometric_two]; norm_num

variable {G}

/-- Each coordinate series defining `G.gurevichDist hrf h x y` is summable. -/
theorem summable_gurevichTerm (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    (x y : G.toUltragraph.ShiftPoint) :
    Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) *
      |(1 : ℝ) / ((h (G.edgeAt hrf x i) : ℕ) : ℝ) - 1 / ((h (G.edgeAt hrf y i) : ℕ) : ℝ)| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) summable_half_pow_succ
  simpa using mul_le_mul_of_nonneg_left (abs_inv_sub_inv_le_one _ _)
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 1))

/-- Reflexivity (`gurevichDist hrf h x x = 0`) of the Gurevich metric. -/
@[simp] theorem gurevichDist_self (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    (x : G.toUltragraph.ShiftPoint) : G.gurevichDist hrf h x x = 0 := by simp [gurevichDist]

/-- Symmetry of the Gurevich metric. -/
theorem gurevichDist_comm (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    (x y : G.toUltragraph.ShiftPoint) : G.gurevichDist hrf h x y = G.gurevichDist hrf h y x := by
  simp only [gurevichDist_def, abs_sub_comm]

/-- Nonnegativity of the Gurevich metric. -/
theorem gurevichDist_nonneg (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    (x y : G.toUltragraph.ShiftPoint) : 0 ≤ G.gurevichDist hrf h x y :=
  tsum_nonneg fun _ ↦ by positivity

/-- Triangle inequality for the Gurevich metric. -/
theorem gurevichDist_triangle (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    (x y z : G.toUltragraph.ShiftPoint) :
    G.gurevichDist hrf h x z ≤ G.gurevichDist hrf h x y + G.gurevichDist hrf h y z := by
  have hsxy := summable_gurevichTerm hrf h x y; have hsyz := summable_gurevichTerm hrf h y z
  rw [gurevichDist_def, gurevichDist_def, gurevichDist_def, ← hsxy.tsum_add hsyz]
  refine (summable_gurevichTerm hrf h x z).tsum_le_tsum (fun i ↦ ?_) (hsxy.add hsyz)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

/-- Two shift points have Gurevich distance `0` if and only if they are equal. -/
theorem gurevichDist_eq_zero_iff (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    {x y : G.toUltragraph.ShiftPoint} : G.gurevichDist hrf h x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ G.edgeAt_ext hrf fun i ↦ ?_, fun heq ↦ heq ▸ G.gurevichDist_self hrf h x⟩
  have hi_le : (1 / 2 : ℝ) ^ (i + 1) * |(1 : ℝ) / ((h (G.edgeAt hrf x i) : ℕ) : ℝ) -
      1 / ((h (G.edgeAt hrf y i) : ℕ) : ℝ)| ≤ 0 :=
    h0 ▸ (summable_gurevichTerm hrf h x y).le_tsum i fun _ _ ↦ by positivity
  have habs := abs_eq_zero.mp
    ((mul_eq_zero.mp (le_antisymm hi_le (by positivity))).resolve_left (by positivity))
  have heq : (1 : ℝ) / ((h (G.edgeAt hrf x i) : ℕ) : ℝ) =
      1 / ((h (G.edgeAt hrf y i) : ℕ) : ℝ) := sub_eq_zero.mp habs
  rw [one_div, one_div, inv_inj] at heq; exact h.injective (PNat.eq (Nat.cast_injective heq))

private lemma inv_sub_inv_ge_of_ne {a b : ℕ+} {M : ℕ} (ha : (a : ℕ) ≤ M) (hne : a ≠ b) :
    (1 : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) ≤ |(1 : ℝ) / ((a : ℕ) : ℝ) - 1 / ((b : ℕ) : ℝ)| := by
  have hlt {u v : ℕ+} (hu : (u : ℕ) ≤ M) (huv : u < v) :
      (1 : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) ≤ (1 : ℝ) / ((u : ℕ) : ℝ) - 1 / ((v : ℕ) : ℝ) := by
    have _hu_pos : (0 : ℝ) < (u : ℕ) := Nat.cast_pos.mpr u.pos
    have _hv_pos : (0 : ℝ) < (v : ℕ) := Nat.cast_pos.mpr v.pos
    have hu1 : ((u : ℕ) : ℝ) + 1 ≤ (v : ℕ) := by exact_mod_cast (huv : (u : ℕ) < v)
    calc (1 : ℝ) / ((M : ℝ) * ((M : ℝ) + 1))
      _ ≤ 1 / (((u : ℕ) : ℝ) * (((u : ℕ) : ℝ) + 1)) := by gcongr
      _ = 1 / ((u : ℕ) : ℝ) - 1 / (((u : ℕ) : ℝ) + 1) := by field_simp; ring
      _ ≤ 1 / ((u : ℕ) : ℝ) - 1 / ((v : ℕ) : ℝ) := by gcongr
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact (hlt ha hab).trans (le_abs_self _)
  · rw [abs_sub_comm]; exact (hlt (le_trans (le_of_lt hba) ha) hba).trans (le_abs_self _)

private lemma gurevichDist_le_pow_of_prefix_eq (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    {x y : G.toUltragraph.ShiftPoint} (m : ℕ)
    (hpre : y.prefixList (m + 1) = x.prefixList (m + 1)) :
    G.gurevichDist hrf h x y ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  have hzero := (prefixList_eq_iff_edgeAt hrf (m + 1)).mp hpre
  have hhead : (∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (i + 1) *
      |(1 : ℝ) / ((h (G.edgeAt hrf x i) : ℕ) : ℝ) - 1 / ((h (G.edgeAt hrf y i) : ℕ) : ℝ)|) =
      0 := Finset.sum_eq_zero fun i hi ↦ by rw [hzero i (Finset.mem_range.mp hi)]; simp
  rw [gurevichDist_def, ← (summable_gurevichTerm hrf h x y).sum_add_tsum_nat_add (m + 1),
    hhead, zero_add]
  refine ((((summable_gurevichTerm hrf h x y).comp_injective
    (add_left_injective (m + 1))).tsum_le_tsum (fun i ↦ ?_)
    (summable_half_pow_succ.mul_left _))).trans_eq
    (by rw [summable_half_pow_succ.tsum_mul_left, tsum_half_pow_succ, mul_one])
  refine (mul_le_mul_of_nonneg_left (abs_inv_sub_inv_le_one _ _) (by positivity)).trans_eq ?_
  dsimp only; rw [mul_one, ← pow_add]; congr 1; omega

/-- Open sets in `G.toUltragraph.ShiftPoint` are characterized by open `gurevichDist`-balls. -/
theorem gurevichDist_isOpen_iff (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    (s : Set G.toUltragraph.ShiftPoint) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, G.gurevichDist hrf h x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun hs ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
  · obtain ⟨γ, rfl⟩ := (G.infPathEquiv hrf).symm.surjective x
    obtain ⟨m, -, hm⟩ := (G.toUltragraph.hasBasis_nhds_inf γ).mem_iff.mp (hs.mem_nhds hx)
    let f : Fin (m + 1) → ℕ := fun i ↦ (h (G.edgeAt hrf (.inf γ) i) : ℕ)
    let M : ℕ := Finset.univ.sup f
    have hM_pos : 0 < M := lt_of_lt_of_le (h (G.edgeAt hrf (.inf γ) 0)).pos
      (Finset.le_sup (f := f) (Finset.mem_univ (0 : Fin (m + 1))))
    let δ : ℝ := (1 / 2 : ℝ) ^ (m + 1) * (1 / ((M : ℝ) * ((M : ℝ) + 1)))
    refine ⟨δ, by positivity, fun y hy ↦ hm ?_⟩
    rw [G.toUltragraph.mem_cylinder_prefixPath_iff (ENat.natCast_lt_top m),
      prefixList_eq_iff_edgeAt hrf (m + 1)]
    intro i hi
    have hterm_lt := lt_of_le_of_lt ((summable_gurevichTerm hrf h (.inf γ) y).le_tsum i
      fun _ _ ↦ by positivity) hy
    have habs_lt : |(1 : ℝ) / ((h (G.edgeAt hrf (.inf γ) i) : ℕ) : ℝ) -
        1 / ((h (G.edgeAt hrf y i) : ℕ) : ℝ)| < 1 / ((M : ℝ) * ((M : ℝ) + 1)) :=
      lt_of_mul_lt_mul_left (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (abs_nonneg _)) hterm_lt)
        (by positivity)
    by_contra hne
    have hle_M : f ⟨i, hi⟩ ≤ M := Finset.le_sup (f := f) (Finset.mem_univ (⟨i, hi⟩ : Fin (m + 1)))
    exact not_lt_of_ge (inv_sub_inv_ge_of_ne hle_M (fun heq ↦ hne (h.injective heq).symm)) habs_lt
  · obtain ⟨γ, rfl⟩ := (G.infPathEquiv hrf).symm.surjective x
    obtain ⟨ε, hε, hball⟩ := hs (.inf γ) hx
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hlt : (m : ℕ∞) < (Ultragraph.ShiftPoint.inf γ).length := ENat.natCast_lt_top m
    refine ⟨G.toUltragraph.cylinder (G.toUltragraph.prefixPath (.inf γ) m hlt),
      fun y hy ↦ hball y ?_, G.toUltragraph.isOpen_cylinder _,
      (G.toUltragraph.mem_cylinder_prefixPath_iff hlt).mpr rfl⟩
    exact ((gurevichDist_le_pow_of_prefix_eq hrf h m
      ((G.toUltragraph.mem_cylinder_prefixPath_iff hlt).mp hy)).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m))).trans_lt hm

variable (G)

/-- The `MetricSpace` on `G.toUltragraph.ShiftPoint` induced by the Gurevich metric
`gurevichDist` and generating `G.toUltragraph.instTopologicalSpaceShiftPoint`. -/
@[expose, instance_reducible]
noncomputable def gurevichMetricSpace (hrf : G.IsRowFinite) (h : E ↪ ℕ+) :
    MetricSpace G.toUltragraph.ShiftPoint :=
  let m₀ : MetricSpace G.toUltragraph.ShiftPoint :=
    { dist := G.gurevichDist hrf h, dist_self := G.gurevichDist_self hrf h,
      dist_comm := G.gurevichDist_comm hrf h, dist_triangle := G.gurevichDist_triangle hrf h,
      eq_of_dist_eq_zero := (gurevichDist_eq_zero_iff hrf h).mp }
  m₀.replaceTopology <| TopologicalSpace.ext_iff.mpr fun s ↦ by
    rw [gurevichDist_isOpen_iff hrf h s, @Metric.isOpen_iff _ m₀.toPseudoMetricSpace s]
    simp only [Set.subset_def, @Metric.mem_ball _ m₀.toPseudoMetricSpace]
    exact forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
      forall_congr' fun y ↦ by rw [m₀.dist_comm]; rfl

@[simp] theorem gurevichMetricSpace_dist (hrf : G.IsRowFinite) (h : E ↪ ℕ+)
    (x y : G.toUltragraph.ShiftPoint) :
    @dist _ (G.gurevichMetricSpace hrf h).toDist x y = G.gurevichDist hrf h x y := rfl

/-- The topology induced by `gurevichMetricSpace` agrees definitionally with
`G.toUltragraph.instTopologicalSpaceShiftPoint`. -/
theorem gurevichMetricSpace_toTopologicalSpace (hrf : G.IsRowFinite) (h : E ↪ ℕ+) :
    (G.gurevichMetricSpace hrf h).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      G.toUltragraph.instTopologicalSpaceShiftPoint := rfl

end Metrics
end DirectedGraph
end PaperLib.Dynamics

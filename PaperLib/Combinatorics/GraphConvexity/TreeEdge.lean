module

public import PaperLib.Combinatorics.GraphConvexity.Accessibility
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Tree Edge Convexity, Deleted-Edge Components, and Extreme-Edge Characterization

This module develops the edge convexity of a graph `T : SimpleGraph V` on `↥T.edgeSet`,
connecting trees to `Set.IsAccessibleConvexGeometry`, `Set.IsConvexGeometryFamily`,
`Set.HasAntiExchange`, and `Set.hullExt` from
`PaperLib.Combinatorics.GraphConvexity.Accessibility`.

## References

* Seomgeun Shim, *Impartial Avoidance Games on Convex Geometries*, arXiv:2512.06267 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Edge-Induced Subgraphs and Tree Edge Convexity -/

section TreeEdgeConvexity

variable {V : Type*}

/-- The set of vertices incident to at least one edge in `K : Set ↥T.edgeSet`. -/
def edgeIncVerts {T : SimpleGraph V} (K : Set ↥T.edgeSet) : Set V := {v : V | ∃ e ∈ K, v ∈ e.val}

/-- Definitional equality for `SimpleGraph.edgeIncVerts`. -/
theorem edgeIncVerts_def {T : SimpleGraph V} (K : Set ↥T.edgeSet) :
    edgeIncVerts K = {v : V | ∃ e ∈ K, v ∈ e.val} := by rfl

/-- Membership characterization for `SimpleGraph.edgeIncVerts`. -/
@[simp, grind =]
theorem mem_edgeIncVerts_iff {T : SimpleGraph V} {K : Set ↥T.edgeSet} {v : V} :
    v ∈ edgeIncVerts K ↔ ∃ e ∈ K, v ∈ e.val := by rfl

/-- No vertices are incident to the empty edge set. -/
@[simp]
theorem edgeIncVerts_empty (T : SimpleGraph V) : edgeIncVerts (∅ : Set ↥T.edgeSet) = ∅ := by
  ext v; simp

/-- Monotonicity of `SimpleGraph.edgeIncVerts` under set inclusion. -/
@[gcongr]
theorem edgeIncVerts_mono {T : SimpleGraph V} {K L : Set ↥T.edgeSet} (hKL : K ⊆ L) :
    edgeIncVerts K ⊆ edgeIncVerts L := fun _ ⟨e, heK, hve⟩ ↦ ⟨e, hKL heK, hve⟩

/-- The simple graph induced by `K : Set ↥T.edgeSet` on `edgeIncVerts K`. -/
def edgeInducedGraph (T : SimpleGraph V) (K : Set ↥T.edgeSet) : SimpleGraph (edgeIncVerts K) :=
  (SimpleGraph.fromEdgeSet (Subtype.val '' K)).induce (edgeIncVerts K)

/-- Definitional equality for `SimpleGraph.edgeInducedGraph`. -/
theorem edgeInducedGraph_def (T : SimpleGraph V) (K : Set ↥T.edgeSet) :
    T.edgeInducedGraph K =
      (SimpleGraph.fromEdgeSet (Subtype.val '' K)).induce (edgeIncVerts K) := by rfl

/-- Adjacency characterization for `SimpleGraph.edgeInducedGraph`. -/
@[simp, grind =]
theorem edgeInducedGraph_adj {T : SimpleGraph V} {K : Set ↥T.edgeSet} {u v : edgeIncVerts K} :
    (T.edgeInducedGraph K).Adj u v ↔ s(u.val, v.val) ∈ Subtype.val '' K := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun huv ↦ ?_⟩⟩
  obtain ⟨e, _, he⟩ := h
  exact T.not_isDiag_of_mem_edgeSet e.property (he ▸ Sym2.mk_isDiag_iff.mpr (huv : u.val = v.val))

private def edgeInducedGraphToGraph (T : SimpleGraph V) (K : Set ↥T.edgeSet) :
    T.edgeInducedGraph K →g T where
  toFun u := u.val
  map_rel' h := by
    obtain ⟨e, _, he⟩ := edgeInducedGraph_adj.mp h
    exact T.mem_edgeSet.mp (he ▸ e.property)

private def edgeInducedGraphHomOfSubset {T : SimpleGraph V} {K L : Set ↥T.edgeSet}
    (hKL : K ⊆ L) : T.edgeInducedGraph K →g T.edgeInducedGraph L where
  toFun u := ⟨u.val, edgeIncVerts_mono hKL u.property⟩
  map_rel' h := edgeInducedGraph_adj.mpr (Set.image_mono hKL (edgeInducedGraph_adj.mp h))

private lemma reachable_edgeInducedGraph_of_edges_subset {T : SimpleGraph V}
    {K : Set ↥T.edgeSet} {a b : V} (p : T.Walk a b)
    (hp : ∀ e ∈ p.edges, e ∈ Subtype.val '' K) (ha : a ∈ edgeIncVerts K)
    (hb : b ∈ edgeIncVerts K) : (T.edgeInducedGraph K).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons x y z _ q ih =>
    obtain ⟨e, heK, he⟩ := hp s(x, y) List.mem_cons_self
    have hy : y ∈ edgeIncVerts K := ⟨e, heK, he ▸ Sym2.mem_mk_right x y⟩
    exact (edgeInducedGraph_adj.mpr ⟨e, heK, he⟩).reachable.trans
      (ih (fun e' he' ↦ hp e' (List.mem_cons_of_mem _ he')) hy hb)

/-- The edge convexity family `T.treeEdgeConvexity` of `T`. -/
def treeEdgeConvexity (T : SimpleGraph V) : Set (Set ↥T.edgeSet) :=
  {K | (T.edgeInducedGraph K).Preconnected}

/-- Definitional equality for `SimpleGraph.treeEdgeConvexity`. -/
theorem treeEdgeConvexity_def (T : SimpleGraph V) :
    T.treeEdgeConvexity = {K | (T.edgeInducedGraph K).Preconnected} := by rfl

/-- Membership characterization for `SimpleGraph.treeEdgeConvexity`. -/
@[simp, grind =]
theorem mem_treeEdgeConvexity_iff {T : SimpleGraph V} {K : Set ↥T.edgeSet} :
    K ∈ T.treeEdgeConvexity ↔ (T.edgeInducedGraph K).Preconnected := by rfl

/-- The empty edge set belongs to `T.treeEdgeConvexity`. -/
theorem empty_mem_treeEdgeConvexity (T : SimpleGraph V) :
    (∅ : Set ↥T.edgeSet) ∈ T.treeEdgeConvexity := fun u _ ↦ by exfalso; simpa using u.property

/-- Every singleton edge set `{e}` belongs to `T.treeEdgeConvexity`. -/
theorem singleton_mem_treeEdgeConvexity (T : SimpleGraph V) (e : ↥T.edgeSet) :
    ({e} : Set ↥T.edgeSet) ∈ T.treeEdgeConvexity := fun u v ↦ by
  by_cases huv : u.val = v.val
  · exact (Subtype.ext huv) ▸ Reachable.rfl
  · obtain ⟨_, he₁, hu⟩ := u.property; obtain ⟨_, he₂, hv⟩ := v.property
    rw [Set.mem_singleton_iff.mp he₁] at hu; rw [Set.mem_singleton_iff.mp he₂] at hv
    exact (edgeInducedGraph_adj.mpr
      ⟨e, Set.mem_singleton e, (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩⟩).reachable

/-- If `T` is connected, then `Set.univ ∈ T.treeEdgeConvexity`. -/
theorem Connected.univ_mem_treeEdgeConvexity {T : SimpleGraph V} (hT : T.Connected) :
    Set.univ ∈ T.treeEdgeConvexity := fun u v ↦ by
  obtain ⟨p⟩ := hT.preconnected u.val v.val
  exact reachable_edgeInducedGraph_of_edges_subset p
    (fun e he ↦ ⟨⟨e, p.edges_subset_edgeSet he⟩, Set.mem_univ _, rfl⟩) u.property v.property

end TreeEdgeConvexity

/-! ### Unique-Path Convexity, Intersection Closure, and Tree Edge Convex Geometry -/

section TreeConvexGeometry

variable {V : Type*}

/-- **Unique-path edge convexity**: in a tree `T`, every edge of a `(u, v)`-path with
`u, v ∈ edgeIncVerts K` and `K ∈ T.treeEdgeConvexity` lies in `Subtype.val '' K`. -/
theorem IsTree.edges_subset_of_mem_treeEdgeConvexity {T : SimpleGraph V} (hT : T.IsTree)
    {K : Set ↥T.edgeSet} (hK : K ∈ T.treeEdgeConvexity) {u v : V}
    (hu : u ∈ edgeIncVerts K) (hv : v ∈ edgeIncVerts K)
    {p : T.Walk u v} (hp : p.IsPath) : ∀ e ∈ p.edges, e ∈ Subtype.val '' K := by
  obtain ⟨q, hq⟩ := (mem_treeEdgeConvexity_iff.mp hK ⟨u, hu⟩ ⟨v, hv⟩).exists_isPath
  have hmap : (q.map (edgeInducedGraphToGraph T K)).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]; exact hq.support_nodup.map Subtype.val_injective
  have hpq : p = q.map (edgeInducedGraphToGraph T K) :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, hmap⟩)
  intro e he
  have hed : p.edges = (q.map (edgeInducedGraphToGraph T K)).edges := by cases hpq; rfl
  rw [hed, Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he'q, rfl⟩ := he
  have he'Set := q.edges_subset_edgeSet he'q
  induction e' using Sym2.ind with | _ x y => exact edgeInducedGraph_adj.mp he'Set

/-- Binary intersection closure of `T.treeEdgeConvexity` when `T` is a tree. -/
theorem IsTree.inter_mem_treeEdgeConvexity {T : SimpleGraph V} (hT : T.IsTree)
    {K L : Set ↥T.edgeSet} (hK : K ∈ T.treeEdgeConvexity) (hL : L ∈ T.treeEdgeConvexity) :
    K ∩ L ∈ T.treeEdgeConvexity := fun u v ↦ by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u.val v.val
  refine reachable_edgeInducedGraph_of_edges_subset p (fun e he ↦ ?_) u.property v.property
  obtain ⟨e₁, he₁K, rfl⟩ := hT.edges_subset_of_mem_treeEdgeConvexity hK
    (edgeIncVerts_mono Set.inter_subset_left u.property)
    (edgeIncVerts_mono Set.inter_subset_left v.property) hp e he
  obtain ⟨e₂, he₂L, hEq⟩ := hT.edges_subset_of_mem_treeEdgeConvexity hL
    (edgeIncVerts_mono Set.inter_subset_right u.property)
    (edgeIncVerts_mono Set.inter_subset_right v.property) hp e₁.val he
  exact ⟨e₁, ⟨he₁K, Subtype.ext hEq.symm ▸ he₂L⟩, rfl⟩

/-- Arbitrary intersection closure of `T.treeEdgeConvexity` when `T` is a tree. -/
theorem IsTree.sInter_mem_treeEdgeConvexity {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set (Set ↥T.edgeSet)} (hD : D ⊆ T.treeEdgeConvexity) : ⋂₀ D ∈ T.treeEdgeConvexity := by
  rcases D.eq_empty_or_nonempty with rfl | _
  · rw [Set.sInter_empty]; exact hT.connected.univ_mem_treeEdgeConvexity
  · intro u v; obtain ⟨p, hp⟩ := hT.connected.exists_isPath u.val v.val
    refine reachable_edgeInducedGraph_of_edges_subset p (fun e he ↦ ?_) u.property v.property
    refine ⟨⟨e, p.edges_subset_edgeSet he⟩, fun K hKD ↦ Subtype.val_injective.mem_set_image.mp
      (hT.edges_subset_of_mem_treeEdgeConvexity (hD hKD)
        (edgeIncVerts_mono (Set.sInter_subset_of_mem hKD) u.property)
        (edgeIncVerts_mono (Set.sInter_subset_of_mem hKD) v.property) hp e he), rfl⟩

/-- Closure of `T.treeEdgeConvexity` under unions of inclusion chains. -/
theorem sUnion_chain_mem_treeEdgeConvexity {T : SimpleGraph V} {D : Set (Set ↥T.edgeSet)}
    (hD : D ⊆ T.treeEdgeConvexity) (hch : IsChain (· ⊆ ·) D) : ⋃₀ D ∈ T.treeEdgeConvexity := by
  intro u v
  obtain ⟨e₁, ⟨K₁, hK₁D, he₁K₁⟩, hu⟩ := u.property; obtain ⟨e₂, ⟨K₂, hK₂D, he₂K₂⟩, hv⟩ := v.property
  rcases hch.total hK₁D hK₂D with hsub | hsub
  · exact (mem_treeEdgeConvexity_iff.mp (hD hK₂D) ⟨u.val, ⟨e₁, hsub he₁K₁, hu⟩⟩
      ⟨v.val, ⟨e₂, he₂K₂, hv⟩⟩).map
        (edgeInducedGraphHomOfSubset (Set.subset_sUnion_of_mem hK₂D))
  · exact (mem_treeEdgeConvexity_iff.mp (hD hK₁D) ⟨u.val, ⟨e₁, he₁K₁, hu⟩⟩
      ⟨v.val, ⟨e₂, hsub he₂K₂, hv⟩⟩).map
        (edgeInducedGraphHomOfSubset (Set.subset_sUnion_of_mem hK₁D))

/-- **Single-edge accessibility**: every proper `K ∈ T.treeEdgeConvexity` admits `e ∉ K` with
`insert e K ∈ T.treeEdgeConvexity`. -/
theorem IsTree.exists_insert_mem_treeEdgeConvexity {T : SimpleGraph V} (hT : T.IsTree)
    {K : Set ↥T.edgeSet} (hK : K ∈ T.treeEdgeConvexity) (hKuniv : K ≠ Set.univ) :
    ∃ e ∉ K, insert e K ∈ T.treeEdgeConvexity := by
  obtain ⟨e₁, he₁K⟩ : ∃ e : ↥T.edgeSet, e ∉ K := by
    by_contra! h; exact hKuniv (Set.eq_univ_iff_forall.mpr h)
  rcases K.eq_empty_or_nonempty with rfl | ⟨e₀, he₀K⟩
  · exact ⟨e₁, he₁K, by simpa using singleton_mem_treeEdgeConvexity T e₁⟩
  · obtain ⟨u₀, hu₀e₀⟩ : ∃ u : V, u ∈ e₀.val := by
      rcases e₀ with ⟨e₀', _⟩; induction e₀' using Sym2.ind with | _ a _ => exact ⟨a, by simp⟩
    obtain ⟨u₁, hu₁⟩ : ∃ u : V, u ∉ edgeIncVerts K := by
      rcases e₁ with ⟨e₁', he₁'⟩; induction e₁' using Sym2.ind with | _ a b =>
        by_cases ha : a ∈ edgeIncVerts K
        · refine ⟨b, fun hb ↦ he₁K (Subtype.val_injective.mem_set_image.mp ?_)⟩
          have hadj : T.Adj a b := he₁'
          exact hT.edges_subset_of_mem_treeEdgeConvexity hK ha hb hadj.isPath_toWalk
            s(a, b) (by simp)
        · exact ⟨a, ha⟩
    obtain ⟨p, _⟩ := hT.connected.exists_isPath u₀ u₁
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart (edgeIncVerts K) ⟨e₀, he₀K, hu₀e₀⟩ hu₁
    let e : ↥T.edgeSet := ⟨d.edge, d.edge_mem⟩
    have hde : e.val = s(d.fst, d.snd) := d.sym2Mk_fst_snd.symm
    refine ⟨e, fun he ↦ hdsnd ⟨e, he, hde ▸ Sym2.mem_mk_right _ _⟩, fun x y ↦ ?_⟩
    let r : edgeIncVerts (insert e K) := ⟨d.fst, edgeIncVerts_mono (Set.subset_insert e K) hdfst⟩
    have hreachRoot : ∀ z : edgeIncVerts (insert e K),
        (T.edgeInducedGraph (insert e K)).Reachable r z := fun z ↦ by
      obtain ⟨ez, hez, hzx⟩ := z.property
      rcases Set.mem_insert_iff.mp hez with rfl | hezK
      · rcases Sym2.mem_iff.mp (hde ▸ hzx) with hzf | hzs
        · exact (Subtype.ext hzf.symm : r = z) ▸ Reachable.rfl
        · exact (edgeInducedGraph_adj.mpr ⟨e, Set.mem_insert e K, by rw [hzs, hde]⟩).reachable
      · exact (mem_treeEdgeConvexity_iff.mp hK ⟨d.fst, hdfst⟩ ⟨z.val, ⟨ez, hezK, hzx⟩⟩).map
          (edgeInducedGraphHomOfSubset (Set.subset_insert e K))
    exact (hreachRoot x).symm.trans (hreachRoot y)

/-- For any tree `T`, `T.treeEdgeConvexity` is an abstract convexity family. -/
theorem IsTree.isConvexityFamily_treeEdgeConvexity {T : SimpleGraph V} (hT : T.IsTree) :
    Set.IsConvexityFamily T.treeEdgeConvexity :=
  ⟨empty_mem_treeEdgeConvexity T, hT.connected.univ_mem_treeEdgeConvexity,
    fun _ _ hD ↦ hT.sInter_mem_treeEdgeConvexity hD,
    fun _ _ hD hch ↦ sUnion_chain_mem_treeEdgeConvexity hD hch⟩

/-- For any tree `T`, `T.treeEdgeConvexity` is an accessible convex geometry. -/
theorem IsTree.isAccessibleConvexGeometry_treeEdgeConvexity {T : SimpleGraph V} (hT : T.IsTree) :
    Set.IsAccessibleConvexGeometry T.treeEdgeConvexity :=
  Set.isAccessibleConvexGeometry_iff.mpr
    ⟨hT.connected.univ_mem_treeEdgeConvexity, fun _ _ hD ↦ hT.sInter_mem_treeEdgeConvexity hD,
      fun _ hK hKne ↦ hT.exists_insert_mem_treeEdgeConvexity hK hKne⟩

/-- For any finite tree `T`, `T.treeEdgeConvexity` is a convex geometry. -/
theorem IsTree.isConvexGeometryFamily_treeEdgeConvexity [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : Set.IsConvexGeometryFamily T.treeEdgeConvexity :=
  (Set.isAccessibleConvexGeometry_and_empty_iff_isConvexGeometryFamily).mp
    ⟨hT.isAccessibleConvexGeometry_treeEdgeConvexity, empty_mem_treeEdgeConvexity T⟩

/-- For any finite tree `T`, `T.treeEdgeConvexity` satisfies the anti-exchange property. -/
theorem IsTree.hasAntiExchange_treeEdgeConvexity [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : Set.HasAntiExchange T.treeEdgeConvexity :=
  hT.isAccessibleConvexGeometry_treeEdgeConvexity.hasAntiExchange

end TreeConvexGeometry

/-! ### Deleted-Edge Component Decomposition -/

section DeletedEdgeComponents

variable {V : Type*}

/-- The edge set of component `c : (T.deleteEdges {w.1}).ConnectedComponent`. -/
def treeEdgeComponent (T : SimpleGraph V) (w : ↥T.edgeSet)
    (c : (T.deleteEdges {w.val}).ConnectedComponent) : Set ↥T.edgeSet :=
  {e | e ≠ w ∧ ∀ v ∈ e.val, (T.deleteEdges {w.val}).connectedComponentMk v = c}

/-- Definitional equality for `SimpleGraph.treeEdgeComponent`. -/
theorem treeEdgeComponent_def (T : SimpleGraph V) (w : ↥T.edgeSet)
    (c : (T.deleteEdges {w.val}).ConnectedComponent) : T.treeEdgeComponent w c =
      {e | e ≠ w ∧ ∀ v ∈ e.val, (T.deleteEdges {w.val}).connectedComponentMk v = c} := by rfl

/-- Membership characterization for `SimpleGraph.treeEdgeComponent`. -/
@[simp, grind =]
theorem mem_treeEdgeComponent_iff {T : SimpleGraph V} {w : ↥T.edgeSet}
    {c : (T.deleteEdges {w.val}).ConnectedComponent} {e : ↥T.edgeSet} :
    e ∈ T.treeEdgeComponent w c ↔
      e ≠ w ∧ ∀ v ∈ e.val, (T.deleteEdges {w.val}).connectedComponentMk v = c := by rfl

/-- The deleted edge `w` never belongs to `T.treeEdgeComponent w c`. -/
theorem notMem_treeEdgeComponent_self (T : SimpleGraph V) (w : ↥T.edgeSet)
    (c : (T.deleteEdges {w.val}).ConnectedComponent) : w ∉ T.treeEdgeComponent w c :=
  fun h ↦ (mem_treeEdgeComponent_iff.mp h).1 rfl

/-- The family of nonempty edge sets of connected components of
`T.deleteEdges (Subtype.val '' W)`. -/
def treeDeletedEdgesComponents (T : SimpleGraph V) (W : Set ↥T.edgeSet) : Set (Set ↥T.edgeSet) :=
  {E : Set ↥T.edgeSet | E.Nonempty ∧
    ∃ c : (T.deleteEdges (Subtype.val '' W)).ConnectedComponent,
      E = {e | e ∉ W ∧ ∀ v ∈ e.val, (T.deleteEdges (Subtype.val '' W)).connectedComponentMk v = c}}

/-- Definitional equality for `SimpleGraph.treeDeletedEdgesComponents`. -/
theorem treeDeletedEdgesComponents_def (T : SimpleGraph V) (W : Set ↥T.edgeSet) :
    T.treeDeletedEdgesComponents W = {E : Set ↥T.edgeSet | E.Nonempty ∧
      ∃ c : (T.deleteEdges (Subtype.val '' W)).ConnectedComponent, E = {e | e ∉ W ∧
        ∀ v ∈ e.val, (T.deleteEdges (Subtype.val '' W)).connectedComponentMk v = c}} := by rfl

/-- Membership characterization for `SimpleGraph.treeDeletedEdgesComponents`. -/
@[simp, grind =]
theorem mem_treeDeletedEdgesComponents_iff {T : SimpleGraph V} {W : Set ↥T.edgeSet}
    {E : Set ↥T.edgeSet} : E ∈ T.treeDeletedEdgesComponents W ↔ E.Nonempty ∧
      ∃ c : (T.deleteEdges (Subtype.val '' W)).ConnectedComponent, E = {e | e ∉ W ∧
        ∀ v ∈ e.val, (T.deleteEdges (Subtype.val '' W)).connectedComponentMk v = c} := by rfl

private lemma reachable_deleteEdges_of_walk_edgeInducedGraph {T : SimpleGraph V}
    {K W : Set ↥T.edgeSet} (hKW : Disjoint K W) {u v : edgeIncVerts K}
    (q : (T.edgeInducedGraph K).Walk u v) :
    (T.deleteEdges (Subtype.val '' W)).Reachable u.val v.val := by
  induction q with
  | nil => exact Reachable.rfl
  | @cons a b _ hadj _ ih =>
    obtain ⟨e, heK, he⟩ := edgeInducedGraph_adj.mp hadj
    have hadjDel : (T.deleteEdges (Subtype.val '' W)).Adj a.val b.val :=
      deleteEdges_adj.mpr ⟨T.mem_edgeSet.mp (he ▸ e.property), fun ⟨e', he'W, he'⟩ ↦
        hKW.notMem_of_mem_left heK (Subtype.ext (he'.trans he.symm) ▸ he'W)⟩
    exact hadjDel.reachable.trans ih

private lemma deletedEdgeComponent_mem_treeEdgeConvexity {T : SimpleGraph V}
    (W : Set ↥T.edgeSet) (c : (T.deleteEdges (Subtype.val '' W)).ConnectedComponent) :
    {e : ↥T.edgeSet | e ∉ W ∧
      ∀ v ∈ e.val, (T.deleteEdges (Subtype.val '' W)).connectedComponentMk v = c} ∈
        T.treeEdgeConvexity := fun u v ↦ by
  by_cases huv : u.val = v.val
  · exact (Subtype.ext huv) ▸ Reachable.rfl
  · obtain ⟨_, ⟨_, he₁c⟩, hu⟩ := u.property; obtain ⟨_, ⟨_, he₂c⟩, hv⟩ := v.property
    obtain ⟨p⟩ := ConnectedComponent.exact ((he₁c u.val hu).trans (he₂c v.val hv).symm)
    refine reachable_edgeInducedGraph_of_edges_subset (p.mapLe (T.deleteEdges_le _))
      (fun e he ↦ ?_) u.property v.property
    rw [Walk.edges_mapLe_eq_edges] at he
    have heDel := p.edges_subset_edgeSet he; rw [edgeSet_deleteEdges] at heDel
    refine ⟨⟨e, heDel.1⟩, ⟨fun hw ↦ heDel.2 ⟨⟨e, heDel.1⟩, hw, rfl⟩, fun w hw ↦ ?_⟩, rfl⟩
    induction e using Sym2.ind with | _ a b =>
      have hwx : w ∈ p.support := (Sym2.mem_iff.mp hw).elim
        (· ▸ p.fst_mem_support_of_mem_edges he) (· ▸ p.snd_mem_support_of_mem_edges he)
      exact (ConnectedComponent.sound
        (p.reachable_of_mem_support p.start_mem_support hwx)).symm.trans (he₁c u.val hu)

/-- Every component `E ∈ T.treeDeletedEdgesComponents W` is disjoint from `W`. -/
theorem disjoint_of_mem_treeDeletedEdgesComponents {T : SimpleGraph V} {W : Set ↥T.edgeSet}
    {E : Set ↥T.edgeSet} (hE : E ∈ T.treeDeletedEdgesComponents W) : Disjoint E W := by
  obtain ⟨_, _, rfl⟩ := hE; exact Set.disjoint_left.mpr fun _ he ↦ he.1

/-- Distinct members of `T.treeDeletedEdgesComponents W` are pairwise disjoint. -/
theorem pairwise_disjoint_treeDeletedEdgesComponents (T : SimpleGraph V) (W : Set ↥T.edgeSet) :
    (T.treeDeletedEdgesComponents W).Pairwise Disjoint := by
  rintro E₁ ⟨_, c₁, rfl⟩ E₂ ⟨_, c₂, rfl⟩ hne
  refine Set.disjoint_left.mpr fun e he₁' he₂' ↦ hne ?_
  obtain ⟨u, hu⟩ : ∃ u : V, u ∈ e.val := by
    rcases e with ⟨e', _⟩; induction e' using Sym2.ind with | _ a _ => exact ⟨a, by simp⟩
  have hc : c₁ = c₂ := (he₁'.2 u hu).symm.trans (he₂'.2 u hu)
  subst hc; rfl

/-- The union of all deleted-edge components `T.treeDeletedEdgesComponents W` is `Wᶜ`. -/
theorem sUnion_treeDeletedEdgesComponents (T : SimpleGraph V) (W : Set ↥T.edgeSet) :
    ⋃₀ (T.treeDeletedEdgesComponents W) = Wᶜ := by
  ext e
  refine ⟨fun ⟨E, hE, heE⟩ ↦
    (disjoint_of_mem_treeDeletedEdgesComponents hE).notMem_of_mem_left heE, fun heW ↦ ?_⟩
  rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ a b =>
    let G' := T.deleteEdges (Subtype.val '' W); let c := G'.connectedComponentMk a
    have hab : G'.Adj a b := deleteEdges_adj.mpr ⟨he', fun ⟨e'', he''W, he''eq⟩ ↦
      heW ((Subtype.ext he''eq : e'' = ⟨s(a, b), he'⟩) ▸ he''W)⟩
    have hmkb := (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm
    let E : Set ↥T.edgeSet := {e | e ∉ W ∧ ∀ v ∈ e.val, G'.connectedComponentMk v = c}
    have heE : (⟨s(a, b), he'⟩ : ↥T.edgeSet) ∈ E :=
      ⟨heW, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ rfl) (· ▸ hmkb)⟩
    exact ⟨E, ⟨⟨_, heE⟩, c, rfl⟩, heE⟩

/-- Every member of `T.treeDeletedEdgesComponents W` belongs to `T.treeEdgeConvexity`. -/
theorem mem_treeEdgeConvexity_of_mem_treeDeletedEdgesComponents {T : SimpleGraph V}
    {W : Set ↥T.edgeSet} {E : Set ↥T.edgeSet} (hE : E ∈ T.treeDeletedEdgesComponents W) :
    E ∈ T.treeEdgeConvexity := by
  obtain ⟨_, c, rfl⟩ := hE; exact deletedEdgeComponent_mem_treeEdgeConvexity W c

/-- Every edge `e ∉ W` belongs to a unique component in `T.treeDeletedEdgesComponents W`. -/
theorem existsUnique_mem_treeDeletedEdgesComponents_of_notMem (T : SimpleGraph V)
    {W : Set ↥T.edgeSet} {e : ↥T.edgeSet} (heW : e ∉ W) :
    ∃! E, E ∈ T.treeDeletedEdgesComponents W ∧ e ∈ E := by
  obtain ⟨E, hE, heE⟩ := Set.mem_sUnion.mp
    ((sUnion_treeDeletedEdgesComponents T W).symm ▸ heW : e ∈ ⋃₀ (T.treeDeletedEdgesComponents W))
  refine ⟨E, ⟨hE, heE⟩, fun E' ⟨hE', heE'⟩ ↦ ?_⟩
  by_contra hne
  exact (pairwise_disjoint_treeDeletedEdgesComponents T W hE' hE hne).notMem_of_mem_left heE' heE

/-- Every convex edge set disjoint from `W` is empty or lies in a single component of
`T.treeDeletedEdgesComponents W`. -/
theorem subset_mem_treeDeletedEdgesComponents_of_mem_treeEdgeConvexity {T : SimpleGraph V}
    {K W : Set ↥T.edgeSet} (hK : K ∈ T.treeEdgeConvexity) (hKW : Disjoint K W) :
    K = ∅ ∨ ∃ E ∈ T.treeDeletedEdgesComponents W, K ⊆ E := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨e₀, he₀K⟩
  · exact Or.inl rfl
  · obtain ⟨u₀, hu₀e₀⟩ : ∃ u : V, u ∈ e₀.val := by
      rcases e₀ with ⟨e₀', _⟩; induction e₀' using Sym2.ind with | _ a _ => exact ⟨a, by simp⟩
    let G' := T.deleteEdges (Subtype.val '' W); let c := G'.connectedComponentMk u₀
    let E : Set ↥T.edgeSet := {e | e ∉ W ∧ ∀ v ∈ e.val, G'.connectedComponentMk v = c}
    have hKE : K ⊆ E := fun e heK ↦ ⟨hKW.notMem_of_mem_left heK, fun v hv ↦ by
      obtain ⟨q⟩ := mem_treeEdgeConvexity_iff.mp hK ⟨u₀, ⟨e₀, he₀K, hu₀e₀⟩⟩ ⟨v, ⟨e, heK, hv⟩⟩
      exact (ConnectedComponent.sound
        (reachable_deleteEdges_of_walk_edgeInducedGraph hKW q)).symm⟩
    exact Or.inr ⟨E, ⟨⟨e₀, hKE he₀K⟩, c, rfl⟩, hKE⟩

/-- For `{w}`, `T.treeDeletedEdgesComponents {w}` consists of nonempty
`T.treeEdgeComponent w c`. -/
theorem mem_treeDeletedEdgesComponents_singleton_iff (T : SimpleGraph V) (w : ↥T.edgeSet)
    (E : Set ↥T.edgeSet) : E ∈ T.treeDeletedEdgesComponents {w} ↔
      E.Nonempty ∧ ∃ c : (T.deleteEdges {w.val}).ConnectedComponent,
        E = T.treeEdgeComponent w c := by
  rw [mem_treeDeletedEdgesComponents_iff, Set.image_singleton]
  simp only [Set.mem_singleton_iff, treeEdgeComponent_def]

/-- Every edge `e ≠ w` belongs to a unique `T.treeEdgeComponent w c`. -/
theorem existsUnique_treeEdgeComponent_of_ne (T : SimpleGraph V) {w e : ↥T.edgeSet}
    (hew : e ≠ w) :
    ∃! c : (T.deleteEdges {w.val}).ConnectedComponent, e ∈ T.treeEdgeComponent w c := by
  obtain ⟨E, ⟨hE, heE⟩, huniq⟩ :=
    existsUnique_mem_treeDeletedEdgesComponents_of_notMem T (W := {w}) hew
  obtain ⟨_, c, hc⟩ := (mem_treeDeletedEdgesComponents_singleton_iff T w E).mp hE
  subst hc
  refine ⟨c, heE, fun c' (hec' : e ∈ T.treeEdgeComponent w c') ↦ ?_⟩
  have hEq : T.treeEdgeComponent w c' = T.treeEdgeComponent w c := huniq _
    ⟨(mem_treeDeletedEdgesComponents_singleton_iff T w _).mpr ⟨⟨e, hec'⟩, c', rfl⟩, hec'⟩
  obtain ⟨u, hu⟩ : ∃ u : V, u ∈ e.val := by
    rcases e with ⟨e', _⟩; induction e' using Sym2.ind with | _ a _ => exact ⟨a, by simp⟩
  exact ((mem_treeEdgeComponent_iff.mp (hEq ▸ hec')).2 u hu).symm.trans
    ((mem_treeEdgeComponent_iff.mp heE).2 u hu)

/-- Every `T.treeEdgeComponent w c` belongs to `T.treeEdgeConvexity`. -/
theorem treeEdgeComponent_mem_treeEdgeConvexity (T : SimpleGraph V) (w : ↥T.edgeSet)
    (c : (T.deleteEdges {w.val}).ConnectedComponent) :
    T.treeEdgeComponent w c ∈ T.treeEdgeConvexity := by
  have h := deletedEdgeComponent_mem_treeEdgeConvexity (T := T) {w}
  rw [Set.image_singleton] at h
  simpa only [Set.mem_singleton_iff, ← treeEdgeComponent_def] using h c

/-- Every convex edge set avoiding `w` is empty or contained in some `T.treeEdgeComponent w c`. -/
theorem subset_treeEdgeComponent_of_mem_treeEdgeConvexity {T : SimpleGraph V}
    {K : Set ↥T.edgeSet} {w : ↥T.edgeSet} (hK : K ∈ T.treeEdgeConvexity) (hw : w ∉ K) :
    K = ∅ ∨ ∃ c : (T.deleteEdges {w.val}).ConnectedComponent, K ⊆ T.treeEdgeComponent w c := by
  rcases subset_mem_treeDeletedEdgesComponents_of_mem_treeEdgeConvexity hK
      (Set.disjoint_singleton_right.mpr hw) with rfl | ⟨E, hE, hKE⟩
  · exact Or.inl rfl
  · obtain ⟨_, c, rfl⟩ := (mem_treeDeletedEdgesComponents_singleton_iff T w E).mp hE
    exact Or.inr ⟨c, hKE⟩

/-- Every edge of a tree is a bridge. -/
theorem IsTree.isBridge_of_mem_edgeSet {T : SimpleGraph V} (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : T.IsBridge e := isAcyclic_iff_forall_isBridge.mp hT.isAcyclic he

/-- Deleting a tree edge `s(a, b)` separates `a` and `b` into distinct connected components. -/
theorem IsTree.connectedComponentMk_ne_of_adj {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    (hab : T.Adj a b) : (T.deleteEdges {s(a, b)}).connectedComponentMk a ≠
      (T.deleteEdges {s(a, b)}).connectedComponentMk b :=
  fun hEq ↦ hT.isBridge_of_mem_edgeSet (T.mem_edgeSet.mpr hab) (ConnectedComponent.exact hEq)

/-- Every component of `T.deleteEdges {s(a, b)}` for a tree edge `s(a, b)` is that of `a` or
`b`. -/
theorem IsTree.eq_connectedComponentMk_or_of_adj {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    (hab : T.Adj a b) (c : (T.deleteEdges {s(a, b)}).ConnectedComponent) :
    c = (T.deleteEdges {s(a, b)}).connectedComponentMk a ∨
      c = (T.deleteEdges {s(a, b)}).connectedComponentMk b := by
  induction c using ConnectedComponent.ind with | _ v =>
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath a v
    by_cases hw : s(a, b) ∈ p.edges
    · cases p with
      | nil => simp at hw
      | @cons _ u _ hadj q =>
        have hq : s(a, b) ∉ q.edges := fun hmem ↦
          (Walk.cons_isPath_iff hadj q).mp hp |>.2 (q.fst_mem_support_of_mem_edges hmem)
        have hbu : b = u := (Sym2.eq_iff.mp ((List.mem_cons.mp hw).resolve_right hq)).elim
          (·.2) fun h ↦ absurd h.2.symm hab.ne
        subst hbu; exact Or.inr (ConnectedComponent.sound ⟨q.toDeleteEdge s(a, b) hq⟩).symm
    · exact Or.inl (ConnectedComponent.sound ⟨p.toDeleteEdge s(a, b) hw⟩).symm

/-- Deleting any edge from a tree yields a graph with exactly two connected components. -/
theorem IsTree.ncard_connectedComponent_deleteEdges_singleton {T : SimpleGraph V}
    (hT : T.IsTree) (w : ↥T.edgeSet) :
    Nat.card (T.deleteEdges {w.val}).ConnectedComponent = 2 := by
  classical
  rcases w with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
    have hab : T.Adj a b := he; have hne := hT.connectedComponentMk_ne_of_adj hab
    let ca := (T.deleteEdges {s(a, b)}).connectedComponentMk a
    let cb := (T.deleteEdges {s(a, b)}).connectedComponentMk b
    let eBool : (T.deleteEdges {s(a, b)}).ConnectedComponent ≃ Bool :=
      { toFun := fun c ↦ decide (c = ca), invFun := fun t ↦ if t then ca else cb
        left_inv := fun c ↦ by
          rcases hT.eq_connectedComponentMk_or_of_adj hab c with rfl | rfl <;>
            simp [ca, cb, hne.symm]
        right_inv := fun t ↦ by cases t <;> simp [ca, cb, hne.symm] }
    simpa using Nat.card_congr eBool

end DeletedEdgeComponents

/-! ### Extreme-Edge Characterization and Nontriviality -/

section HullExtremePoints

variable {V : Type*}

/-- Characterization of `Set.hullExt T.treeEdgeConvexity W` in a tree `T`: `w ∈ W` is extreme iff
`W \ {w} = ∅` or `W \ {w} ⊆ T.treeEdgeComponent w c` for some component `c`. -/
theorem IsTree.mem_hullExt_treeEdgeConvexity_iff {T : SimpleGraph V}
    (_hT : T.IsTree) (W : Set ↥T.edgeSet) {w : ↥T.edgeSet} :
    w ∈ Set.hullExt T.treeEdgeConvexity W ↔ w ∈ W ∧ (W \ {w} = ∅ ∨
      ∃ c : (T.deleteEdges {w.val}).ConnectedComponent, W \ {w} ⊆ T.treeEdgeComponent w c) := by
  rw [Set.mem_hullExt_iff, Set.mem_convexityHull_iff]; push Not
  refine and_congr_right fun _ ↦ ⟨fun ⟨K, hKC, hsub, hwK⟩ ↦ ?_, ?_⟩
  · rcases subset_treeEdgeComponent_of_mem_treeEdgeConvexity hKC hwK with rfl | ⟨c, hKc⟩
    · exact Or.inl (Set.subset_empty_iff.mp hsub)
    · exact Or.inr ⟨c, hsub.trans hKc⟩
  · rintro (hemp | ⟨c, hsub⟩)
    · exact ⟨∅, empty_mem_treeEdgeConvexity T, hemp.symm ▸ Set.Subset.rfl, Set.notMem_empty w⟩
    · exact ⟨T.treeEdgeComponent w c, treeEdgeComponent_mem_treeEdgeConvexity T w c, hsub,
        notMem_treeEdgeComponent_self T w c⟩

/-- **Extreme-edge nontriviality**: for any nontrivial `W : Set ↥T.edgeSet` in a finite tree `T`,
`Set.hullExt T.treeEdgeConvexity W` is nontrivial. -/
theorem IsTree.hullExt_treeEdgeConvexity_nontrivial [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {W : Set ↥T.edgeSet} (hW : W.Nontrivial) :
    (Set.hullExt T.treeEdgeConvexity W).Nontrivial := by
  refine (Set.subsingleton_or_nontrivial (Set.hullExt T.treeEdgeConvexity W)).resolve_left
    fun hsub ↦ ?_
  have hHull := hT.isAccessibleConvexGeometry_treeEdgeConvexity.convexityHull_hullExt W
  rcases hsub.eq_empty_or_singleton with hemp | ⟨e, he⟩
  · have hEq : Set.convexityHull T.treeEdgeConvexity W = ∅ := by
      rw [← hHull, hemp, Set.convexityHull_empty (empty_mem_treeEdgeConvexity T)]
    exact hW.nonempty.ne_empty (Set.subset_empty_iff.mp
      (hEq ▸ Set.subset_convexityHull T.treeEdgeConvexity W))
  · have hEq : Set.convexityHull T.treeEdgeConvexity W = {e} := by
      rw [← hHull, he, Set.convexityHull_eq_self (singleton_mem_treeEdgeConvexity T e)]
    exact Set.subsingleton_singleton.not_nontrivial
      (hW.mono (hEq ▸ Set.subset_convexityHull T.treeEdgeConvexity W))

end HullExtremePoints

/-! ### Path-Graph Edge Geometry Witness -/

section Witnesses

/-- The edge `s(0, 1)` of `pathGraph 4`. -/
def pathGraph4Edge01 : ↥(pathGraph 4).edgeSet := ⟨s(0, 1), by simp [pathGraph_adj]⟩

/-- The edge `s(1, 2)` of `pathGraph 4`. -/
def pathGraph4Edge12 : ↥(pathGraph 4).edgeSet := ⟨s(1, 2), by simp [pathGraph_adj]⟩

/-- The edge `s(2, 3)` of `pathGraph 4`. -/
def pathGraph4Edge23 : ↥(pathGraph 4).edgeSet := ⟨s(2, 3), by simp [pathGraph_adj]⟩

private lemma forall_edge_pathGraph4 (e : ↥(pathGraph 4).edgeSet) :
    e = pathGraph4Edge01 ∨ e = pathGraph4Edge12 ∨ e = pathGraph4Edge23 := by
  rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, pathGraph_adj] at he'
    fin_cases u <;> fin_cases v <;>
      simp_all [pathGraph4Edge01, pathGraph4Edge12, pathGraph4Edge23]

private lemma pathGraph4Edge01_ne_12 : pathGraph4Edge01 ≠ pathGraph4Edge12 := by
  intro h; have := congrArg Subtype.val h; simp [pathGraph4Edge01, pathGraph4Edge12] at this

private lemma pathGraph4Edge01_ne_23 : pathGraph4Edge01 ≠ pathGraph4Edge23 := by
  intro h; have := congrArg Subtype.val h; simp [pathGraph4Edge01, pathGraph4Edge23] at this

private lemma pathGraph4Edge12_ne_23 : pathGraph4Edge12 ≠ pathGraph4Edge23 := by
  intro h; have := congrArg Subtype.val h; simp [pathGraph4Edge12, pathGraph4Edge23] at this

/-- `pathGraph 4` is a tree. -/
theorem isTree_pathGraph4 : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3

/-- `(pathGraph 4).treeEdgeConvexity` is a convex geometry. -/
theorem isConvexGeometryFamily_treeEdgeConvexity_pathGraph4 :
    Set.IsConvexGeometryFamily (pathGraph 4).treeEdgeConvexity :=
  isTree_pathGraph4.isConvexGeometryFamily_treeEdgeConvexity

/-- `(pathGraph 4).treeEdgeConvexity` is an accessible convex geometry. -/
theorem isAccessibleConvexGeometry_treeEdgeConvexity_pathGraph4 :
    Set.IsAccessibleConvexGeometry (pathGraph 4).treeEdgeConvexity :=
  isTree_pathGraph4.isAccessibleConvexGeometry_treeEdgeConvexity

/-- `(pathGraph 4).treeEdgeConvexity` satisfies the anti-exchange property. -/
theorem hasAntiExchange_treeEdgeConvexity_pathGraph4 :
    Set.HasAntiExchange (pathGraph 4).treeEdgeConvexity :=
  isTree_pathGraph4.hasAntiExchange_treeEdgeConvexity

private lemma pathGraph4_deleteEdges_adj (w : ↥(pathGraph 4).edgeSet) (a b : Fin 4)
    (hab : (pathGraph 4).Adj a b) (hne : s(a, b) ≠ w.val) :
    ((pathGraph 4).deleteEdges {w.val}).connectedComponentMk a =
      ((pathGraph 4).deleteEdges {w.val}).connectedComponentMk b :=
  ConnectedComponent.connectedComponentMk_eq_of_adj (deleteEdges_adj.mpr ⟨hab, hne⟩)

/-- The hull extreme edges of `Set.univ` in `pathGraph 4` are `{e₀₁, e₂₃}`. -/
@[simp, grind =]
theorem hullExt_treeEdgeConvexity_pathGraph4_univ :
    Set.hullExt (pathGraph 4).treeEdgeConvexity Set.univ =
      {pathGraph4Edge01, pathGraph4Edge23} := by
  ext e; rw [isTree_pathGraph4.mem_hullExt_treeEdgeConvexity_iff Set.univ]
  rcases forall_edge_pathGraph4 e with rfl | rfl | rfl
  · simp only [Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, iff_true]
    refine Or.inr ⟨((pathGraph 4).deleteEdges {pathGraph4Edge01.val}).connectedComponentMk 1,
      fun x hx ↦ ?_⟩
    have hm2 := (pathGraph4_deleteEdges_adj pathGraph4Edge01 1 2
      (by simp [pathGraph_adj]) (by simp [pathGraph4Edge01])).symm
    have hm3 := (pathGraph4_deleteEdges_adj pathGraph4Edge01 2 3
      (by simp [pathGraph_adj]) (by simp [pathGraph4Edge01])).symm.trans hm2
    rcases forall_edge_pathGraph4 x with rfl | rfl | rfl
    · exact absurd rfl hx.2
    · exact ⟨hx.2, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ rfl) (· ▸ hm2)⟩
    · exact ⟨hx.2, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ hm2) (· ▸ hm3)⟩
  · simp only [Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff,
      pathGraph4Edge01_ne_12.symm, pathGraph4Edge12_ne_23, or_self, iff_false]
    rintro (hemp | ⟨c, hsub⟩)
    · exact (hemp ▸ ⟨Set.mem_univ _, pathGraph4Edge01_ne_12⟩ : pathGraph4Edge01 ∈ (∅ : Set _))
    · have hc1 := (mem_treeEdgeComponent_iff.mp
        (hsub ⟨Set.mem_univ _, pathGraph4Edge01_ne_12⟩)).2 1 (Sym2.mem_mk_right _ _)
      have hc2 := (mem_treeEdgeComponent_iff.mp
        (hsub ⟨Set.mem_univ _, pathGraph4Edge12_ne_23.symm⟩)).2 2 (Sym2.mem_mk_left _ _)
      exact isTree_pathGraph4.connectedComponentMk_ne_of_adj
        (by simp [pathGraph_adj] : (pathGraph 4).Adj 1 2) (hc1.trans hc2.symm)
  · simp only [Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff,
      or_true, iff_true]
    refine Or.inr ⟨((pathGraph 4).deleteEdges {pathGraph4Edge23.val}).connectedComponentMk 1,
      fun x hx ↦ ?_⟩
    have hm0 := pathGraph4_deleteEdges_adj pathGraph4Edge23 0 1
      (by simp [pathGraph_adj]) (by simp [pathGraph4Edge23])
    have hm2 := (pathGraph4_deleteEdges_adj pathGraph4Edge23 1 2
      (by simp [pathGraph_adj]) (by simp [pathGraph4Edge23])).symm
    rcases forall_edge_pathGraph4 x with rfl | rfl | rfl
    · exact ⟨hx.2, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ hm0) (· ▸ rfl)⟩
    · exact ⟨hx.2, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ rfl) (· ▸ hm2)⟩
    · exact absurd rfl hx.2

/-- The extreme-edge set of `Set.univ` in `pathGraph 4` is nontrivial. -/
theorem nontrivial_hullExt_treeEdgeConvexity_pathGraph4_univ :
    (Set.hullExt (pathGraph 4).treeEdgeConvexity Set.univ).Nontrivial := by
  rw [hullExt_treeEdgeConvexity_pathGraph4_univ]
  exact ⟨pathGraph4Edge01, Set.mem_insert _ _, pathGraph4Edge23,
    Set.mem_insert_of_mem _ (Set.mem_singleton _), pathGraph4Edge01_ne_23⟩

/-- The convex hull of `{e₀₁, e₂₃}` in `(pathGraph 4).treeEdgeConvexity` is `Set.univ`. -/
@[simp, grind =]
theorem convexityHull_treeEdgeConvexity_pathGraph4_endpoints :
    Set.convexityHull (pathGraph 4).treeEdgeConvexity
      {pathGraph4Edge01, pathGraph4Edge23} = Set.univ := by
  rw [← hullExt_treeEdgeConvexity_pathGraph4_univ,
    isAccessibleConvexGeometry_treeEdgeConvexity_pathGraph4.convexityHull_hullExt,
    Set.convexityHull_univ]

/-- The endpoint pair `{e₀₁, e₂₃}` is not convex in `(pathGraph 4).treeEdgeConvexity`. -/
theorem notMem_treeEdgeConvexity_pathGraph4_endpoints :
    ({pathGraph4Edge01, pathGraph4Edge23} : Set ↥(pathGraph 4).edgeSet) ∉
      (pathGraph 4).treeEdgeConvexity := by
  intro hmem
  have heq : ({pathGraph4Edge01, pathGraph4Edge23} : Set ↥(pathGraph 4).edgeSet) = Set.univ := by
    rw [← Set.convexityHull_eq_self hmem, convexityHull_treeEdgeConvexity_pathGraph4_endpoints]
  rcases (heq ▸ Set.mem_univ pathGraph4Edge12 :
      pathGraph4Edge12 ∈ ({pathGraph4Edge01, pathGraph4Edge23} : Set _)) with h | h
  · exact pathGraph4Edge01_ne_12 h.symm
  · exact pathGraph4Edge12_ne_23 h

end Witnesses

end SimpleGraph

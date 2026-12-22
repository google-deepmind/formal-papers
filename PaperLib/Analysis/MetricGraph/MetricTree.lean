module

public import PaperLib.Analysis.MetricGraph.CycleBasis
public import PaperLib.Analysis.MetricGraph.Gluing
public import PaperLib.Analysis.MetricGraph.IntrinsicCechVanishing
public import PaperLib.Analysis.MetricGraph.RealTree

/-!
# Finite Metric Trees, Leaf-Peeling Decomposition, and $\mathbb{R}$-Tree Equivalence

This module develops finite metric trees and leaves on metric multigraphs `MetricGraph V BEdge Ray`,
proves leaf existence and the leaf-peeling pointed-wedge decomposition with its induction
principles, shows that pointed wedge sums preserve the $\mathbb{R}$-tree (`Metric.IsRealTree`)
property (reusing isometric transfer `Metric.IsRealTree.of_isometryEquiv` /
`IsometryEquiv.isRealTree_iff` from
`PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree`), characterizes finite metric
trees as $\mathbb{R}$-trees, and specializes intrinsic Čech homology vanishing
(`Metric.IntrinsicCechH1`) to finite metric trees.

## Main declarations

- `MetricGraph.IsMetricTree`, `MetricGraph.isMetricTree_def`, `MetricGraph.isMetricTree_iff`,
  `MetricGraph.isMetricTree_iff_card_eq`, `MetricGraph.isMetricTree_iff_bettiNumber_eq_zero`,
  `MetricGraph.isMetricTree_iff_cycleSpace_eq_bot`,
  `MetricGraph.isMetricTree_iff_univ_isSpanningTree`, `MetricGraph.CombIso.isMetricTree_iff`.
- `MetricGraph.IsLeaf`, `MetricGraph.isLeaf_def`, `MetricGraph.isLeaf_iff`,
  `MetricGraph.isLeaf_iff_vertexDegree_eq_one`,
  `MetricGraph.isLeaf_iff_nonempty_subsingleton_incidHalfEdge`, `MetricGraph.CombIso.isLeaf_iff`,
  `MetricGraph.IsLeaf.existsUnique_incident_bEdge`, `MetricGraph.IsLeaf.not_selfLoop`,
  `MetricGraph.IsLeaf.incident_ne`.
- `MetricGraph.isMetricTree_trivialTree`, `MetricGraph.isMetricTree_segmentGraph`,
  `MetricGraph.isLeaf_segmentGraph`, `MetricGraph.not_isMetricTree_cycleGraph`,
  `MetricGraph.not_isLeaf_cycleGraph`, `MetricGraph.isMetricTree_bouquetGraph_iff`,
  `MetricGraph.isMetricTree_pointedWedge`, `MetricGraph.isMetricTree_pointedWedgeRayless`,
  `MetricGraph.isMetricTree_attachLeafSegment`.
- `MetricGraph.IsMetricTree.src_ne_tgt`,
  `MetricGraph.IsMetricTree.nontrivial_vertex_iff_nonempty_bEdge`,
  `MetricGraph.IsMetricTree.one_le_vertexDegree`, `MetricGraph.IsMetricTree.exists_two_leaves`.
- `MetricGraph.deleteLeaf`, `MetricGraph.deleteLeaf_isPreconnected`,
  `MetricGraph.deleteLeaf_isConnected`, `MetricGraph.deleteLeaf_isMetricTree`,
  `MetricGraph.deleteLeafAttachCombIso`, `MetricGraph.deleteLeafAttachIsometryEquiv`,
  `MetricGraph.IsMetricTree.exists_leaf_peeling`, `MetricGraph.combIsoTrivialTree`,
  `MetricGraph.IsMetricTree.exists_combIso_fin`, `MetricGraph.IsMetricTree.induction`,
  `MetricGraph.IsMetricTree.induction_isometryEquiv`.
- `MetricGraph.CombIso.isRealTree_iff`, `MetricGraph.trivialTreePointIsometryEquivPUnit`,
  `MetricGraph.isRealTree_trivialTree`, `MetricGraph.isRealTree_segmentGraph`,
  `MetricGraph.isRealTree_pointedWedge`, `MetricGraph.isRealTree_pointedWedgeRayless`,
  `MetricGraph.isRealTree_attachLeafSegment`, `MetricGraph.isRealTree_of_isMetricTree`,
  `MetricGraph.dist_src_tgt_eq_edgeLen_of_isRealTree`,
  `MetricGraph.dist_edgeMap_eq_abs_sub_of_isRealTree`,
  `MetricGraph.metricSegment_src_tgt_eq_closedEdgeSet`, `MetricGraph.not_isRealTree_cycleGraph`,
  `MetricGraph.isMetricTree_of_isRealTree`, `MetricGraph.isMetricTree_iff_isRealTree`.
- `MetricGraph.contractibleSpace_of_isMetricTree`,
  `MetricGraph.simplyConnectedSpace_of_isMetricTree`,
  `MetricGraph.pathConnectedSpace_of_isMetricTree`,
  `MetricGraph.subsingleton_intrinsicCechH1_of_isMetricTree`,
  `MetricGraph.exists_isMetricTree_nontrivial`, `MetricGraph.exists_not_isMetricTree_nontrivial`,
  `MetricGraph.exists_isLeaf_nontrivial`, `MetricGraph.exists_not_isLeaf_nontrivial`,
  `MetricGraph.exists_not_isLeaf_metricTree_nontrivial`.
-/

@[expose] public section

namespace MetricGraph

/-! ### 1. Finite Metric Trees and Leaves -/

section DefsAndEquivalences
variable {V BEdge Ray : Type*}

/-- A metric multigraph `G` is a *finite metric tree* if it is connected, has finite vertex and
bounded-edge sets, has no unbounded rays, and satisfies `|BEdge| + 1 = |V|` (equivalently
`β₁(G) = 0`). -/
def IsMetricTree (G : MetricGraph V BEdge Ray) : Prop :=
  G.IsConnected ∧ Finite V ∧ Finite BEdge ∧ IsEmpty Ray ∧ Nat.card BEdge + 1 = Nat.card V

lemma isMetricTree_def (G : MetricGraph V BEdge Ray) :
    G.IsMetricTree =
      (G.IsConnected ∧ Finite V ∧ Finite BEdge ∧ IsEmpty Ray ∧
        Nat.card BEdge + 1 = Nat.card V) := rfl

@[grind =] lemma isMetricTree_iff (G : MetricGraph V BEdge Ray) :
    G.IsMetricTree ↔
      G.IsConnected ∧ Finite V ∧ Finite BEdge ∧ IsEmpty Ray ∧
        Nat.card BEdge + 1 = Nat.card V := Iff.rfl

/-- A vertex `v` of `G` is a *leaf* if its extended degree `G.enatVertexDegree v` equals `1`. -/
def IsLeaf (G : MetricGraph V BEdge Ray) (v : V) : Prop :=
  G.enatVertexDegree v = 1

lemma isLeaf_def (G : MetricGraph V BEdge Ray) (v : V) :
    G.IsLeaf v = (G.enatVertexDegree v = 1) := rfl

@[grind =] lemma isLeaf_iff (G : MetricGraph V BEdge Ray) (v : V) :
    G.IsLeaf v ↔ G.enatVertexDegree v = 1 := Iff.rfl

section LeafAPI
variable {G : MetricGraph V BEdge Ray} {v : V}

/-- `G.IsLeaf v` holds iff `G.IncidHalfEdge v` is nonempty and subsingleton. -/
theorem isLeaf_iff_nonempty_subsingleton_incidHalfEdge :
    G.IsLeaf v ↔ Nonempty (G.IncidHalfEdge v) ∧ Subsingleton (G.IncidHalfEdge v) := by
  rw [MetricGraph.isLeaf_iff, G.enatVertexDegree_def]
  refine ⟨fun h ↦ ?_, fun ⟨⟨x⟩, hsub⟩ ↦ ?_⟩
  · have : Finite (G.IncidHalfEdge v) := ENat.card_lt_top.mp (h ▸ ENat.one_lt_top)
    cases nonempty_fintype (G.IncidHalfEdge v)
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_eq_one] at h
    exact ⟨Fintype.card_pos_iff.mp (by omega), Fintype.card_le_one_iff_subsingleton.mp (by omega)⟩
  · have : Unique (G.IncidHalfEdge v) := uniqueOfSubsingleton x
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_unique]; rfl

/-- `G.IsLeaf v` holds iff `G.vertexDegree v = 1` (valid without finiteness since infinite
`IncidHalfEdge v` has `Nat.card = 0 ≠ 1` and `ENat.card = ⊤ ≠ 1`). -/
theorem isLeaf_iff_vertexDegree_eq_one : G.IsLeaf v ↔ G.vertexDegree v = 1 := by
  rw [isLeaf_iff_nonempty_subsingleton_incidHalfEdge, G.vertexDegree_def]
  refine ⟨fun ⟨⟨x⟩, _⟩ ↦ by have : Unique (G.IncidHalfEdge v) := uniqueOfSubsingleton x
                            exact Nat.card_unique, fun h ↦ ?_⟩
  have : Finite (G.IncidHalfEdge v) := Nat.finite_of_card_ne_zero (by omega)
  cases nonempty_fintype (G.IncidHalfEdge v); rw [Nat.card_eq_fintype_card] at h
  exact ⟨Fintype.card_pos_iff.mp (by omega), Fintype.card_le_one_iff_subsingleton.mp (by omega)⟩

/-- A leaf cannot carry a self-loop. -/
theorem IsLeaf.not_selfLoop (hv : G.IsLeaf v) (e : BEdge) (hsrc : G.src e = v) : G.tgt e ≠ v :=
  fun htgt ↦ by
    cases (isLeaf_iff_nonempty_subsingleton_incidHalfEdge.mp hv).2.elim
      (.outEdge e hsrc) (.inEdge e htgt)

/-- Combinatorial metric-graph isomorphisms preserve leaves. -/
theorem CombIso.isLeaf_iff {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) (u : V₁) : G₂.IsLeaf (φ.vEquiv u) ↔ G₁.IsLeaf u := by
  rw [MetricGraph.isLeaf_iff, MetricGraph.isLeaf_iff, φ.enatVertexDegree_eq]

/-- At a leaf `v` of a rayless metric multigraph, there is a unique incident bounded edge. -/
theorem IsLeaf.existsUnique_incident_bEdge [IsEmpty Ray] (hu : G.IsLeaf v) :
    ∃! e₀ : BEdge, G.src e₀ = v ∨ G.tgt e₀ = v := by
  obtain ⟨⟨h₀⟩, hsub⟩ := isLeaf_iff_nonempty_subsingleton_incidHalfEdge.mp hu
  cases h₀ with
  | outEdge e₀ hs =>
    refine ⟨e₀, Or.inl hs, fun e he ↦ ?_⟩
    rcases he with hes | het
    · cases hsub.elim (.outEdge e hes) (.outEdge e₀ hs); rfl
    · cases hsub.elim (.inEdge e het) (.outEdge e₀ hs)
  | inEdge e₀ ht =>
    refine ⟨e₀, Or.inr ht, fun e he ↦ ?_⟩
    rcases he with hes | het
    · cases hsub.elim (.outEdge e hes) (.inEdge e₀ ht)
    · cases hsub.elim (.inEdge e het) (.inEdge e₀ ht); rfl
  | ray r _ => exact IsEmpty.elim inferInstance r

/-- Any bounded edge other than the unique edge incident to a leaf `v` misses `v`. -/
theorem IsLeaf.incident_ne [IsEmpty Ray] (hu : G.IsLeaf v) {e₀ : BEdge}
    (he₀ : G.src e₀ = v ∨ G.tgt e₀ = v) {e : BEdge} (hne : e ≠ e₀) :
    G.src e ≠ v ∧ G.tgt e ≠ v := by
  obtain ⟨e₁, _, huniq⟩ := hu.existsUnique_incident_bEdge
  have h01 : e₀ = e₁ := huniq e₀ he₀
  exact ⟨fun hs ↦ hne ((huniq e (Or.inl hs)).trans h01.symm),
    fun ht ↦ hne ((huniq e (Or.inr ht)).trans h01.symm)⟩
end LeafAPI

section MetricTreeProjections
variable {G : MetricGraph V BEdge Ray}
lemma IsMetricTree.isConnected (hT : G.IsMetricTree) : G.IsConnected := hT.1

lemma IsMetricTree.isPreconnected (hT : G.IsMetricTree) : G.IsPreconnected := hT.1.isPreconnected

lemma IsMetricTree.finite_vertex (hT : G.IsMetricTree) : Finite V := hT.2.1

lemma IsMetricTree.finite_bEdge (hT : G.IsMetricTree) : Finite BEdge := hT.2.2.1

lemma IsMetricTree.isEmpty_ray (hT : G.IsMetricTree) : IsEmpty Ray := hT.2.2.2.1

lemma IsMetricTree.card_bEdge_add_one_eq (hT : G.IsMetricTree) :
    Nat.card BEdge + 1 = Nat.card V := hT.2.2.2.2

/-- Every finite metric tree is combinatorially compact (`Finite BEdge ∧ IsEmpty Ray`). -/
theorem IsMetricTree.isCompactGraph (hT : G.IsMetricTree) : G.IsCompactGraph :=
  G.isCompactGraph_iff.mpr ⟨hT.finite_bEdge, hT.isEmpty_ray⟩

/-- Every finite metric tree has positive infimal edge length. -/
theorem IsMetricTree.hasPosInfEdgeLen (hT : G.IsMetricTree) : G.HasPosInfEdgeLen := by
  have := hT.finite_bEdge; exact G.hasPosInfEdgeLen_of_finite

/-- Every finite metric tree is locally finite. -/
theorem IsMetricTree.isLocallyFinite (hT : G.IsMetricTree) : G.IsLocallyFinite := by
  have := hT.finite_bEdge; have := hT.isEmpty_ray; intro v; infer_instance

/-- On a finite metric tree with `[Fintype V] [Fintype BEdge]`, `|BEdge| + 1 = |V|`. -/
theorem IsMetricTree.fintype_card_eq [Fintype V] [Fintype BEdge] (hT : G.IsMetricTree) :
    Fintype.card BEdge + 1 = Fintype.card V := by
  simpa only [Nat.card_eq_fintype_card] using hT.card_bEdge_add_one_eq

/-- Every finite metric tree has `G.bettiNumber = 0`. -/
theorem IsMetricTree.bettiNumber_eq_zero [Fintype V] [Fintype BEdge] (hT : G.IsMetricTree) :
    G.bettiNumber = 0 :=
  (G.bettiNumber_eq_zero_iff_card_eq hT.isConnected).mpr hT.fintype_card_eq

/-- Every finite metric tree has trivial binary cycle space `G.cycleSpace = ⊥`. -/
theorem IsMetricTree.cycleSpace_eq_bot [Fintype BEdge] (hT : G.IsMetricTree) :
    G.cycleSpace = ⊥ := by
  have := hT.finite_vertex; cases nonempty_fintype V
  exact (G.cycleSpace_eq_bot_iff_bettiNumber_eq_zero hT.isConnected).mpr hT.bettiNumber_eq_zero

/-- Automatic `Fact G.IsConnected` from `Fact G.IsMetricTree`. -/
instance instFactIsConnectedOfIsMetricTree [Fact G.IsMetricTree] : Fact G.IsConnected :=
  ⟨IsMetricTree.isConnected Fact.out⟩

/-- Automatic `Fact G.HasPosInfEdgeLen` from `Fact G.IsMetricTree`. -/
instance instFactHasPosInfEdgeLenOfIsMetricTree [Fact G.IsMetricTree] : Fact G.HasPosInfEdgeLen :=
  ⟨IsMetricTree.hasPosInfEdgeLen Fact.out⟩
end MetricTreeProjections

/-- Euler criterion for finite metric trees with explicit `Fintype` instances. -/
theorem isMetricTree_iff_card_eq [Fintype V] [Fintype BEdge] (G : MetricGraph V BEdge Ray) :
    G.IsMetricTree ↔ G.IsConnected ∧ IsEmpty Ray ∧ Fintype.card BEdge + 1 = Fintype.card V := by
  rw [MetricGraph.isMetricTree_iff, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact ⟨fun ⟨h1, _, _, h4, h5⟩ ↦ ⟨h1, h4, h5⟩,
    fun ⟨h1, h4, h5⟩ ↦ ⟨h1, inferInstance, inferInstance, h4, h5⟩⟩

/-- Betti-number criterion: `G.IsMetricTree` iff connected, rayless, and `G.bettiNumber = 0`. -/
theorem isMetricTree_iff_bettiNumber_eq_zero [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Ray) :
    G.IsMetricTree ↔ G.IsConnected ∧ IsEmpty Ray ∧ G.bettiNumber = 0 := by
  rw [isMetricTree_iff_card_eq]
  exact and_congr_right fun hc ↦ and_congr_right fun _ ↦ (G.bettiNumber_eq_zero_iff_card_eq hc).symm

/-- Cycle-space criterion: with `[Fintype BEdge]`, `G.IsMetricTree` holds iff `G` is connected,
rayless, and `G.cycleSpace = ⊥`. -/
theorem isMetricTree_iff_cycleSpace_eq_bot [Fintype BEdge] (G : MetricGraph V BEdge Ray) :
    G.IsMetricTree ↔ G.IsConnected ∧ IsEmpty Ray ∧ G.cycleSpace = ⊥ := by
  refine ⟨fun hT ↦ ⟨hT.isConnected, hT.isEmpty_ray, hT.cycleSpace_eq_bot⟩,
    fun ⟨hc, hr, hbot⟩ ↦ ?_⟩
  have : Finite V := hc.finite_of_finite_edges; cases nonempty_fintype V
  rw [isMetricTree_iff_bettiNumber_eq_zero]
  exact ⟨hc, hr, (G.cycleSpace_eq_bot_iff_bettiNumber_eq_zero hc).mp hbot⟩

/-- Spanning-tree criterion: `G.IsMetricTree` iff `G` is rayless and `Finset.univ` is a spanning
tree of `G`. -/
theorem isMetricTree_iff_univ_isSpanningTree [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Ray) :
    G.IsMetricTree ↔ IsEmpty Ray ∧ G.IsSpanningTree Finset.univ := by
  rw [isMetricTree_iff_card_eq, G.isSpanningTree_iff]
  refine ⟨fun ⟨hc, hr, hcard⟩ ↦ ⟨hr, hc, fun u v ↦ ?_, by simpa using hcard⟩,
    fun ⟨hr, hc, _, hcard⟩ ↦ ⟨hc, hr, by simpa using hcard⟩⟩
  obtain ⟨p⟩ := hc.isPreconnected u v
  refine ⟨p, ?_⟩
  induction p with
  | nil _ => exact trivial
  | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => exact ⟨Finset.mem_univ _, ih⟩

/-- Combinatorial metric-graph isomorphisms preserve `IsMetricTree`. -/
theorem CombIso.isMetricTree_iff {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) : G₁.IsMetricTree ↔ G₂.IsMetricTree := by
  rw [MetricGraph.isMetricTree_iff, MetricGraph.isMetricTree_iff, φ.isConnected_iff,
    Equiv.finite_iff φ.vEquiv, Equiv.finite_iff φ.bEdgeEquiv,
    Equiv.isEmpty_congr φ.rayEquiv, Nat.card_congr φ.bEdgeEquiv, Nat.card_congr φ.vEquiv]
end DefsAndEquivalences

/-! ### 2. Canonical Metric Trees and Pointed-Wedge Preservation -/

section CanonicalTrees
/-- The trivial one-vertex edgeless graph `trivialTree` is a finite metric tree. -/
theorem isMetricTree_trivialTree : trivialTree.IsMetricTree := by
  rw [isMetricTree_iff_card_eq]; exact ⟨isConnected_trivialTree, inferInstance, by decide⟩

/-- The single-segment graph `segmentGraph L hL` is a finite metric tree. -/
theorem isMetricTree_segmentGraph (L : ℝ) (hL : 0 < L) : (segmentGraph L hL).IsMetricTree := by
  rw [isMetricTree_iff_card_eq]; exact ⟨isConnected_segmentGraph L hL, inferInstance, by decide⟩

/-- Both vertices of `segmentGraph L hL` are leaves. -/
theorem isLeaf_segmentGraph (L : ℝ) (hL : 0 < L) (b : Bool) : (segmentGraph L hL).IsLeaf b := by
  rw [isLeaf_iff_vertexDegree_eq_one, (segmentGraph L hL).vertexDegree_eq_card_filter_add]
  simp only [segmentGraph_src, segmentGraph_tgt]; cases b <;> simp

/-- The single-cycle graph `cycleGraph L hL` is not a finite metric tree. -/
theorem not_isMetricTree_cycleGraph (L : ℝ) (hL : 0 < L) : ¬ (cycleGraph L hL).IsMetricTree := by
  rw [isMetricTree_iff_card_eq]; rintro ⟨_, _, hcard⟩; exact absurd hcard (by decide)

/-- The unique vertex of `cycleGraph L hL` has degree `2`, so it is not a leaf. -/
theorem not_isLeaf_cycleGraph (L : ℝ) (hL : 0 < L) : ¬ (cycleGraph L hL).IsLeaf () := by
  rw [isLeaf_iff_vertexDegree_eq_one, (cycleGraph L hL).vertexDegree_eq_card_filter_add]; simp

/-- An $m$-loop bouquet graph is a finite metric tree iff $m = 0$. -/
theorem isMetricTree_bouquetGraph_iff (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (bouquetGraph m ℓ hℓ).IsMetricTree ↔ m = 0 := by
  rw [isMetricTree_iff_card_eq]
  simp only [isConnected_bouquetGraph, Fintype.card_fin, Fintype.card_punit, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨inferInstance, by omega⟩⟩

/-- Pointed wedge sums of finite metric trees are finite metric trees. -/
theorem isMetricTree_pointedWedge {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (v₁ : V₁) (v₂ : V₂) (h₁ : G₁.IsMetricTree) (h₂ : G₂.IsMetricTree) :
    (G₁.pointedWedge G₂ v₁ v₂).IsMetricTree := by
  classical
  have := h₁.finite_vertex; have := h₁.finite_bEdge; have := h₁.isEmpty_ray
  have := h₂.finite_vertex; have := h₂.finite_bEdge; have := h₂.isEmpty_ray
  cases nonempty_fintype V₁; cases nonempty_fintype BEdge₁
  cases nonempty_fintype V₂; cases nonempty_fintype BEdge₂
  rw [isMetricTree_iff_card_eq]
  refine ⟨isConnected_pointedWedge G₁ G₂ v₁ v₂ h₁.isPreconnected h₂.isPreconnected,
    inferInstance, ?_⟩
  have := card_wedgeVertex (V₁ := V₁) (V₂ := V₂) v₂
  have := h₁.fintype_card_eq; have := h₂.fintype_card_eq; rw [Fintype.card_sum]; omega

/-- Rayless pointed wedge sums of finite metric trees are finite metric trees. -/
theorem isMetricTree_pointedWedgeRayless {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (v₁ : V₁) (v₂ : V₂) (h₁ : G₁.IsMetricTree) (h₂ : G₂.IsMetricTree) :
    (G₁.pointedWedgeRayless G₂ v₁ v₂).IsMetricTree :=
  (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).isMetricTree_iff.mpr
    (isMetricTree_pointedWedge v₁ v₂ h₁ h₂)

/-- Attaching a pendant segment $\mathcal{I}_L$ to a finite metric tree yields a finite metric
tree. -/
theorem isMetricTree_attachLeafSegment {V₁ BEdge₁ : Type*}
    {G : MetricGraph V₁ BEdge₁ Empty} (hT : G.IsMetricTree) (v₀ : V₁) (L : ℝ) (hL : 0 < L) :
    (G.attachLeafSegment v₀ L hL).IsMetricTree := by
  rw [G.attachLeafSegment_def]
  exact isMetricTree_pointedWedgeRayless v₀ false hT (isMetricTree_segmentGraph L hL)
end CanonicalTrees

/-! ### 3. Self-Loop Exclusion and Leaf Existence -/

section LeafExistence
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

/-- A finite metric tree contains no self-loops (`src e ≠ tgt e`). -/
theorem IsMetricTree.src_ne_tgt (hT : G.IsMetricTree) (e : BEdge) : G.src e ≠ G.tgt e := by
  intro hloop
  have := hT.finite_bEdge; cases nonempty_fintype BEdge
  have hmem : singleChain e ∈ G.cycleSpace := by
    rw [G.mem_cycleSpace_iff]; exact G.edgeBoundary_singleChain_of_loop hloop
  rw [hT.cycleSpace_eq_bot, Submodule.mem_bot] at hmem
  have h1 : singleChain e e = 1 := by simp
  rw [hmem] at h1; exact one_ne_zero h1.symm

/-- On a finite metric tree, the vertex set is nontrivial iff there is at least one bounded edge. -/
theorem IsMetricTree.nontrivial_vertex_iff_nonempty_bEdge (hT : G.IsMetricTree) :
    Nontrivial V ↔ Nonempty BEdge := by
  have := hT.finite_vertex; have := hT.finite_bEdge
  cases nonempty_fintype V; cases nonempty_fintype BEdge
  have := hT.fintype_card_eq; rw [← Fintype.one_lt_card_iff_nontrivial, ← Fintype.card_pos_iff]
  omega

/-- On a finite metric tree with at least one bounded edge, every vertex has degree at least `1`. -/
theorem IsMetricTree.one_le_vertexDegree (hT : G.IsMetricTree) (hne : Nonempty BEdge) (v : V) :
    1 ≤ G.vertexDegree v :=
  hT.isPreconnected.one_le_vertexDegree (hne.map Sum.inl) hT.isLocallyFinite v

/-- Every finite metric tree with at least one bounded edge (`Nonempty BEdge`) has at least two
distinct leaves. -/
theorem IsMetricTree.exists_two_leaves (hT : G.IsMetricTree) (hne : Nonempty BEdge) :
    ∃ u w : V, u ≠ w ∧ G.IsLeaf u ∧ G.IsLeaf w := by
  classical
  have := hT.finite_vertex; have := hT.finite_bEdge; have := hT.isEmpty_ray
  cases nonempty_fintype V; cases nonempty_fintype BEdge; cases nonempty_fintype Ray
  have hsum := G.sum_vertexDegree_eq
  rw [Fintype.card_eq_zero (α := Ray), add_zero] at hsum
  have hcard := hT.fintype_card_eq
  let L : Finset V := Finset.univ.filter fun v ↦ G.vertexDegree v = 1
  have hle : ∑ v : V, (if G.vertexDegree v = 1 then 1 else 2) ≤ ∑ v : V, G.vertexDegree v :=
    Finset.sum_le_sum fun v _ ↦ by have := hT.one_le_vertexDegree hne v; split_ifs <;> omega
  have hsplit : ∑ v : V, ((if G.vertexDegree v = 1 then 1 else 2) +
      if G.vertexDegree v = 1 then 1 else 0) = 2 * Fintype.card V := by
    trans ∑ _v : V, 2
    · exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> omega
    · simp [mul_comm]
  rw [Finset.sum_add_distrib] at hsplit
  have hL : L.card = ∑ v : V, (if G.vertexDegree v = 1 then 1 else 0) := Finset.card_filter _ _
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  exact ⟨u, w, huw, isLeaf_iff_vertexDegree_eq_one.mpr (Finset.mem_filter.mp hu).2,
    isLeaf_iff_vertexDegree_eq_one.mpr (Finset.mem_filter.mp hw).2⟩
end LeafExistence

/-! ### 4. Leaf-Peeling Decomposition and Induction -/

section LeafPeeling

section DeleteLeafAPI
variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) (u : V) (e₀ : BEdge)
  (hinc : ∀ e : BEdge, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u)

/-- Delete vertex `u` and bounded edge `e₀` from `G`, assuming every other bounded edge avoids `u`,
yielding a rayless graph (`Ray := Empty`). -/
def deleteLeaf : MetricGraph {v : V // v ≠ u} {e : BEdge // e ≠ e₀} Empty where
  src e := ⟨G.src e.val, (hinc e.val e.property).1⟩
  tgt e := ⟨G.tgt e.val, (hinc e.val e.property).2⟩
  edgeLenPos e := G.edgeLenPos e.val
  rayOrigin := Empty.elim

lemma deleteLeaf_def :
    G.deleteLeaf u e₀ hinc =
      ⟨fun e ↦ ⟨G.src e.val, (hinc e.val e.property).1⟩, fun e ↦ ⟨G.tgt e.val,
          (hinc e.val e.property).2⟩,
       fun e ↦ G.edgeLenPos e.val, Empty.elim⟩ := rfl

@[simp, grind =] lemma deleteLeaf_src (e : {e : BEdge // e ≠ e₀}) :
    ((G.deleteLeaf u e₀ hinc).src e).val = G.src e.val := rfl

@[simp, grind =] lemma deleteLeaf_tgt (e : {e : BEdge // e ≠ e₀}) :
    ((G.deleteLeaf u e₀ hinc).tgt e).val = G.tgt e.val := rfl

@[simp, grind =] lemma deleteLeaf_edgeLen (e : {e : BEdge // e ≠ e₀}) :
    (G.deleteLeaf u e₀ hinc).edgeLen e = G.edgeLen e.val := rfl

/-- Canonical combinatorial isomorphism identifying the leaf-attached graph
`(G.deleteLeaf u e₀ hinc).attachLeafSegment w (G.edgeLen e₀) _` with `G`. -/
noncomputable def deleteLeafAttachCombIso [IsEmpty Ray]
    (w : {v : V // v ≠ u}) (he₀ : s(G.src e₀, G.tgt e₀) = s(w.val, u)) :
    ((G.deleteLeaf u e₀ hinc).attachLeafSegment w (G.edgeLen e₀) (G.edgeLen_pos e₀)).CombIso G where
  vEquiv := by
    classical
    exact
      { toFun := Sum.elim Subtype.val (fun _ ↦ u)
        invFun := fun v ↦ if hv : v = u then .inr ⟨true, by decide⟩ else .inl ⟨v, hv⟩
        left_inv := fun x ↦ by
          rcases x with v | ⟨b, hb⟩; · simp [v.property]
          · cases b; · exact absurd rfl hb
            · simp
        right_inv := fun v ↦ by by_cases hv : v = u <;> simp [hv] }
  bEdgeEquiv := by
    classical
    exact
      { toFun := Sum.elim Subtype.val (fun _ ↦ e₀)
        invFun := fun e ↦ if he : e = e₀ then .inr () else .inl ⟨e, he⟩
        left_inv := fun x ↦ by
          rcases x with e | ⟨⟩
          · simp [e.property]
          · simp
        right_inv := fun e ↦ by by_cases he : e = e₀ <;> simp [he] }
  rayEquiv := Equiv.equivOfIsEmpty Empty Ray
  edgeLen_eq := fun e ↦ by rw [attachLeafSegment_def]; rcases e with _ | ⟨⟩ <;> rfl
  endpoints_eq := fun e ↦ by
    rw [attachLeafSegment_def]
    rcases e with _ | ⟨⟩
    · rfl
    · have hsrc : ((G.deleteLeaf u e₀ hinc).pointedWedgeRayless
          (segmentGraph (G.edgeLen e₀) (G.edgeLen_pos e₀)) w false).src (.inr ()) = .inl w := by
        simp [wedgeVertexInr_self]
      have htgt : ((G.deleteLeaf u e₀ hinc).pointedWedgeRayless
          (segmentGraph (G.edgeLen e₀) (G.edgeLen_pos e₀)) w false).tgt (.inr ()) =
          .inr ⟨true, by decide⟩ := by simp [wedgeVertexInr_of_ne]
      rw [hsrc, htgt]; exact he₀
  rayOrigin_eq := fun r ↦ r.elim

lemma deleteLeafAttachCombIso_def [IsEmpty Ray]
    (w : {v : V // v ≠ u}) (he₀ : s(G.src e₀, G.tgt e₀) = s(w.val, u)) :
    ⇑(deleteLeafAttachCombIso G u e₀ hinc w he₀).vEquiv = Sum.elim Subtype.val (fun _ ↦ u) ∧
      ⇑(deleteLeafAttachCombIso G u e₀ hinc w he₀).bEdgeEquiv =
        Sum.elim Subtype.val (fun _ ↦ e₀) := ⟨rfl, rfl⟩

@[simp, grind =] lemma deleteLeafAttachCombIso_bEdgeEquiv_inl [IsEmpty Ray]
    (w : {v : V // v ≠ u}) (he₀ : s(G.src e₀, G.tgt e₀) = s(w.val, u))
    (e : {e : BEdge // e ≠ e₀}) :
    (deleteLeafAttachCombIso G u e₀ hinc w he₀).bEdgeEquiv (.inl e) = e.val := rfl

@[simp, grind =] lemma deleteLeafAttachCombIso_bEdgeEquiv_inr [IsEmpty Ray]
    (w : {v : V // v ≠ u}) (he₀ : s(G.src e₀, G.tgt e₀) = s(w.val, u)) :
    (deleteLeafAttachCombIso G u e₀ hinc w he₀).bEdgeEquiv (.inr ()) = e₀ := rfl

@[simp, grind =] lemma deleteLeafAttachCombIso_vEquiv_inl [IsEmpty Ray]
    (w : {v : V // v ≠ u}) (he₀ : s(G.src e₀, G.tgt e₀) = s(w.val, u))
    (v : {v : V // v ≠ u}) :
    (deleteLeafAttachCombIso G u e₀ hinc w he₀).vEquiv (.inl v) = v.val := rfl

@[simp, grind =] lemma deleteLeafAttachCombIso_vEquiv_inr [IsEmpty Ray]
    (w : {v : V // v ≠ u}) (he₀ : s(G.src e₀, G.tgt e₀) = s(w.val, u))
    (b : {b : Bool // b ≠ false}) :
    (deleteLeafAttachCombIso G u e₀ hinc w he₀).vEquiv (.inr b) = u := rfl

/-- Explicit global surjective isometry identifying
`((G.deleteLeaf u e₀ hinc).attachLeafSegment w (G.edgeLen e₀) _).Point` with `G.Point`. -/
noncomputable def deleteLeafAttachIsometryEquiv [IsEmpty Ray] [Fact G.IsPreconnected]
    (w : {v : V // v ≠ u}) (he₀ : s(G.src e₀, G.tgt e₀) = s(w.val, u))
    [Fact ((G.deleteLeaf u e₀ hinc).attachLeafSegment w (G.edgeLen e₀)
      (G.edgeLen_pos e₀)).IsPreconnected] :
    ((G.deleteLeaf u e₀ hinc).attachLeafSegment w (G.edgeLen e₀) (G.edgeLen_pos e₀)).Point ≃ᵢ
      G.Point :=
  (deleteLeafAttachCombIso G u e₀ hinc w he₀).toIsometryEquiv

lemma deleteLeafAttachIsometryEquiv_def [IsEmpty Ray] [Fact G.IsPreconnected]
    (w : {v : V // v ≠ u}) (he₀ : s(G.src e₀, G.tgt e₀) = s(w.val, u))
    [Fact ((G.deleteLeaf u e₀ hinc).attachLeafSegment w (G.edgeLen e₀)
      (G.edgeLen_pos e₀)).IsPreconnected] :
    deleteLeafAttachIsometryEquiv G u e₀ hinc w he₀ =
      (deleteLeafAttachCombIso G u e₀ hinc w he₀).toIsometryEquiv := rfl
end DeleteLeafAPI

private def walkSteps {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} :
    ∀ {a b : V}, G.Walk a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .consFwd _ _ _ q | _, _, .consBwd _ _ _ q => walkSteps q + 1

private lemma exists_walk_deleteLeaf {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u : V} {e₀ : BEdge}
    (hinc : ∀ e : BEdge, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u)
    (hloop : G.src e₀ ≠ G.tgt e₀) (he₀ : G.src e₀ = u ∨ G.tgt e₀ = u)
    {a b : V} (p : G.Walk a b) (ha : a ≠ u) (hb : b ≠ u) :
    Nonempty ((G.deleteLeaf u e₀ hinc).Walk ⟨a, ha⟩ ⟨b, hb⟩) := by
  suffices h : ∀ n : ℕ, ∀ {a b : V} (p : G.Walk a b), walkSteps p ≤ n →
      (ha : a ≠ u) → (hb : b ≠ u) →
      Nonempty ((G.deleteLeaf u e₀ hinc).Walk ⟨a, ha⟩ ⟨b, hb⟩) from
    h (walkSteps p) p le_rfl ha hb
  intro n
  induction n with
  | zero =>
    intro a b p hp ha _
    cases p with
    | nil _ => exact ⟨Walk.nil (⟨a, ha⟩ : {v : V // v ≠ u})⟩
    | consFwd _ _ _ _ | consBwd _ _ _ _ => simp [walkSteps] at hp
  | succ k ih =>
    intro a b p hp ha hb
    cases p with
    | nil _ => exact ⟨Walk.nil (⟨a, ha⟩ : {v : V // v ≠ u})⟩
    | @consFwd _ v _ e hs ht q =>
      by_cases he : e = e₀
      · have hs₀ : G.src e₀ = a := he ▸ hs; have ht₀ : G.tgt e₀ = v := he ▸ ht
        have htu : G.tgt e₀ = u := he₀.resolve_left (hs₀.symm ▸ ha)
        cases q with
        | nil _ => exact absurd (ht₀.symm.trans htu) hb
        | consFwd e' hs' _ _ =>
          by_cases he' : e' = e₀
          · exact absurd ((he' ▸ hs').trans ht₀.symm) hloop
          · exact absurd (hs'.trans (ht₀.symm.trans htu)) (hinc e' he').1
        | consBwd e' ht' hs' q' =>
          by_cases he' : e' = e₀
          · have hmid : a = _ := hs₀.symm.trans (he' ▸ hs'); subst hmid
            exact ih q' (by simp [walkSteps] at hp; omega) ha hb
          · exact absurd (ht'.trans (ht₀.symm.trans htu)) (hinc e' he').2
      · have hvb : v ≠ u := ht ▸ (hinc e he).2
        obtain ⟨q'⟩ := ih q (by simp [walkSteps] at hp; omega) hvb hb
        exact ⟨Walk.consFwd ⟨e, he⟩ (Subtype.ext hs)
          (Subtype.ext ht : (G.deleteLeaf u e₀ hinc).tgt ⟨e, he⟩ = ⟨v, hvb⟩) q'⟩
    | @consBwd _ v _ e ht hs q =>
      by_cases he : e = e₀
      · have ht₀ : G.tgt e₀ = a := he ▸ ht; have hs₀ : G.src e₀ = v := he ▸ hs
        have hsu : G.src e₀ = u := he₀.resolve_right (ht₀.symm ▸ ha)
        cases q with
        | nil _ => exact absurd (hs₀.symm.trans hsu) hb
        | consBwd e' ht' _ _ =>
          by_cases he' : e' = e₀
          · exact absurd (hs₀.trans (he' ▸ ht').symm) hloop
          · exact absurd (ht'.trans (hs₀.symm.trans hsu)) (hinc e' he').2
        | consFwd e' hs' ht' q' =>
          by_cases he' : e' = e₀
          · have hmid : a = _ := ht₀.symm.trans (he' ▸ ht'); subst hmid
            exact ih q' (by simp [walkSteps] at hp; omega) ha hb
          · exact absurd (hs'.trans (hs₀.symm.trans hsu)) (hinc e' he').1
      · have hvb : v ≠ u := hs ▸ (hinc e he).1
        obtain ⟨q'⟩ := ih q (by simp [walkSteps] at hp; omega) hvb hb
        exact ⟨Walk.consBwd ⟨e, he⟩ (Subtype.ext ht)
          (Subtype.ext hs : (G.deleteLeaf u e₀ hinc).src ⟨e, he⟩ = ⟨v, hvb⟩) q'⟩

private lemma card_subtype_ne_add_one {α : Type*} [Finite α] (a₀ : α) :
    Nat.card {a : α // a ≠ a₀} + 1 = Nat.card α := by
  classical
  cases nonempty_fintype α
  have h1 : Fintype.card {a : α // a ≠ a₀} = Fintype.card α - Fintype.card {a : α // a = a₀} :=
    Fintype.card_subtype_compl (fun a : α ↦ a = a₀)
  have h2 : Fintype.card {a : α // a = a₀} = 1 := Fintype.card_unique
  have h3 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
  simp only [Nat.card_eq_fintype_card]; omega

/-- Deleting a non-loop leaf `(u, e₀)` preserves walk-preconnectedness. -/
theorem deleteLeaf_isPreconnected {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (hpre : G.IsPreconnected) {u : V} {e₀ : BEdge}
    (hinc : ∀ e : BEdge, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u)
    (hloop : G.src e₀ ≠ G.tgt e₀) (he₀ : G.src e₀ = u ∨ G.tgt e₀ = u) :
    (G.deleteLeaf u e₀ hinc).IsPreconnected := fun x y ↦ by
  obtain ⟨p⟩ := hpre x.val y.val; exact exists_walk_deleteLeaf hinc hloop he₀ p x.property
      y.property

/-- Deleting a non-loop leaf `(u, e₀)` preserves connectedness. -/
theorem deleteLeaf_isConnected {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (hpre : G.IsPreconnected) {u : V} {e₀ : BEdge}
    (hinc : ∀ e : BEdge, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u)
    (hloop : G.src e₀ ≠ G.tgt e₀) (he₀ : G.src e₀ = u ∨ G.tgt e₀ = u) :
    (G.deleteLeaf u e₀ hinc).IsConnected := by
  refine ⟨?_, deleteLeaf_isPreconnected hpre hinc hloop he₀⟩
  rcases he₀ with hs | ht
  · exact ⟨⟨G.tgt e₀, fun h ↦ hloop (hs.trans h.symm)⟩⟩
  · exact ⟨⟨G.src e₀, fun h ↦ hloop (h.trans ht.symm)⟩⟩

/-- Deleting a leaf `(u, e₀)` of a finite metric tree yields a finite metric tree. -/
theorem deleteLeaf_isMetricTree {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (hT : G.IsMetricTree) {u : V} {e₀ : BEdge}
    (hinc : ∀ e : BEdge, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u)
    (he₀ : G.src e₀ = u ∨ G.tgt e₀ = u) :
    (G.deleteLeaf u e₀ hinc).IsMetricTree := by
  have := hT.finite_vertex; have := hT.finite_bEdge
  rw [MetricGraph.isMetricTree_iff]
  refine ⟨deleteLeaf_isConnected hT.isPreconnected hinc (hT.src_ne_tgt e₀) he₀,
    inferInstance, inferInstance, inferInstance, ?_⟩
  have := card_subtype_ne_add_one e₀; have := card_subtype_ne_add_one u
  have := hT.card_bEdge_add_one_eq; omega

/-- Leaf-peeling decomposition at any leaf `u` of a finite metric tree `G`: isolates the unique
incident edge `e₀`, opposite endpoint `w ≠ u`, and yields the finite metric tree
`G' := G.deleteLeaf u e₀ hinc` with `|E(G')| + 1 = |E(G)|` together with a combinatorial
isomorphism `G'.attachLeafSegment w (G.edgeLen e₀) _ ≃ G`. -/
theorem IsMetricTree.exists_leaf_peeling {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (hT : G.IsMetricTree) {u : V} (hu : G.IsLeaf u) :
    ∃ (e₀ : BEdge) (hinc : ∀ e : BEdge, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u)
      (w : {v : V // v ≠ u}),
      (G.deleteLeaf u e₀ hinc).IsMetricTree ∧
      Nat.card {e : BEdge // e ≠ e₀} + 1 = Nat.card BEdge ∧
      Nonempty (((G.deleteLeaf u e₀ hinc).attachLeafSegment w (G.edgeLen e₀)
        (G.edgeLen_pos e₀)).CombIso G) := by
  have := hT.isEmpty_ray; have := hT.finite_bEdge
  obtain ⟨e₀, he₀, -⟩ := hu.existsUnique_incident_bEdge
  have hinc : ∀ e : BEdge, e ≠ e₀ → G.src e ≠ u ∧ G.tgt e ≠ u :=
    fun e hne ↦ hu.incident_ne he₀ hne
  have hloop : G.src e₀ ≠ G.tgt e₀ := hT.src_ne_tgt e₀
  have hsym : ∃ w : {v : V // v ≠ u}, s(G.src e₀, G.tgt e₀) = s(w.val, u) := by
    rcases he₀ with hs | ht
    · refine ⟨⟨G.tgt e₀, fun h ↦ hloop (hs.trans h.symm)⟩, ?_⟩
      change s(G.src e₀, G.tgt e₀) = s(G.tgt e₀, u); rw [hs, Sym2.eq_swap]
    · refine ⟨⟨G.src e₀, fun h ↦ hloop (h.trans ht.symm)⟩, ?_⟩
      change s(G.src e₀, G.tgt e₀) = s(G.src e₀, u); rw [ht]
  obtain ⟨w, hw⟩ := hsym
  exact ⟨e₀, hinc, w, deleteLeaf_isMetricTree hT hinc he₀, card_subtype_ne_add_one e₀,
    ⟨deleteLeafAttachCombIso G u e₀ hinc w hw⟩⟩

/-- Canonical `CombIso` between `trivialTree` and any single-vertex edgeless rayless graph. -/
noncomputable def combIsoTrivialTree {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (hV : Nat.card V = 1) [IsEmpty BEdge] [IsEmpty Ray] : trivialTree.CombIso G :=
  have hne : Nonempty V := by
    have : Finite V := Nat.finite_of_card_ne_zero (by omega); cases nonempty_fintype V
    exact Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  have hsub : Subsingleton V := by
    have : Finite V := Nat.finite_of_card_ne_zero (by omega); cases nonempty_fintype V
    exact Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  { vEquiv := ⟨fun _ ↦ Classical.choice hne, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ hsub.elim _ _⟩
    bEdgeEquiv := Equiv.equivOfIsEmpty Empty BEdge
    rayEquiv := Equiv.equivOfIsEmpty Empty Ray
    edgeLen_eq := fun e ↦ e.elim
    endpoints_eq := fun e ↦ e.elim
    rayOrigin_eq := fun r ↦ r.elim }

lemma combIsoTrivialTree_vEquiv_symm {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (hV : Nat.card V = 1) [IsEmpty BEdge] [IsEmpty Ray] (v : V) :
    (combIsoTrivialTree G hV).vEquiv.symm v = () := rfl

/-- Every finite metric tree (in arbitrary universe levels) is combinatorially isomorphic to a
rayless finite metric tree indexed by `Fin (Nat.card V)` and `Fin (Nat.card BEdge)`. -/
theorem IsMetricTree.exists_combIso_fin {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (hT : G.IsMetricTree) :
    ∃ G₀ : MetricGraph (Fin (Nat.card V)) (Fin (Nat.card BEdge)) Empty,
      G₀.IsMetricTree ∧ Nonempty (G₀.CombIso G) := by
  have := hT.finite_vertex; have := hT.finite_bEdge; have := hT.isEmpty_ray
  cases nonempty_fintype V; cases nonempty_fintype BEdge
  let eV := (finCongr (Nat.card_eq_fintype_card (α := V))).trans (Fintype.equivFin V).symm
  let eE := (finCongr (Nat.card_eq_fintype_card (α := BEdge))).trans (Fintype.equivFin BEdge).symm
  let G₀ : MetricGraph (Fin (Nat.card V)) (Fin (Nat.card BEdge)) Empty :=
    ⟨fun e ↦ eV.symm (G.src (eE e)), fun e ↦ eV.symm (G.tgt (eE e)),
     fun e ↦ G.edgeLenPos (eE e), Empty.elim⟩
  let φ : G₀.CombIso G :=
    ⟨eV, eE, Equiv.equivOfIsEmpty Empty Ray, fun _ ↦ rfl, fun e ↦ by simp [G₀], fun r ↦ r.elim⟩
  exact ⟨G₀, φ.isMetricTree_iff.mpr hT, ⟨φ⟩⟩

/-- Leaf-peeling induction principle for finite metric trees: any `CombIso`-invariant property `P`
holding on `trivialTree` and preserved under attaching a pendant segment `attachLeafSegment` holds
on every finite metric tree in `Type`. -/
theorem IsMetricTree.induction
    (P : ∀ {V BEdge Ray : Type}, MetricGraph V BEdge Ray → Prop)
    (htrivial : P trivialTree)
    (hattach : ∀ {V BEdge : Type} (G : MetricGraph V BEdge Empty),
      G.IsMetricTree → P G → ∀ (v₀ : V) (L : ℝ) (hL : 0 < L), P (G.attachLeafSegment v₀ L hL))
    (hiso : ∀ {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type}
      {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂},
      G₁.CombIso G₂ → P G₁ → P G₂)
    {V BEdge Ray : Type} {G : MetricGraph V BEdge Ray} (hT : G.IsMetricTree) : P G := by
  suffices h : ∀ n : ℕ, ∀ {V BEdge Ray : Type} {G : MetricGraph V BEdge Ray},
      G.IsMetricTree → Nat.card BEdge = n → P G from h (Nat.card BEdge) hT rfl
  intro n
  induction n with
  | zero =>
    intro V BEdge Ray G hT hn
    have := hT.finite_bEdge; have := hT.isEmpty_ray; cases nonempty_fintype BEdge
    have : IsEmpty BEdge := Fintype.card_eq_zero_iff.mp (by rwa [Nat.card_eq_fintype_card] at hn)
    exact hiso (combIsoTrivialTree G (by have := hT.card_bEdge_add_one_eq; omega)) htrivial
  | succ k ih =>
    intro V BEdge Ray G hT hn
    have := hT.finite_bEdge; cases nonempty_fintype BEdge
    have hne : Nonempty BEdge := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨u, _, _, hu, _⟩ := hT.exists_two_leaves hne
    obtain ⟨e₀, _, w, hT', _, ⟨φ⟩⟩ := hT.exists_leaf_peeling hu
    exact hiso φ (hattach _ hT' (ih hT' (by omega)) w (G.edgeLen e₀) (G.edgeLen_pos e₀))

/-- Metric-isometry induction principle for finite metric trees in `Type`: any
`IsometryEquiv`-invariant property on small metric spaces holding on `trivialTree.Point` and
preserved under attaching a pendant segment `attachLeafSegment` holds on `G.Point`. -/
theorem IsMetricTree.induction_isometryEquiv
    (P : ∀ (X : Type) [MetricSpace X], Prop)
    (htrivial : P trivialTree.Point)
    (hattach : ∀ {V BEdge : Type} (G : MetricGraph V BEdge Empty)
      [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen],
      G.IsMetricTree → P G.Point → ∀ (v₀ : V) (L : ℝ) (hL : 0 < L)
      [Fact (G.attachLeafSegment v₀ L hL).IsPreconnected]
      [Fact (G.attachLeafSegment v₀ L hL).HasPosInfEdgeLen],
      P (G.attachLeafSegment v₀ L hL).Point)
    (hiso : ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y], (X ≃ᵢ Y) → P X → P Y)
    {V BEdge Ray : Type} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen] (hT : G.IsMetricTree) : P G.Point := by
  have hmain : ∀ [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen], P G.Point :=
    IsMetricTree.induction
      (P := fun H ↦ ∀ [Fact H.IsPreconnected] [Fact H.HasPosInfEdgeLen], P H.Point)
      (by intro _ _; exact htrivial)
      (by
        intro _ _ H hH ih v₀ L hL _ _
        have : Fact H.IsPreconnected := ⟨hH.isPreconnected⟩
        have : Fact H.HasPosInfEdgeLen := ⟨hH.hasPosInfEdgeLen⟩
        exact hattach H hH ih v₀ L hL)
      (by
        intro _ _ _ _ _ _ _ _ ψ ih _ _
        have : Fact _ := ⟨ψ.isPreconnected_iff.mpr Fact.out⟩
        have : Fact _ := ⟨ψ.hasPosInfEdgeLen_iff.mpr Fact.out⟩
        exact hiso ψ.toIsometryEquiv ih)
      hT
  exact hmain

end LeafPeeling

/-! ### 5. $\mathbb{R}$-Tree Geometry, Wedge Closure, and Characterization -/

section RealTreeEquivalence

/-- Combinatorial metric-graph isomorphisms preserve the `Metric.IsRealTree` property. -/
theorem CombIso.isRealTree_iff {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    [Fact G₁.IsPreconnected] [Fact G₁.HasPosInfEdgeLen]
    [Fact G₂.IsPreconnected] [Fact G₂.HasPosInfEdgeLen]
    (φ : G₁.CombIso G₂) : Metric.IsRealTree G₁.Point ↔ Metric.IsRealTree G₂.Point :=
  φ.toIsometryEquiv.isRealTree_iff

/-- Explicit isometric equivalence `trivialTree.Point ≃ᵢ PUnit`. -/
noncomputable def trivialTreePointIsometryEquivPUnit : trivialTree.Point ≃ᵢ PUnit.{1} where
  toFun _ := ()
  invFun _ := .vertex ()
  left_inv x := (trivialTree_point_eq_vertex x).symm
  right_inv u := by cases u; rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [trivialTree_point_eq_vertex x, trivialTree_point_eq_vertex y, dist_self, dist_self]

@[simp, grind =] lemma trivialTreePointIsometryEquivPUnit_apply (x : trivialTree.Point) :
    trivialTreePointIsometryEquivPUnit x = () := rfl

@[simp, grind =] lemma trivialTreePointIsometryEquivPUnit_symm_apply (u : PUnit.{1}) :
    trivialTreePointIsometryEquivPUnit.symm u = .vertex () := rfl

/-- The trivial metric tree `trivialTree` is an $\mathbb{R}$-tree (`Metric.IsRealTree`). -/
theorem isRealTree_trivialTree : Metric.IsRealTree trivialTree.Point :=
  trivialTreePointIsometryEquivPUnit.isRealTree_iff.mpr inferInstance

/-- Typeclass instance witnessing that `trivialTree.Point` is an $\mathbb{R}$-tree. -/
instance instIsRealTreeTrivialTree : Metric.IsRealTree trivialTree.Point := isRealTree_trivialTree

/-- Every single-segment graph `segmentGraph L hL` is an $\mathbb{R}$-tree
(`Metric.IsRealTree`). -/
theorem isRealTree_segmentGraph (L : ℝ) (hL : 0 < L) :
    Metric.IsRealTree (segmentGraph L hL).Point :=
  (segmentGraphIccIsometryEquiv L hL).isRealTree_iff.mpr inferInstance

/-- Typeclass instance witnessing that `(segmentGraph L hL).Point` is an $\mathbb{R}$-tree. -/
instance instIsRealTreeSegmentGraph (L : ℝ) (hL : 0 < L) :
    Metric.IsRealTree (segmentGraph L hL).Point := isRealTree_segmentGraph L hL

/-- `Fact` instance witnessing `HasPosInfEdgeLen` for `pointedWedgeRayless`. -/
instance instFactHasPosInfEdgeLenPointedWedgeRayless {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty) (v₁ : V₁) (v₂ : V₂)
    [Fact G₁.HasPosInfEdgeLen] [Fact G₂.HasPosInfEdgeLen] :
    Fact (G₁.pointedWedgeRayless G₂ v₁ v₂).HasPosInfEdgeLen :=
  ⟨hasPosInfEdgeLen_pointedWedgeRayless G₁ G₂ v₁ v₂ Fact.out Fact.out⟩

private lemma exists_geodesic_concat {X : Type*} [MetricSpace X] {a b c : X}
    {γ₁ γ₂ : ℝ → X} (hγ₁ : TauCeti.IsGeodesicSegment γ₁ a b)
    (hγ₂ : TauCeti.IsGeodesicSegment γ₂ b c)
    (hadd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      dist (γ₁ u) (γ₂ v) = dist (γ₁ u) b + dist b (γ₂ v)) :
    ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ a c := by
  let d₁ : ℝ := dist a b; let d₂ : ℝ := dist b c
  have hd₁ : 0 ≤ d₁ := dist_nonneg; have hd₂ : 0 ≤ d₂ := dist_nonneg
  have hD : dist a c = d₁ + d₂ := by
    have := hadd 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    rwa [hγ₁.source, hγ₂.target] at this
  by_cases hD0 : d₁ + d₂ = 0
  · have ha : a = b := dist_eq_zero.mp (by linarith)
    have hc : b = c := dist_eq_zero.mp (by linarith)
    subst ha; subst hc; exact ⟨fun _ ↦ a, TauCeti.isGeodesicSegment_const a⟩
  have hDpos : 0 < d₁ + d₂ := lt_of_le_of_ne (by linarith) (Ne.symm hD0)
  by_cases hd₁0 : d₁ = 0
  · have hab : a = b := dist_eq_zero.mp hd₁0; subst hab; exact ⟨γ₂, hγ₂⟩
  by_cases hd₂0 : d₂ = 0
  · have hbc : b = c := dist_eq_zero.mp hd₂0; subst hbc; exact ⟨γ₁, hγ₁⟩
  have hd₁pos : 0 < d₁ := lt_of_le_of_ne hd₁ (Ne.symm hd₁0)
  have hd₂pos : 0 < d₂ := lt_of_le_of_ne hd₂ (Ne.symm hd₂0)
  let t₀ : ℝ := d₁ / (d₁ + d₂)
  have ht₀_pos : 0 < t₀ := div_pos hd₁pos hDpos
  have ht₀_lt : t₀ < 1 := (div_lt_one hDpos).mpr (by linarith)
  have h1t₀ : (1 - t₀) * (d₁ + d₂) = d₂ := by simp only [t₀]; field_simp; ring
  let γ : ℝ → X := fun t ↦
    if t ≤ t₀ then γ₁ (t * (d₁ + d₂) / d₁) else γ₂ ((t - t₀) * (d₁ + d₂) / d₂)
  have hleft : ∀ {t : ℝ}, 0 ≤ t → t ≤ t₀ → t * (d₁ + d₂) / d₁ ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht0 htt₀
    refine ⟨div_nonneg (mul_nonneg ht0 hDpos.le) hd₁pos.le, (div_le_one hd₁pos).mpr ?_⟩
    have := mul_le_mul_of_nonneg_right htt₀ hDpos.le
    rwa [show t₀ * (d₁ + d₂) = d₁ by simp only [t₀]; field_simp] at this
  have hright : ∀ {t : ℝ}, t₀ < t → t ≤ 1 → (t - t₀) * (d₁ + d₂) / d₂ ∈ Set.Icc (0 : ℝ) 1 := by
    intro t htt₀ ht1
    refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr htt₀.le) hDpos.le) hd₂pos.le,
      (div_le_one hd₂pos).mpr ?_⟩
    have := mul_le_mul_of_nonneg_right (show t - t₀ ≤ 1 - t₀ by linarith) hDpos.le; linarith
  have hcross : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t₀ → t₀ < t → t ≤ 1 →
      dist (γ s) (γ t) = |s - t| * dist a c := by
    intro s t hs0 hst₀ ht₀t ht1
    have hs' := hleft hs0 hst₀; have ht' := hright ht₀t ht1
    simp only [γ, hst₀, ↓reduceIte, not_le.mpr ht₀t]
    rw [hadd _ hs' _ ht', hγ₁.dist_apply_target hs', hγ₂.dist_source_apply ht', hD,
      abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ t - s)]
    change (1 - s * (d₁ + d₂) / d₁) * d₁ + (t - t₀) * (d₁ + d₂) / d₂ * d₂ = (t - s) * (d₁ + d₂)
    simp only [t₀]; field_simp; ring
  refine ⟨γ, by simp [γ, ht₀_pos.le, hγ₁.source],
    by simp only [γ, not_le.mpr ht₀_lt, ↓reduceIte, h1t₀, div_self hd₂0, hγ₂.target],
    fun s hs t ht ↦ ?_⟩
  by_cases hst₀ : s ≤ t₀ <;> by_cases htt₀ : t ≤ t₀
  · simp only [γ, hst₀, htt₀, ↓reduceIte]
    rw [hγ₁.dist_eq _ (hleft hs.1 hst₀) _ (hleft ht.1 htt₀), hD,
      show s * (d₁ + d₂) / d₁ - t * (d₁ + d₂) / d₁ = (s - t) * ((d₁ + d₂) / d₁) by ring,
      abs_mul, abs_of_pos (div_pos hDpos hd₁pos)]
    change |s - t| * ((d₁ + d₂) / d₁) * d₁ = |s - t| * (d₁ + d₂); field_simp
  · exact hcross hs.1 hst₀ (not_le.mp htt₀) ht.2
  · rw [dist_comm, abs_sub_comm]; exact hcross ht.1 htt₀ (not_le.mp hst₀) hs.2
  · simp only [γ, hst₀, htt₀, ↓reduceIte]
    rw [hγ₂.dist_eq _ (hright (not_le.mp hst₀) hs.2) _ (hright (not_le.mp htt₀) ht.2), hD,
      show (s - t₀) * (d₁ + d₂) / d₂ - (t - t₀) * (d₁ + d₂) / d₂ =
        (s - t) * ((d₁ + d₂) / d₂) by ring, abs_mul, abs_of_pos (div_pos hDpos hd₂pos)]
    change |s - t| * ((d₁ + d₂) / d₂) * d₂ = |s - t| * (d₁ + d₂); field_simp

section PointedWedgeRealTree
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
  (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂) (v₁ : V₁) (v₂ : V₂)
  [Fact G₁.IsPreconnected] [Fact G₁.HasPosInfEdgeLen]
  [Fact G₂.IsPreconnected] [Fact G₂.HasPosInfEdgeLen]

private lemma isGeodesicSpace_pointedWedge
    [TauCeti.IsGeodesicSpace G₁.Point] [TauCeti.IsGeodesicSpace G₂.Point] :
    TauCeti.IsGeodesicSpace (G₁.pointedWedge G₂ v₁ v₂).Point where
  exists_isGeodesicSegment p q := by
    let inl := G₁.pointedWedgeInl G₂ v₁ v₂; let inr := G₁.pointedWedgeInr G₂ v₁ v₂
    have hinl : Isometry inl := isometry_pointedWedgeInl G₁ G₂ v₁ v₂
    have hinr : Isometry inr := isometry_pointedWedgeInr G₁ G₂ v₁ v₂
    have hbase : inl (.vertex v₁) = inr (.vertex v₂) := by simp [inl, inr]
    have hpair : ∀ (x : G₁.Point) (y : G₂.Point),
        ∃ γ : ℝ → (G₁.pointedWedge G₂ v₁ v₂).Point,
          TauCeti.IsGeodesicSegment γ (inl x) (inr y) := fun x y ↦ by
      obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x (.vertex v₁)
      obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (.vertex v₂) y
      refine exists_geodesic_concat (b := inl (.vertex v₁))
        (hγ₁.comp_isometry hinl) (hbase ▸ hγ₂.comp_isometry hinr) fun u _ v _ ↦ ?_
      change dist (inl (γ₁ u)) (inr (γ₂ v)) =
        dist (inl (γ₁ u)) (inl (.vertex v₁)) + dist (inl (.vertex v₁)) (inr (γ₂ v))
      rw [hbase, dist_pointedWedgeInr_pointedWedgeInr, ← hbase,
        dist_pointedWedgeInl_pointedWedgeInl, dist_pointedWedgeInl_pointedWedgeInr]
    rcases pointedWedge_point_mem_range_inl_or_inr G₁ G₂ v₁ v₂ p with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases pointedWedge_point_mem_range_inl_or_inr G₁ G₂ v₁ v₂ q with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
      exact ⟨inl ∘ γ, hγ.comp_isometry hinl⟩
    · exact hpair x y
    · obtain ⟨γ, hγ⟩ := hpair y x; exact ⟨fun t ↦ γ (1 - t), hγ.reverse⟩
    · obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
      exact ⟨inr ∘ γ, hγ.comp_isometry hinr⟩

omit [Fact G₁.HasPosInfEdgeLen] [Fact G₂.HasPosInfEdgeLen] in
private lemma dist_inl_inr_comm (x : G₁.Point) (y : G₂.Point) :
    dist (G₁.pointedWedgeInr G₂ v₁ v₂ y) (G₁.pointedWedgeInl G₂ v₁ v₂ x) =
      dist (.vertex v₂) y + dist x (.vertex v₁) := by
  rw [dist_comm, dist_pointedWedgeInl_pointedWedgeInr, add_comm]

private lemma isGromovHyperbolicWith_zero_pointedWedge
    [Metric.IsRealTree G₁.Point] [Metric.IsRealTree G₂.Point] :
    Metric.IsGromovHyperbolicWith 0 (G₁.pointedWedge G₂ v₁ v₂).Point := by
  rw [Metric.isGromovHyperbolicWith_iff_four_point]
  refine ⟨le_rfl, fun z₁ z₂ z₃ z₄ ↦ ?_⟩
  simp only [mul_zero, add_zero]
  have hmem := pointedWedge_point_mem_range_inl_or_inr G₁ G₂ v₁ v₂
  rcases hmem z₁ with ⟨x₁, rfl⟩ | ⟨x₁, rfl⟩ <;> rcases hmem z₂ with ⟨x₂, rfl⟩ | ⟨x₂, rfl⟩ <;>
    rcases hmem z₃ with ⟨x₃, rfl⟩ | ⟨x₃, rfl⟩ <;> rcases hmem z₄ with ⟨x₄, rfl⟩ | ⟨x₄, rfl⟩
  · simpa only [dist_pointedWedgeInl_pointedWedgeInl] using
      Metric.IsRealTree.four_point_ineq x₁ x₂ x₃ x₄
  · simp only [dist_pointedWedgeInl_pointedWedgeInl, dist_pointedWedgeInl_pointedWedgeInr]
    exact (le_max_iff.mp (Metric.IsRealTree.four_point_ineq x₁ x₂ x₃ (.vertex v₁))).elim
      (fun _ ↦ le_max_of_le_left (by linarith)) (fun _ ↦ le_max_of_le_right (by linarith))
  · simp only [dist_pointedWedgeInl_pointedWedgeInl, dist_pointedWedgeInl_pointedWedgeInr,
      dist_inl_inr_comm]
    exact (le_max_iff.mp (Metric.IsRealTree.four_point_ineq x₁ x₂ (.vertex v₁) x₄)).elim
      (fun _ ↦ le_max_of_le_left (by
        linarith [dist_comm (.vertex v₁) x₄, dist_comm (.vertex v₁) x₁]))
      (fun _ ↦ le_max_of_le_right (by
        linarith [dist_comm (.vertex v₁) x₂, dist_comm (.vertex v₁) x₄]))
  · simp only [dist_pointedWedgeInl_pointedWedgeInl, dist_pointedWedgeInr_pointedWedgeInr,
      dist_pointedWedgeInl_pointedWedgeInr]
    exact le_max_of_le_left (by
      linarith [dist_triangle x₁ (.vertex v₁) x₂, dist_triangle x₃ (.vertex v₂) x₄,
        dist_comm (.vertex v₁) x₂, dist_comm x₃ (.vertex v₂)])
  · simp only [dist_pointedWedgeInl_pointedWedgeInl, dist_pointedWedgeInl_pointedWedgeInr,
      dist_inl_inr_comm]
    exact (le_max_iff.mp (Metric.IsRealTree.four_point_ineq x₁ (.vertex v₁) x₃ x₄)).elim
      (fun _ ↦ le_max_of_le_left (by linarith [dist_comm (.vertex v₁) x₄]))
      (fun _ ↦ le_max_of_le_right (by linarith [dist_comm (.vertex v₁) x₃]))
  · simp only [dist_pointedWedgeInl_pointedWedgeInr, dist_inl_inr_comm]
    exact le_max_of_le_right (by linarith)
  · simp only [dist_pointedWedgeInl_pointedWedgeInr, dist_inl_inr_comm]
    exact le_max_of_le_left (by linarith)
  · simp only [dist_pointedWedgeInr_pointedWedgeInr, dist_pointedWedgeInl_pointedWedgeInr]
    exact (le_max_iff.mp (Metric.IsRealTree.four_point_ineq (.vertex v₂) x₂ x₃ x₄)).elim
      (fun _ ↦ le_max_of_le_left (by linarith)) (fun _ ↦ le_max_of_le_right (by linarith))
  · simp only [dist_pointedWedgeInl_pointedWedgeInl, dist_inl_inr_comm]
    exact (le_max_iff.mp (Metric.IsRealTree.four_point_ineq (.vertex v₁) x₂ x₃ x₄)).elim
      (fun _ ↦ le_max_of_le_left (by
        linarith [dist_comm (.vertex v₁) x₂, dist_comm (.vertex v₁) x₃]))
      (fun _ ↦ le_max_of_le_right (by
        linarith [dist_comm (.vertex v₁) x₂, dist_comm (.vertex v₁) x₄]))
  · simp only [dist_pointedWedgeInl_pointedWedgeInr, dist_inl_inr_comm]
    exact le_max_of_le_left (by linarith)
  · simp only [dist_pointedWedgeInl_pointedWedgeInr, dist_inl_inr_comm]
    exact le_max_of_le_right (by linarith)
  · simp only [dist_pointedWedgeInr_pointedWedgeInr, dist_pointedWedgeInl_pointedWedgeInr,
      dist_inl_inr_comm]
    exact (le_max_iff.mp (Metric.IsRealTree.four_point_ineq x₁ (.vertex v₂) x₃ x₄)).elim
      (fun _ ↦ le_max_of_le_left (by linarith [dist_comm x₁ (.vertex v₂)]))
      (fun _ ↦ le_max_of_le_right (by linarith [dist_comm x₁ (.vertex v₂)]))
  · simp only [dist_pointedWedgeInl_pointedWedgeInl, dist_pointedWedgeInr_pointedWedgeInr,
      dist_inl_inr_comm]
    exact le_max_of_le_left (by
      linarith [dist_triangle x₁ (.vertex v₂) x₂, dist_triangle x₃ (.vertex v₁) x₄,
        dist_comm x₁ (.vertex v₂), dist_comm (.vertex v₁) x₄])
  · simp only [dist_pointedWedgeInr_pointedWedgeInr, dist_pointedWedgeInl_pointedWedgeInr,
      dist_inl_inr_comm]
    exact (le_max_iff.mp (Metric.IsRealTree.four_point_ineq x₁ x₂ (.vertex v₂) x₄)).elim
      (fun _ ↦ le_max_of_le_left (by linarith [dist_comm x₁ (.vertex v₂)]))
      (fun _ ↦ le_max_of_le_right (by linarith [dist_comm x₂ (.vertex v₂)]))
  · simp only [dist_pointedWedgeInr_pointedWedgeInr, dist_inl_inr_comm]
    exact (le_max_iff.mp (Metric.IsRealTree.four_point_ineq x₁ x₂ x₃ (.vertex v₂))).elim
      (fun _ ↦ le_max_of_le_left (by
        linarith [dist_comm x₃ (.vertex v₂), dist_comm x₂ (.vertex v₂)]))
      (fun _ ↦ le_max_of_le_right (by
        linarith [dist_comm x₃ (.vertex v₂), dist_comm x₁ (.vertex v₂)]))
  · simpa only [dist_pointedWedgeInr_pointedWedgeInr] using
      Metric.IsRealTree.four_point_ineq x₁ x₂ x₃ x₄

/-- The pointed wedge sum of two connected positive-infimal-edge-length $\mathbb{R}$-tree metric
multigraphs is an $\mathbb{R}$-tree (`Metric.IsRealTree`). -/
theorem isRealTree_pointedWedge [Metric.IsRealTree G₁.Point] [Metric.IsRealTree G₂.Point] :
    Metric.IsRealTree (G₁.pointedWedge G₂ v₁ v₂).Point :=
  { toIsGeodesicSpace := isGeodesicSpace_pointedWedge G₁ G₂ v₁ v₂
    isGromovHyperbolicWith_zero := isGromovHyperbolicWith_zero_pointedWedge G₁ G₂ v₁ v₂ }
end PointedWedgeRealTree

/-- The rayless pointed wedge sum of two connected positive-infimal-edge-length $\mathbb{R}$-tree
metric multigraphs is an $\mathbb{R}$-tree (`Metric.IsRealTree`). -/
theorem isRealTree_pointedWedgeRayless {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂)
    [Fact G₁.IsPreconnected] [Fact G₁.HasPosInfEdgeLen]
    [Fact G₂.IsPreconnected] [Fact G₂.HasPosInfEdgeLen]
    [Metric.IsRealTree G₁.Point] [Metric.IsRealTree G₂.Point] :
    Metric.IsRealTree (G₁.pointedWedgeRayless G₂ v₁ v₂).Point := by
  have : Metric.IsRealTree (G₁.pointedWedge G₂ v₁ v₂).Point :=
    isRealTree_pointedWedge G₁ G₂ v₁ v₂
  exact (G₁.pointedWedgeRaylessCombIso G₂ v₁ v₂).isRealTree_iff.mpr this

/-- Attaching a pendant segment $\mathcal{I}_L$ to an $\mathbb{R}$-tree metric multigraph preserves
`Metric.IsRealTree`. -/
theorem isRealTree_attachLeafSegment {V₁ BEdge₁ : Type*}
    (G : MetricGraph V₁ BEdge₁ Empty) (v₀ : V₁) (L : ℝ) (hL : 0 < L)
    [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen] [Metric.IsRealTree G.Point]
    [Fact (G.attachLeafSegment v₀ L hL).IsPreconnected]
    [Fact (G.attachLeafSegment v₀ L hL).HasPosInfEdgeLen] :
    Metric.IsRealTree (G.attachLeafSegment v₀ L hL).Point :=
  isRealTree_pointedWedgeRayless G (segmentGraph L hL) v₀ false

/-- Every finite metric tree (in any universe) is an $\mathbb{R}$-tree (`Metric.IsRealTree`). -/
theorem isRealTree_of_isMetricTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    (hT : G.IsMetricTree) : Metric.IsRealTree G.Point := by
  obtain ⟨G₀, hT₀, ⟨φ⟩⟩ := hT.exists_combIso_fin
  have : Fact G₀.IsPreconnected := ⟨hT₀.isPreconnected⟩
  have : Fact G₀.HasPosInfEdgeLen := ⟨hT₀.hasPosInfEdgeLen⟩
  refine φ.isRealTree_iff.mp (hT₀.induction_isometryEquiv
    (P := fun X _ ↦ Metric.IsRealTree X) isRealTree_trivialTree
    (fun H _ _ _ hRT v₀ L hL _ _ ↦ by
      have : Metric.IsRealTree H.Point := hRT; exact isRealTree_attachLeafSegment H v₀ L hL)
    (fun e hRT ↦ e.isRealTree_iff.mp hRT))

/-- Typeclass instance witnessing that every finite metric tree `[Fact G.IsMetricTree]` is an
$\mathbb{R}$-tree (`Metric.IsRealTree`). -/
instance instIsRealTreeOfFactIsMetricTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsMetricTree] : Metric.IsRealTree G.Point :=
  G.isRealTree_of_isMetricTree Fact.out

/-- On any connected positive-infimal-edge-length metric multigraph whose point space is an
$\mathbb{R}$-tree, every bounded edge realizes its length:
`dist (.vertex (G.src e)) (.vertex (G.tgt e)) = G.edgeLen e`. -/
theorem dist_src_tgt_eq_edgeLen_of_isRealTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    [Metric.IsRealTree G.Point] (e : BEdge) :
    dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e)) = G.edgeLen e := by
  set L : ℝ := G.edgeLen e
  set d : ℝ := dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))
  have hL : 0 < L := G.edgeLen_pos e; have hd_nonneg : 0 ≤ d := dist_nonneg
  have hd_le : d ≤ L := by
    have h := G.dist_edgeMap_le e 0 L
    rwa [G.edgeMap_zero e, G.edgeMap_edgeLen e, sub_zero, abs_of_pos hL] at h
  refine le_antisymm hd_le ?_
  by_contra hlt; push Not at hlt
  have hs₀ : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have hs₁ : (L - d) / 4 ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
  have hs₂ : (L - d) / 2 ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
  have hs₃ : (3 * L + d) / 4 ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
  have hx02 : dist (G.edgeMap e 0) (G.edgeMap e ((L - d) / 2)) = (L - d) / 2 := by
    rw [G.dist_edgeMap_eq_min e hs₀ hs₂, sub_zero, abs_of_nonneg (by linarith)]
    exact min_eq_left (by linarith)
  have hx13 : dist (G.edgeMap e ((L - d) / 4)) (G.edgeMap e ((3 * L + d) / 4)) = (L + d) / 2 := by
    rw [G.dist_edgeMap_eq_min e hs₁ hs₃,
      show (3 * L + d) / 4 - (L - d) / 4 = (L + d) / 2 by ring, abs_of_pos (by linarith)]
    exact min_eq_left (by linarith)
  have hx01 : dist (G.edgeMap e 0) (G.edgeMap e ((L - d) / 4)) = (L - d) / 4 := by
    rw [G.dist_edgeMap_eq_min e hs₀ hs₁, sub_zero, abs_of_nonneg (by linarith)]
    exact min_eq_left (by linarith)
  have hx23 : dist (G.edgeMap e ((L - d) / 2)) (G.edgeMap e ((3 * L + d) / 4)) =
      (L + 3 * d) / 4 := by
    rw [G.dist_edgeMap_eq_min e hs₂ hs₃,
      show (3 * L + d) / 4 - (L - d) / 2 = (L + 3 * d) / 4 by ring, abs_of_pos (by linarith)]
    exact min_eq_left (by linarith)
  have hx03 : dist (G.edgeMap e 0) (G.edgeMap e ((3 * L + d) / 4)) = (L + 3 * d) / 4 := by
    rw [G.dist_edgeMap_eq_min e hs₀ hs₃, sub_zero, abs_of_pos (by linarith),
      min_eq_right (by linarith)]; ring
  have hx12 : dist (G.edgeMap e ((L - d) / 4)) (G.edgeMap e ((L - d) / 2)) = (L - d) / 4 := by
    rw [G.dist_edgeMap_eq_min e hs₁ hs₂,
      show (L - d) / 2 - (L - d) / 4 = (L - d) / 4 by ring, abs_of_pos (by linarith)]
    exact min_eq_left (by linarith)
  have hfour := Metric.IsRealTree.four_point_ineq
    (G.edgeMap e 0) (G.edgeMap e ((L - d) / 2))
    (G.edgeMap e ((L - d) / 4)) (G.edgeMap e ((3 * L + d) / 4))
  rw [hx02, hx13, hx01, hx23, hx03, dist_comm (G.edgeMap e ((L - d) / 2)), hx12] at hfour
  rcases le_max_iff.mp hfour with h | h <;> linarith

/-- The single-cycle graph `cycleGraph L hL` (`L > 0`) is not an $\mathbb{R}$-tree. -/
theorem not_isRealTree_cycleGraph (L : ℝ) (hL : 0 < L) :
    ¬ Metric.IsRealTree (cycleGraph L hL).Point := by
  intro _
  have h := dist_src_tgt_eq_edgeLen_of_isRealTree (cycleGraph L hL) 0
  simp only [cycleGraph_src, cycleGraph_tgt, cycleGraph_edgeLen, dist_self] at h; linarith

/-- On an $\mathbb{R}$-tree metric multigraph, every bounded edge `e` embeds isometrically:
`dist (G.edgeMap e s) (G.edgeMap e t) = |t - s|` for `s, t ∈ [0, G.edgeLen e]`. -/
theorem dist_edgeMap_eq_abs_sub_of_isRealTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    [Metric.IsRealTree G.Point] (e : BEdge) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (G.edgeLen e)) (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    dist (G.edgeMap e s) (G.edgeMap e t) = |t - s| := by
  rw [G.dist_edgeMap_eq_min e hs ht, dist_src_tgt_eq_edgeLen_of_isRealTree G e]
  have habs : |t - s| ≤ G.edgeLen e :=
    abs_le.mpr ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith [hs.1, hs.2, ht.1, ht.2]⟩
  exact min_eq_left (by linarith)

/-- On an $\mathbb{R}$-tree metric multigraph, the metric segment between `src e` and `tgt e`
equals the closed edge `G.closedEdgeSet e`. -/
theorem metricSegment_src_tgt_eq_closedEdgeSet {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    [Metric.IsRealTree G.Point] (e : BEdge) :
    Metric.metricSegment G.Point (.vertex (G.src e)) (.vertex (G.tgt e)) = G.closedEdgeSet e := by
  ext z; rw [G.closedEdgeSet_def]
  have hL := G.edgeLen_pos e; have hst := dist_src_tgt_eq_edgeLen_of_isRealTree G e
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hmem := Metric.mem_metricSegment_iff.mp hz
    let s := dist (Point.vertex (G.src e) : G.Point) z
    have hs : s ∈ Set.Icc 0 (G.edgeLen e) :=
      ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := Point.vertex (G.tgt e))]⟩
    have hds : dist (Point.vertex (G.src e) : G.Point) (G.edgeMap e s) = s := by
      have h := dist_edgeMap_eq_abs_sub_of_isRealTree G e (Set.left_mem_Icc.mpr hL.le) hs
      rwa [G.edgeMap_zero e, sub_zero, abs_of_nonneg hs.1] at h
    have hdt : dist (G.edgeMap e s) (Point.vertex (G.tgt e) : G.Point) = G.edgeLen e - s := by
      have h := dist_edgeMap_eq_abs_sub_of_isRealTree G e hs (Set.right_mem_Icc.mpr hL.le)
      rwa [G.edgeMap_edgeLen e, abs_of_nonneg (sub_nonneg.mpr hs.2)] at h
    have he_mem : G.edgeMap e s ∈
        Metric.metricSegment G.Point (.vertex (G.src e)) (.vertex (G.tgt e)) := by
      rw [Metric.mem_metricSegment_iff, hds, hdt, hst]; ring
    exact ⟨s, hs, Metric.IsRealTree.eq_of_mem_metricSegment_of_dist_eq he_mem hz hds⟩
  · rintro ⟨t, ht, rfl⟩
    rw [Metric.mem_metricSegment_iff, hst]
    have h1 := dist_edgeMap_eq_abs_sub_of_isRealTree G e (Set.left_mem_Icc.mpr hL.le) ht
    have h2 := dist_edgeMap_eq_abs_sub_of_isRealTree G e ht (Set.right_mem_Icc.mpr hL.le)
    rw [G.edgeMap_zero e, sub_zero, abs_of_nonneg ht.1] at h1
    rw [G.edgeMap_edgeLen e, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2; linarith

private lemma edgeMidpoint_notMem_closedEdgeSet_of_ne {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) {e₀ e : BEdge} (hne : e₀ ≠ e) :
    G.edgeMidpoint e₀ ∉ G.closedEdgeSet e := by
  intro hmem; rw [G.closedEdgeSet_eq_insert_union e] at hmem
  have hmid_open : G.edgeMidpoint e₀ ∈ G.openEdgeSet e₀ := by
    rw [G.edgeMidpoint_def]; exact G.edge_mem_openEdgeSet e₀ _
  rcases hmem with (h1 | h2) | h3
  · exact Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e₀)
      (h1 ▸ G.vertex_mem_vertexSet (G.src e)) hmid_open
  · exact Set.disjoint_left.mp (G.disjoint_vertexSet_openEdgeSet e₀)
      (h2 ▸ G.vertex_mem_vertexSet (G.tgt e)) hmid_open
  · exact Set.disjoint_left.mp (G.disjoint_openEdgeSet hne) hmid_open h3

private lemma edgeMidpoint_notMem_metricSegment_of_walk {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    [Metric.IsRealTree G.Point] {T : Finset BEdge} {e₀ : BEdge} (he₀ : e₀ ∉ T) :
    ∀ {u v : V} (p : G.Walk u v), p.InEdgeSet T →
      G.edgeMidpoint e₀ ∉ Metric.metricSegment G.Point (.vertex u) (.vertex v)
  | u, _, .nil _, _ => by
    rw [Metric.metricSegment_self, Set.mem_singleton_iff, G.edgeMidpoint_def]
    exact fun h ↦ by cases h
  | u, v, .consFwd e hs ht q, hp => fun hmem ↦ by
    rw [Walk.inEdgeSet_def] at hp; rcases hp with ⟨heT, hq⟩
    have hne : e₀ ≠ e := fun h ↦ he₀ (h ▸ heT)
    rcases Metric.IsRealTree.metricSegment_subset_union (T := G.Point)
        (.vertex u) (.vertex (G.tgt e)) (.vertex v) hmem with h1 | h2
    · rw [← hs, metricSegment_src_tgt_eq_closedEdgeSet G e] at h1
      exact edgeMidpoint_notMem_closedEdgeSet_of_ne G hne h1
    · rw [ht] at h2; exact edgeMidpoint_notMem_metricSegment_of_walk G he₀ q hq h2
  | u, v, .consBwd e ht hs q, hp => fun hmem ↦ by
    rw [Walk.inEdgeSet_def] at hp; rcases hp with ⟨heT, hq⟩
    have hne : e₀ ≠ e := fun h ↦ he₀ (h ▸ heT)
    rcases Metric.IsRealTree.metricSegment_subset_union (T := G.Point)
        (.vertex u) (.vertex (G.src e)) (.vertex v) hmem with h1 | h2
    · rw [← ht, Metric.metricSegment_comm, metricSegment_src_tgt_eq_closedEdgeSet G e] at h1
      exact edgeMidpoint_notMem_closedEdgeSet_of_ne G hne h1
    · rw [hs] at h2; exact edgeMidpoint_notMem_metricSegment_of_walk G he₀ q hq h2

/-- Converse: every connected rayless finite-edge metric multigraph whose point space is an
$\mathbb{R}$-tree is a finite metric tree. -/
theorem isMetricTree_of_isRealTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] [Finite BEdge] [IsEmpty Ray]
    (hRT : Metric.IsRealTree G.Point) : G.IsMetricTree := by
  have hconn : G.IsConnected := Fact.out
  have : Finite V := hconn.finite_of_finite_edges
  cases nonempty_fintype V; cases nonempty_fintype BEdge
  obtain ⟨T, hT⟩ := G.exists_isSpanningTree hconn
  have hTall : T = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]; intro e₀; by_contra he₀
    obtain ⟨p, hp⟩ := hT.exists_walk (G.src e₀) (G.tgt e₀)
    have hmid : G.edgeMidpoint e₀ ∈
        Metric.metricSegment G.Point (.vertex (G.src e₀)) (.vertex (G.tgt e₀)) := by
      rw [metricSegment_src_tgt_eq_closedEdgeSet G e₀]
      exact G.openEdgeSet_subset_closedEdgeSet e₀ (by
        rw [G.edgeMidpoint_def]; exact G.edge_mem_openEdgeSet e₀ _)
    exact edgeMidpoint_notMem_metricSegment_of_walk G he₀ p hp hmid
  rw [isMetricTree_iff_univ_isSpanningTree]; exact ⟨inferInstance, hTall ▸ hT⟩

/-- Characterization theorem: a connected rayless metric multigraph with finite bounded-edge set is
a finite metric tree if and only if its point metric space `(G.Point, dist)` is an
$\mathbb{R}$-tree (`Metric.IsRealTree`). -/
theorem isMetricTree_iff_isRealTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] [Finite BEdge] [IsEmpty Ray] :
    G.IsMetricTree ↔ Metric.IsRealTree G.Point :=
  ⟨G.isRealTree_of_isMetricTree, G.isMetricTree_of_isRealTree⟩
end RealTreeEquivalence

/-! ### 6. Intrinsic Čech Homology Vanishing, Topology, and Nontrivial Witnesses -/

section CorollariesAndWitnesses

/-- Every finite metric tree is contractible (`ContractibleSpace G.Point`). -/
theorem contractibleSpace_of_isMetricTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    (hT : G.IsMetricTree) : ContractibleSpace G.Point := by
  have : Metric.IsRealTree G.Point := G.isRealTree_of_isMetricTree hT
  have : Nonempty G.Point := ⟨.vertex (Classical.choice hT.isConnected.nonempty)⟩
  exact Metric.IsRealTree.contractibleSpace

/-- Every finite metric tree is simply connected (`SimplyConnectedSpace G.Point`). -/
theorem simplyConnectedSpace_of_isMetricTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    (hT : G.IsMetricTree) : SimplyConnectedSpace G.Point := by
  have : Metric.IsRealTree G.Point := G.isRealTree_of_isMetricTree hT
  have : Nonempty G.Point := ⟨.vertex (Classical.choice hT.isConnected.nonempty)⟩
  exact Metric.IsRealTree.simplyConnectedSpace

/-- Every finite metric tree is path-connected (`PathConnectedSpace G.Point`). -/
theorem pathConnectedSpace_of_isMetricTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    (hT : G.IsMetricTree) : PathConnectedSpace G.Point := by
  have : Metric.IsRealTree G.Point := G.isRealTree_of_isMetricTree hT
  have : Nonempty G.Point := ⟨.vertex (Classical.choice hT.isConnected.nonempty)⟩
  exact Metric.IsRealTree.pathConnectedSpace

/-- Degree-$1$ intrinsic Čech homology vanishing on finite metric trees: for every finite metric
tree `G` and every scale `r : ℝ`, `H₁(Č_r(G); 𝔽₂) = 0`. -/
theorem subsingleton_intrinsicCechH1_of_isMetricTree {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (hT : G.IsMetricTree) (r : ℝ) : Subsingleton (Metric.IntrinsicCechH1 G.Point r) := by
  have : Fact G.HasPosInfEdgeLen := ⟨hT.hasPosInfEdgeLen⟩
  have : Metric.IsRealTree G.Point := G.isRealTree_of_isMetricTree hT
  have : Nonempty G.Point := ⟨.vertex (Classical.choice hT.isConnected.nonempty)⟩
  exact Metric.IsRealTree.subsingleton_intrinsicCechH1 G.Point r

/-- Positive nontrivial witness for `IsMetricTree`: `segmentGraph 1 zero_lt_one` has nontrivial
vertex and point carriers and is a finite metric tree (and an $\mathbb{R}$-tree). -/
theorem exists_isMetricTree_nontrivial :
    Nontrivial Bool ∧ Nontrivial (segmentGraph 1 zero_lt_one).Point ∧
      (segmentGraph 1 zero_lt_one).IsMetricTree ∧
      Metric.IsRealTree (segmentGraph 1 zero_lt_one).Point :=
  ⟨inferInstance, inferInstance, isMetricTree_segmentGraph 1 zero_lt_one,
    isRealTree_segmentGraph 1 zero_lt_one⟩

/-- Negative nontrivial witness for `IsMetricTree` and `Metric.IsRealTree`: `cycleGraph 1
zero_lt_one` has a nontrivial point carrier and is neither a finite metric tree nor an
$\mathbb{R}$-tree. -/
theorem exists_not_isMetricTree_nontrivial :
    Nontrivial (cycleGraph 1 zero_lt_one).Point ∧
      ¬ (cycleGraph 1 zero_lt_one).IsMetricTree ∧
      ¬ Metric.IsRealTree (cycleGraph 1 zero_lt_one).Point :=
  ⟨inferInstance, not_isMetricTree_cycleGraph 1 zero_lt_one,
    not_isRealTree_cycleGraph 1 zero_lt_one⟩

/-- Positive nontrivial witness for `IsLeaf`: `segmentGraph 1 zero_lt_one` has two distinct
leaves `false` and `true`. -/
theorem exists_isLeaf_nontrivial :
    Nontrivial Bool ∧ (false : Bool) ≠ true ∧
      (segmentGraph 1 zero_lt_one).IsLeaf false ∧ (segmentGraph 1 zero_lt_one).IsLeaf true :=
  ⟨inferInstance, by decide, isLeaf_segmentGraph 1 zero_lt_one false,
    isLeaf_segmentGraph 1 zero_lt_one true⟩

/-- Negative nontrivial witness for `IsLeaf`: on `cycleGraph 1 zero_lt_one`, the unique vertex is
not a leaf. -/
theorem exists_not_isLeaf_nontrivial :
    Nontrivial (cycleGraph 1 zero_lt_one).Point ∧ ¬ (cycleGraph 1 zero_lt_one).IsLeaf () :=
  ⟨inferInstance, not_isLeaf_cycleGraph 1 zero_lt_one⟩

/-- Negative nontrivial witness for `IsLeaf` inside a finite metric tree: attaching a second
segment at vertex `true` of `segmentGraph 1 zero_lt_one` yields a 2-edge finite metric tree whose
internal vertex `.inl true` is not a leaf. -/
theorem exists_not_isLeaf_metricTree_nontrivial :
    let T := (segmentGraph 1 zero_lt_one).attachLeafSegment true 1 zero_lt_one
    Nontrivial (WedgeVertex Bool Bool false) ∧ T.IsMetricTree ∧ ¬ T.IsLeaf (.inl true) := by
  let T := (segmentGraph 1 zero_lt_one).attachLeafSegment true 1 zero_lt_one
  refine ⟨⟨⟨.inl false, .inl true, by decide⟩⟩,
    isMetricTree_attachLeafSegment (isMetricTree_segmentGraph 1 zero_lt_one)
      true 1 zero_lt_one, ?_⟩
  rw [isLeaf_iff_nonempty_subsingleton_incidHalfEdge]
  rintro ⟨_, hsub⟩
  have h1 : T.tgt (.inl ()) = .inl true := rfl
  have h2 : T.src (.inr ()) = .inl true := by
    simp [T, attachLeafSegment_def, wedgeVertexInr_self]
  cases hsub.elim (.inEdge (.inl ()) h1) (.outEdge (.inr ()) h2)

end CorollariesAndWitnesses

end MetricGraph

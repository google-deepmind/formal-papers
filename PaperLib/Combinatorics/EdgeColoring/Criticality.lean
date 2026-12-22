module

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.AvdTotalColoring
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Regular

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Edge-Chromatic Criticality, Overfull Graphs, and Vertex Splitting

Chromatic-index criticality, overfull graphs, missing-color parity, vertex-to-pair shortest-path
distances, and Hilton--Zhao vertex splitting on Mathlib's `SimpleGraph`, `SimpleGraph.Subgraph`,
and `SimpleGraph.EdgeLabeling` types.

## Main declarations

- `SimpleGraph.chromaticIndex`, `SimpleGraph.isClassOne_iff`, `SimpleGraph.isClassTwo_iff`,
  `SimpleGraph.not_isClassOne_iff_isClassTwo`, `SimpleGraph.not_isClassTwo_iff_isClassOne`,
  `SimpleGraph.IsClassTwo.two_le_maxDegree`, `SimpleGraph.IsClassTwo.three_le_card`: chromatic
  index `χ'(G)` and Class 1 / Class 2 characterizations and degree/order thresholds.
- `SimpleGraph.IsOverfull`, `SimpleGraph.IsOverfull.odd_card`, `SimpleGraph.IsOverfull.isClassTwo`:
  overfull graphs, odd-order parity, and Class 2 implication.
- `SimpleGraph.IsIndexCriticalEdge`, `SimpleGraph.IsDeltaCritical`,
  `SimpleGraph.Connected.isDeltaCritical_iff_forall_isIndexCriticalEdge`: index-critical edges and
  `Δ`-critical graphs.
- `SimpleGraph.EdgeLabeling.missingColorSet`, `SimpleGraph.EdgeLabeling.missingColorUnion`,
  `SimpleGraph.EdgeLabeling.IsElementary`,
  `SimpleGraph.EdgeLabeling.ncard_missingColorUnion_eq_sum`,
  `SimpleGraph.IsProperEdgeColoring.ncard_missingColorSet_modeq_card`,
  `SimpleGraph.IsClassOne.even_card_of_isRegularOfDegree`: missing colors, elementary sets,
  single-edge deletion degrees, and the Parity Lemma.
- `SimpleGraph.edistToSet_pair`, `SimpleGraph.Connected.edistToSet_pair_eq_natCast_min_dist`,
  `SimpleGraph.edistToSet_pair_eq_two_iff`: vertex-to-pair extended shortest-path distance APIs on
  `SimpleGraph.edistToSet`.
- `SimpleGraph.vertexSplitGraph`, `SimpleGraph.IsVertexSplitAt`, `SimpleGraph.IsVertexSplit`,
  `SimpleGraph.IsVertexSplit.connected_iff`,
  `SimpleGraph.IsVertexSplit.four_le_card_of_isRegularOfDegree_of_isClassOne`,
  `SimpleGraph.IsVertexSplit.odd_card_of_isRegularOfDegree_of_isClassOne`,
  `SimpleGraph.IsVertexSplit.card_edgeFinset_eq`,
  `SimpleGraph.connected_of_isRegularOfDegree_of_two_mul_ge`,
  `SimpleGraph.IsVertexSplit.exists_isIndexCriticalEdge_of_isRegularOfDegree_of_isClassOne`,
  `SimpleGraph.HiltonZhaoVertexSplittingConjecture`,
  `SimpleGraph.HiltonZhaoVertexSplittingConjecture.isDeltaCritical`: vertex splitting and the
  Hilton--Zhao conjecture, with concrete witnesses on `K_3` and `K_4`.

## References

* Yan Cao, Guantao Chen, Songling Shan, *An improvement to the vertex-splitting conjecture*,
  arXiv:2103.05171 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Chromatic index and Vizing Class 1 / Class 2 dichotomy -/

section ChromaticIndex

variable {V : Type*}

private lemma degree_eq_ncard_neighborSet (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.degree v = (G.neighborSet v).ncard := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; rfl

lemma chromaticIndex_def (G : SimpleGraph V) : G.chromaticIndex = G.lineGraph.chromaticNumber := rfl

/-- `SimpleGraph.chromaticIndex` equals `G.lineGraph.chromaticNumber`. -/
@[grind =] theorem chromaticIndex_eq_chromaticNumber_lineGraph (G : SimpleGraph V) :
    G.chromaticIndex = G.lineGraph.chromaticNumber := rfl

/-- Deleting a set of edges does not increase the chromatic index. -/
theorem chromaticIndex_deleteEdges_le (G : SimpleGraph V) (s : Set (Sym2 V)) :
    (G.deleteEdges s).chromaticIndex ≤ G.chromaticIndex :=
  chromaticIndex_mono (G.deleteEdges_le s)

/-- `H.coe.chromaticIndex ≤ G.chromaticIndex` for every subgraph `H : G.Subgraph`. -/
theorem Subgraph.coe_chromaticIndex_le {G : SimpleGraph V} (H : G.Subgraph) :
    H.coe.chromaticIndex ≤ G.chromaticIndex :=
  IsContained.chromaticIndex_mono ⟨Copy.mk H.hom Subtype.val_injective⟩

end ChromaticIndex

section ClassDichotomy

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Vizing's upper bound: `G.chromaticIndex ≤ G.maxDegree + 1` for any finite simple graph `G`. -/
theorem chromaticIndex_le_maxDegree_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticIndex ≤ G.maxDegree + 1 := G.chromaticNumber_lineGraph_le_maxDegree_add_one

/-- A finite simple graph `G` is of Class 1 iff `G.chromaticIndex = G.maxDegree`. -/
@[simp, grind =] theorem isClassOne_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsClassOne ↔ G.chromaticIndex = G.maxDegree := Iff.rfl

/-- A finite simple graph `G` is of Class 1 iff `G.lineGraph` is `G.maxDegree`-colorable. -/
theorem isClassOne_iff_colorable_lineGraph {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsClassOne ↔ G.lineGraph.Colorable G.maxDegree := G.isClassOne_iff_colorable

/-- A finite simple graph `G` is of Class 2 iff `G.chromaticIndex = G.maxDegree + 1`. -/
@[simp, grind =] theorem isClassTwo_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsClassTwo ↔ G.chromaticIndex = G.maxDegree + 1 := Iff.rfl

/-- A finite simple graph is not of Class 1 if and only if it is of Class 2. -/
theorem not_isClassOne_iff_isClassTwo {G : SimpleGraph V} [DecidableRel G.Adj] :
    ¬ G.IsClassOne ↔ G.IsClassTwo := by
  refine ⟨fun h ↦ (G.isClassOne_or_isClassTwo).resolve_left h, fun h2 h1 ↦ ?_⟩
  rw [isClassOne_iff] at h1; rw [isClassTwo_iff, h1] at h2
  exact (by rw [← Nat.cast_add_one, Nat.cast_lt]; omega :
    (G.maxDegree : ℕ∞) < (G.maxDegree : ℕ∞) + 1).ne h2

/-- A finite simple graph is not of Class 2 if and only if it is of Class 1. -/
theorem not_isClassTwo_iff_isClassOne {G : SimpleGraph V} [DecidableRel G.Adj] :
    ¬ G.IsClassTwo ↔ G.IsClassOne := by rw [← not_isClassOne_iff_isClassTwo, Classical.not_not]

/-- A finite simple graph `G` is of Class 2 iff `G.lineGraph` is not `G.maxDegree`-colorable. -/
theorem isClassTwo_iff_not_colorable_lineGraph {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsClassTwo ↔ ¬ G.lineGraph.Colorable G.maxDegree := G.isClassTwo_iff_not_colorable

/-- Graph isomorphisms preserve `SimpleGraph.IsClassTwo`. -/
theorem Iso.isClassTwo_iff {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (e : G ≃g G') : G.IsClassTwo ↔ G'.IsClassTwo := by
  rw [SimpleGraph.isClassTwo_iff, SimpleGraph.isClassTwo_iff, chromaticIndex_congr e,
    e.maxDegree_eq]

/-- Every Class 2 graph has at least one edge. -/
theorem IsClassTwo.edgeSet_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsClassTwo) : G.edgeSet.Nonempty := by
  by_contra hemp
  have : IsEmpty G.edgeSet := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
  exact isClassTwo_iff_not_colorable_lineGraph.mp h
    ⟨Coloring.mk isEmptyElim fun {x} ↦ isEmptyElim x⟩

/-- Every Class 2 graph has maximum degree at least `2`. -/
theorem IsClassTwo.two_le_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsClassTwo) : 2 ≤ G.maxDegree := by
  by_contra hlt; have hnot := isClassTwo_iff_not_colorable_lineGraph.mp h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : G.maxDegree ≤ 1) with h0 | h1
  · obtain ⟨e, he⟩ := h.edgeSet_nonempty; induction e using Sym2.ind with | _ u v =>
    have hpos : 1 ≤ G.degree u :=
      Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr (G.mem_edgeSet.mp he)⟩
    have hle := h0 ▸ G.degree_le_maxDegree u; omega
  · refine hnot (h1 ▸ ⟨Coloring.mk (fun _ ↦ 0) fun {e₁ e₂} hadj ↦ False.elim ?_⟩)
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
    rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
    obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁; obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    have hcard : 2 ≤ G.degree v := by
      classical rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_lt_card.mpr ⟨w₁, (G.mem_neighborFinset v w₁).mpr he₁,
        w₂, (G.mem_neighborFinset v w₂).mpr he₂, fun heq ↦ hne (Subtype.ext (by simp [heq]))⟩
    have := h1 ▸ G.degree_le_maxDegree v; omega

/-- Every Class 2 graph has at least `3` vertices. -/
theorem IsClassTwo.three_le_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsClassTwo) : 3 ≤ Fintype.card V := by
  obtain ⟨e, _⟩ := h.edgeSet_nonempty; have : Nonempty V := ⟨e.out.1⟩
  have := h.two_le_maxDegree; have := G.maxDegree_lt_card_verts; omega

end ClassDichotomy

/-! ### Overfull graphs -/

section Overfull

variable {V W : Type*} [Fintype V] [Fintype W]

/-- A finite simple graph `G` is *overfull* if `G.maxDegree * (Fintype.card V / 2) < |E(G)|`. -/
def IsOverfull (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.maxDegree * (Fintype.card V / 2) < G.edgeFinset.card

lemma isOverfull_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsOverfull = (G.maxDegree * (Fintype.card V / 2) < G.edgeFinset.card) := rfl

@[simp, grind =] theorem isOverfull_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsOverfull ↔ G.maxDegree * (Fintype.card V / 2) < G.edgeFinset.card := Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsOverfull`. -/
theorem Iso.isOverfull_iff {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (e : G ≃g G') : G.IsOverfull ↔ G'.IsOverfull := by
  rw [SimpleGraph.isOverfull_iff, SimpleGraph.isOverfull_iff, e.maxDegree_eq,
    Fintype.card_congr e.toEquiv, e.card_edgeFinset_eq]

/-- Every overfull graph has an odd number of vertices. -/
theorem IsOverfull.odd_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsOverfull) : Odd (Fintype.card V) := by
  rw [isOverfull_iff] at h; by_contra hnot; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot
  have hsum : 2 * G.edgeFinset.card ≤ Fintype.card V * G.maxDegree := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact (Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v).trans_eq (by simp)
  have hdiv : Fintype.card V / 2 = m := by omega
  have : Fintype.card V * G.maxDegree = 2 * (G.maxDegree * m) := by rw [hm]; ring
  rw [hdiv] at h; omega

/-- Matching-capacity upper bound: any proper `Fin k`-edge-coloring of `G` satisfies
`G.edgeFinset.card ≤ k * (Fintype.card V / 2)`. -/
theorem IsProperEdgeColoring.card_edgeFinset_le {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {φ : G.EdgeLabeling (Fin k)} (hc : G.IsProperEdgeColoring φ) :
    G.edgeFinset.card ≤ k * (Fintype.card V / 2) := by
  classical
  have hfiber : ∀ a : Fin k, (φ.labelGraph a).edgeFinset.card ≤ Fintype.card V / 2 := fun a ↦ by
    have hdeg : ∀ v : V, (φ.labelGraph a).degree v ≤ 1 := fun v ↦ by
      rw [← (φ.labelGraph a).card_neighborFinset_eq_degree]
      exact Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
        rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hw₁ hw₂
        exact isProperEdgeColoring_iff_forall_adj.mp hc v w₁ w₂ hw₁.1 hw₂.1 (hw₁.2.trans hw₂.2.symm)
    have h2 : 2 * (φ.labelGraph a).edgeFinset.card ≤ Fintype.card V := by
      rw [← (φ.labelGraph a).sum_degrees_eq_twice_card_edges]
      exact (Finset.sum_le_sum fun v _ ↦ hdeg v).trans_eq (by simp)
    omega
  have hcov : G.edgeFinset ⊆ Finset.univ.biUnion fun a : Fin k ↦ (φ.labelGraph a).edgeFinset :=
    fun e he ↦ Finset.mem_biUnion.mpr ⟨φ ⟨e, G.mem_edgeFinset.mp he⟩, Finset.mem_univ _, by
      rw [mem_edgeFinset]; induction e using Sym2.ind with | _ u v =>
      exact (EdgeLabeling.labelGraph_adj u v).mpr ⟨G.mem_edgeSet.mp (G.mem_edgeFinset.mp he), rfl⟩⟩
  exact (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun a _ ↦ hfiber a).trans_eq (by simp)))

/-- Every overfull simple graph is of Class 2. -/
theorem IsOverfull.isClassTwo {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsOverfull) : G.IsClassTwo := by
  rw [isClassTwo_iff_not_colorable_lineGraph, colorable_lineGraph_iff_exists_isProperEdgeColoring]
  exact fun ⟨_, hφ⟩ ↦ (not_le_of_gt h) hφ.card_edgeFinset_le

end Overfull

/-! ### Index-critical edges and `Δ`-critical graphs -/

section Criticality

variable {V W : Type*}

/-- An edge `e` of `G` is *index-critical* if `e ∈ G.edgeSet` and deleting `e` strictly decreases
`G.chromaticIndex`. -/
def IsIndexCriticalEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ (G.deleteEdges {e}).chromaticIndex < G.chromaticIndex

lemma isIndexCriticalEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.IsIndexCriticalEdge e =
      (e ∈ G.edgeSet ∧ (G.deleteEdges {e}).chromaticIndex < G.chromaticIndex) := rfl

@[simp, grind =] theorem isIndexCriticalEdge_iff {G : SimpleGraph V} {e : Sym2 V} :
    G.IsIndexCriticalEdge e ↔
      e ∈ G.edgeSet ∧ (G.deleteEdges {e}).chromaticIndex < G.chromaticIndex := Iff.rfl

private def isoDeleteEdgesSingleton {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (e : Sym2 V) : G.deleteEdges {e} ≃g G'.deleteEdges {Sym2.map f e} where
  toEquiv := f.toEquiv
  map_rel_iff' {u v} := by
    simp only [deleteEdges_adj, Set.mem_singleton_iff]
    have hadj : G'.Adj (f.toEquiv u) (f.toEquiv v) ↔ G.Adj u v := f.map_rel_iff
    have hmap : s(f.toEquiv u, f.toEquiv v) = Sym2.map f e ↔ s(u, v) = e := by
      change Sym2.map f s(u, v) = Sym2.map f e ↔ s(u, v) = e
      exact (Sym2.map.injective f.injective).eq_iff
    rw [hadj, hmap]

/-- Graph isomorphisms preserve index-critical edges. -/
theorem Iso.isIndexCriticalEdge_iff {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    {e : Sym2 V} : G.IsIndexCriticalEdge e ↔ G'.IsIndexCriticalEdge (Sym2.map f e) := by
  rw [SimpleGraph.isIndexCriticalEdge_iff, SimpleGraph.isIndexCriticalEdge_iff,
    f.map_mem_edgeSet_iff, chromaticIndex_congr f,
    chromaticIndex_congr (isoDeleteEdgesSingleton f e)]

/-- In a finite Class 2 graph `G`, `G.IsIndexCriticalEdge e` iff `e ∈ G.edgeSet` and
`(G.deleteEdges {e}).lineGraph` is `G.maxDegree`-colorable. -/
theorem IsClassTwo.isIndexCriticalEdge_iff_colorable {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hc2 : G.IsClassTwo) {e : Sym2 V} :
    G.IsIndexCriticalEdge e ↔
      e ∈ G.edgeSet ∧ (G.deleteEdges {e}).lineGraph.Colorable G.maxDegree := by
  rw [isIndexCriticalEdge_iff, isClassTwo_iff.mp hc2, chromaticIndex_def,
    ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable]

/-- In a finite Class 2 graph `G`, a proper `G.maxDegree`-edge-coloring of `G.deleteEdges {e}`
for `e ∈ G.edgeSet` witnesses `G.IsIndexCriticalEdge e`. -/
theorem IsClassTwo.isIndexCriticalEdge_of_isProperEdgeColoring {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hc2 : G.IsClassTwo) {e : Sym2 V} (he : e ∈ G.edgeSet)
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) : G.IsIndexCriticalEdge e :=
  hc2.isIndexCriticalEdge_iff_colorable.mpr
    ⟨he, colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨φ, hφ⟩⟩

/-- A finite simple graph `G` is *`Δ`-critical* if `G` is of Class 2 and every proper subgraph
`H < ⊤` has `H.coe.chromaticIndex < G.maxDegree + 1`. -/
def IsDeltaCritical (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.IsClassTwo ∧ ∀ H : G.Subgraph, H < ⊤ → H.coe.chromaticIndex < G.maxDegree + 1

lemma isDeltaCritical_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.IsDeltaCritical =
      (G.IsClassTwo ∧ ∀ H : G.Subgraph, H < ⊤ → H.coe.chromaticIndex < G.maxDegree + 1) := rfl

@[grind =] theorem isDeltaCritical_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.IsDeltaCritical ↔
      G.IsClassTwo ∧ ∀ H : G.Subgraph, H < ⊤ → H.coe.chromaticIndex < G.maxDegree + 1 := Iff.rfl

/-- Every `Δ`-critical graph is of Class 2. -/
theorem IsDeltaCritical.isClassTwo {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : G.IsDeltaCritical) : G.IsClassTwo := h.1

private lemma IsDeltaCritical.of_iso {G : SimpleGraph V} {G' : SimpleGraph W} [Fintype V]
    [Fintype W] [DecidableRel G.Adj] [DecidableRel G'.Adj] (h : G.IsDeltaCritical) (f : G ≃g G') :
    G'.IsDeltaCritical := by
  refine ⟨f.isClassTwo_iff.mp h.1, fun H' hlt ↦ ?_⟩
  let H : G.Subgraph :=
    { verts := f ⁻¹' H'.verts, Adj := fun u v ↦ H'.Adj (f u) (f v),
      adj_sub := fun ha ↦ f.map_rel_iff.mp ha.adj_sub, edge_vert := fun ha ↦ ha.fst_mem,
      symm := ⟨fun _ _ ha ↦ ha.symm⟩ }
  let iso : H.coe ≃g H'.coe :=
    { toFun := fun x ↦ ⟨f x.val, x.property⟩, invFun := fun y ↦ ⟨f.symm y.val, by simp [H]⟩,
      left_inv := fun x ↦ Subtype.ext (f.left_inv x.val),
      right_inv := fun y ↦ Subtype.ext (f.right_inv y.val), map_rel_iff' := Iff.rfl }
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hlt.ne <| by
    ext x y
    · exact ⟨fun _ ↦ trivial, fun _ ↦ by simpa [H] using (show f.symm x ∈ H.verts by simp [htop])⟩
    · exact ⟨fun hxy ↦ hxy.adj_sub, fun hxy ↦ by
        simpa [H] using (show H.Adj (f.symm x) (f.symm y) by
          simpa [htop] using f.symm.map_rel_iff.mpr hxy)⟩
  rw [← chromaticIndex_congr iso, ← f.maxDegree_eq]; exact h.2 H hH_lt

/-- Graph isomorphisms preserve `SimpleGraph.IsDeltaCritical`. -/
theorem Iso.isDeltaCritical_iff {G : SimpleGraph V} {G' : SimpleGraph W} [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (f : G ≃g G') :
    G.IsDeltaCritical ↔ G'.IsDeltaCritical := ⟨fun h ↦ h.of_iso f, fun h ↦ h.of_iso f.symm⟩

/-- Every edge of a `Δ`-critical graph is index-critical. -/
theorem IsDeltaCritical.isIndexCriticalEdge {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : G.IsDeltaCritical) {e : Sym2 V} (he : e ∈ G.edgeSet) : G.IsIndexCriticalEdge e := by
  refine ⟨he, ?_⟩
  let H : G.Subgraph :=
    { verts := Set.univ, Adj := (G.deleteEdges {e}).Adj,
      adj_sub := fun ha ↦ (deleteEdges_adj.mp ha).1, edge_vert := fun _ ↦ trivial,
      symm := (G.deleteEdges {e}).symm }
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    induction e using Sym2.ind with | _ u v =>
    have hadj_top : (⊤ : G.Subgraph).Adj u v := by simpa using G.mem_edgeSet.mp he
    exact (deleteEdges_adj.mp (htop ▸ hadj_top : H.Adj u v)).2 (Set.mem_singleton _)
  let iso : G.deleteEdges {e} ≃g H.coe :=
    { toFun := fun x ↦ ⟨x, trivial⟩, invFun := Subtype.val, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  rw [chromaticIndex_congr iso, isClassTwo_iff.mp h.1]; exact h.2 H hH_lt

/-- A finite connected Class 2 graph is `Δ`-critical iff every edge is index-critical. -/
theorem Connected.isDeltaCritical_iff_forall_isIndexCriticalEdge {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hc2 : G.IsClassTwo) :
    G.IsDeltaCritical ↔ ∀ e ∈ G.edgeSet, G.IsIndexCriticalEdge e := by
  refine ⟨fun h _ he ↦ h.isIndexCriticalEdge he, fun hcrit ↦ ⟨hc2, fun H hH_lt ↦ ?_⟩⟩
  rw [← isClassTwo_iff.mp hc2]
  have step : ∀ {e : Sym2 V}, e ∈ G.edgeSet →
      (∀ x y : H.verts, H.coe.Adj x y → s(x.val, y.val) ≠ e) →
      H.coe.chromaticIndex < G.chromaticIndex := fun {e} he hne ↦
    (IsContained.chromaticIndex_mono ⟨Copy.mk
      ⟨Subtype.val, fun {x y} hxy ↦
        deleteEdges_adj.mpr ⟨(show H.Adj x.val y.val from hxy).adj_sub, hne x y hxy⟩⟩
      Subtype.val_injective⟩).trans_lt (hcrit e he).2
  by_cases hverts : ∀ v : V, v ∈ H.verts
  · have hex : ∃ u w : V, G.Adj u w ∧ ¬ H.Adj u w := by
      by_contra hno; push Not at hno; refine hH_lt.ne ?_
      ext x y; · simp [hverts x]
      · exact ⟨(·.adj_sub), fun ha ↦ hno x y ha⟩
    obtain ⟨u, w, huw, hnot_uw⟩ := hex
    refine step (G.mem_edgeSet.mpr huw) fun x y hxy heq ↦ hnot_uw ?_
    exact (Sym2.eq_iff.mp heq).elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hxy)
      (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hxy.symm)
  · push Not at hverts; obtain ⟨v, hv⟩ := hverts
    have : Nontrivial V :=
      Fintype.one_lt_card_iff_nontrivial.mp (by have := hc2.three_le_card; omega)
    obtain ⟨u, huv_ne⟩ := exists_ne v; obtain ⟨p⟩ := hconn.preconnected v u
    cases p with
    | nil => exact False.elim (huv_ne rfl)
    | @cons _ w _ hvw _ =>
      refine step (G.mem_edgeSet.mpr hvw) fun x y _ heq ↦ hv ?_
      rcases Sym2.mem_iff.mp (heq.symm ▸ Sym2.mem_mk_left v w) with rfl | rfl
      exacts [x.property, y.property]

end Criticality

/-! ### Missing colors, elementary sets, single-edge deletion degrees, and the Parity Lemma -/

namespace EdgeLabeling

section MissingColors

variable {V K : Type*} {G : SimpleGraph V}

/-- The set of colors *missing* at `v` under `φ : G.EdgeLabeling K`, i.e.,
`(φ.incidentColorSet v)ᶜ`. -/
def missingColorSet (φ : G.EdgeLabeling K) (v : V) : Set K := (φ.incidentColorSet v)ᶜ

lemma missingColorSet_def (φ : G.EdgeLabeling K) (v : V) :
    φ.missingColorSet v = (φ.incidentColorSet v)ᶜ := rfl

@[simp, grind =] theorem mem_missingColorSet_iff {φ : G.EdgeLabeling K} {v : V} {c : K} :
    c ∈ φ.missingColorSet v ↔ c ∉ φ.incidentColorSet v := Iff.rfl

/-- Decidability of membership in `EdgeLabeling.missingColorSet` on finite graphs. -/
instance instDecidableMemMissingColorSet [Fintype V] [DecidableRel G.Adj] [DecidableEq K]
    (φ : G.EdgeLabeling K) (v : V) (c : K) : Decidable (c ∈ φ.missingColorSet v) :=
  decidable_of_iff (¬ ∃ u : V, ∃ h : G.Adj v u, φ.get v u h = c)
    (mem_missingColorSet_iff.trans (not_congr mem_incidentColorSet_iff)).symm

/-- The union `⋃ v ∈ X, φ.missingColorSet v` of missing-color sets across `X : Set V`. -/
def missingColorUnion (φ : G.EdgeLabeling K) (X : Set V) : Set K := ⋃ v ∈ X, φ.missingColorSet v

lemma missingColorUnion_def (φ : G.EdgeLabeling K) (X : Set V) :
    φ.missingColorUnion X = ⋃ v ∈ X, φ.missingColorSet v := rfl

@[simp, grind =] theorem mem_missingColorUnion_iff {φ : G.EdgeLabeling K} {X : Set V} {c : K} :
    c ∈ φ.missingColorUnion X ↔ ∃ v ∈ X, c ∈ φ.missingColorSet v := by simp [missingColorUnion_def]

/-- A vertex set `X : Set V` is *elementary* under `φ` if `φ.missingColorSet` is pairwise disjoint
on `X`. -/
def IsElementary (φ : G.EdgeLabeling K) (X : Set V) : Prop := X.PairwiseDisjoint φ.missingColorSet

lemma isElementary_def (φ : G.EdgeLabeling K) (X : Set V) :
    φ.IsElementary X = X.PairwiseDisjoint φ.missingColorSet := rfl

@[grind =] theorem isElementary_iff {φ : G.EdgeLabeling K} {X : Set V} :
    φ.IsElementary X ↔ X.PairwiseDisjoint φ.missingColorSet := Iff.rfl

/-- For a finite `φ`-elementary set `X : Finset V` over a finite palette `K`,
`(φ.missingColorUnion X).ncard = ∑ v ∈ X, (φ.missingColorSet v).ncard`. -/
theorem ncard_missingColorUnion_eq_sum [Finite K] {φ : G.EdgeLabeling K} {X : Finset V}
    (hX : φ.IsElementary (X : Set V)) :
    (φ.missingColorUnion (X : Set V)).ncard = ∑ v ∈ X, (φ.missingColorSet v).ncard := by
  classical
  rw [missingColorUnion_def]
  induction X using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hs_elem : φ.IsElementary (s : Set V) :=
      hX.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdisj : Disjoint (φ.missingColorSet a) (⋃ v ∈ (s : Set V), φ.missingColorSet v) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hX (by simp) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun hab ↦ has (hab ▸ hb))
    rw [show (⋃ v ∈ (↑(insert a s) : Set V), φ.missingColorSet v) =
          φ.missingColorSet a ∪ ⋃ v ∈ (s : Set V), φ.missingColorSet v by simp,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Finset.sum_insert has,
      ih hs_elem]

end MissingColors

end EdgeLabeling

section ProperMissingAndParity

variable {V K : Type*}

private lemma ncard_incidentColorSet_eq_degree_at {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} (hc : G.IsProperEdgeColoring φ) (v : V) [Fintype (G.neighborSet v)] :
    (φ.incidentColorSet v).ncard = G.degree v := by
  let f : G.neighborSet v → K := fun u ↦ φ.get v u.val u.property
  have hrange : Set.range f = φ.incidentColorSet v := by
    ext c; simp [f, EdgeLabeling.mem_incidentColorSet_iff]
  have hinj : Function.Injective f := fun u₁ u₂ heq ↦
    Subtype.ext (isProperEdgeColoring_iff_forall_adj.mp hc v u₁.val u₂.val u₁.property u₂.property
        heq)
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    G.card_neighborSet_eq_degree]

/-- Under a proper `Fin k`-edge-coloring `φ`, every locally finite vertex has `G.degree v ≤ k`. -/
theorem IsProperEdgeColoring.degree_le {G : SimpleGraph V} {k : ℕ} {φ : G.EdgeLabeling (Fin k)}
    (hc : G.IsProperEdgeColoring φ) (v : V) [Fintype (G.neighborSet v)] : G.degree v ≤ k := by
  rw [← ncard_incidentColorSet_eq_degree_at hc v]
  simpa using Set.ncard_le_ncard (Set.subset_univ (φ.incidentColorSet v)) Set.finite_univ

/-- Under a proper `Fin k`-edge-coloring `φ`, `(φ.missingColorSet v).ncard = k - G.degree v`. -/
theorem IsProperEdgeColoring.ncard_missingColorSet_eq {G : SimpleGraph V} {k : ℕ}
    {φ : G.EdgeLabeling (Fin k)} (hc : G.IsProperEdgeColoring φ) (v : V)
    [Fintype (G.neighborSet v)] : (φ.missingColorSet v).ncard = k - G.degree v := by
  have hsum : (φ.incidentColorSet v).ncard + (φ.incidentColorSet v)ᶜ.ncard = k := by
    simpa using Set.ncard_add_ncard_compl (φ.incidentColorSet v)
  rw [EdgeLabeling.missingColorSet_def]; rw [ncard_incidentColorSet_eq_degree_at hc v] at hsum
  omega

/-- Deleting a single edge `s(a, b)` of `G` drops the degree of `a` by `1`. -/
theorem degree_deleteEdges_singleton_left {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    [Fintype (G.neighborSet a)] [Fintype ((G.deleteEdges {s(a, b)}).neighborSet a)] :
    (G.deleteEdges {s(a, b)}).degree a = G.degree a - 1 := by
  have hset : (G.deleteEdges {s(a, b)}).neighborSet a = G.neighborSet a \ {b} := by
    ext w; simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_sdiff]
    exact and_congr_right fun _ ↦ not_congr <| Sym2.eq_iff.trans
      ⟨fun h ↦ h.elim (·.2) (fun h2 ↦ False.elim ((G.ne_of_adj hab) h2.1)), fun h ↦ Or.inl ⟨rfl, h⟩⟩
  rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet, hset,
    Set.ncard_sdiff_singleton_of_mem hab]

/-- Deleting a single edge `s(a, b)` of `G` drops the degree of `b` by `1`. -/
theorem degree_deleteEdges_singleton_right {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    [Fintype (G.neighborSet b)] [Fintype ((G.deleteEdges {s(a, b)}).neighborSet b)] :
    (G.deleteEdges {s(a, b)}).degree b = G.degree b - 1 := by
  have hset : (G.deleteEdges {s(a, b)}).neighborSet b = G.neighborSet b \ {a} := by
    ext w; simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_sdiff]
    exact and_congr_right fun _ ↦ not_congr <| Sym2.eq_iff.trans
      ⟨fun h ↦ h.elim (fun h1 ↦ False.elim ((G.ne_of_adj hab.symm) h1.1)) (·.2),
        fun h ↦ Or.inr ⟨rfl, h⟩⟩
  rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet, hset,
    Set.ncard_sdiff_singleton_of_mem hab.symm]

/-- Deleting a single edge `s(a, b)` leaves the degree of every vertex `v ≠ a, b` unchanged. -/
theorem degree_deleteEdges_singleton_of_ne {G : SimpleGraph V} {a b v : V}
    (hva : v ≠ a) (hvb : v ≠ b) [Fintype (G.neighborSet v)]
    [Fintype ((G.deleteEdges {s(a, b)}).neighborSet v)] :
    (G.deleteEdges {s(a, b)}).degree v = G.degree v := by
  have hset : (G.deleteEdges {s(a, b)}).neighborSet v = G.neighborSet v := by
    ext w; simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact fun _ heq ↦ (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left v w)).elim hva hvb
  rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet, hset]

/-- **Parity Lemma (`Set.ncard` form).** Under any proper edge coloring `φ` of a finite graph `G`,
for every color `α`, `{v : V | α ∈ φ.missingColorSet v}.ncard ≡ Fintype.card V [MOD 2]`. -/
theorem IsProperEdgeColoring.ncard_missingColorSet_modeq_card [Fintype V] {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} (hc : G.IsProperEdgeColoring φ) (α : K) :
    {v : V | α ∈ φ.missingColorSet v}.ncard ≡ Fintype.card V [MOD 2] := by
  classical
  let S : Set V := {v : V | α ∈ φ.missingColorSet v}
  let M : G.Subgraph :=
    { verts := Sᶜ, Adj := fun u v ↦ (φ.labelGraph α).Adj u v,
      adj_sub := fun h ↦ ((EdgeLabeling.labelGraph_adj _ _).mp h).1,
      edge_vert := fun {u v} h ↦ by
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, EdgeLabeling.mem_missingColorSet_iff,
          Classical.not_not, EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj]; exact ⟨v, h⟩,
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  have hM : M.IsMatching := fun v hv ↦ by
    change v ∈ Sᶜ at hv
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, EdgeLabeling.mem_missingColorSet_iff,
      Classical.not_not] at hv
    obtain ⟨w, hw⟩ := EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mp hv
    refine ⟨w, hw, fun w' hw' ↦ ?_⟩
    obtain ⟨hadj₁, hcol₁⟩ := (EdgeLabeling.labelGraph_adj v w').mp hw'
    obtain ⟨hadj₂, hcol₂⟩ := (EdgeLabeling.labelGraph_adj v w).mp hw
    exact isProperEdgeColoring_iff_forall_adj.mp hc v w' w hadj₁ hadj₂ (hcol₁.trans hcol₂.symm)
  have heven : Even Sᶜ.ncard := by
    change Even M.verts.ncard; rw [Set.ncard_eq_toFinset_card' M.verts]; exact hM.even_card
  obtain ⟨m, hm⟩ := heven
  have hcompl : S.ncard + Sᶜ.ncard = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S
  change S.ncard % 2 = Fintype.card V % 2; omega

/-- **Parity Lemma (`Finset.filter` form).** Under any proper edge coloring `φ` of a finite graph
`G`, `(Finset.univ.filter fun v ↦ α ∈ φ.missingColorSet v).card ≡ Fintype.card V [MOD 2]`. -/
theorem IsProperEdgeColoring.card_filter_missingColorSet_modeq_card [Fintype V] {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} (hc : G.IsProperEdgeColoring φ) (α : K)
    [DecidablePred fun v : V ↦ α ∈ φ.missingColorSet v] :
    (Finset.univ.filter fun v ↦ α ∈ φ.missingColorSet v).card ≡ Fintype.card V [MOD 2] := by
  have heq : (Finset.univ.filter fun v : V ↦ α ∈ φ.missingColorSet v).card =
      {v : V | α ∈ φ.missingColorSet v}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [heq]; exact hc.ncard_missingColorSet_modeq_card α

/-- Every finite `Δ`-regular Class 1 simple graph with `1 ≤ Δ` has an even number of vertices. -/
theorem IsClassOne.even_card_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hc1 : G.IsClassOne) (hreg : G.IsRegularOfDegree Δ)
    (hΔ : 1 ≤ Δ) : Even (Fintype.card V) := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr =>
    obtain ⟨φ, hφ⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
      (hreg.maxDegree_eq ▸ isClassOne_iff_colorable_lineGraph.mp hc1)
    let α : Fin Δ := ⟨0, hΔ⟩
    have hemp : {v : V | α ∈ φ.missingColorSet v} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hmem
      have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨α, hmem⟩
      have hzero : (φ.missingColorSet v).ncard = 0 := by
        rw [hφ.ncard_missingColorSet_eq v, hreg v, Nat.sub_self]
      omega
    have hmod := hφ.ncard_missingColorSet_modeq_card α
    rw [hemp, Set.ncard_empty, Nat.ModEq] at hmod; exact Nat.even_iff.mpr hmod.symm

end ProperMissingAndParity

/-! ### Extended vertex-to-pair shortest-path distance -/

section EdistToSetPair

variable {V : Type*}

/-- The extended distance from `u` to `{a, b}` equals `min (G.edist u a) (G.edist u b)`. -/
@[simp]
theorem edistToSet_pair (G : SimpleGraph V) (u a b : V) :
    G.edistToSet u {a, b} = min (G.edist u a) (G.edist u b) := by
  rw [edistToSet_def, iInf_insert, iInf_singleton]

/-- In a connected simple graph `G`, the extended distance `G.edistToSet u {a, b}` equals the cast
of `min (G.dist u a) (G.dist u b)` into `ℕ∞`. -/
theorem Connected.edistToSet_pair_eq_natCast_min_dist {G : SimpleGraph V} (hconn : G.Connected)
    (u a b : V) : G.edistToSet u {a, b} = (min (G.dist u a) (G.dist u b) : ℕ∞) := by
  rw [edistToSet_pair, ← (hconn u a).coe_dist_eq_edist, ← (hconn u b).coe_dist_eq_edist]

private lemma two_le_edist_iff {G : SimpleGraph V} {x y : V} :
    (2 : ℕ∞) ≤ G.edist x y ↔ x ≠ y ∧ ¬ G.Adj x y := by
  rw [ne_eq, ← edist_eq_zero_iff, ← edist_eq_one_iff_adj]
  cases h : G.edist x y with
  | top => simp
  | coe n =>
    rw [Nat.cast_eq_zero, Nat.cast_eq_one, Nat.ofNat_le_cast]
    omega

private lemma exists_two_step_of_edist_eq_two {G : SimpleGraph V} {x y : V}
    (h : G.edist x y = 2) : ∃ u, G.Adj y u ∧ G.Adj u x := by
  have hyx : G.edist y x = 2 := by rw [edist_comm, h]
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (by rw [hyx]; simp)
  have hplen : p.length = 2 := Nat.cast_injective (hp.trans hyx)
  cases p with
  | nil => simp at hplen
  | @cons _ u _ hyu q =>
    cases q with
    | nil => simp at hplen
    | @cons _ w _ huw r =>
      cases r with
      | nil => exact ⟨u, hyu, huw⟩
      | cons _ _ => simp at hplen

private lemma edist_le_two_of_two_step {G : SimpleGraph V} {x y u : V}
    (hyu : G.Adj y u) (hux : G.Adj u x) : G.edist x y ≤ 2 :=
  (Walk.cons hux.symm (Walk.cons hyu.symm .nil)).edist_le

/-- Exact characterization of vertex-to-pair extended distance `2`: `G.edistToSet x {a, b} = 2`
holds if and only if `x` is distinct from and non-adjacent to both `a` and `b`, and has a two-step
walk to `b` or to `a`. -/
theorem edistToSet_pair_eq_two_iff {G : SimpleGraph V} {x a b : V} :
    G.edistToSet x {a, b} = 2 ↔
      x ≠ a ∧ x ≠ b ∧ ¬ G.Adj x a ∧ ¬ G.Adj x b ∧
        ((∃ u, G.Adj b u ∧ G.Adj u x) ∨ (∃ u, G.Adj a u ∧ G.Adj u x)) := by
  rw [edistToSet_pair]
  constructor
  · intro hmin
    obtain ⟨h2a, h2b⟩ := le_min_iff.mp (hmin.symm.le : (2 : ℕ∞) ≤ _)
    obtain ⟨hxa, hnadj_xa⟩ := two_le_edist_iff.mp h2a
    obtain ⟨hxb, hnadj_xb⟩ := two_le_edist_iff.mp h2b
    refine ⟨hxa, hxb, hnadj_xa, hnadj_xb, ?_⟩
    rcases min_choice (G.edist x a) (G.edist x b) with h_eq | h_eq
    · exact Or.inr (exists_two_step_of_edist_eq_two (h_eq ▸ hmin))
    · exact Or.inl (exists_two_step_of_edist_eq_two (h_eq ▸ hmin))
  · rintro ⟨hxa, hxb, hnadj_xa, hnadj_xb, hstep⟩
    refine le_antisymm ?_ (le_min (two_le_edist_iff.mpr ⟨hxa, hnadj_xa⟩)
      (two_le_edist_iff.mpr ⟨hxb, hnadj_xb⟩))
    rcases hstep with ⟨u, hbu, hux⟩ | ⟨u, hau, hux⟩
    · exact (min_le_right _ _).trans (edist_le_two_of_two_step hbu hux)
    · exact (min_le_left _ _).trans (edist_le_two_of_two_step hau hux)

end EdistToSetPair

/-! ### Vertex splitting and the Hilton--Zhao Conjecture -/

section VertexSplitting

variable {V V₁ V₂ W W₁ W₂ : Type*}

/-- Adjacency relation on `Option V` splitting `v : V` into `none` (`v₁`) and `some v` (`v₂`)
joined by an edge, sending `N₁ \ {v}` to `none` and `N₂ \ {v}` to `some v`. -/
@[simp]
def vertexSplitAdj (G : SimpleGraph V) (v : V) (N₁ N₂ : Set V) : Option V → Option V → Prop
  | none, none => False
  | none, some w | some w, none => w = v ∨ (w ≠ v ∧ w ∈ N₁)
  | some w₁, some w₂ => (w₁ = v ∧ w₂ ≠ v ∧ w₂ ∈ N₂) ∨ (w₂ = v ∧ w₁ ≠ v ∧ w₁ ∈ N₂) ∨
      (w₁ ≠ v ∧ w₂ ≠ v ∧ G.Adj w₁ w₂)

lemma vertexSplitAdj_def (G : SimpleGraph V) (v : V) (N₁ N₂ : Set V) (x y : Option V) :
    G.vertexSplitAdj v N₁ N₂ x y = match x, y with
      | none, none => False
      | none, some w | some w, none => w = v ∨ (w ≠ v ∧ w ∈ N₁)
      | some w₁, some w₂ => (w₁ = v ∧ w₂ ≠ v ∧ w₂ ∈ N₂) ∨ (w₂ = v ∧ w₁ ≠ v ∧ w₁ ∈ N₂) ∨
          (w₁ ≠ v ∧ w₂ ≠ v ∧ G.Adj w₁ w₂) := rfl

/-- The simple graph on `Option V` obtained from `G` by splitting `v` into `none` and `some v`
along `N₁` and `N₂` and adding the edge `s(none, some v)`. -/
def vertexSplitGraph (G : SimpleGraph V) (v : V) (N₁ N₂ : Set V) : SimpleGraph (Option V) where
  Adj := G.vertexSplitAdj v N₁ N₂
  symm := ⟨fun {x y} h ↦ by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · rcases h with h | h | ⟨h₁, h₂, ha⟩
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr ⟨h₂, h₁, ha.symm⟩)]⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | none => exact h
    | some w =>
      rcases h with ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, _⟩ | ⟨_, _, ha⟩
      exacts [h₂ h₁, h₂ h₁, G.loopless.irrefl w ha]⟩

lemma vertexSplitGraph_def (G : SimpleGraph V) (v : V) (N₁ N₂ : Set V) :
    (G.vertexSplitGraph v N₁ N₂).Adj = G.vertexSplitAdj v N₁ N₂ := rfl

@[simp, grind =] theorem vertexSplitGraph_adj (G : SimpleGraph V) (v : V) (N₁ N₂ : Set V)
    (x y : Option V) :
    (G.vertexSplitGraph v N₁ N₂).Adj x y ↔ G.vertexSplitAdj v N₁ N₂ x y := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.vertexSplitGraph`. -/
instance instDecidableRelVertexSplitGraphAdj (G : SimpleGraph V) (v : V) (N₁ N₂ : Set V)
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ N₁)] [DecidablePred (· ∈ N₂)] :
    DecidableRel (G.vertexSplitGraph v N₁ N₂).Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp [vertexSplitGraph, vertexSplitAdj] <;> infer_instance

/-- `(N₁, N₂)` is a valid *vertex-splitting partition* at `v` in `G` if `N₁` and `N₂` are nonempty,
disjoint, and partition `G.neighborSet v`. -/
def IsVertexSplitAt (G : SimpleGraph V) (v : V) (N₁ N₂ : Set V) : Prop :=
  N₁.Nonempty ∧ N₂.Nonempty ∧ Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = G.neighborSet v

lemma isVertexSplitAt_def (G : SimpleGraph V) (v : V) (N₁ N₂ : Set V) :
    G.IsVertexSplitAt v N₁ N₂ =
      (N₁.Nonempty ∧ N₂.Nonempty ∧ Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = G.neighborSet v) := rfl

@[simp, grind =] theorem isVertexSplitAt_iff {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V} :
    G.IsVertexSplitAt v N₁ N₂ ↔
      N₁.Nonempty ∧ N₂.Nonempty ∧ Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = G.neighborSet v := Iff.rfl

/-- `G'` is obtained from `G` by *vertex splitting* if `G'` is isomorphic to
`G.vertexSplitGraph v N₁ N₂` for some valid partition `G.IsVertexSplitAt v N₁ N₂`. -/
def IsVertexSplit (G : SimpleGraph V) (G' : SimpleGraph W) : Prop :=
  ∃ v N₁ N₂, G.IsVertexSplitAt v N₁ N₂ ∧ Nonempty (G' ≃g G.vertexSplitGraph v N₁ N₂)

lemma isVertexSplit_def (G : SimpleGraph V) (G' : SimpleGraph W) :
    G.IsVertexSplit G' =
      (∃ v N₁ N₂, G.IsVertexSplitAt v N₁ N₂ ∧ Nonempty (G' ≃g G.vertexSplitGraph v N₁ N₂)) := rfl

@[grind =] theorem isVertexSplit_iff {G : SimpleGraph V} {G' : SimpleGraph W} :
    G.IsVertexSplit G' ↔
      ∃ v N₁ N₂, G.IsVertexSplitAt v N₁ N₂ ∧ Nonempty (G' ≃g G.vertexSplitGraph v N₁ N₂) := Iff.rfl

/-- Every valid partition `G.IsVertexSplitAt v N₁ N₂` makes `G.vertexSplitGraph v N₁ N₂` a vertex
split of `G`. -/
theorem IsVertexSplitAt.isVertexSplit_vertexSplitGraph {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) : G.IsVertexSplit (G.vertexSplitGraph v N₁ N₂) :=
  ⟨v, N₁, N₂, h, ⟨Iso.refl⟩⟩

/-- `SimpleGraph.IsVertexSplit` is invariant under isomorphism of the target graph. -/
theorem IsVertexSplit.of_iso_right {G : SimpleGraph V} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (h : G.IsVertexSplit G₁) (e : G₁ ≃g G₂) : G.IsVertexSplit G₂ :=
  let ⟨v, N₁, N₂, hsplit, ⟨iso⟩⟩ := h; ⟨v, N₁, N₂, hsplit, ⟨e.symm.trans iso⟩⟩

/-- `SimpleGraph.IsVertexSplit` is invariant under isomorphism of the source graph. -/
theorem IsVertexSplit.of_iso_left {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G' : SimpleGraph W}
    (h : G₁.IsVertexSplit G') (e : G₁ ≃g G₂) : G₂.IsVertexSplit G' := by
  obtain ⟨v, N₁, N₂, ⟨h1, h2, hdisj, hunion⟩, ⟨iso⟩⟩ := h
  refine ⟨e v, e '' N₁, e '' N₂, ⟨h1.image e, h2.image e, Set.disjoint_image_of_injective
    e.injective hdisj, ?_⟩, ⟨iso.trans ?_⟩⟩
  · ext y; simp only [Set.mem_union, Set.mem_image, mem_neighborSet]
    refine ⟨fun hy ↦ ?_, fun hadj ↦ ?_⟩
    · rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
        exact e.map_rel_iff.mpr (by rw [← mem_neighborSet, ← hunion]; simp [hx])
    · have hx : e.symm y ∈ N₁ ∪ N₂ := by
        rw [hunion, mem_neighborSet]; simpa [e.left_inv v] using e.symm.map_rel_iff.mpr hadj
      exact hx.elim (fun hx ↦ Or.inl ⟨e.symm y, hx, e.right_inv y⟩)
        (fun hx ↦ Or.inr ⟨e.symm y, hx, e.right_inv y⟩)
  · refine { toEquiv := Equiv.optionCongr e.toEquiv, map_rel_iff' := fun {x y} ↦ ?_ }
    have hm : ∀ (S : Set V₁) (w : V₁), e w ∈ e '' S ↔ w ∈ S := fun S w ↦
      ⟨fun ⟨z, hz, heq⟩ ↦ e.injective heq ▸ hz, fun hw ↦ ⟨w, hw, rfl⟩⟩
    cases x <;> cases y <;> simp [e.injective.eq_iff, hm, e.map_rel_iff]

private lemma IsVertexSplitAt.adj_of_mem_left {G : SimpleGraph V} {v w : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) (hw : w ∈ N₁) : G.Adj v w := by
  change w ∈ G.neighborSet v; rw [← h.2.2.2]; exact Or.inl hw

private lemma IsVertexSplitAt.adj_of_mem_right {G : SimpleGraph V} {v w : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) (hw : w ∈ N₂) : G.Adj v w := by
  change w ∈ G.neighborSet v; rw [← h.2.2.2]; exact Or.inr hw

private lemma IsVertexSplitAt.not_mem_left {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) : v ∉ N₁ := fun hv ↦ G.loopless.irrefl v (h.adj_of_mem_left hv)

private lemma IsVertexSplitAt.not_mem_right {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) : v ∉ N₂ := fun hv ↦ G.loopless.irrefl v (h.adj_of_mem_right hv)

private lemma IsVertexSplitAt.neighborSet_none {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) :
    (G.vertexSplitGraph v N₁ N₂).neighborSet none = insert (some v) (some '' N₁) := by
  ext (_ | w); · simp
  simp only [mem_neighborSet, vertexSplitGraph_adj, vertexSplitAdj, Set.mem_insert_iff,
    Option.some.injEq, Set.mem_image]
  exact ⟨fun hw ↦ hw.elim Or.inl (fun ⟨_, hw1⟩ ↦ Or.inr ⟨w, hw1, rfl⟩),
    fun hw ↦ hw.elim Or.inl (fun ⟨u, hu, heq⟩ ↦ heq ▸ Or.inr ⟨fun hv ↦ h.not_mem_left (hv ▸ hu),
      hu⟩)⟩

private lemma IsVertexSplitAt.neighborSet_some_self {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) :
    (G.vertexSplitGraph v N₁ N₂).neighborSet (some v) = insert none (some '' N₂) := by
  ext (_ | w); · simp
  simp only [mem_neighborSet, vertexSplitGraph_adj, vertexSplitAdj, true_and, Set.mem_insert_iff,
    reduceCtorEq, Set.mem_image, Option.some.injEq, false_or]
  exact ⟨fun hw ↦ hw.elim (fun ⟨_, hw2⟩ ↦ ⟨w, hw2, rfl⟩)
      (fun h' ↦ h'.elim (fun ⟨_, hvv, _⟩ ↦ False.elim (hvv rfl))
        (fun ⟨hvv, _, _⟩ ↦ False.elim (hvv rfl))),
    fun ⟨u, hu, heq⟩ ↦ heq ▸ Or.inl ⟨fun huv ↦ h.not_mem_right (huv ▸ hu), hu⟩⟩

private lemma IsVertexSplitAt.ncard_neighborSet_some_of_ne [Finite V] {G : SimpleGraph V}
    {v w : V} {N₁ N₂ : Set V} (h : G.IsVertexSplitAt v N₁ N₂) (hw : w ≠ v) :
    ((G.vertexSplitGraph v N₁ N₂).neighborSet (some w)).ncard = (G.neighborSet w).ncard := by
  by_cases hw1 : w ∈ N₁
  · have hw2 : w ∉ N₂ := Set.disjoint_left.mp h.2.2.1 hw1
    have hv_mem : v ∈ G.neighborSet w := (h.adj_of_mem_left hw1).symm
    have hset : (G.vertexSplitGraph v N₁ N₂).neighborSet (some w) =
        insert none (some '' (G.neighborSet w \ {v})) := by
      ext (_ | u); · simp [hw, hw1]
      simp only [mem_neighborSet, vertexSplitGraph_adj, vertexSplitAdj, Set.mem_insert_iff,
        reduceCtorEq, Set.mem_image, Option.some.injEq, false_or, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨fun hu ↦ hu.elim (fun ⟨rfl, _⟩ ↦ False.elim (hw rfl)) fun h' ↦
          h'.elim (fun ⟨_, _, hm2⟩ ↦ False.elim (hw2 hm2)) fun ⟨_, huv, ha⟩ ↦ ⟨u, ⟨ha, huv⟩, rfl⟩,
        fun ⟨z, ⟨ha, hzv⟩, heq⟩ ↦ heq ▸ Or.inr (Or.inr ⟨hw, hzv, ha⟩)⟩
    rw [hset, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Option.some_injective V),
      Set.ncard_sdiff_singleton_of_mem hv_mem]
    have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_mem⟩; omega
  · have hset : (G.vertexSplitGraph v N₁ N₂).neighborSet (some w) = some '' G.neighborSet w := by
      ext (_ | u); · simp [hw, hw1]
      simp only [mem_neighborSet, vertexSplitGraph_adj, vertexSplitAdj, Set.mem_image,
        Option.some.injEq]
      refine ⟨fun hu ↦ hu.elim (fun ⟨rfl, _⟩ ↦ False.elim (hw rfl)) fun h' ↦
          h'.elim (fun ⟨rfl, _, hw2⟩ ↦ ⟨u, (h.adj_of_mem_right hw2).symm, rfl⟩)
            fun ⟨_, _, ha⟩ ↦ ⟨u, ha, rfl⟩, fun ⟨z, ha, heq⟩ ↦ heq ▸ ?_⟩
      by_cases hzv : z = v
      · subst hzv; have hw_mem : w ∈ G.neighborSet z := ha.symm; rw [← h.2.2.2] at hw_mem
        exact Or.inr (Or.inl ⟨rfl, hw, hw_mem.resolve_left hw1⟩)
      · exact Or.inr (Or.inr ⟨hw, hzv, ha⟩)
    rw [hset, Set.ncard_image_of_injective _ (Option.some_injective V)]

private def vertexSplitProj (v : V) : Option V → V | none => v | some x => x

private lemma vertexSplitDelete_adj_proj {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) {x y : Option V}
    (hxy : ((G.vertexSplitGraph v N₁ N₂).deleteEdges {s(none, some v)}).Adj x y) :
    G.Adj (vertexSplitProj v x) (vertexSplitProj v y) := by
  obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hxy; rw [Set.mem_singleton_iff] at hne
  cases x <;> cases y
  · exact False.elim hadj
  · exact hadj.elim (fun heq ↦ False.elim (hne (by subst heq; rfl)))
      (fun ⟨_, hw1⟩ ↦ h.adj_of_mem_left hw1)
  · exact hadj.elim (fun heq ↦ False.elim (hne (by subst heq; exact Sym2.eq_swap)))
      (fun ⟨_, hw1⟩ ↦ (h.adj_of_mem_left hw1).symm)
  · exact hadj.elim (fun ⟨rfl, _, hw2⟩ ↦ h.adj_of_mem_right hw2) fun h' ↦
      h'.elim (fun ⟨rfl, _, hw2⟩ ↦ (h.adj_of_mem_right hw2).symm) (·.2.2)

private def vertexSplitDeleteHom {G : SimpleGraph V} {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) :
    ((G.vertexSplitGraph v N₁ N₂).deleteEdges {s(none, some v)}).lineGraph →g G.lineGraph where
  toFun e := ⟨Sym2.map (vertexSplitProj v) e.val, by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y =>
    exact vertexSplitDelete_adj_proj h he⟩
  map_rel' {e₁ e₂} hadj := by
    obtain ⟨hne, z, hz₁, hz₂⟩ := lineGraph_adj_iff_exists.mp hadj
    rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
    obtain ⟨y₁, rfl⟩ := Sym2.mem_iff_exists.mp hz₁; obtain ⟨y₂, rfl⟩ := Sym2.mem_iff_exists.mp hz₂
    have hy_ne : y₁ ≠ y₂ := fun heq ↦ hne (Subtype.ext (by simp [heq]))
    refine lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ ?_, vertexSplitProj v z, by simp, by simp⟩
    have hsym : s(vertexSplitProj v z, vertexSplitProj v y₁) =
        s(vertexSplitProj v z, vertexSplitProj v y₂) := by simpa using congrArg Subtype.val heq
    have hproj_eq : vertexSplitProj v y₁ = vertexSplitProj v y₂ := (Sym2.eq_iff.mp hsym).elim (·.2)
      fun ⟨h1, _⟩ ↦ False.elim ((G.ne_of_adj (vertexSplitDelete_adj_proj h he₂)) h1)
    have hboth : ((G.vertexSplitGraph v N₁ N₂).deleteEdges {s(none, some v)}).Adj z none ∧
        ((G.vertexSplitGraph v N₁ N₂).deleteEdges {s(none, some v)}).Adj z (some v) := by
      cases y₁ <;> cases y₂
      · exact False.elim (hy_ne rfl)
      · exact ⟨he₁, congrArg some hproj_eq ▸ he₂⟩
      · exact ⟨he₂, congrArg some hproj_eq.symm ▸ he₁⟩
      · exact False.elim (hy_ne (congrArg some hproj_eq))
    obtain ⟨⟨hzn, hne_n⟩, ⟨hzv, _⟩⟩ :=
      And.intro (deleteEdges_adj.mp hboth.1) (deleteEdges_adj.mp hboth.2)
    cases z with
    | none => exact hzn
    | some w =>
      have hwv : w ≠ v := fun hwv ↦ by
        subst hwv; exact hne_n (Set.mem_singleton_iff.mpr Sym2.eq_swap)
      have hw1 : w ∈ N₁ := (hzn.resolve_left hwv).2
      have hw2 : w ∈ N₂ := hzv.elim (fun ⟨rfl, _⟩ ↦ False.elim (hwv rfl)) fun h' ↦
        h'.elim (·.2.2) fun ⟨_, hvv, _⟩ ↦ False.elim (hvv rfl)
      exact Set.disjoint_left.mp h.2.2.1 hw1 hw2

/-- Vertex splitting increases the number of vertices of a finite graph by `1`. -/
theorem IsVertexSplit.card_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (hsplit : G.IsVertexSplit G') : Fintype.card W = Fintype.card V + 1 := by
  obtain ⟨_, _, _, _, ⟨iso⟩⟩ := hsplit; rw [Fintype.card_congr iso.toEquiv, Fintype.card_option]

/-- Vertex splitting preserves graph connectedness. -/
theorem IsVertexSplit.connected {G : SimpleGraph V} {G' : SimpleGraph W}
    (hsplit : G.IsVertexSplit G') (hconn : G.Connected) : G'.Connected := by
  obtain ⟨v, N₁, N₂, h, ⟨iso⟩⟩ := hsplit
  let Gs := G.vertexSplitGraph v N₁ N₂
  have hv_lift : ∀ {y : V}, G.Adj v y → Gs.Reachable (some v) (some y) := fun {y} hvy ↦ by
    have hy_ne : y ≠ v := (G.ne_of_adj hvy).symm
    rcases (h.2.2.2.symm ▸ hvy : y ∈ N₁ ∪ N₂) with hy1 | hy2
    · exact (Adj.reachable (show Gs.Adj (some v) none from Or.inl rfl)).trans
        (Adj.reachable (show Gs.Adj none (some y) from Or.inr ⟨hy_ne, hy1⟩))
    · exact Adj.reachable (show Gs.Adj (some v) (some y) from Or.inl ⟨rfl, hy_ne, hy2⟩)
  have hadj_lift : ∀ {x y : V}, G.Adj x y → Gs.Reachable (some x) (some y) := fun {x y} hxy ↦ by
    by_cases hxv : x = v; · exact hxv ▸ hv_lift (hxv ▸ hxy)
    by_cases hyv : y = v; · exact (hyv ▸ hv_lift (hyv ▸ hxy.symm)).symm
    exact Adj.reachable (show Gs.Adj (some x) (some y) from Or.inr (Or.inr ⟨hxv, hyv, hxy⟩))
  have hwalk : ∀ {x y : V}, G.Walk x y → Gs.Reachable (some x) (some y) := by
    intro x y p; induction p with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (hadj_lift hadj).trans ih
  have hreach : ∀ x : Option V, Gs.Reachable (some v) x := fun
    | none => Adj.reachable (show Gs.Adj (some v) none from Or.inl rfl)
    | some u => let ⟨p⟩ := hconn.preconnected v u; hwalk p
  exact ({ preconnected := fun x y ↦ (hreach x).symm.trans (hreach y),
           nonempty := ⟨none⟩ } : Gs.Connected).map iso.symm.toHom iso.symm.surjective

/-- Vertex splitting reflects graph connectedness. -/
theorem IsVertexSplit.connected_of_connected {G : SimpleGraph V} {G' : SimpleGraph W}
    (hsplit : G.IsVertexSplit G') (hconn' : G'.Connected) : G.Connected := by
  obtain ⟨v, N₁, N₂, h, ⟨iso⟩⟩ := hsplit
  let Gs := G.vertexSplitGraph v N₁ N₂
  have hconnGs : Gs.Connected := hconn'.map iso.toHom iso.surjective
  have hadj_proj : ∀ {x y : Option V}, Gs.Adj x y →
      G.Reachable (vertexSplitProj v x) (vertexSplitProj v y) := fun {x y} hadj ↦ by
    by_cases heq : s(x, y) = s(none, some v)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Reachable.refl v
    · exact (vertexSplitDelete_adj_proj h (deleteEdges_adj.mpr ⟨hadj, heq⟩)).reachable
  have hwalk_proj : ∀ {x y : Option V}, Gs.Walk x y →
      G.Reachable (vertexSplitProj v x) (vertexSplitProj v y) := by
    intro x y p; induction p with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (hadj_proj hadj).trans ih
  exact { preconnected := fun x y ↦
            let ⟨p⟩ := hconnGs.preconnected (some x) (some y); hwalk_proj p
          nonempty := ⟨v⟩ }

/-- A vertex-split graph `G'` is connected if and only if `G` is connected. -/
theorem IsVertexSplit.connected_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (hsplit : G.IsVertexSplit G') : G'.Connected ↔ G.Connected :=
  ⟨hsplit.connected_of_connected, hsplit.connected⟩

/-- Every nonempty finite `Δ`-regular simple graph with `Fintype.card V ≤ 2 * Δ + 1` is
connected. -/
theorem connected_of_isRegularOfDegree_of_two_mul_ge {G : SimpleGraph V} [Fintype V] [Nonempty V]
    [DecidableRel G.Adj] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    (hcard : Fintype.card V ≤ 2 * Δ + 1) : G.Connected := by
  classical
  refine ⟨fun u w ↦ ?_⟩
  by_cases huw : u = w; · exact huw ▸ Reachable.refl u
  by_cases hadj : G.Adj u w; · exact hadj.reachable
  have hsdiff : (Finset.univ \ ({u, w} : Finset V)).card + 2 = Fintype.card V := by
    rw [← Finset.card_pair huw]
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, w} : Finset V))
  have hsub : G.neighborFinset u ∪ G.neighborFinset w ⊆ Finset.univ \ {u, w} := fun z hz ↦ by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨Finset.mem_univ z, ?_⟩
    rcases Finset.mem_union.mp hz with hzu | hzw
    · rw [mem_neighborFinset] at hzu
      exact fun h ↦ h.elim (fun h1 ↦ G.loopless.irrefl u (h1 ▸ hzu)) fun h2 ↦ hadj (h2 ▸ hzu)
    · rw [mem_neighborFinset] at hzw
      exact fun h ↦ h.elim (fun h1 ↦ hadj (h1 ▸ hzw).symm) fun h2 ↦ G.loopless.irrefl w (h2 ▸ hzw)
  have hnot_disj : ¬ Disjoint (G.neighborFinset u) (G.neighborFinset w) := fun hdisj ↦ by
    have hunion : (G.neighborFinset u ∪ G.neighborFinset w).card = 2 * Δ := by
      rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree, hreg u, hreg w]; ring
    have := Finset.card_le_card hsub; omega
  obtain ⟨z, hzu, hzw⟩ := Finset.not_disjoint_iff.mp hnot_disj
  exact ((G.mem_neighborFinset u z).mp hzu).reachable.trans
    ((G.mem_neighborFinset w z).mp hzw).symm.reachable

/-- If a locally finite `Δ`-regular graph `G` admits a vertex split, then `2 ≤ Δ`. -/
theorem IsVertexSplit.two_le_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    {G' : SimpleGraph W} {Δ : ℕ} (hsplit : G.IsVertexSplit G') (hreg : G.IsRegularOfDegree Δ) :
    2 ≤ Δ := by
  obtain ⟨v, N₁, N₂, ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, hdisj, hunion⟩, _⟩ := hsplit
  have hne : u₁ ≠ u₂ := fun heq ↦ Set.disjoint_left.mp hdisj hu₁ (heq ▸ hu₂)
  have hsub : ({u₁, u₂} : Set V) ⊆ G.neighborSet v := fun x hx ↦ by
    rw [← hunion]; exact (Set.mem_insert_iff.mp hx).elim (· ▸ Or.inl hu₁)
      (fun h ↦ Set.mem_singleton_iff.mp h ▸ Or.inr hu₂)
  rw [← hreg v, degree_eq_ncard_neighborSet, ← Set.ncard_pair hne]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- If a finite `Δ`-regular Class 1 graph `G` admits a vertex split, then `Fintype.card V` is
even. -/
theorem IsVertexSplit.even_card_of_isRegularOfDegree_of_isClassOne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {G' : SimpleGraph W} {Δ : ℕ} (hsplit : G.IsVertexSplit G')
    (hreg : G.IsRegularOfDegree Δ) (hc1 : G.IsClassOne) : Even (Fintype.card V) :=
  hc1.even_card_of_isRegularOfDegree hreg
    (Nat.le_trans (by decide) (hsplit.two_le_of_isRegularOfDegree hreg))

/-- If a finite `Δ`-regular Class 1 graph `G` admits a vertex split, then `4 ≤ Fintype.card V`. -/
theorem IsVertexSplit.four_le_card_of_isRegularOfDegree_of_isClassOne [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph W} {Δ : ℕ}
    (hsplit : G.IsVertexSplit G') (hreg : G.IsRegularOfDegree Δ) (hc1 : G.IsClassOne) :
    4 ≤ Fintype.card V := by
  obtain ⟨m, hm⟩ := hsplit.even_card_of_isRegularOfDegree_of_isClassOne hreg hc1
  have hΔ2 : 2 ≤ Δ := hsplit.two_le_of_isRegularOfDegree hreg
  obtain ⟨v, _, _, _, _⟩ := hsplit
  have hlt : Δ < Fintype.card V := hreg v ▸ G.degree_lt_card_verts v
  omega

/-- If a finite `Δ`-regular Class 1 graph `G` admits a vertex split `G'`, then `Fintype.card W` is
odd. -/
theorem IsVertexSplit.odd_card_of_isRegularOfDegree_of_isClassOne [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph W} {Δ : ℕ}
    (hsplit : G.IsVertexSplit G') (hreg : G.IsRegularOfDegree Δ) (hc1 : G.IsClassOne) :
    Odd (Fintype.card W) := by
  obtain ⟨m, hm⟩ := hsplit.even_card_of_isRegularOfDegree_of_isClassOne hreg hc1
  exact ⟨m, by rw [hsplit.card_eq, hm]; ring⟩

end VertexSplitting

section VertexSplittingFinite

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
  {G' : SimpleGraph W} [DecidableRel G'.Adj] {Δ : ℕ}

/-- Degree formulas at the two split vertices `none` and `some v` of `G.vertexSplitGraph v N₁ N₂`,
together with the partition identity `N₁.ncard + N₂.ncard = G.degree v`. -/
theorem IsVertexSplitAt.degree_none_and_some_self {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) :
    ∀ [DecidableRel (G.vertexSplitGraph v N₁ N₂).Adj],
      (G.vertexSplitGraph v N₁ N₂).degree none = N₁.ncard + 1 ∧
      (G.vertexSplitGraph v N₁ N₂).degree (some v) = N₂.ncard + 1 ∧
      N₁.ncard + N₂.ncard = G.degree v := by
  intro _
  have hn1 : some v ∉ some '' N₁ := fun ⟨u, hu, heq⟩ ↦ h.not_mem_left (Option.some.inj heq ▸ hu)
  refine ⟨?_, ?_, ?_⟩
  · rw [degree_eq_ncard_neighborSet, h.neighborSet_none,
      Set.ncard_insert_of_notMem hn1 (Set.toFinite _),
      Set.ncard_image_of_injective N₁ (Option.some_injective V), add_comm]
  · rw [degree_eq_ncard_neighborSet, h.neighborSet_some_self,
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_image_of_injective N₂ (Option.some_injective V), add_comm]
  · rw [degree_eq_ncard_neighborSet, ← h.2.2.2,
      Set.ncard_union_eq h.2.2.1 (Set.toFinite _) (Set.toFinite _)]

/-- Degree preservation `degree (some w) = G.degree w` at every unsplit vertex `w ≠ v` of
`G.vertexSplitGraph v N₁ N₂`. -/
theorem IsVertexSplitAt.degree_some_of_ne {v w : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) (hw : w ≠ v) :
    ∀ [DecidableRel (G.vertexSplitGraph v N₁ N₂).Adj],
      (G.vertexSplitGraph v N₁ N₂).degree (some w) = G.degree w := by
  intro _; rw [degree_eq_ncard_neighborSet, degree_eq_ncard_neighborSet,
    h.ncard_neighborSet_some_of_ne hw]

/-- Degree bounds `2 ≤ degree ≤ Δ` at the two split vertices `none` and `some v` of
`G.vertexSplitGraph v N₁ N₂` when `G` is `Δ`-regular. -/
theorem IsVertexSplitAt.two_le_degree_and_le_of_isRegularOfDegree {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) (hreg : G.IsRegularOfDegree Δ)
    [DecidableRel (G.vertexSplitGraph v N₁ N₂).Adj] :
    2 ≤ (G.vertexSplitGraph v N₁ N₂).degree none ∧
    (G.vertexSplitGraph v N₁ N₂).degree none ≤ Δ ∧
    2 ≤ (G.vertexSplitGraph v N₁ N₂).degree (some v) ∧
    (G.vertexSplitGraph v N₁ N₂).degree (some v) ≤ Δ := by
  obtain ⟨hd_none, hd_some, hn_sum⟩ := h.degree_none_and_some_self
  have hn1 := (Set.ncard_pos (Set.toFinite _)).mpr h.1
  have hn2 := (Set.ncard_pos (Set.toFinite _)).mpr h.2.1
  have hv := hreg v
  omega

/-- Vertex splitting at `(v, N₁, N₂)` increases the number of edges by `1`. -/
theorem IsVertexSplitAt.card_edgeFinset {v : V} {N₁ N₂ : Set V}
    (h : G.IsVertexSplitAt v N₁ N₂) :
    ∀ [DecidableRel (G.vertexSplitGraph v N₁ N₂).Adj],
      (G.vertexSplitGraph v N₁ N₂).edgeFinset.card = G.edgeFinset.card + 1 := by
  intro _
  let Gs := G.vertexSplitGraph v N₁ N₂
  obtain ⟨hd_none, hd_some, hn_sum⟩ := h.degree_none_and_some_self
  have hsum_Gs : ∑ x : Option V, Gs.degree x = (∑ u : V, G.degree u) + 2 := by
    classical
    rw [Fintype.sum_option,
      ← Finset.add_sum_erase Finset.univ (fun u ↦ Gs.degree (some u)) (Finset.mem_univ v),
      ← Finset.add_sum_erase Finset.univ (fun u ↦ G.degree u) (Finset.mem_univ v),
      Finset.sum_congr rfl fun u hu ↦ h.degree_some_of_ne (Finset.ne_of_mem_erase hu)]
    change Gs.degree none + (Gs.degree (some v) + _) = _; rw [hd_none, hd_some]; omega
  have h2_Gs : ∑ x : Option V, Gs.degree x = 2 * Gs.edgeFinset.card :=
    Gs.sum_degrees_eq_twice_card_edges
  have h2_G : ∑ u : V, G.degree u = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  change Gs.edgeFinset.card = G.edgeFinset.card + 1; omega

/-- Any vertex split `G'` of a finite simple graph `G` satisfies
`G'.edgeFinset.card = G.edgeFinset.card + 1`. -/
theorem IsVertexSplit.card_edgeFinset_eq (hsplit : G.IsVertexSplit G') :
    G'.edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  obtain ⟨v, N₁, N₂, h, ⟨iso⟩⟩ := hsplit
  rw [iso.card_edgeFinset_eq, h.card_edgeFinset]

/-- Any vertex split `G'` of a finite `Δ`-regular graph `G` has maximum degree `Δ`. -/
theorem IsVertexSplit.maxDegree_eq_of_isRegularOfDegree (hsplit : G.IsVertexSplit G')
    (hreg : G.IsRegularOfDegree Δ) : G'.maxDegree = Δ := by
  classical
  obtain ⟨v, N₁, N₂, h, ⟨iso⟩⟩ := hsplit; rw [iso.maxDegree_eq]
  obtain ⟨hd_none, hd_some, hn_sum⟩ := h.degree_none_and_some_self
  have hn1 := (Set.ncard_pos (Set.toFinite _)).mpr h.1
  have hn2 := (Set.ncard_pos (Set.toFinite _)).mpr h.2.1
  have hv := hreg v
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ Δ fun x ↦ ?_) ?_
  · cases x with
    | none => rw [hd_none]; omega
    | some w => by_cases hwv : w = v <;> [ (subst hwv; rw [hd_some]; omega);
        rw [h.degree_some_of_ne hwv, hreg w] ]
  · obtain ⟨w, hw1⟩ := h.1
    exact (hreg w).symm.trans_le ((h.degree_some_of_ne fun heq ↦ h.not_mem_left (heq ▸ hw1)
      ).symm.trans_le (degree_le_maxDegree _ _))

/-- Any vertex split `G'` of an even-order finite `Δ`-regular graph `G` is overfull. -/
theorem IsVertexSplit.isOverfull_of_isRegularOfDegree_of_even (hsplit : G.IsVertexSplit G')
    (hreg : G.IsRegularOfDegree Δ) (heven : Even (Fintype.card V)) : G'.IsOverfull := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hmax : G'.maxDegree = Δ := hsplit.maxDegree_eq_of_isRegularOfDegree hreg
  have hcardW : Fintype.card W = 2 * m + 1 := by rw [hsplit.card_eq, hm]; ring
  have hedges_G : G.edgeFinset.card = Δ * m := by
    have h2 : ∑ u : V, G.degree u = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ u : V, G.degree u = 2 * (Δ * m) := by
      calc ∑ u : V, G.degree u = ∑ _u : V, Δ := Finset.sum_congr rfl fun u _ ↦ hreg u
        _ = Fintype.card V * Δ := by simp
        _ = 2 * (Δ * m) := by rw [hm]; ring
    omega
  obtain ⟨v, N₁, N₂, h, ⟨iso⟩⟩ := hsplit
  rw [isOverfull_iff, hmax, show Fintype.card W / 2 = m by omega, iso.card_edgeFinset_eq,
    h.card_edgeFinset, hedges_G]; omega

/-- Any vertex split `G'` of an even-order finite `Δ`-regular graph `G` is of Class 2. -/
theorem IsVertexSplit.isClassTwo_of_isRegularOfDegree_of_even (hsplit : G.IsVertexSplit G')
    (hreg : G.IsRegularOfDegree Δ) (heven : Even (Fintype.card V)) : G'.IsClassTwo :=
  (hsplit.isOverfull_of_isRegularOfDegree_of_even hreg heven).isClassTwo

/-- Any vertex split `G'` of a finite `Δ`-regular Class 1 graph `G` is overfull. -/
theorem IsVertexSplit.isOverfull_of_isRegularOfDegree_of_isClassOne (hsplit : G.IsVertexSplit G')
    (hreg : G.IsRegularOfDegree Δ) (hc1 : G.IsClassOne) : G'.IsOverfull :=
  hsplit.isOverfull_of_isRegularOfDegree_of_even hreg
    (hsplit.even_card_of_isRegularOfDegree_of_isClassOne hreg hc1)

/-- Any vertex split `G'` of a finite `Δ`-regular Class 1 graph `G` is of Class 2. -/
theorem IsVertexSplit.isClassTwo_of_isRegularOfDegree_of_isClassOne (hsplit : G.IsVertexSplit G')
    (hreg : G.IsRegularOfDegree Δ) (hc1 : G.IsClassOne) : G'.IsClassTwo :=
  (hsplit.isOverfull_of_isRegularOfDegree_of_isClassOne hreg hc1).isClassTwo

/-- If `G` is a finite `Δ`-regular Class 1 graph and `G'` is obtained from `G` by vertex splitting,
then `G'` contains adjacent vertices `a` and `b` with `G'.degree a + G'.degree b = Δ + 2`, every
other vertex of `G'` has degree `Δ`, and `s(a, b)` is an index-critical edge of `G'`. -/
theorem IsVertexSplit.exists_isIndexCriticalEdge_of_isRegularOfDegree_of_isClassOne
    (hsplit : G.IsVertexSplit G') (hreg : G.IsRegularOfDegree Δ) (hc1 : G.IsClassOne) :
    ∃ a b : W, G'.Adj a b ∧ G'.degree a + G'.degree b = Δ + 2 ∧
      (∀ x : W, x ≠ a → x ≠ b → G'.degree x = Δ) ∧ G'.IsIndexCriticalEdge s(a, b) := by
  classical
  have hc2 := hsplit.isClassTwo_of_isRegularOfDegree_of_isClassOne hreg hc1
  have hmaxG' := hsplit.maxDegree_eq_of_isRegularOfDegree hreg
  obtain ⟨v, N₁, N₂, h, ⟨iso⟩⟩ := hsplit; have : Nonempty V := ⟨v⟩
  let a : W := iso.symm none; let b : W := iso.symm (some v)
  have hadj_ab : G'.Adj a b :=
    iso.symm.map_rel_iff.mpr (show (G.vertexSplitGraph v N₁ N₂).Adj none (some v) from Or.inl rfl)
  obtain ⟨hd_none, hd_some, hn_sum⟩ := h.degree_none_and_some_self
  refine ⟨a, b, hadj_ab, ?_, ?_, G'.mem_edgeSet.mpr hadj_ab, ?_⟩
  · rw [show G'.degree a = _ from iso.symm.degree_eq none,
      show G'.degree b = _ from iso.symm.degree_eq (some v), hd_none, hd_some]
    have := hreg v; omega
  · intro x hxa hxb; rw [(iso.degree_eq x).symm]
    cases hix : iso x with
    | none => exact False.elim (hxa ((iso.left_inv x).symm.trans (congrArg iso.symm hix)))
    | some w =>
      have hwv : w ≠ v := fun hwv ↦ by
        subst hwv; exact hxb ((iso.left_inv x).symm.trans (congrArg iso.symm hix))
      rw [h.degree_some_of_ne hwv, hreg w]
  · have hmap_ab : Sym2.map iso s(a, b) = s(none, some v) := by simp [a, b]
    have hdel_iso := hmap_ab ▸ isoDeleteEdgesSingleton iso s(a, b)
    have hle_G : ((G.vertexSplitGraph v N₁ N₂).deleteEdges {s(none, some v)}).chromaticIndex ≤
        G.chromaticIndex := chromaticNumber_mono_of_hom (vertexSplitDeleteHom h)
    rw [chromaticIndex_congr hdel_iso, show G'.chromaticIndex = (Δ : ℕ∞) + 1 by
      rw [isClassTwo_iff.mp hc2, hmaxG']]
    refine (hle_G.trans_eq (by rw [isClassOne_iff.mp hc1, hreg.maxDegree_eq])).trans_lt ?_
    rw [← Nat.cast_add_one, Nat.cast_lt]; omega

end VertexSplittingFinite

/-- **Hilton--Zhao Vertex-Splitting Conjecture** (A. J. W. Hilton and C. Zhao, *Vertex-splitting
and chromatic index critical graphs*, Discrete Applied Mathematics 76 (1997), 205--211): every
graph `G'` on `Fin (n + 1)` obtained by vertex splitting from a connected `Δ`-regular Class 1
simple graph `G` on `Fin n` with `(n : ℝ) / 3 < (Δ : ℝ)` is `Δ`-critical. -/
def HiltonZhaoVertexSplittingConjecture : Prop :=
  ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (G' : SimpleGraph (Fin (n + 1))) [DecidableRel G'.Adj],
    G.Connected → G.IsRegularOfDegree Δ → G.IsClassOne → (n : ℝ) / 3 < (Δ : ℝ) →
    G.IsVertexSplit G' → G'.IsDeltaCritical

lemma hiltonZhaoVertexSplittingConjecture_def :
    HiltonZhaoVertexSplittingConjecture =
      ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (G' : SimpleGraph (Fin (n + 1))) [DecidableRel G'.Adj],
        G.Connected → G.IsRegularOfDegree Δ → G.IsClassOne → (n : ℝ) / 3 < (Δ : ℝ) →
        G.IsVertexSplit G' → G'.IsDeltaCritical := rfl

@[simp]
theorem hiltonZhaoVertexSplittingConjecture_iff :
    HiltonZhaoVertexSplittingConjecture ↔
      ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (G' : SimpleGraph (Fin (n + 1))) [DecidableRel G'.Adj],
        G.Connected → G.IsRegularOfDegree Δ → G.IsClassOne → (n : ℝ) / 3 < (Δ : ℝ) →
        G.IsVertexSplit G' → G'.IsDeltaCritical := Iff.rfl

/-- Universe-polymorphic elimination principle for `HiltonZhaoVertexSplittingConjecture`: under
`HiltonZhaoVertexSplittingConjecture`, any finite simple graph `G'` obtained by vertex splitting
from a connected finite `Δ`-regular Class 1 simple graph `G` with
`(Fintype.card V : ℝ) / 3 < (Δ : ℝ)` is `Δ`-critical. -/
theorem HiltonZhaoVertexSplittingConjecture.isDeltaCritical {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph W} [DecidableRel G'.Adj] {Δ : ℕ}
    (hHZ : HiltonZhaoVertexSplittingConjecture) (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree Δ) (hc1 : G.IsClassOne)
    (hbound : (Fintype.card V : ℝ) / 3 < (Δ : ℝ)) (hsplit : G.IsVertexSplit G') :
    G'.IsDeltaCritical := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eW : W ≃ Fin (Fintype.card V + 1) := Fintype.equivFinOfCardEq hsplit.card_eq
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
  let G'₀ : SimpleGraph (Fin (Fintype.card V + 1)) := G'.comap eW.symm
  let isoG : G₀ ≃g G := Iso.comap eV.symm G
  let isoG' : G'₀ ≃g G' := Iso.comap eW.symm G'
  have hconn₀ : G₀.Connected := hconn.map isoG.symm.toHom isoG.symm.surjective
  have hreg₀ : G₀.IsRegularOfDegree Δ := fun x ↦ by
    rw [← isoG.degree_eq x, hreg (isoG x)]
  have hc1₀ : G₀.IsClassOne := isoG.isClassOne_iff.mpr hc1
  have hsplit₀ : G₀.IsVertexSplit G'₀ := (hsplit.of_iso_left isoG.symm).of_iso_right isoG'.symm
  exact isoG'.isDeltaCritical_iff.mp
    (hHZ (Fintype.card V) Δ G₀ G'₀ hconn₀ hreg₀ hc1₀ hbound hsplit₀)

/-! ### Concrete benchmark witnesses -/

section Witnesses

/-- The complete graph `K_3` on `Fin 3` is overfull (`2 * 1 < 3`). -/
theorem isOverfull_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsOverfull := by
  rw [isOverfull_iff, show (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 by simp,
    show (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 by decide]; decide

/-- The complete graph `K_3` on `Fin 3` is of Class 2. -/
theorem isClassTwo_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsClassTwo :=
  isOverfull_top_fin_three.isClassTwo

/-- The complete graph `K_3` on `Fin 3` is `Δ`-critical. -/
theorem isDeltaCritical_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsDeltaCritical := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  rw [hconn.isDeltaCritical_iff_forall_isIndexCriticalEdge isClassTwo_top_fin_three]
  intro e he; rw [isClassTwo_top_fin_three.isIndexCriticalEdge_iff_colorable]
  refine ⟨he, ?_⟩; rw [show (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 by simp]
  let H := (⊤ : SimpleGraph (Fin 3)).deleteEdges {e}
  have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset.erase e := fun x hx ↦ by
    have hx' := H.mem_edgeFinset.mp hx
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hx'
    exact Finset.mem_erase.mpr ⟨hx'.2, (⊤ : SimpleGraph (Fin 3)).mem_edgeFinset.mpr hx'.1⟩
  have hcard : Fintype.card H.edgeSet ≤ 2 := by
    rw [H.card_edgeSet]; refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Finset.card_erase_of_mem ((⊤ : SimpleGraph (Fin 3)).mem_edgeFinset.mpr he)]; decide
  exact H.lineGraph.colorable_of_fintype.mono hcard

/-- The complete graph `K_4` on `Fin 4` is of Class 1 (`χ'(K_4) = 3 = Δ(K_4)`). -/
theorem isClassOne_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsClassOne := by
  rw [isClassOne_iff, chromaticIndex_def, chromaticNumber_lineGraph_top_fin_four]; simp

/-- The complete graph `K_4` on `Fin 4` is not of Class 2. -/
theorem not_isClassTwo_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsClassTwo :=
  not_isClassTwo_iff_isClassOne.mpr isClassOne_top_fin_four

/-- Splitting vertex `0` of `K_4` along `{1}` and `{2, 3}` is a valid vertex-splitting partition. -/
theorem isVertexSplitAt_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsVertexSplitAt 0 {1} {2, 3} := by
  refine ⟨⟨1, rfl⟩, ⟨2, Or.inl rfl⟩, Set.disjoint_singleton_left.mpr (by decide), ?_⟩
  ext x; fin_cases x <;> simp

/-- Vertex-splitting `K_4` at `0` along `{1}` and `{2, 3}` yields an overfull Class 2 graph on
`Option (Fin 4)` possessing an index-critical edge. -/
theorem isOverfull_vertexSplitGraph_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).vertexSplitGraph 0 {1} {2, 3}).IsOverfull ∧
    ∃ e, ((⊤ : SimpleGraph (Fin 4)).vertexSplitGraph 0 {1} {2, 3}).IsIndexCriticalEdge e := by
  classical
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := IsRegularOfDegree.top
  have hsplit := isVertexSplitAt_top_fin_four.isVertexSplit_vertexSplitGraph
  obtain ⟨a, b, _, _, _, hcrit⟩ :=
    hsplit.exists_isIndexCriticalEdge_of_isRegularOfDegree_of_isClassOne
      hreg isClassOne_top_fin_four
  exact ⟨hsplit.isOverfull_of_isRegularOfDegree_of_isClassOne hreg isClassOne_top_fin_four,
    s(a, b), hcrit⟩

end Witnesses

end SimpleGraph

module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Weighted Uniform Spanning Trees and Kirchhoff's Effective-Resistance Edge Law

Weighted uniform spanning tree (WUST) probability theory on finite simple graphs `G : SimpleGraph V`
(Kirchhoff 1847; Pemantle 1991; Lyons--Peres *Probability on Trees and Networks* §4.1--4.2):
weighted spanning-tree partition functions and marginals, path-contracted Matrix--Tree identities,
grounded Cramer--escape determinant factorizations, Kirchhoff's weighted effective-resistance edge
law, maximum-degree edge-inclusion lower bounds, and concrete `Fin 2` / `Fin 3` witnesses.

## Main declarations

- `SimpleGraph.weightedConductance`, `SimpleGraph.isConductanceNetwork_weightedConductance`,
  `SimpleGraph.isIrreducible_conductanceKernel_weightedConductance`: symmetric conductance network
  and irreducible Markov kernel induced by `(G, w)`.
- `SimpleGraph.spanningTrees`, `SimpleGraph.spanningTreeWeight`,
  `SimpleGraph.spanningTreePartitionFun`, `SimpleGraph.wustEdgeProb`, `SimpleGraph.wustPathProb`,
  `SimpleGraph.wustPathEdgeProb`, `SimpleGraph.wustPathEdgeProb_eq_sum_wustPathProb`: WUST
  combinatorial and marginal probability API on `SimpleGraph V`.
- `SimpleGraph.edgeWeightedLapMatrix`, `SimpleGraph.setGroundedLapMatrix`,
  `SimpleGraph.groundedLapMatrix_det_congr`, `SimpleGraph.det_groundedLapMatrix_path`,
  `SimpleGraph.det_groundedLapMatrix_singleton`, `SimpleGraph.det_groundedLapMatrix_insert`,
  `SimpleGraph.det_groundedLapMatrix_pos`: grounded Laplacian Matrix--Tree and Cramer--escape
  determinant identities.
- `SimpleGraph.hittingAfter_ne_top_weightedConductance`,
  `SimpleGraph.vertexConductance_mul_escape_pos`,
  `SimpleGraph.one_sub_sum_hitBeforeProb_eq_escape`, `SimpleGraph.wustEdgeProb_eq_div_escape`,
  `SimpleGraph.wustEdgeProb_eq_mul_effectiveResistance`,
  `SimpleGraph.wustEdgeProb_ge_div_maxDegree`: almost-sure hitting and escape helpers, Kirchhoff's
  weighted edge-inclusion theorem, and maximum-degree lower bound.
- `SimpleGraph.spanningTrees_bot_fin_two`, `SimpleGraph.spanningTrees_top_fin_three_card`,
  `SimpleGraph.wustEdgeProb_top_fin_three`: concrete `Fin 2` and `Fin 3` witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Set Matrix TauCeti.Probability
open scoped ENNReal NNReal

namespace SimpleGraph

section WeightedSpanningTrees
variable {V : Type*}

/-- Symmetric nonnegative conductance kernel `V → V → ℝ≥0` induced by `(G, w)`. -/
noncomputable def weightedConductance (G : SimpleGraph V) (w : Sym2 V → ℝ) (x y : V) : ℝ≥0 :=
  @ite ℝ≥0 (G.Adj x y) (Classical.propDecidable _) (Real.toNNReal (w s(x, y))) 0

theorem weightedConductance_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (x y : V) :
    G.weightedConductance w x y =
      @ite ℝ≥0 (G.Adj x y) (Classical.propDecidable _) (Real.toNNReal (w s(x, y))) 0 := by
  unfold weightedConductance; rfl

@[simp, grind =] theorem weightedConductance_of_adj {G : SimpleGraph V} {w : Sym2 V → ℝ} {x y : V}
    (h : G.Adj x y) : G.weightedConductance w x y = Real.toNNReal (w s(x, y)) := by
  classical simp [weightedConductance_def, h]

@[simp, grind =] theorem weightedConductance_of_not_adj {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {x y : V} (h : ¬ G.Adj x y) : G.weightedConductance w x y = 0 := by
  classical simp [weightedConductance_def, h]

@[grind =] theorem weightedConductance_self (G : SimpleGraph V) (w : Sym2 V → ℝ) (x : V) :
    G.weightedConductance w x x = 0 := weightedConductance_of_not_adj (G.loopless.irrefl x)

/-- `G.weightedConductance w` is always a symmetric conductance network. -/
theorem isConductanceNetwork_weightedConductance (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    IsConductanceNetwork (G.weightedConductance w) :=
  isConductanceNetwork_iff.mpr fun x y ↦ by
    by_cases h : G.Adj x y
    · rw [weightedConductance_of_adj h, weightedConductance_of_adj h.symm, Sym2.eq_swap]
    · rw [weightedConductance_of_not_adj h, weightedConductance_of_not_adj fun hyx ↦ h hyx.symm]

/-- Unit edge weights recover `G.unitConductance`. -/
@[simp, grind =] theorem weightedConductance_one (G : SimpleGraph V) :
    G.weightedConductance (fun _ ↦ 1) = G.unitConductance := by
  ext x y; by_cases h : G.Adj x y <;> simp [h]

/-- Vertex conductance of `G.weightedConductance w` equals the incident edge-weight sum. -/
theorem vertexConductance_weightedConductance [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (u : V) :
    vertexConductance (G.weightedConductance w) u = ∑ v ∈ G.neighborFinset u, w s(u, v) := by
  rw [vertexConductance_def, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hadj := (G.mem_neighborFinset u v).mp hv
    rw [weightedConductance_of_adj hadj, Real.coe_toNNReal _ (hw _ (G.mem_edgeSet.mpr hadj))]
  · exact fun v _ hv ↦ NNReal.coe_eq_zero.mpr
      (weightedConductance_of_not_adj fun hadj ↦ hv ((G.mem_neighborFinset u v).mpr hadj))

/-- When `w ≤ 1` on `G.edgeSet`, every vertex conductance is at most `G.maxDegree`. -/
theorem vertexConductance_weightedConductance_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, w e ≤ 1) (u : V) :
    vertexConductance (G.weightedConductance w) u ≤ (G.maxDegree : ℝ) := by
  rw [vertexConductance_def, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
  · refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun v hv ↦ ?_).trans ?_
    · have hadj := (G.mem_neighborFinset u v).mp hv
      rw [weightedConductance_of_adj hadj]
      exact Real.toNNReal_le_one.mpr (hw _ (G.mem_edgeSet.mpr hadj))
    · simpa [G.card_neighborFinset_eq_degree] using
        (Nat.cast_le.mpr (G.degree_le_maxDegree u) : (G.degree u : ℝ) ≤ G.maxDegree)
  · exact fun v _ hv ↦ NNReal.coe_eq_zero.mpr
      (weightedConductance_of_not_adj fun hadj ↦ hv ((G.mem_neighborFinset u v).mpr hadj))

/-- The finite set of spanning trees `{T : SimpleGraph V | T ≤ G ∧ T.IsTree}` of `G`. -/
noncomputable def spanningTrees [Fintype V] (G : SimpleGraph V) : Finset (SimpleGraph V) := by
  classical exact ({T : SimpleGraph V | T ≤ G ∧ T.IsTree} : Set (SimpleGraph V)).toFinset

theorem spanningTrees_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.spanningTrees = Finset.univ.filter (fun T : SimpleGraph V ↦
      @Decidable.decide (T ≤ G ∧ T.IsTree) (Classical.propDecidable _)) := by
  ext T; unfold spanningTrees; simp

@[simp, grind =] theorem mem_spanningTrees_iff [Fintype V] {G T : SimpleGraph V} :
    T ∈ G.spanningTrees ↔ T ≤ G ∧ T.IsTree := by unfold spanningTrees; simp

/-- A disconnected finite simple graph has no spanning trees. -/
theorem spanningTrees_eq_empty_of_not_connected [Fintype V] {G : SimpleGraph V}
    (h : ¬ G.Connected) : G.spanningTrees = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hT ↦
    h ((mem_spanningTrees_iff.mp hT).2.connected.mono (mem_spanningTrees_iff.mp hT).1)

/-- Every finite connected simple graph has at least one spanning tree. -/
theorem Connected.spanningTrees_nonempty [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.spanningTrees.Nonempty :=
  let ⟨T, hTG, hT⟩ := hG.exists_isTree_le; ⟨T, mem_spanningTrees_iff.mpr ⟨hTG, hT⟩⟩

/-- Product weight `∏ e ∈ T.edgeFinset, w e` of the edges of a finite simple graph `T`. -/
noncomputable def spanningTreeWeight [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ := by
  classical exact ∏ e ∈ T.edgeSet.toFinset, w e

theorem spanningTreeWeight_def [Fintype V] (T : SimpleGraph V) [Fintype T.edgeSet]
    (w : Sym2 V → ℝ) : T.spanningTreeWeight w = ∏ e ∈ T.edgeFinset, w e := by
  classical unfold spanningTreeWeight; exact Finset.prod_congr (by ext e; simp) fun _ _ ↦ rfl

/-- Nonnegativity of `T.spanningTreeWeight w` when `w ≥ 0` on `T.edgeSet`. -/
theorem spanningTreeWeight_nonneg [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) : 0 ≤ T.spanningTreeWeight w := by
  unfold spanningTreeWeight; exact Finset.prod_nonneg fun e he ↦ hw e (by simpa using he)

/-- Strict positivity of `T.spanningTreeWeight w` when `0 < w` on `T.edgeSet`. -/
theorem spanningTreeWeight_pos [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) : 0 < T.spanningTreeWeight w := by
  unfold spanningTreeWeight; exact Finset.prod_pos fun e he ↦ hw e (by simpa using he)

@[simp, grind =] theorem spanningTreeWeight_one [Fintype V] (T : SimpleGraph V) :
    T.spanningTreeWeight (fun _ ↦ 1) = 1 := by unfold spanningTreeWeight; simp

/-- Spanning-tree partition function `Z_G(w) = ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w`. -/
noncomputable def spanningTreePartitionFun [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w

theorem spanningTreePartitionFun_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    G.spanningTreePartitionFun w = ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w := by
  unfold spanningTreePartitionFun; rfl

/-- Nonnegativity of `G.spanningTreePartitionFun w` when `w ≥ 0` on `G.edgeSet`. -/
theorem spanningTreePartitionFun_nonneg [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) : 0 ≤ G.spanningTreePartitionFun w :=
  Finset.sum_nonneg fun _ hT ↦
    spanningTreeWeight_nonneg fun e he ↦ hw e (edgeSet_mono (mem_spanningTrees_iff.mp hT).1 he)

/-- Strict positivity of `G.spanningTreePartitionFun w` on a connected graph with `0 < w`. -/
theorem Connected.spanningTreePartitionFun_pos [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) : 0 < G.spanningTreePartitionFun w :=
  Finset.sum_pos (fun _ hT ↦ spanningTreeWeight_pos fun e he ↦
    hw e (edgeSet_mono (mem_spanningTrees_iff.mp hT).1 he)) hG.spanningTrees_nonempty

@[simp, grind =] theorem spanningTreePartitionFun_one [Fintype V] (G : SimpleGraph V) :
    G.spanningTreePartitionFun (fun _ ↦ 1) = (G.spanningTrees.card : ℝ) := by
  simp [spanningTreePartitionFun_def]

/-- Marginal WUST edge-inclusion probability on `(G, w)`. -/
noncomputable def wustEdgeProb [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  (∑ T ∈ G.spanningTrees,
      @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
    G.spanningTreePartitionFun w

theorem wustEdgeProb_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) :
    G.wustEdgeProb w e = (∑ T ∈ G.spanningTrees,
      @ite ℝ (e ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
        G.spanningTreePartitionFun w := by
  unfold wustEdgeProb; rfl

/-- Filtered-sum form of `G.wustEdgeProb w e` over spanning trees of `G` containing `e`. -/
theorem wustEdgeProb_eq_sum_filter [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V)
    [DecidablePred fun T : SimpleGraph V ↦ e ∈ T.edgeSet] :
    G.wustEdgeProb w e = (∑ T ∈ G.spanningTrees with e ∈ T.edgeSet, T.spanningTreeWeight w) /
        G.spanningTreePartitionFun w := by
  rw [wustEdgeProb_def, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun T _ ↦ by by_cases h : e ∈ T.edgeSet <;> simp [h]

/-- Nonnegativity of `G.wustEdgeProb w e` when `w ≥ 0` on `G.edgeSet`. -/
theorem wustEdgeProb_nonneg [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ a ∈ G.edgeSet, 0 ≤ w a) (e : Sym2 V) : 0 ≤ G.wustEdgeProb w e := by
  rw [wustEdgeProb_def]
  refine div_nonneg (Finset.sum_nonneg fun T hT ↦ ?_) (spanningTreePartitionFun_nonneg hw)
  split_ifs <;> [exact spanningTreeWeight_nonneg fun a ha ↦
    hw a (edgeSet_mono (mem_spanningTrees_iff.mp hT).1 ha); exact le_rfl]

/-- Upper bound `G.wustEdgeProb w e ≤ 1` when `w ≥ 0` on `G.edgeSet`. -/
theorem wustEdgeProb_le_one [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ a ∈ G.edgeSet, 0 ≤ w a) (e : Sym2 V) : G.wustEdgeProb w e ≤ 1 := by
  rw [wustEdgeProb_def]
  rcases eq_or_lt_of_le (spanningTreePartitionFun_nonneg hw) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos, spanningTreePartitionFun_def]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    split_ifs <;> [exact le_rfl; exact spanningTreeWeight_nonneg fun a ha ↦
      hw a (edgeSet_mono (mem_spanningTrees_iff.mp hT).1 ha)]

/-- WUST probability that a random spanning tree `T` contains `p.edgeSet`. -/
noncomputable def wustPathProb [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {N F : V}
    (p : G.Walk N F) : ℝ :=
  (∑ T ∈ G.spanningTrees,
      @ite ℝ (p.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
    G.spanningTreePartitionFun w

theorem wustPathProb_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {N F : V}
    (p : G.Walk N F) : G.wustPathProb w p = (∑ T ∈ G.spanningTrees,
      @ite ℝ (p.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
        G.spanningTreePartitionFun w := by
  unfold wustPathProb; rfl

/-- Marginal WUST probability that `e` lies on the unique path from `N` to `F` in `T`. -/
noncomputable def wustPathEdgeProb [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (N F : V)
    (e : Sym2 V) : ℝ :=
  (∑ T ∈ G.spanningTrees,
      @ite ℝ (∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges)
        (Classical.propDecidable _) (T.spanningTreeWeight w) 0) / G.spanningTreePartitionFun w

theorem wustPathEdgeProb_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (N F : V)
    (e : Sym2 V) : G.wustPathEdgeProb w N F e = (∑ T ∈ G.spanningTrees,
      @ite ℝ (∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges)
        (Classical.propDecidable _) (T.spanningTreeWeight w) 0) /
      G.spanningTreePartitionFun w := by
  unfold wustPathEdgeProb; rfl

/-- Filtered-sum form of `G.wustPathEdgeProb w N F e` over spanning trees of `G` whose unique
`N`-to-`F` path contains `e`. -/
theorem wustPathEdgeProb_eq_sum_filter [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (N F : V)
    (e : Sym2 V) [DecidablePred fun T : SimpleGraph V ↦
      ∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges] :
    G.wustPathEdgeProb w N F e =
      (∑ T ∈ G.spanningTrees with ∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges,
          T.spanningTreeWeight w) / G.spanningTreePartitionFun w := by
  rw [wustPathEdgeProb_def, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun T _ ↦ by
    by_cases h : ∃ hT : T.IsTree, e ∈ (hT.existsUnique_path N F).choose.edges <;> simp [h]

private lemma isPath_edgeSet_subset_tree_iff {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {N F : V} {p : G.Walk N F} (hp : p.IsPath) :
    p.edgeSet ⊆ T.edgeSet ↔ (hT.existsUnique_path N F).choose.mapLe hTG = p := by
  refine ⟨fun hsub ↦ ?_, fun heq a ha ↦ ?_⟩
  · have hpT_mem : ∀ a ∈ p.edges, a ∈ T.edgeSet := fun a ha ↦ hsub (p.mem_edgeSet.mpr ha)
    let pT : T.Walk N F := p.transfer T hpT_mem
    rw [← (hT.existsUnique_path N F).choose_spec.2 pT (hp.transfer hpT_mem),
      ← Walk.transfer_eq_mapLe pT (fun a ha ↦ edgeSet_mono hTG (pT.edges_subset_edgeSet ha)) hTG,
      Walk.transfer_transfer, Walk.transfer_self]
  · rw [← heq, Walk.mem_edgeSet, Walk.mapLe, Walk.edges_map, Hom.coe_ofLE,
      Sym2.map_id, List.map_id_fun, id_eq] at ha
    exact (hT.existsUnique_path N F).choose.edges_subset_edgeSet ha

/-- Decomposition of `wustPathEdgeProb` over simple `G`-paths `p : G.Path N F` containing `e`. -/
theorem wustPathEdgeProb_eq_sum_wustPathProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (N F : V) (e : Sym2 V) :
    G.wustPathEdgeProb w N F e =
      ∑ p ∈ Finset.univ.filter (fun p : G.Path N F ↦ e ∈ p.val.edges), G.wustPathProb w p.val := by
  classical
  simp_rw [wustPathProb_def]; rw [← Finset.sum_div, wustPathEdgeProb_def, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hTG, hTtree⟩ := mem_spanningTrees_iff.mp hT
  let qT := (hTtree.existsUnique_path N F).choose
  let pT : G.Path N F := ⟨qT.mapLe hTG, (hTtree.existsUnique_path N F).choose_spec.1.mapLe hTG⟩
  have hpT_edges : pT.val.edges = qT.edges := by
    simp [pT, Walk.mapLe, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id]
  simp_rw [show ∀ p : G.Path N F,
      @ite ℝ (p.val.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 =
        if p = pT then T.spanningTreeWeight w else 0 from fun p ↦
    if_congr ((isPath_edgeSet_subset_tree_iff hTG hTtree p.property).trans
      ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg Subtype.val h).symm⟩) rfl rfl]
  by_cases he : e ∈ qT.edges
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hTtree, he⟩ h,
      Finset.sum_eq_single pT (fun p _ hp ↦ ite_eq_right hp)
        (fun h ↦ absurd (by simp [hpT_edges, he]) h), ite_eq_left rfl]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h fun ⟨_, he'⟩ ↦ he he']
    refine (Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun h ↦ ?_).symm
    subst h; exact he (hpT_edges ▸ (Finset.mem_filter.mp hp).2)

/-- For an edge `G.Adj u v`, `wustEdgeProb` equals `wustPathProb` along `huv.toWalk`. -/
theorem wustEdgeProb_eq_wustPathProb_adj [Fintype V] {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v : V} (huv : G.Adj u v) : G.wustEdgeProb w s(u, v) = G.wustPathProb w huv.toWalk := by
  classical
  rw [wustEdgeProb_def, wustPathProb_def]; congr 1
  exact Finset.sum_congr rfl fun T _ ↦
    if_congr (by simp [Walk.edgeSet_cons, Walk.edgeSet_nil]) rfl rfl

end WeightedSpanningTrees

section PrincipalMinorMatrixTree
variable {V : Type*}

/-- Weighted graph Laplacian matrix `L_{G, w} : Matrix V V ℝ` of `(G, w)`. -/
noncomputable def edgeWeightedLapMatrix [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    Matrix V V ℝ := by
  classical exact fun x y ↦ if x = y then ∑ z ∈ (G.neighborSet x).toFinset, w s(x, z)
    else if G.Adj x y then -w s(x, y) else 0

theorem edgeWeightedLapMatrix_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (x y : V) :
    G.edgeWeightedLapMatrix w x y = @ite ℝ (x = y) (Classical.propDecidable _)
      (∑ z ∈ G.neighborFinset x, w s(x, z)) (if G.Adj x y then -w s(x, y) else 0) := by
  unfold edgeWeightedLapMatrix; by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    exact Finset.sum_congr (by ext z; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  · simp only [hxy, ↓reduceIte]; by_cases hadj : G.Adj x y <;> simp [hadj]

@[simp, grind =] theorem weightedLapMatrix_apply_self [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (x : V) :
    G.edgeWeightedLapMatrix w x x = ∑ z ∈ G.neighborFinset x, w s(x, z) := by
  rw [edgeWeightedLapMatrix_def]; simp

theorem edgeWeightedLapMatrix_apply_of_ne [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {x y : V} (hxy : x ≠ y) :
    G.edgeWeightedLapMatrix w x y = if G.Adj x y then -w s(x, y) else 0 := by
  rw [edgeWeightedLapMatrix_def]; simp [hxy]

/-- Principal submatrix `L_{G, w}[Sᶜ]` obtained by grounding boundary vertices `S : Set V`. -/
noncomputable def setGroundedLapMatrix [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Set V) : Matrix {x : V // x ∉ S} {x : V // x ∉ S} ℝ :=
  (G.edgeWeightedLapMatrix w).submatrix Subtype.val Subtype.val

theorem setGroundedLapMatrix_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Set V) :
    G.setGroundedLapMatrix w S = (G.edgeWeightedLapMatrix w).submatrix Subtype.val Subtype.val := by
  unfold setGroundedLapMatrix; rfl

@[simp, grind =] theorem groundedLapMatrix_apply [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Set V) (x y : {x : V // x ∉ S}) :
    G.setGroundedLapMatrix w S x y = G.edgeWeightedLapMatrix w x.val y.val := by
  unfold setGroundedLapMatrix; rfl

private lemma sym2_mk_out (e : Sym2 V) : s(e.out.fst, e.out.snd) = e :=
  Quot.out_eq e

private lemma sym2_out_ne_of_not_isDiag {e : Sym2 V} (h : ¬ e.IsDiag) :
    e.out.fst ≠ e.out.snd := by
  intro heq
  apply h
  rw [← sym2_mk_out e]
  exact Sym2.mk_isDiag_iff.mpr heq

private lemma sym2_mem_iff_out {x : V} {e : Sym2 V} :
    x ∈ e ↔ x = e.out.fst ∨ x = e.out.snd := by
  conv_lhs => rw [← sym2_mk_out e]
  exact Sym2.mem_iff

private lemma sym2_eq_mk_iff_out {e : Sym2 V} {x y : V} :
    e = s(x, y) ↔ (x = e.out.fst ∧ y = e.out.snd) ∨ (x = e.out.snd ∧ y = e.out.fst) := by
  conv_lhs => rw [← sym2_mk_out e]
  rw [Sym2.eq_iff]
  tauto

private noncomputable def groundedIncMat [DecidableEq V] (G : SimpleGraph V) (R : Set V) :
    Matrix {x : V // x ∉ R} {e : Sym2 V // e ∈ G.edgeSet} ℝ :=
  fun x e ↦
    (if x.val = e.val.out.fst then (1 : ℝ) else 0) -
      (if x.val = e.val.out.snd then 1 else 0)

private lemma setGroundedLapMatrix_eq_incMat_mul [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (R : Set V)
    [Fintype {e : Sym2 V // e ∈ G.edgeSet}] :
    G.setGroundedLapMatrix w R =
      groundedIncMat G R * Matrix.diagonal (fun e : {e : Sym2 V // e ∈ G.edgeSet} ↦ w e.val) *
        (groundedIncMat G R)ᴴ := by
  classical
  ext x y
  rw [groundedLapMatrix_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
  by_cases hxy : x = y
  · subst hxy
    rw [weightedLapMatrix_apply_self]
    have hterm : ∀ e : {e : Sym2 V // e ∈ G.edgeSet},
        groundedIncMat G R x e * w e.val * groundedIncMat G R x e =
          if x.val ∈ e.val then w e.val else 0 := fun e ↦ by
      have hne := sym2_out_ne_of_not_isDiag (G.not_isDiag_of_mem_edgeSet e.property)
      simp only [groundedIncMat, sym2_mem_iff_out]
      by_cases h1 : x.val = e.val.out.fst
      · simp [h1, hne]
      · by_cases h2 : x.val = e.val.out.snd
        · simp [h2, hne.symm]
        · simp [h1, h2]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun z hz ↦ ⟨s(x.val, z), G.mem_edgeSet.mpr ((G.mem_neighborFinset x.val z).mp hz)⟩)
      ?_ ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left x.val z⟩
    · intro z₁ _ z₂ _ hEq
      have h := congrArg Subtype.val hEq
      exact (Sym2.eq_iff.mp h).elim And.right fun ⟨h1, h2⟩ ↦ h2.trans h1
    · intro e he
      have hmem : x.val ∈ e.val := (Finset.mem_filter.mp he).2
      rcases sym2_mem_iff_out.mp hmem with h1 | h2
      · refine ⟨e.val.out.snd, ?_, Subtype.ext (by dsimp only; rw [h1, sym2_mk_out])⟩
        rw [G.mem_neighborFinset]
        exact G.mem_edgeSet.mp (by rw [h1, sym2_mk_out]; exact e.property)
      · refine ⟨e.val.out.fst, ?_, Subtype.ext (by dsimp only; rw [h2, Sym2.eq_swap, sym2_mk_out])⟩
        rw [G.mem_neighborFinset]
        exact G.mem_edgeSet.mp (by rw [h2, Sym2.eq_swap, sym2_mk_out]; exact e.property)
    · intro _ _; rfl
  · have hxy' : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
    rw [edgeWeightedLapMatrix_apply_of_ne G w hxy']
    have hterm : ∀ e : {e : Sym2 V // e ∈ G.edgeSet},
        groundedIncMat G R x e * w e.val * groundedIncMat G R y e =
          if e.val = s(x.val, y.val) then -w e.val else 0 := fun e ↦ by
      have hne := sym2_out_ne_of_not_isDiag (G.not_isDiag_of_mem_edgeSet e.property)
      simp only [groundedIncMat, sym2_eq_mk_iff_out]
      by_cases h1 : x.val = e.val.out.fst
      · have h3 : y.val ≠ e.val.out.fst := fun h ↦ hxy' (h1.trans h.symm)
        by_cases h4 : y.val = e.val.out.snd
        · simp [h1, h4, hne, hne.symm]
        · simp [h1, h3, h4, hne]
      · by_cases h2 : x.val = e.val.out.snd
        · have h4 : y.val ≠ e.val.out.snd := fun h ↦ hxy' (h2.trans h.symm)
          by_cases h3 : y.val = e.val.out.fst
          · simp [h2, h3, hne, hne.symm]
          · simp [h2, h3, h4, hne.symm]
        · simp [h1, h2]
    simp_rw [hterm]
    by_cases hadj : G.Adj x.val y.val
    · rw [ite_eq_left hadj]
      let e₀ : {e : Sym2 V // e ∈ G.edgeSet} := ⟨s(x.val, y.val), G.mem_edgeSet.mpr hadj⟩
      rw [Finset.sum_eq_single e₀
        (fun e _ he ↦ ite_eq_right fun h ↦ he (Subtype.ext h))
        (fun h ↦ absurd (Finset.mem_univ e₀) h)]
      simp [e₀]
    · rw [ite_eq_right hadj]
      refine (Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun h ↦ ?_).symm
      exact hadj (G.mem_edgeSet.mp (h ▸ e.property))

private lemma det_incSubmatrix_eq_zero_of_not_reachable [Fintype V] [DecidableEq V]
    (R : Set V) [DecidablePred (· ∈ R)] (f : {x : V // x ∉ R} → Sym2 V)
    (hdiag : ∀ j, ¬ (f j).IsDiag)
    {x₀ : V} (hx₀ : x₀ ∉ R)
    (hno : ∀ r ∈ R, ¬ (SimpleGraph.fromEdgeSet (Set.range f)).Reachable x₀ r) :
    (Matrix.of fun (x j : {x : V // x ∉ R}) ↦
      (if x.val = (f j).out.fst then (1 : ℝ) else 0) -
        (if x.val = (f j).out.snd then 1 else 0)).det = 0 := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (Set.range f)
  let M : Matrix {x : V // x ∉ R} {x : V // x ∉ R} ℝ :=
    Matrix.of fun x j ↦
      (if x.val = (f j).out.fst then (1 : ℝ) else 0) -
        (if x.val = (f j).out.snd then 1 else 0)
  let v : {x : V // x ∉ R} → ℝ := fun x ↦ if H.Reachable x₀ x.val then 1 else 0
  have hvM : v ᵥ* M = 0 := by
    ext j
    simp only [vecMul, dotProduct, Pi.zero_apply, M, Matrix.of_apply, mul_sub,
      Finset.sum_sub_distrib]
    let a := (f j).out.fst
    let b := (f j).out.snd
    have hab : H.Adj a b :=
      (SimpleGraph.fromEdgeSet_adj _).mpr
        ⟨by rw [show s(a, b) = f j from sym2_mk_out (f j)]; exact ⟨j, rfl⟩,
          sym2_out_ne_of_not_isDiag (hdiag j)⟩
    have hiff : H.Reachable x₀ a ↔ H.Reachable x₀ b :=
      ⟨fun h ↦ h.trans hab.reachable, fun h ↦ h.trans hab.symm.reachable⟩
    by_cases ha : H.Reachable x₀ a
    · have hb : H.Reachable x₀ b := hiff.mp ha
      have haR : a ∉ R := fun h ↦ hno a h ha
      have hbR : b ∉ R := fun h ↦ hno b h hb
      have hs1 : (∑ x : {x : V // x ∉ R}, v x * (if x.val = a then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single ⟨a, haR⟩
          (fun x _ hx ↦ by rw [ite_eq_right (fun h ↦ hx (Subtype.ext h)), mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [v, ha]
      have hs2 : (∑ x : {x : V // x ∉ R}, v x * (if x.val = b then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single ⟨b, hbR⟩
          (fun x _ hx ↦ by rw [ite_eq_right (fun h ↦ hx (Subtype.ext h)), mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [v, hb]
      rw [hs1, hs2, sub_self]
    · have hb : ¬ H.Reachable x₀ b := fun h ↦ ha (hiff.mpr h)
      have hs1 : (∑ x : {x : V // x ∉ R}, v x * (if x.val = a then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx : x.val = a
          · simp [v, hx, ha]
          · simp [hx]
      have hs2 : (∑ x : {x : V // x ∉ R}, v x * (if x.val = b then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx : x.val = b
          · simp [v, hx, hb]
          · simp [hx]
      rw [hs1, hs2, sub_self]
  have h1 : (v ᵥ* (M * M.adjugate)) ⟨x₀, hx₀⟩ = 0 := by
    rw [← Matrix.vecMul_vecMul, hvM, Matrix.zero_vecMul, Pi.zero_apply]
  rw [Matrix.mul_adjugate] at h1
  have h2 : (v ᵥ* (M.det • (1 : Matrix {x : V // x ∉ R} {x : V // x ∉ R} ℝ))) ⟨x₀, hx₀⟩ =
      M.det := by
    simp [vecMul, dotProduct, Matrix.one_apply, v, Reachable.rfl]
  rw [h2] at h1
  exact h1

private lemma det_sq_eq_submatrix_sq_of_row_single {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (M : Matrix ι ι ℝ) (x₀ j₀ : ι)
    (eR : α ≃ {x : ι // x ≠ x₀}) (eC : α ≃ {j : ι // j ≠ j₀})
    (hzero : ∀ j, j ≠ j₀ → M x₀ j = 0)
    (hpm : (M x₀ j₀) ^ 2 = 1) :
    M.det ^ 2 =
      (M.submatrix (fun a ↦ (eR a).val) (fun a ↦ (eC a).val)).det ^ 2 := by
  let n := Fintype.card α
  let eα : Fin n ≃ α := (Fintype.equivFin α).symm
  let fR : Fin (n + 1) ≃ ι :=
    ⟨Fin.cases x₀ fun i ↦ (eR (eα i)).val,
      fun x ↦ if hx : x = x₀ then 0 else (eα.symm (eR.symm ⟨x, hx⟩)).succ,
      fun i ↦ Fin.cases (by simp) (fun j ↦ by simp [(eR (eα j)).property]) i,
      fun x ↦ by by_cases hx : x = x₀ <;> simp [hx]⟩
  let fC : Fin (n + 1) ≃ ι :=
    ⟨Fin.cases j₀ fun i ↦ (eC (eα i)).val,
      fun j ↦ if hj : j = j₀ then 0 else (eα.symm (eC.symm ⟨j, hj⟩)).succ,
      fun i ↦ Fin.cases (by simp) (fun j ↦ by simp [(eC (eα j)).property]) i,
      fun j ↦ by by_cases hj : j = j₀ <;> simp [hj]⟩
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := M.submatrix fR fC
  let σ : Equiv.Perm ι := fR.symm.trans fC
  have hBdet : B.det = (Equiv.Perm.sign σ : ℝ) * M.det := by
    have hBeq : B = (M.submatrix id σ).submatrix fR fR :=
      Matrix.ext fun i j ↦ by simp [B, σ]
    rw [hBeq, Matrix.det_submatrix_equiv_self fR, ← Matrix.det_transpose,
      Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
  have hsign : ((Equiv.Perm.sign σ : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hBsq : B.det ^ 2 = M.det ^ 2 := by
    rw [hBdet, mul_pow, hsign, one_mul]
  have hrow0 : ∀ k : Fin (n + 1), k ≠ 0 → B 0 k = 0 := fun k hk ↦
    hzero (fC k) (fun h ↦ hk (fC.injective h))
  have hBexp : B.det =
      M x₀ j₀ * (M.submatrix (fun a ↦ (eR a).val) (fun a ↦ (eC a).val)).det := by
    rw [Matrix.det_succ_row_zero B,
      Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hrow0 k hk]) (by simp),
      show B 0 0 = M x₀ j₀ from rfl,
      show B.submatrix Fin.succ (Fin.succAbove 0) =
        (M.submatrix (fun a ↦ (eR a).val) (fun a ↦ (eC a).val)).submatrix eα eα from
        Matrix.ext fun i j ↦ by simp [B, fR, fC],
      Matrix.det_submatrix_equiv_self eα]
    simp
  rw [← hBsq, hBexp, mul_pow, hpm, one_mul]

private lemma notMem_edges_of_unique_inc {H : SimpleGraph V} {x₀ : V} {e₀ : Sym2 V}
    (hx₀e : x₀ ∈ e₀) :
    ∀ {a b : V} (q : H.Walk a b), q.IsPath → a ≠ x₀ → b ≠ x₀ →
      (∀ e ∈ q.edges, x₀ ∈ e → e = e₀) → e₀ ∉ q.edges
  | _, _, .nil, _, _, _, _ => by simp
  | a, b, .cons (v := c) h₁ q', hq, ha, hb, huniq => by
    by_cases hc : c = x₀
    · subst hc
      cases q' with
      | nil => exact absurd rfl hb
      | @cons _ d _ h₂ q'' =>
        have he1 : s(a, c) = e₀ := huniq _ (by simp) (by simp)
        have he2 : s(c, d) = e₀ := huniq _ (by simp) (by simp)
        have hnd := hq.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
        exact absurd (Or.inl (he1.trans he2.symm)) hnd.1
    · intro hmem
      simp only [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact (Sym2.mem_iff.mp hx₀e).elim ha.symm (Ne.symm hc)
      · exact notMem_edges_of_unique_inc hx₀e q' hq.of_cons hc hb
          (fun e he ↦ huniq e (by simp [he])) hmem'

private lemma exists_cross_edge_of_walk {H : SimpleGraph V} {R : Set V} :
    ∀ {a b : V} (q : H.Walk a b), a ∉ R → b ∈ R →
      ∃ u v : V, s(u, v) ∈ q.edges ∧ u ∉ R ∧ v ∈ R
  | _, _, .nil, ha, hb => absurd hb ha
  | a, _, .cons (v := c) _ q', ha, hb => by
    by_cases hc : c ∈ R
    · exact ⟨a, c, by simp, ha, hc⟩
    · obtain ⟨u, v, huv, hu, hv⟩ := exists_cross_edge_of_walk q' hc hb
      exact ⟨u, v, by simp [huv], hu, hv⟩

private lemma det_incSubmatrix_sq_eq_one_aux [Fintype V] [DecidableEq V] :
    ∀ (n : ℕ) (R : Set V) [DecidablePred (· ∈ R)] (f : {x : V // x ∉ R} → Sym2 V),
      Fintype.card {x : V // x ∉ R} = n →
      Function.Injective f →
      (∀ j, ¬ (f j).IsDiag) →
      (∀ x ∉ R, ∃ r ∈ R, (SimpleGraph.fromEdgeSet (Set.range f)).Reachable x r) →
      (Matrix.of fun (x j : {x : V // x ∉ R}) ↦
        (if x.val = (f j).out.fst then (1 : ℝ) else 0) -
          (if x.val = (f j).out.snd then 1 else 0)).det ^ 2 = 1
  | 0, R, _, f, hcard, _, _, _ => by
    have : IsEmpty {x : V // x ∉ R} := Fintype.card_eq_zero_iff.mp hcard
    rw [Matrix.det_isEmpty, one_pow]
  | n + 1, R, _, f, hcard, hinj, hdiag, hreach => by
    classical
    let ι := {x : V // x ∉ R}
    have hneι : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ Nat.succ_pos n)
    obtain ⟨x₁⟩ := hneι
    obtain ⟨r₁, hr₁R, ⟨w₁⟩⟩ := hreach x₁.val x₁.property
    obtain ⟨u₁, v₁, huv₁, hu₁R, hv₁R⟩ := exists_cross_edge_of_walk w₁ x₁.property hr₁R
    have huv₁_mem : s(u₁, v₁) ∈ Set.range f := by
      have he := w₁.edges_subset_edgeSet huv₁
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he
      exact he.1
    obtain ⟨j₁, hj₁⟩ := huv₁_mem
    have hdeg_edge_le : ∀ j : ι, (Finset.univ.filter fun x : ι ↦ x.val ∈ f j).card ≤ 2 := by
      intro j
      refine (Finset.card_le_card_of_injOn (t := ({(f j).out.fst, (f j).out.snd} : Finset V))
        Subtype.val (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)).trans Finset.card_le_two
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact sym2_mem_iff_out.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hdeg_j₁ : (Finset.univ.filter fun x : ι ↦ x.val ∈ f j₁).card < 2 := by
      have hsub : (Finset.univ.filter fun x : ι ↦ x.val ∈ f j₁) ⊆ {⟨u₁, hu₁R⟩} := by
        intro x hx
        have hmem : x.val ∈ s(u₁, v₁) := hj₁ ▸ (Finset.mem_filter.mp hx).2
        rw [Finset.mem_singleton]
        rcases Sym2.mem_iff.mp hmem with h | h
        · exact Subtype.ext h
        · exact absurd (h ▸ hv₁R) x.property
      exact (Finset.card_le_card hsub).trans_lt (by simp)
    have hsum_eq : (∑ x : ι, (Finset.univ.filter fun j : ι ↦ x.val ∈ f j).card) =
        ∑ j : ι, (Finset.univ.filter fun x : ι ↦ x.val ∈ f j).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsum_lt : (∑ x : ι, (Finset.univ.filter fun j : ι ↦ x.val ∈ f j).card) <
        2 * Fintype.card ι := by
      rw [hsum_eq]
      have hlt : (∑ j : ι, (Finset.univ.filter fun x : ι ↦ x.val ∈ f j).card) <
          ∑ _j : ι, 2 :=
        Finset.sum_lt_sum (fun j _ ↦ hdeg_edge_le j) ⟨j₁, Finset.mem_univ j₁, hdeg_j₁⟩
      simpa [mul_comm] using hlt
    have hex_le1 : ∃ x₀ : ι, (Finset.univ.filter fun j : ι ↦ x₀.val ∈ f j).card ≤ 1 := by
      by_contra h
      push Not at h
      have hge : 2 * Fintype.card ι ≤
          ∑ x : ι, (Finset.univ.filter fun j : ι ↦ x.val ∈ f j).card := by
        calc 2 * Fintype.card ι = ∑ _x : ι, 2 := by simp [mul_comm]
          _ ≤ ∑ x : ι, (Finset.univ.filter fun j : ι ↦ x.val ∈ f j).card :=
            Finset.sum_le_sum fun x _ ↦ h x
      omega
    obtain ⟨x₀, hx₀_le⟩ := hex_le1
    obtain ⟨r₀, hr₀R, ⟨w₀⟩⟩ := hreach x₀.val x₀.property
    have hex_j₀ : ∃ j₀ : ι, x₀.val ∈ f j₀ := by
      cases w₀ with
      | nil => exact absurd hr₀R x₀.property
      | cons hstep _ =>
        obtain ⟨j₀, hj₀⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp hstep).1
        exact ⟨j₀, hj₀.symm ▸ Sym2.mem_mk_left _ _⟩
    obtain ⟨j₀, hj₀_mem⟩ := hex_j₀
    have huniq_j₀ : ∀ j : ι, x₀.val ∈ f j → j = j₀ := by
      intro j hj
      by_contra hne
      have hpair : ({j, j₀} : Finset ι) ⊆ Finset.univ.filter fun k : ι ↦ x₀.val ∈ f k := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [hj, hj₀_mem]
      have h2 := Finset.card_le_card hpair
      rw [Finset.card_pair hne] at h2
      omega
    let M : Matrix ι ι ℝ :=
      Matrix.of fun x j ↦
        (if x.val = (f j).out.fst then (1 : ℝ) else 0) -
          (if x.val = (f j).out.snd then 1 else 0)
    have hzero : ∀ j : ι, j ≠ j₀ → M x₀ j = 0 := fun j hj ↦ by
      have hnm : x₀.val ∉ f j := fun hm ↦ hj (huniq_j₀ j hm)
      have h1 : x₀.val ≠ (f j).out.fst := fun h ↦ hnm (sym2_mem_iff_out.mpr (Or.inl h))
      have h2 : x₀.val ≠ (f j).out.snd := fun h ↦ hnm (sym2_mem_iff_out.mpr (Or.inr h))
      simp [M, h1, h2]
    have hpm : (M x₀ j₀) ^ 2 = 1 := by
      have hne := sym2_out_ne_of_not_isDiag (hdiag j₀)
      rcases sym2_mem_iff_out.mp hj₀_mem with h1 | h2
      · simp [M, h1, hne]
      · simp [M, h2, hne.symm]
    let R' : Set V := insert x₀.val R
    let eR : {x : V // x ∉ R'} ≃ {x : ι // x ≠ x₀} :=
      ⟨fun x ↦ ⟨⟨x.val, fun h ↦ x.property (Set.mem_insert_of_mem _ h)⟩,
          fun h ↦ x.property (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))⟩,
        fun x ↦ ⟨x.val.val, fun h ↦ (Set.mem_insert_iff.mp h).elim
          (fun hx ↦ x.property (Subtype.ext hx)) x.val.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcardR' : Fintype.card {x : V // x ∉ R'} = n := by
      rw [Fintype.card_congr eR, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    have hcardC : Fintype.card {x : V // x ∉ R'} = Fintype.card {j : ι // j ≠ j₀} := by
      rw [hcardR', Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    let eC : {x : V // x ∉ R'} ≃ {j : ι // j ≠ j₀} := Fintype.equivOfCardEq hcardC
    let f' : {x : V // x ∉ R'} → Sym2 V := fun k ↦ f (eC k).val
    have hinj' : Function.Injective f' := fun a b hab ↦
      eC.injective (Subtype.ext (hinj hab))
    have hdiag' : ∀ k, ¬ (f' k).IsDiag := fun k ↦ hdiag (eC k).val
    have hreach' : ∀ x ∉ R', ∃ r ∈ R',
        (SimpleGraph.fromEdgeSet (Set.range f')).Reachable x r := by
      intro x hxR'
      have hxR : x ∉ R := fun h ↦ hxR' (Set.mem_insert_of_mem _ h)
      have hxx₀ : x ≠ x₀.val := fun h ↦ hxR' (Set.mem_insert_iff.mpr (Or.inl h))
      obtain ⟨r, hrR, hxr⟩ := hreach x hxR
      obtain ⟨q, hq⟩ := hxr.exists_isPath
      have hrx₀ : r ≠ x₀.val := fun h ↦ x₀.property (h ▸ hrR)
      have huniq_e : ∀ e ∈ q.edges, x₀.val ∈ e → e = f j₀ := fun e he hx₀e ↦ by
        have heH := q.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_fromEdgeSet] at heH
        obtain ⟨j, rfl⟩ := heH.1
        exact congrArg f (huniq_j₀ j hx₀e)
      have hnot_j₀ : f j₀ ∉ q.edges :=
        notMem_edges_of_unique_inc hj₀_mem q hq hxx₀ hrx₀ huniq_e
      have hsub : ∀ e ∈ q.edges, e ∈ (SimpleGraph.fromEdgeSet (Set.range f')).edgeSet := by
        intro e he
        have heH := q.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_fromEdgeSet] at heH ⊢
        obtain ⟨j, rfl⟩ := heH.1
        have hne : j ≠ j₀ := fun h ↦ hnot_j₀ (h ▸ he)
        exact ⟨⟨eC.symm ⟨j, hne⟩, by simp [f']⟩, heH.2⟩
      exact ⟨r, Set.mem_insert_of_mem _ hrR, ⟨q.transfer _ hsub⟩⟩
    have hsubeq : M.submatrix (fun a ↦ (eR a).val) (fun a ↦ (eC a).val) =
        Matrix.of fun (x j : {x : V // x ∉ R'}) ↦
          (if x.val = (f' j).out.fst then (1 : ℝ) else 0) -
            (if x.val = (f' j).out.snd then 1 else 0) :=
      Matrix.ext fun _ _ ↦ rfl
    rw [det_sq_eq_submatrix_sq_of_row_single M x₀ j₀ eR eC hzero hpm, hsubeq]
    exact det_incSubmatrix_sq_eq_one_aux n R' f' hcardR' hinj' hdiag' hreach'

private lemma det_setGroundedLapMatrix_eq_sum_rootedForests [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (R : Set V) [DecidablePred (· ∈ R)] :
    (G.setGroundedLapMatrix w R).det =
      ∑ F ∈ G.edgeFinset.powersetCard (Fintype.card {x : V // x ∉ R}),
        @ite ℝ (∀ x ∉ R, ∃ r ∈ R, (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x r)
          (Classical.propDecidable _) (∏ e ∈ F, w e) 0 := by
  classical
  let ι := {x : V // x ∉ R}
  let κ := {e : Sym2 V // e ∈ G.edgeSet}
  have hfac : ((Fintype.card ι).factorial : ℝ) * (G.setGroundedLapMatrix w R).det =
      ∑ f : ι → κ, (∏ i : ι, w (f i).val) *
        ((groundedIncMat G R).submatrix id f).det ^ 2 := by
    rw [setGroundedLapMatrix_eq_incMat_mul G w R,
      Matrix.factorial_mul_det_mul_diagonal_mul_conjTranspose (groundedIncMat G R)
        (fun e : κ ↦ w e.val)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [star_trivial, sq]
  have hsub_inj : (∑ f : ι → κ, (∏ i : ι, w (f i).val) *
        ((groundedIncMat G R).submatrix id f).det ^ 2) =
      ∑ f ∈ Finset.univ.filter (fun f : ι → κ ↦ Function.Injective f),
        (∏ i : ι, w (f i).val) * ((groundedIncMat G R).submatrix id f).det ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hinj : Function.Injective f
    · rw [ite_eq_left hinj]
    · rw [ite_eq_right hinj]
      have hne : ∃ i j : ι, i ≠ j ∧ f i = f j := by
        by_contra h
        push Not at h
        exact hinj fun i j hij ↦ by_contra fun hne' ↦ h i j hne' hij
      obtain ⟨i, j, hij, hfij⟩ := hne
      have hdet0 : ((groundedIncMat G R).submatrix id f).det = 0 := by
        rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
        exact Matrix.det_submatrix_eq_zero_of_apply_eq (groundedIncMat G R)ᵀ id hij hfij
      rw [hdet0, sq, mul_zero, mul_zero]
  rw [hsub_inj] at hfac
  let img : (ι → κ) → Finset (Sym2 V) := fun f ↦ Finset.univ.image fun i ↦ (f i).val
  have hmaps : ∀ f ∈ Finset.univ.filter (fun f : ι → κ ↦ Function.Injective f),
      img f ∈ G.edgeFinset.powersetCard (Fintype.card ι) := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact G.mem_edgeFinset.mpr (f i).property
    · rw [Finset.card_image_of_injective Finset.univ (fun i j h ↦ hinj (Subtype.ext h)),
        Finset.card_univ]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hfac
  have hfib : ∀ F ∈ G.edgeFinset.powersetCard (Fintype.card ι),
      (∑ f ∈ (Finset.univ.filter fun f : ι → κ ↦ Function.Injective f).filter (fun f ↦ img f = F),
        (∏ i : ι, w (f i).val) * ((groundedIncMat G R).submatrix id f).det ^ 2) =
      ((Fintype.card ι).factorial : ℝ) *
        (@ite ℝ (∀ x ∉ R, ∃ r ∈ R, (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x r)
          (Classical.propDecidable _) (∏ e ∈ F, w e) 0) := by
    intro F hF
    obtain ⟨hFsub, hFcard⟩ := Finset.mem_powersetCard.mp hF
    have hconst : ∀ f ∈ (Finset.univ.filter fun f : ι → κ ↦ Function.Injective f).filter
          (fun f ↦ img f = F),
        (∏ i : ι, w (f i).val) * ((groundedIncMat G R).submatrix id f).det ^ 2 =
          @ite ℝ (∀ x ∉ R, ∃ r ∈ R, (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x r)
            (Classical.propDecidable _) (∏ e ∈ F, w e) 0 := by
      intro f hf
      have hf1 := Finset.mem_filter.mp hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf1.1).2
      have himg : img f = F := hf1.2
      have hprod : (∏ i : ι, w (f i).val) = ∏ e ∈ F, w e := by
        rw [← himg, Finset.prod_image (fun i _ j _ h ↦ hinj (Subtype.ext h))]
      have hrange : Set.range (fun i : ι ↦ (f i).val) = (F : Set (Sym2 V)) := by
        rw [← himg]
        ext e
        simp [img]
      have hdiag : ∀ i : ι, ¬ (f i).val.IsDiag :=
        fun i ↦ G.not_isDiag_of_mem_edgeSet (f i).property
      have hmat : (groundedIncMat G R).submatrix id f =
          Matrix.of fun (x j : ι) ↦
            (if x.val = (f j).val.out.fst then (1 : ℝ) else 0) -
              (if x.val = (f j).val.out.snd then 1 else 0) :=
        Matrix.ext fun _ _ ↦ rfl
      by_cases hreach : ∀ x ∉ R, ∃ r ∈ R,
          (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x r
      · rw [ite_eq_left hreach, hprod, hmat,
          det_incSubmatrix_sq_eq_one_aux (Fintype.card ι) R (fun i ↦ (f i).val) rfl
            (Subtype.val_injective.comp hinj) hdiag (by rwa [hrange]), mul_one]
      · rw [ite_eq_right hreach]
        push Not at hreach
        obtain ⟨x₀, hx₀, hno⟩ := hreach
        rw [hmat,
          det_incSubmatrix_eq_zero_of_not_reachable R (fun i ↦ (f i).val) hdiag hx₀
            (by rwa [hrange]), sq, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_fib :
        ((Finset.univ.filter fun f : ι → κ ↦ Function.Injective f).filter
          fun f ↦ img f = F).card = (Fintype.card ι).factorial := by
      let S := (Finset.univ.filter fun f : ι → κ ↦ Function.Injective f).filter fun f ↦ img f = F
      have hcard_eq : Fintype.card {e : Sym2 V // e ∈ F} = Fintype.card ι := by
        rw [Fintype.card_coe, hFcard]
      let e0 : {e : Sym2 V // e ∈ F} ≃ ι := Fintype.equivOfCardEq hcard_eq
      let φ : S ≃ Equiv.Perm ι :=
        { toFun := fun f ↦
            (Equiv.ofBijective
              (fun i : ι ↦ ⟨(f.val i).val, by
                have hf := Finset.mem_filter.mp f.property
                rw [← hf.2]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun i j h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp f.property).1).2
                  (Subtype.ext (Subtype.mk.inj h)), hcard_eq.symm⟩)).trans e0
          invFun := fun σ ↦
            ⟨fun i ↦ ⟨(e0.symm (σ i)).val, G.mem_edgeFinset.mp (hFsub (e0.symm (σ i)).property)⟩,
              by
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · intro i j hij
                  exact σ.injective (e0.symm.injective (Subtype.ext (Subtype.mk.inj hij)))
                · ext e
                  simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨i, rfl⟩
                    exact (e0.symm (σ i)).property
                  · intro he
                    exact ⟨σ.symm (e0 ⟨e, he⟩), by simp⟩⟩
          left_inv := fun f ↦ by
            ext i
            simp
          right_inv := fun σ ↦ by
            ext i
            simp }
      rw [← Fintype.card_coe, Fintype.card_congr φ, Fintype.card_perm]
    exact_mod_cast hcard_fib
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum] at hfac
  have hne0 : ((Fintype.card ι).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_left_cancel₀ hne0 hfac

/-- **Path-contracted Matrix--Tree identity** for any simple path `p : G.Walk u v` (`p.IsPath`). -/
theorem det_groundedLapMatrix_path [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (∏ e ∈ p.edges.toFinset, w e) * (G.setGroundedLapMatrix w {x | x ∈ p.support}).det =
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (p.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 := by
  classical
  let R : Set V := {x | x ∈ p.support}
  let P : Finset (Sym2 V) := p.edges.toFinset
  have hP_card : P.card + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, List.toFinset_card_of_nodup hp.support_nodup,
      Walk.length_edges, Walk.length_support]
  have hR_card : p.support.toFinset.card + Fintype.card {x : V // x ∉ R} = Fintype.card V := by
    have h1 : Fintype.card {x : V // x ∈ R} = p.support.toFinset.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.val, List.mem_toFinset.mpr x.property⟩,
          fun x ↦ ⟨x.val, List.mem_toFinset.mp x.property⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h2 := Fintype.card_subtype_compl (· ∈ R)
    have hle : Fintype.card {x : V // x ∈ R} ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  have hP_coe : (P : Set (Sym2 V)) = p.edgeSet := by
    ext e; simp [P]
  have hdisj_tree : ∀ F ∈ (G.edgeFinset.powersetCard (Fintype.card {x : V // x ∉ R})).filter
      (fun F : Finset (Sym2 V) ↦
        ∀ x ∉ R, ∃ r ∈ R, (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x r),
      Disjoint F P ∧
        SimpleGraph.fromEdgeSet ((F : Set (Sym2 V)) ∪ p.edgeSet) ∈ G.spanningTrees ∧
        (SimpleGraph.fromEdgeSet ((F : Set (Sym2 V)) ∪ p.edgeSet)).edgeSet =
          (F : Set (Sym2 V)) ∪ p.edgeSet := by
    intro F hF
    obtain ⟨hFpc, hFreach⟩ := Finset.mem_filter.mp hF
    obtain ⟨hFsub, hFcard⟩ := Finset.mem_powersetCard.mp hFpc
    let T : SimpleGraph V := SimpleGraph.fromEdgeSet ((F : Set (Sym2 V)) ∪ p.edgeSet)
    have hTedge : T.edgeSet = (F : Set (Sym2 V)) ∪ p.edgeSet := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      refine ⟨And.left, fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet ?_⟩⟩
      rcases he with heF | heP
      · exact G.mem_edgeFinset.mp (hFsub heF)
      · exact p.edges_subset_edgeSet (p.mem_edgeSet.mp heP)
    have hTG : T ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp (by
      rw [hTedge]
      exact Set.union_subset (fun e he ↦ G.mem_edgeFinset.mp (hFsub he))
        (fun e he ↦ p.edges_subset_edgeSet (p.mem_edgeSet.mp he)))
    have hPsubT : p.edgeSet ⊆ T.edgeSet := by rw [hTedge]; exact Set.subset_union_right
    have hFsubT : SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) ≤ T :=
      SimpleGraph.fromEdgeSet_mono Set.subset_union_left
    have hTconn : T.Connected := by
      have : Nonempty V := ⟨v⟩
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      have hreach_v : ∀ z : V, T.Reachable z v := fun z ↦ by
        have hR_v : ∀ r ∈ R, T.Reachable r v := fun r hr ↦
          ⟨(p.dropUntil r hr).transfer T fun e he ↦
            hPsubT (p.mem_edgeSet.mpr (Walk.edges_dropUntil_subset_edges p hr he))⟩
        by_cases hz : z ∈ R
        · exact hR_v z hz
        · obtain ⟨r, hr, hzr⟩ := hFreach z hz
          exact (hzr.mono hFsubT).trans (hR_v r hr)
      exact (hreach_v x).trans (hreach_v y).symm
    obtain ⟨T₀, hT₀T, hT₀tree⟩ := hTconn.exists_isTree_le
    have hT₀card : T₀.edgeSet.ncard + 1 = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using hT₀tree.ncard_edgeSet_add_one
    have hT_finset : T.edgeSet.toFinset = F ∪ P := by
      ext e; simp [hTedge, P]
    have hT_ncard : T.edgeSet.ncard = (F ∪ P).card := by
      rw [← Set.ncard_coe_finset, ← hT_finset, Set.coe_toFinset]
    have hle1 : T₀.edgeSet.ncard ≤ (F ∪ P).card :=
      hT_ncard ▸ Set.ncard_le_ncard (edgeSet_mono hT₀T) (Set.toFinite _)
    have hle2 : (F ∪ P).card ≤ F.card + P.card := Finset.card_union_le F P
    have hcard_union : (F ∪ P).card = F.card + P.card := by omega
    have hdisj : Disjoint F P := by
      have hi := Finset.card_union_add_card_inter F P
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hTtree : T.IsTree :=
      SimpleGraph.isTree_iff_connected_and_card.mpr
        ⟨hTconn, by rw [Nat.card_coe_set_eq, hT_ncard, Nat.card_eq_fintype_card]; omega⟩
    exact ⟨hdisj, mem_spanningTrees_iff.mpr ⟨hTG, hTtree⟩, hTedge⟩
  rw [det_setGroundedLapMatrix_eq_sum_rootedForests G w R, ← Finset.sum_filter,
    show (∑ F ∈ G.edgeFinset.powersetCard (Fintype.card {x : V // x ∉ R}),
        @ite ℝ (∀ x ∉ R, ∃ r ∈ R, (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x r)
          (Classical.propDecidable _) (∏ e ∈ F, w e) 0) =
      ∑ F ∈ (G.edgeFinset.powersetCard (Fintype.card {x : V // x ∉ R})).filter
        (fun F : Finset (Sym2 V) ↦
          ∀ x ∉ R, ∃ r ∈ R, (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x r),
        ∏ e ∈ F, w e from by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun F _ ↦ by
        by_cases h : ∀ x ∉ R, ∃ r ∈ R,
          (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x r <;> simp [h],
    Finset.mul_sum]
  refine Finset.sum_nbij
    (fun F ↦ SimpleGraph.fromEdgeSet ((F : Set (Sym2 V)) ∪ p.edgeSet)) ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨_, hmem, hTedge⟩ := hdisj_tree F hF
    exact Finset.mem_filter.mpr ⟨hmem, by rw [hTedge]; exact Set.subset_union_right⟩
  · intro F₁ hF₁ F₂ hF₂ hEq
    obtain ⟨hdisj₁, _, hE₁⟩ := hdisj_tree F₁ (Finset.mem_coe.mp hF₁)
    obtain ⟨hdisj₂, _, hE₂⟩ := hdisj_tree F₂ (Finset.mem_coe.mp hF₂)
    have hU : (F₁ : Set (Sym2 V)) ∪ p.edgeSet = (F₂ : Set (Sym2 V)) ∪ p.edgeSet := by
      rw [← hE₁, ← hE₂]; exact congrArg SimpleGraph.edgeSet hEq
    have hU' : F₁ ∪ P = F₂ ∪ P := by
      rw [← Finset.coe_inj, Finset.coe_union, Finset.coe_union, hP_coe, hU]
    ext e
    exact ⟨fun he₁ ↦ (Finset.mem_union.mp (hU' ▸ Finset.mem_union_left P he₁)).resolve_right
        (Finset.disjoint_left.mp hdisj₁ he₁),
      fun he₂ ↦ (Finset.mem_union.mp (hU'.symm ▸ Finset.mem_union_left P he₂)).resolve_right
        (Finset.disjoint_left.mp hdisj₂ he₂)⟩
  · intro T hT
    obtain ⟨hTmem, hPT⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hT)
    obtain ⟨hTG, hTtree⟩ := mem_spanningTrees_iff.mp hTmem
    let F : Finset (Sym2 V) := T.edgeSet.toFinset \ P
    have hPsubT : P ⊆ T.edgeSet.toFinset := fun e he ↦
      Set.mem_toFinset.mpr (hPT (by simpa [P] using he))
    have hTcard : T.edgeSet.toFinset.card + 1 = Fintype.card V := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_eq_fintype_card]
      exact hTtree.ncard_edgeSet_add_one
    have hFcard : F.card = Fintype.card {x : V // x ∉ R} := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsubT]
      omega
    have hFsub : F ⊆ G.edgeFinset := fun e he ↦
      G.mem_edgeFinset.mpr (edgeSet_mono hTG (Set.mem_toFinset.mp (Finset.mem_sdiff.mp he).1))
    have hFreach : ∀ x ∉ R, ∃ r ∈ R,
        (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable x r := by
      intro x hx
      have hwalk : ∀ {a b : V} (q : T.Walk a b), b ∈ R →
          ∃ r ∈ R, (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable a r := by
        intro a b q hb
        induction q with
        | nil => exact ⟨_, hb, Reachable.rfl⟩
        | @cons a c b hac q' ih =>
          by_cases ha : a ∈ R
          · exact ⟨a, ha, Reachable.rfl⟩
          · obtain ⟨r, hr, hcr⟩ := ih hb
            have heF : s(a, c) ∈ (F : Set (Sym2 V)) := by
              rw [Finset.mem_coe, Finset.mem_sdiff]
              refine ⟨Set.mem_toFinset.mpr (T.mem_edgeSet.mpr hac), fun hmemP ↦ ?_⟩
              exact ha (Walk.fst_mem_support_of_mem_edges p (List.mem_toFinset.mp hmemP))
            exact ⟨r, hr, (SimpleGraph.Adj.reachable
              ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨heF, hac.ne⟩)).trans hcr⟩
      obtain ⟨q⟩ := hTtree.connected.preconnected x v
      exact hwalk q p.end_mem_support
    refine ⟨F, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hFsub, hFcard⟩, hFreach⟩), ?_⟩
    have hFP : (F : Set (Sym2 V)) ∪ p.edgeSet = T.edgeSet := by
      rw [← hP_coe, ← Finset.coe_union, Finset.sdiff_union_of_subset hPsubT, Set.coe_toFinset]
    dsimp only
    rw [hFP, SimpleGraph.fromEdgeSet_edgeSet]
  · intro F hF
    obtain ⟨hdisj, _, hTedge⟩ := hdisj_tree F hF
    rw [mul_comm, ← Finset.prod_union hdisj, spanningTreeWeight_def]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext e
    rw [SimpleGraph.mem_edgeFinset, hTedge]
    simp [P]

/-- Extensional congruence for grounded Laplacian determinants along equal boundary sets `S = T`. -/
theorem groundedLapMatrix_det_congr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) {S T : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (h : S = T) :
    (G.setGroundedLapMatrix w S).det = (G.setGroundedLapMatrix w T).det := by
  let e : {x : V // x ∉ S} ≃ {x : V // x ∉ T} :=
    ⟨fun x ↦ ⟨x.val, h ▸ x.property⟩, fun x ↦ ⟨x.val, h.symm ▸ x.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [show G.setGroundedLapMatrix w S = (G.setGroundedLapMatrix w T).submatrix e e from
    Matrix.ext fun _ _ ↦ rfl, Matrix.det_submatrix_equiv_self e]

/-- **Kirchhoff's weighted Matrix--Tree theorem** at root vertex `r : V`. -/
theorem det_groundedLapMatrix_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (r : V) :
    (G.setGroundedLapMatrix w {r}).det = G.spanningTreePartitionFun w := by
  have hp := det_groundedLapMatrix_path G w (Walk.IsPath.nil : (Walk.nil : G.Walk r r).IsPath)
  have hsupp : {x : V | x ∈ (Walk.nil : G.Walk r r).support} = {r} := by ext x; simp
  rw [Walk.edges_nil, List.toFinset_nil, Finset.prod_empty, one_mul,
    groundedLapMatrix_det_congr G w hsupp] at hp
  rw [hp, spanningTreePartitionFun_def]
  exact Finset.sum_congr rfl fun T _ ↦ by simp [Walk.edgeSet_nil]

end PrincipalMinorMatrixTree

section GroundedCramerAndKirchhoff
variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma markovChainLaw_shift_one_real (κ : Kernel V V) [IsMarkovKernel κ]
    {E : Set (ℕ → V)} (hEm : MeasurableSet E) (x : V) :
    (markovChainLaw (Measure.dirac x) κ).real ((shift V)^[1] ⁻¹' E) =
      ∑ y : V, (κ x).real {y} * (markovChainLaw (Measure.dirac y) κ).real E := by
  have hP : markovChainLaw (Measure.dirac x) κ ((shift V)^[1] ⁻¹' E) =
      ∑ y : V, κ.markovChainKernel y E * (κ x) {y} := by
    rw [← Measure.map_apply (measurable_shift_iterate 1) hEm,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hEm κ.markovChainKernel.measurable.aemeasurable, lintegral_fintype]
  rw [Measure.real, hP,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [ENNReal.toReal_mul, Kernel.markovChainKernel_apply, mul_comm, Measure.real, Measure.real]

private lemma hittingAfter_zero_eq_one_of_notMem {S : Type*} {A : Set S} {ω : ℕ → S}
    (hω : ω 0 ∉ A) :
    Function.hittingAfter ω A 0 = Function.hittingAfter ω A 1 := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [Function.hittingAfter_le_iff (t := m), Function.hittingAfter_le_iff (t := m)]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hjA hω
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩

private lemma reaches_conductanceKernel_of_adj {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {x y : V} (hxy : G.Adj x y) :
    (conductanceKernel (G.weightedConductance w)).Reaches x y := by
  apply Kernel.reaches_of_pos
  have hwpos : 0 < w s(x, y) := hw _ (G.mem_edgeSet.mpr hxy)
  have hdeg : 0 < vertexConductance (G.weightedConductance w) x := by
    have hle := le_vertexConductance (G.weightedConductance w) x y
    rw [weightedConductance_of_adj hxy, Real.coe_toNNReal _ hwpos.le] at hle; linarith
  rw [conductanceKernel_apply_singleton_of_pos hdeg, weightedConductance_of_adj hxy,
    Real.coe_toNNReal _ hwpos.le, ENNReal.ofReal_pos]
  exact div_pos hwpos hdeg

/-- `conductanceKernel (G.weightedConductance w)` is `Measure.count`-irreducible when `0 < w`. -/
theorem isIrreducible_conductanceKernel_weightedConductance {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    Kernel.IsIrreducible Measure.count (conductanceKernel (G.weightedConductance w)) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y; obtain ⟨p⟩ := hG.preconnected x y
  induction p with
  | nil => exact Kernel.Reaches.refl _
  | cons hadj _ ih => exact (reaches_conductanceKernel_of_adj hw hadj).trans ih

/-- On a connected finite graph with `0 < w` on `G.edgeSet`, the conductance random walk hits any
nonempty target `B ⊆ V` in finite time almost surely from every vertex `x : V`. -/
theorem hittingAfter_ne_top_weightedConductance {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V} (hB : B.Nonempty) (x : V) :
    markovChainLaw (Measure.dirac x) (conductanceKernel (G.weightedConductance w))
      {ω | Function.hittingAfter ω B 0 ≠ ⊤} = 1 := by
  let κ := conductanceKernel (G.weightedConductance w)
  let _ := isIrreducible_conductanceKernel_weightedConductance hG hw; obtain ⟨b₀, hb₀⟩ := hB
  have hmean : κ.meanSetHittingTime {b₀} x ≠ ⊤ := by
    rw [Kernel.meanSetHittingTime_singleton]; exact κ.meanHittingTime_ne_top_of_isIrreducible x b₀
  have hhit0 :=
    κ.hittingAfter_ne_top_of_meanSetHittingTime_ne_top (measurableSet_singleton b₀) hmean
  exact le_antisymm prob_le_one (hhit0.symm.le.trans (measure_mono fun ω hω ↦
    ne_top_of_le_ne_top hω
      (Function.hittingAfter_set_antitone ω 0 (Set.singleton_subset_iff.mpr hb₀))))

/-- Positivity of `π_w(a) * ℙ_a(τ_B < τ_a^+)` for nonempty `B ⊆ V` and `a ∉ B`. -/
theorem vertexConductance_mul_escape_pos {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V} (hB : B.Nonempty) {a : V}
    (haB : a ∉ B) :
    0 < vertexConductance (G.weightedConductance w) a *
      (markovChainLaw (Measure.dirac a) (conductanceKernel (G.weightedConductance w))).real
        {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 1} := by
  let _ := isIrreducible_conductanceKernel_weightedConductance hG hw
  have hc := isConductanceNetwork_weightedConductance G w; obtain ⟨b₀, hb₀⟩ := hB
  have hab : a ≠ b₀ := fun h ↦ haB (h ▸ hb₀)
  have hpos0 : 0 < effectiveConductance (G.weightedConductance w) {a} {b₀} :=
    effectiveConductance_singleton_pos_of_meanHittingTime_ne_top hc hab
      (fun x ↦ (conductanceKernel _).meanHittingTime_ne_top_of_isIrreducible x a)
      (fun x ↦ (conductanceKernel _).meanHittingTime_ne_top_of_isIrreducible x b₀)
  rw [effectiveConductance_singleton_eq_mul_escape hc (Set.mem_singleton_iff.not.mpr hab)
    (fun x ↦ hittingAfter_ne_top_weightedConductance hG hw ⟨b₀, Or.inr rfl⟩ x)] at hpos0
  exact lt_of_lt_of_le hpos0 (mul_le_mul_of_nonneg_left
    (measureReal_mono fun ω hω ↦ lt_of_le_of_lt
      (Function.hittingAfter_set_antitone ω 0 (Set.singleton_subset_iff.mpr hb₀)) hω)
    (vertexConductance_nonneg _ a))

/-- First-step escape identity `1 - ∑ y, κ(a, {y}) * ℙ_y(τ_a < τ_B) = ℙ_a(τ_B < τ_a^+)`. -/
theorem one_sub_sum_hitBeforeProb_eq_escape (κ : Kernel V V) [IsMarkovKernel κ]
    {a : V} {B : Set V} (haB : a ∉ B)
    (hhit : ∀ x : V, markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω ({a} ∪ B) 0 ≠ ⊤} = 1) :
    1 - ∑ y : V, (κ a).real {y} * κ.hitBeforeProb {a} B y =
      (markovChainLaw (Measure.dirac a) κ).real
        {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 1} := by
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have ha : MeasurableSet ({a} : Set V) := measurableSet_singleton a
  have hcomp : ∀ y : V, κ.hitBeforeProb B {a} y = 1 - κ.hitBeforeProb {a} B y := fun y ↦
    eq_sub_of_add_eq' (κ.hitBeforeProb_add_symm_eq_one ha hB
      (Set.disjoint_singleton_left.mpr haB) (hhit y))
  have hsum1 : ∑ y : V, (κ a).real {y} = 1 := by
    rw [(by simp : (1 : ℝ) = ∫ _ : V, (1 : ℝ) ∂(κ a)), integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  have hae : ({ω : ℕ → V | Function.hittingAfter ω B 0 <
        Function.hittingAfter ω {a} 1} : Set (ℕ → V)) =ᵐ[
      markovChainLaw (Measure.dirac a) κ] ((shift V)^[1] ⁻¹' hitBeforeEvent B {a}) := by
    filter_upwards [κ.ae_eval_zero_eq_self a] with ω hω0
    simp only [Set.mem_preimage, mem_hitBeforeEvent_iff, Function.iterate_one]
    rw [hittingAfter_zero_eq_one_of_notMem (hω0.symm ▸ haB),
      Kernel.hittingAfter_one_eq_one_add_shift, Kernel.hittingAfter_one_eq_one_add_shift]
    cases Function.hittingAfter (shift V ω) B 0 <;>
      cases Function.hittingAfter (shift V ω) {a} 0 <;> simp
  rw [show 1 - ∑ y : V, (κ a).real {y} * κ.hitBeforeProb {a} B y =
      ∑ y : V, (κ a).real {y} * κ.hitBeforeProb B {a} y by
        simp_rw [hcomp, mul_sub, Finset.sum_sub_distrib, mul_one, hsum1],
    measureReal_congr hae, markovChainLaw_shift_one_real κ (measurableSet_hitBeforeEvent hB ha) a]
  simp_rw [Kernel.hitBeforeProb_def]

private lemma det_updateRow_single_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : n) :
    (A.updateRow v (Pi.single v 1)).det =
      (A.submatrix (Subtype.val : {x : n // x ≠ v} → n) Subtype.val).det := by
  let m := Fintype.card {x : n // x ≠ v}
  let e' : Fin m ≃ {x : n // x ≠ v} := (Fintype.equivFin {x : n // x ≠ v}).symm
  let e : Fin (m + 1) ≃ n :=
    ⟨Fin.cases v fun i ↦ (e' i).val, fun x ↦ if hx : x = v then 0 else (e'.symm ⟨x, hx⟩).succ,
     fun i ↦ Fin.cases (by simp) (fun j ↦ by simp [(e' j).property]) i,
     fun x ↦ by by_cases hx : x = v <;> simp [hx]⟩
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (A.updateRow v (Pi.single v 1)).submatrix e e
  rw [← Matrix.det_submatrix_equiv_self e (A.updateRow v (Pi.single v 1))]
  change B.det = _; rw [Matrix.det_succ_row_zero B]
  have h0 : ∀ j : Fin (m + 1), j ≠ 0 → B 0 j = 0 := fun j hj ↦ by
    simp [B, show e 0 = v from rfl, show e j ≠ v from fun h ↦ hj (e.injective h)]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [h0 j hj]) (by simp),
    show B 0 0 = 1 by simp [B, e],
    show B.submatrix Fin.succ (Fin.succAbove 0) =
      (A.submatrix (Subtype.val : {x : n // x ≠ v} → n) Subtype.val).submatrix e' e' from
      Matrix.ext fun i j ↦ by simp [B, e, updateRow_ne (e' i).property],
    Matrix.det_submatrix_equiv_self e']; simp

private lemma groundedLapMatrix_mulVec_hitBefore [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V}
    [DecidablePred (· ∈ B)] (hB : B.Nonempty) (a : {x : V // x ∉ B}) :
    let κ := conductanceKernel (G.weightedConductance w)
    let esc := (markovChainLaw (Measure.dirac a.val) κ).real
      {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a.val} 1}
    (G.setGroundedLapMatrix w B) *ᵥ
        (fun x : {x : V // x ∉ B} ↦
          κ.hitBeforeProb {a.val} B x.val /
            (vertexConductance (G.weightedConductance w) a.val * esc)) =
      Pi.single a 1 := by
  classical
  intro κ esc; have hw0 : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  have hpos := vertexConductance_mul_escape_pos hG hw hB a.property
  have hhitAB : ∀ x, markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω ({a.val} ∪ B) 0 ≠ ⊤} = 1 := fun x ↦
    hittingAfter_ne_top_weightedConductance hG hw (by obtain ⟨b, hb⟩ := hB; exact ⟨b, Or.inr hb⟩) x
  ext x
  have hdegx : 0 < vertexConductance (G.weightedConductance w) x.val := by
    obtain ⟨b₀, hb₀⟩ := hB; obtain ⟨p⟩ := hG.preconnected x.val b₀; cases p with
    | nil => exact absurd hb₀ x.property
    | @cons _ z _ hxz _ =>
      have hle := le_vertexConductance (G.weightedConductance w) x.val z
      rw [weightedConductance_of_adj hxz,
        Real.coe_toNNReal _ (hw0 _ (G.mem_edgeSet.mpr hxz))] at hle
      linarith [hw _ (G.mem_edgeSet.mpr hxz)]
  let f : V → ℝ := fun y ↦ κ.hitBeforeProb {a.val} B y
  have hrow : (∑ y : {y : V // y ∉ B}, G.edgeWeightedLapMatrix w x.val y.val * f y.val) =
      vertexConductance (G.weightedConductance w) x.val *
        (f x.val - ∑ y : V, (κ x.val).real {y} * f y) := by
    have hfull : (∑ y : {y : V // y ∉ B}, G.edgeWeightedLapMatrix w x.val y.val * f y.val) =
        ∑ y : V, G.edgeWeightedLapMatrix w x.val y * f y := by
      let g : V → ℝ := fun y ↦ G.edgeWeightedLapMatrix w x.val y * f y
      change (∑ y : {y : V // y ∉ B}, g y.val) = ∑ y : V, g y
      rw [← Finset.sum_subtype (Finset.univ.filter (fun y : V ↦ y ∉ B)) (by simp)]
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
      simp [g, f, κ.hitBeforeProb_of_mem_right B.to_countable.measurableSet (by simpa using hy)]
    have hsplit2 : (∑ y : V, vertexConductance (G.weightedConductance w) x.val *
          ((κ x.val).real {y} * f y)) =
        ∑ y ∈ Finset.univ.erase x.val,
          vertexConductance (G.weightedConductance w) x.val * ((κ x.val).real {y} * f y) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x.val)]
      have hself : (κ x.val).real {x.val} = 0 := by
        rw [conductanceKernel_real_singleton_of_pos hdegx, weightedConductance_self,
          NNReal.coe_zero, zero_div]
      simp [hself]
    rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ x.val), mul_sub, Finset.mul_sum, hsplit2,
      weightedLapMatrix_apply_self, ← vertexConductance_weightedConductance G hw0 x.val,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [edgeWeightedLapMatrix_apply_of_ne G w (Finset.mem_erase.mp hy).1.symm,
      conductanceKernel_real_singleton_of_pos hdegx, ← mul_assoc, mul_div_cancel₀ _ hdegx.ne']
    by_cases hadj : G.Adj x.val y
    · rw [ite_eq_left hadj, weightedConductance_of_adj hadj,
        Real.coe_toNNReal _ (hw0 _ (G.mem_edgeSet.mpr hadj))]; ring
    · rw [ite_eq_right hadj, weightedConductance_of_not_adj hadj, NNReal.coe_zero]; ring
  have hmul : (G.setGroundedLapMatrix w B *ᵥ
      (fun y : {y : V // y ∉ B} ↦
        f y.val / (vertexConductance (G.weightedConductance w) a.val * esc))) x =
      (∑ y : {y : V // y ∉ B}, G.edgeWeightedLapMatrix w x.val y.val * f y.val) /
        (vertexConductance (G.weightedConductance w) a.val * esc) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_div_assoc]
  change (G.setGroundedLapMatrix w B *ᵥ (fun y : {y : V // y ∉ B} ↦
    f y.val / (vertexConductance (G.weightedConductance w) a.val * esc))) x = _
  rw [hmul, hrow]; by_cases hxa : x = a
  · subst hxa
    rw [show f x.val = 1 from κ.hitBeforeProb_of_mem_left (measurableSet_singleton x.val)
        B.to_countable.measurableSet (Set.mem_singleton x.val) x.property,
      one_sub_sum_hitBeforeProb_eq_escape κ x.property hhitAB, div_self hpos.ne', Pi.single_eq_same]
  · have hharm : f x.val = ∑ y : V, (κ x.val).real {y} * f y := by
      dsimp only [f]
      rw [κ.hitBeforeProb_eq_integral (measurableSet_singleton a.val) B.to_countable.measurableSet
        (by simp [show x.val ≠ a.val from fun h ↦ hxa (Subtype.ext h), x.property]),
        integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]
    rw [hharm, sub_self, mul_zero, zero_div, Pi.single_eq_of_ne hxa]

/-- **Grounded Laplacian Cramer--escape factorization** for nonempty `B ⊆ V` and `a ∉ B`. -/
theorem det_groundedLapMatrix_insert [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V} [DecidablePred (· ∈ B)]
    (hB : B.Nonempty) {a : V} (haB : a ∉ B) :
    (G.setGroundedLapMatrix w B).det =
      vertexConductance (G.weightedConductance w) a *
        (markovChainLaw (Measure.dirac a) (conductanceKernel (G.weightedConductance w))).real
          {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 1} *
        (G.setGroundedLapMatrix w (insert a B)).det := by
  let c := G.weightedConductance w; let κ := conductanceKernel c
  let a' : {x : V // x ∉ B} := ⟨a, haB⟩
  let esc := (markovChainLaw (Measure.dirac a) κ).real
    {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 1}
  let M := G.setGroundedLapMatrix w B
  let u : {x : V // x ∉ B} → ℝ :=
    fun x ↦ κ.hitBeforeProb {a} B x.val / (vertexConductance c a * esc)
  have hMu : M *ᵥ u = Pi.single a' 1 := groundedLapMatrix_mulVec_hitBefore hG hw hB a'
  have hcoord : M.det * u a' = M.adjugate a' a' := by
    have h1 := congrFun (hMu ▸ (show M.adjugate *ᵥ (M *ᵥ u) = M.det • u by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec])) a'
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at h1; exact h1.symm
  have hua' : u a' = (vertexConductance c a * esc)⁻¹ := by
    simp [u, a', κ.hitBeforeProb_of_mem_left (measurableSet_singleton a)
      B.to_countable.measurableSet (Set.mem_singleton a) haB, one_div]
  have hpos := vertexConductance_mul_escape_pos hG hw hB haB
  let eIns : {x : {y : V // y ∉ B} // x ≠ a'} ≃ {x : V // x ∉ insert a B} :=
    ⟨fun x ↦ ⟨x.val.val, fun h ↦ (Set.mem_insert_iff.mp h).elim
        (fun hx ↦ x.property (Subtype.ext hx)) x.val.property⟩,
     fun x ↦ ⟨⟨x.val, fun hxB ↦ x.property (Set.mem_insert_of_mem a hxB)⟩,
        fun h ↦ x.property (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hua', show M.adjugate a' a' = (G.setGroundedLapMatrix w (insert a B)).det by
    rw [Matrix.adjugate_apply, det_updateRow_single_self,
      show M.submatrix (Subtype.val : {x : {y : V // y ∉ B} // x ≠ a'} → {y : V // y ∉ B})
        Subtype.val = (G.setGroundedLapMatrix w (insert a B)).submatrix eIns eIns from
        Matrix.ext fun _ _ ↦ rfl, Matrix.det_submatrix_equiv_self eIns]] at hcoord
  have hEq := congrArg (fun t ↦ (vertexConductance c a * esc) * t) hcoord
  rwa [mul_left_comm, mul_inv_cancel₀ hpos.ne', mul_one] at hEq

/-- Every grounded Laplacian determinant `det(L_{G, w}[Bᶜ])` for nonempty `B ⊆ V` is positive. -/
theorem det_groundedLapMatrix_pos [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {B : Set V} [DecidablePred (· ∈ B)]
    (hB : B.Nonempty) : 0 < (G.setGroundedLapMatrix w B).det := by
  obtain ⟨r, hr⟩ := hB; let S : Finset V := Finset.univ.filter fun x ↦ x ∈ B ∧ x ≠ r
  rw [groundedLapMatrix_det_congr G w (by
    ext x; simp only [S, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun hx ↦ by by_cases hxr : x = r <;> simp [hxr, hx],
      fun h ↦ h.elim (fun hxr ↦ hxr ▸ hr) And.left⟩ : B = insert r (S : Set V))]
  induction S using Finset.induction_on with
  | empty =>
    rw [groundedLapMatrix_det_congr G w (by simp : insert r ((∅ : Finset V) : Set V) = {r}),
      det_groundedLapMatrix_singleton]
    exact hG.spanningTreePartitionFun_pos hw
  | @insert a s has ih =>
    by_cases har : a = r
    · subst har
      rw [groundedLapMatrix_det_congr G w (by ext x; simp :
        insert a ((insert a s : Finset V) : Set V) = insert a (s : Set V))]; exact ih
    · have ha_not : a ∉ insert r (s : Set V) := by simp [har, has]
      have hfac := det_groundedLapMatrix_insert hG hw ⟨r, Set.mem_insert r _⟩ ha_not
      have hpos_fac := vertexConductance_mul_escape_pos hG hw ⟨r, Set.mem_insert r _⟩ ha_not
      rw [groundedLapMatrix_det_congr G w (by ext x; simp [or_left_comm] :
        insert r ((insert a s : Finset V) : Set V) = insert a (insert r (s : Set V)))]
      nlinarith

/-- **Kirchhoff's weighted edge-inclusion theorem (escape-probability form).** -/
theorem wustEdgeProb_eq_div_escape {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {u v : V} (huv : G.Adj u v) :
    G.wustEdgeProb w s(u, v) =
      w s(u, v) / (vertexConductance (G.weightedConductance w) u *
        (markovChainLaw (Measure.dirac u) (conductanceKernel (G.weightedConductance w))).real
          {ω | Function.hittingAfter ω {v} 0 < Function.hittingAfter ω {u} 1}) := by
  classical
  have hpath := det_groundedLapMatrix_path G w
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]) : huv.toWalk.IsPath)
  have hsum_eq : (∑ T ∈ G.spanningTrees,
        @ite ℝ (huv.toWalk.edgeSet ⊆ T.edgeSet) (Classical.propDecidable _)
          (T.spanningTreeWeight w) 0) =
      ∑ T ∈ G.spanningTrees,
        @ite ℝ (s(u, v) ∈ T.edgeSet) (Classical.propDecidable _) (T.spanningTreeWeight w) 0 :=
    Finset.sum_congr rfl fun T _ ↦
      if_congr (by simp [Walk.edgeSet_cons, Walk.edgeSet_nil]) rfl rfl
  rw [show (∏ e ∈ huv.toWalk.edges.toFinset, w e) = w s(u, v) by simp [Walk.edges_cons],
    groundedLapMatrix_det_congr G w (by ext x; simp :
      ({x : V | x ∈ huv.toWalk.support} : Set V) = insert u {v}), hsum_eq] at hpath
  have hdet_pos : 0 < (G.setGroundedLapMatrix w (insert u {v})).det :=
    det_groundedLapMatrix_pos hG hw ⟨v, Or.inr rfl⟩
  have hfac := det_groundedLapMatrix_insert hG hw (Set.singleton_nonempty v)
    (Set.mem_singleton_iff.not.mpr huv.ne)
  rw [det_groundedLapMatrix_singleton] at hfac
  have hpos_esc := vertexConductance_mul_escape_pos hG hw (Set.singleton_nonempty v)
    (Set.mem_singleton_iff.not.mpr huv.ne)
  rw [wustEdgeProb_def, ← hpath, hfac]; field_simp [hpos_esc.ne', hdet_pos.ne']

/-- **Kirchhoff's weighted effective-resistance theorem.** -/
theorem wustEdgeProb_eq_mul_effectiveResistance {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {u v : V} (huv : G.Adj u v) :
    G.wustEdgeProb w s(u, v) =
      w s(u, v) * ProbabilityTheory.effectiveResistance (G.weightedConductance w) u v := by
  rw [wustEdgeProb_eq_div_escape hG hw huv,
    ← effectiveConductance_singleton_eq_mul_escape (isConductanceNetwork_weightedConductance G w)
      (Set.mem_singleton_iff.not.mpr huv.ne)
      (fun x ↦ hittingAfter_ne_top_weightedConductance hG hw ⟨v, Or.inr rfl⟩ x),
    ProbabilityTheory.effectiveResistance_def, div_eq_mul_inv]

/-- **Maximum-degree lower bound on WUST edge inclusion** for `0 < w ≤ 1` on `G.edgeSet`. -/
theorem wustEdgeProb_ge_div_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw_pos : ∀ e ∈ G.edgeSet, 0 < w e) (hw_le : ∀ e ∈ G.edgeSet, w e ≤ 1)
    {u v : V} (huv : G.Adj u v) :
    w s(u, v) / (G.maxDegree : ℝ) ≤ G.wustEdgeProb w s(u, v) := by
  rw [wustEdgeProb_eq_div_escape hG hw_pos huv]
  refine div_le_div_of_nonneg_left (hw_pos _ (G.mem_edgeSet.mpr huv)).le
    (vertexConductance_mul_escape_pos hG hw_pos (Set.singleton_nonempty v)
      (Set.mem_singleton_iff.not.mpr huv.ne)) ?_
  exact (mul_le_mul_of_nonneg_left measureReal_le_one (vertexConductance_nonneg _ u)).trans
    ((mul_one _).le.trans (vertexConductance_weightedConductance_le_maxDegree G hw_le u))

end GroundedCramerAndKirchhoff

section Witnesses

/-- Negative witness: the disconnected graph `⊥ : SimpleGraph (Fin 2)` has no spanning trees. -/
theorem spanningTrees_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).spanningTrees = ∅ :=
  spanningTrees_eq_empty_of_not_connected fun h ↦ by
    obtain ⟨p⟩ := h.preconnected 0 1; cases p with | cons hadj _ => exact hadj

private lemma weightedLapMatrix_top_fin_three_self (x : Fin 3) :
    (⊤ : SimpleGraph (Fin 3)).edgeWeightedLapMatrix (fun _ ↦ 1) x x = 2 := by
  rw [weightedLapMatrix_apply_self, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (by fin_cases x <;> decide : ((⊤ : SimpleGraph (Fin 3)).neighborFinset x).card = 2)

/-- Concrete witness: `⊤ : SimpleGraph (Fin 3)` has `3` spanning trees. -/
theorem spanningTrees_top_fin_three_card : (⊤ : SimpleGraph (Fin 3)).spanningTrees.card = 3 := by
  have hdet := det_groundedLapMatrix_singleton (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) 0
  rw [spanningTreePartitionFun_one] at hdet
  let e2 : Fin 2 ≃ {x : Fin 3 // x ∉ ({0} : Set (Fin 3))} :=
    ⟨fun i ↦ if i = 0 then ⟨1, by simp⟩ else ⟨2, by simp⟩, fun x ↦ if x.val = 1 then 0 else 1,
     fun i ↦ by fin_cases i <;> rfl,
     fun ⟨x, hx⟩ ↦ by fin_cases x <;> [exact absurd (Set.mem_singleton 0) hx; rfl; rfl]⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    ((⊤ : SimpleGraph (Fin 3)).setGroundedLapMatrix (fun _ ↦ 1) {0}).submatrix e2 e2
  have hA : A.det = ((⊤ : SimpleGraph (Fin 3)).spanningTrees.card : ℝ) := by
    rw [Matrix.det_submatrix_equiv_self e2, hdet]
  rw [Matrix.det_fin_two] at hA; have h00 : A 0 0 = 2 := weightedLapMatrix_top_fin_three_self 1
  have h11 : A 1 1 = 2 := weightedLapMatrix_top_fin_three_self 2
  have hoff : ∀ {x y : Fin 3}, x ≠ y →
      (⊤ : SimpleGraph (Fin 3)).edgeWeightedLapMatrix (fun _ ↦ 1) x y = -1 := fun h ↦ by
    rw [edgeWeightedLapMatrix_apply_of_ne _ _ h]; simp [h]
  have h01 : A 0 1 = -1 := hoff (by decide); have h10 : A 1 0 = -1 := hoff (by decide)
  rw [h00, h11, h01, h10] at hA
  exact_mod_cast (by linarith : ((⊤ : SimpleGraph (Fin 3)).spanningTrees.card : ℝ) = 3)

/-- Concrete witness: under unit weights on `⊤ : SimpleGraph (Fin 3)`, `wustEdgeProb = 2 / 3`. -/
theorem wustEdgeProb_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).wustEdgeProb (fun _ ↦ 1) s(0, 2) = 2 / 3 := by
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  have hp := det_groundedLapMatrix_path (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
    (Walk.IsPath.cons Walk.IsPath.nil (by decide) : hadj.toWalk.IsPath)
  let _ : Unique {x : Fin 3 // x ∉ ({x | x ∈ hadj.toWalk.support} : Set (Fin 3))} :=
    { default := ⟨1, by simp [Walk.support_cons]⟩
      uniq := fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp [Walk.support_cons] at hx ⊢ }
  rw [wustEdgeProb_eq_wustPathProb_adj _ hadj, wustPathProb_def, ← hp, Matrix.det_unique,
    show ((⊤ : SimpleGraph (Fin 3)).setGroundedLapMatrix (fun _ ↦ 1)
      {x | x ∈ hadj.toWalk.support}) default default = 2 from
        weightedLapMatrix_top_fin_three_self 1,
    spanningTreePartitionFun_one, spanningTrees_top_fin_three_card]; simp

end Witnesses

end SimpleGraph

end

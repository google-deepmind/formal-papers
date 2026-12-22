/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity
public import PaperLib.Combinatorics.WeightedGraph.FormalOperator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Weighted Multiway Graph Cuts, Partitions, and Transfer Neighborhoods

This module develops foundational graph-cut infrastructure on finite undirected simple graphs
`G : SimpleGraph V` equipped with symmetric pair weights `w : Sym2 V → R`:

1. **Edge-supported weights, degrees, volumes, and cut boundaries
   (`PaperLib.SimpleGraph.pairEdgeWeight`, `PaperLib.SimpleGraph.weightedDeg`,
   `PaperLib.SimpleGraph.maxWeightedDeg`, `PaperLib.SimpleGraph.subsetVolume`,
   `PaperLib.SimpleGraph.cutBoundary`, `PaperLib.SimpleGraph.adjWeightMatrix`)**: bridges
   directly to `TauCeti.pairCutCapacity` (giving symmetric submodularity) and
   `WeightedGraph.IsGraphWeight`, with exact edge-set and neighbor-sum representations.
2. **$k$-way vertex labelings and proper partitions (`PaperLib.SimpleGraph.segment`,
   `PaperLib.SimpleGraph.IsProperCut`, `PaperLib.SimpleGraph.multiCutEdges`,
   `PaperLib.SimpleGraph.cutValue`)**: identifies ordered $k$-way vertex partitions with
   labelings `label : V → Fin k`, characterizes nonempty segments via surjectivity and
   cardinality bounds, and proves double-counting identities
   `two_nsmul_cutValue_eq_sum_cutBoundary` and `two_mul_cutValue_eq_sum_cutBoundary`.
3. **Transfer neighborhoods and cut metrics (`PaperLib.SimpleGraph.moveVertex`,
   `PaperLib.SimpleGraph.movePair`, `PaperLib.SimpleGraph.cutDiffCount`,
   `PaperLib.SimpleGraph.cutEdgeDist`, `PaperLib.SimpleGraph.induceLabel`)**: single-vertex and
   double-vertex transfer maps, label-difference distances, properness criteria for single moves,
   symmetric-difference metric axioms on cut edge sets, and restriction to induced subgraphs
   `G.induce S`.

## Main declarations

- `PaperLib.SimpleGraph.pairEdgeWeight`, `PaperLib.SimpleGraph.weightedDeg`,
  `PaperLib.SimpleGraph.maxWeightedDeg`, `PaperLib.SimpleGraph.subsetVolume`,
  `PaperLib.SimpleGraph.cutBoundary`, `PaperLib.SimpleGraph.adjWeightMatrix`,
  `PaperLib.SimpleGraph.isGraphWeight_adjWeightMatrix`,
  `PaperLib.SimpleGraph.isSymmSubmodular_cutBoundary`,
  `PaperLib.SimpleGraph.cutBoundary_eq_sum_edgeFinset`,
  `PaperLib.SimpleGraph.cutBoundary_eq_sum_neighborFinset`,
  `PaperLib.SimpleGraph.cutBoundary_le_subsetVolume`
- `PaperLib.SimpleGraph.segment`, `PaperLib.SimpleGraph.IsProperCut`,
  `PaperLib.SimpleGraph.isProperCut_iff_surjective`,
  `PaperLib.SimpleGraph.exists_isProperCut_iff`, `PaperLib.SimpleGraph.multiCutEdges`,
  `PaperLib.SimpleGraph.cutValue`,
  `PaperLib.SimpleGraph.two_nsmul_cutValue_eq_sum_cutBoundary`,
  `PaperLib.SimpleGraph.two_mul_cutValue_eq_sum_cutBoundary`,
  `PaperLib.SimpleGraph.half_sum_cutBoundary_eq_cutValue`,
  `PaperLib.SimpleGraph.sum_subsetVolume_sub_cutBoundary_eq`,
  `PaperLib.SimpleGraph.cutValue_le_half_totalVolume`
- `PaperLib.SimpleGraph.moveVertex`, `PaperLib.SimpleGraph.movePair`,
  `PaperLib.SimpleGraph.cutDiffCount`, `PaperLib.SimpleGraph.isProperCut_moveVertex_iff`,
  `PaperLib.SimpleGraph.cutEdgeDist`, `PaperLib.SimpleGraph.cutEdgeDist_triangle`,
  `PaperLib.SimpleGraph.induceLabel`, `PaperLib.SimpleGraph.induceWeight`
- `PaperLib.SimpleGraph.exists_cutValue_identity_finFour`,
  `PaperLib.SimpleGraph.exists_not_isProperCut_finFour`

## References

- B. Korte and J. Vygen, *Combinatorial Optimization*, Springer, 2012,
  DOI `10.1007/978-3-642-24488-9`.
- S. Chopra and M. R. Rao, *On the multiway cut polyhedron*, Networks 21 (1991), no. 1, 51–89,
  DOI `10.1002/net.3230210106`.
- G. Călinescu, H. Karloff, and Y. Rabani, *An Improved Approximation Algorithm for Multiway Cut*,
  J. Comput. System Sci. 60 (2000), no. 3, 564–574, DOI `10.1006/jcss.1999.1687`.
* Sihong Shao, Chuan Yang, *A Parallel Evolutionary Algorithm Framework for Graph $k$-CUT
  Problems*, arXiv:2607.17158 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Edge-Supported Weights, Degrees, Volumes, and Cut Boundaries -/

section EdgeWeights

variable {V R : Type*}

/-- Edge-supported pair weight induced by `w : Sym2 V → R` on `G`: equals `w s(u, v)` whenever
`G.Adj u v` and `0` otherwise. -/
@[expose]
def pairEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R) [Zero R]
    (e : Sym2 V) : R :=
  Sym2.lift ⟨fun u v ↦ if G.Adj u v then w s(u, v) else 0, fun u v ↦ by
    simp only [G.adj_comm, Sym2.eq_swap]⟩ e

lemma pairEdgeWeight_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R) [Zero R]
    (e : Sym2 V) :
    pairEdgeWeight G w e =
      Sym2.lift ⟨fun u v ↦ if G.Adj u v then w s(u, v) else 0, fun u v ↦ by
        simp only [G.adj_comm, Sym2.eq_swap]⟩ e := rfl

@[simp, grind =]
lemma pairEdgeWeight_mk (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R) [Zero R]
    (u v : V) :
    pairEdgeWeight G w s(u, v) = if G.Adj u v then w s(u, v) else 0 := rfl

@[grind =]
lemma pairEdgeWeight_diag (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R) [Zero R]
    (u : V) :
    pairEdgeWeight G w s(u, u) = 0 := by
  simp [pairEdgeWeight_mk]

lemma pairEdgeWeight_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → R} [Zero R]
    {u v : V} (h : G.Adj u v) :
    pairEdgeWeight G w s(u, v) = w s(u, v) := by
  simp [h]

lemma pairEdgeWeight_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → R} [Zero R]
    {u v : V} (h : ¬ G.Adj u v) :
    pairEdgeWeight G w s(u, v) = 0 := by
  simp [h]

lemma pairEdgeWeight_eq_zero_of_not_mem_edgeFinset {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → R} [Zero R] {e : Sym2 V}
    (he : e ∉ G.edgeFinset) :
    pairEdgeWeight G w e = 0 := by
  classical
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    exact pairEdgeWeight_of_not_adj he

/-- Vertex degree in `G` weighted by `w : Sym2 V → R`. -/
@[expose]
def weightedDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommMonoid R] (u : V) : R :=
  ∑ v ∈ G.neighborFinset u, w s(u, v)

lemma weightedDeg_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommMonoid R] (u : V) :
    weightedDeg G w u = ∑ v ∈ G.neighborFinset u, w s(u, v) := rfl

lemma weightedDeg_nonneg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {w : Sym2 V → R}
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (u : V) :
    0 ≤ weightedDeg G w u :=
  Finset.sum_nonneg fun v hv ↦ hw u v ((G.mem_neighborFinset u v).mp hv)

lemma card_neighborFinset_le_weightedDeg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} (hw : ∀ u v, G.Adj u v → 1 ≤ w s(u, v)) (u : V) :
    G.degree u ≤ weightedDeg G w u := by
  rw [← G.card_neighborFinset_eq_degree, weightedDeg_def, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv ↦ hw u v ((G.mem_neighborFinset u v).mp hv)

/-- Maximum weighted vertex degree $d_{\max}$ across all vertices of a nonempty finite graph. -/
@[expose]
def maxWeightedDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (w : Sym2 V → R) [AddCommMonoid R] [LinearOrder R] : R :=
  Finset.univ.sup' Finset.univ_nonempty (weightedDeg G w)

lemma maxWeightedDeg_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (w : Sym2 V → R) [AddCommMonoid R] [LinearOrder R] :
    maxWeightedDeg G w = Finset.univ.sup' Finset.univ_nonempty (weightedDeg G w) := rfl

lemma weightedDeg_le_maxWeightedDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] (w : Sym2 V → R) [AddCommMonoid R] [LinearOrder R] (u : V) :
    weightedDeg G w u ≤ maxWeightedDeg G w :=
  Finset.le_sup' (weightedDeg G w) (Finset.mem_univ u)

/-- Volume $\mathrm{vol}(S) = \sum_{u \in S} d_u$ of a vertex subset `S`. -/
@[expose]
def subsetVolume (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommMonoid R] (S : Finset V) : R :=
  ∑ u ∈ S, weightedDeg G w u

lemma subsetVolume_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommMonoid R] (S : Finset V) :
    subsetVolume G w S = ∑ u ∈ S, weightedDeg G w u := rfl

@[simp, grind =]
lemma subsetVolume_empty (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommMonoid R] :
    subsetVolume G w ∅ = 0 := by
  simp [subsetVolume_def]

@[simp, grind =]
lemma subsetVolume_singleton (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (w : Sym2 V → R)
    [AddCommMonoid R] (u : V) :
    subsetVolume G w {u} = weightedDeg G w u := by
  simp [subsetVolume_def]

lemma subsetVolume_nonneg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {w : Sym2 V → R}
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (S : Finset V) :
    0 ≤ subsetVolume G w S :=
  Finset.sum_nonneg fun u _ ↦ weightedDeg_nonneg hw u

lemma subsetVolume_add_compl [DecidableEq V] (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [AddCommMonoid R] (S : Finset V) :
    subsetVolume G w S + subsetVolume G w Sᶜ = subsetVolume G w Finset.univ := by
  rw [subsetVolume_def, subsetVolume_def, subsetVolume_def,
    Finset.sum_add_sum_compl S (weightedDeg G w)]

lemma subsetVolume_pos_of_adj {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {w : Sym2 V → R}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 < w s(u, v)) {S : Finset V} {u v : V}
    (hu : u ∈ S) (huv : G.Adj u v) :
    0 < subsetVolume G w S := by
  have hdu : 0 < weightedDeg G w u :=
    lt_of_lt_of_le (hw u v huv) <|
      Finset.single_le_sum (f := fun y ↦ w s(u, y))
        (fun y hy ↦ (hw u y ((G.mem_neighborFinset u y).mp hy)).le)
        ((G.mem_neighborFinset u v).mpr huv)
  exact lt_of_lt_of_le hdu <|
    Finset.single_le_sum (f := weightedDeg G w)
      (fun y _ ↦ weightedDeg_nonneg (fun a b hab ↦ (hw a b hab).le) y) hu

/-- Induced `V → V → ℝ` conductance matrix on `G` for bridging to `WeightedGraph`. -/
@[expose]
def adjWeightMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (u v : V) : ℝ :=
  if G.Adj u v then w s(u, v) else 0

lemma adjWeightMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (u v : V) :
    adjWeightMatrix G w u v = if G.Adj u v then w s(u, v) else 0 := rfl

/-- When edge weights are nonnegative on `G`, `adjWeightMatrix G w` satisfies
`WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_adjWeightMatrix (G : SimpleGraph V) [Finite V] [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) :
    WeightedGraph.IsGraphWeight (adjWeightMatrix G w) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun _ ↦ Summable.of_finite⟩
  · dsimp only [adjWeightMatrix]; split_ifs with h
    · exact hw x y h
    · exact le_rfl
  · dsimp only [adjWeightMatrix]; simp only [G.adj_comm, Sym2.eq_swap]
  · simp [adjWeightMatrix]

/-- Weighted vertex degree coincides with `WeightedGraph.weightedDegree (adjWeightMatrix G w)`. -/
theorem weightedDeg_eq_weightedDegree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (u : V) :
    weightedDeg G w u = WeightedGraph.weightedDegree (adjWeightMatrix G w) u := by
  rw [weightedDeg_def, WeightedGraph.weightedDegree_def, tsum_eq_sum (s := G.neighborFinset u)]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [adjWeightMatrix, (G.mem_neighborFinset u v).mp hv]
  · intro v hv
    have hnot : ¬ G.Adj u v := fun h ↦ hv ((G.mem_neighborFinset u v).mpr h)
    simp [adjWeightMatrix, hnot]

/-- Cut boundary weight $\mathrm{cut}(\partial S) = \sum_{\{u,v\} \in \partial S} w_{uv}$,
defined as `TauCeti.pairCutCapacity (pairEdgeWeight G w) S`. -/
noncomputable def cutBoundary (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [AddCommMonoid R] (S : Finset V) : R :=
  TauCeti.pairCutCapacity (pairEdgeWeight G w) S

lemma cutBoundary_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [AddCommMonoid R] (S : Finset V) :
    cutBoundary G w S = TauCeti.pairCutCapacity (pairEdgeWeight G w) S := by rfl

@[simp, grind =]
lemma cutBoundary_zero (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [AddCommMonoid R] :
    cutBoundary G (0 : Sym2 V → R) = 0 := by
  ext S
  have hpe : pairEdgeWeight G (0 : Sym2 V → R) = 0 := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v => simp
  simp [cutBoundary_def, hpe]

@[simp, grind =]
lemma cutBoundary_compl [DecidableEq V] (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [AddCommMonoid R] (S : Finset V) :
    cutBoundary G w Sᶜ = cutBoundary G w S :=
  TauCeti.pairCutCapacity_compl (pairEdgeWeight G w) S

/-- On a graph with nonnegative edge weights, `cutBoundary G w` is symmetric submodular. -/
theorem isSymmSubmodular_cutBoundary [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → R} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) :
    TauCeti.IsSymmSubmodular (cutBoundary G w) := by
  refine TauCeti.isSymmSubmodular_pairCutCapacity (pairEdgeWeight G w) fun x y _ ↦ ?_
  rw [pairEdgeWeight_mk]
  split_ifs with hadj
  · exact hw x y hadj
  · exact le_rfl

/-- `cutBoundary G w S` equals the sum of edge weights over edges in `G.edgeFinset` crossing
`S`. -/
theorem cutBoundary_eq_sum_edgeFinset (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommMonoid R] (S : Finset V)
    [DecidablePred fun e : Sym2 V ↦ e.Crosses (S : Set V)] :
    cutBoundary G w S =
      ∑ e ∈ G.edgeFinset with e.Crosses (S : Set V), w e := by
  rw [cutBoundary_def, TauCeti.pairCutCapacity_def]
  have hsub :
      (∑ e : Sym2 V, if e.Crosses (S : Set V) then pairEdgeWeight G w e else 0) =
        ∑ e ∈ G.edgeFinset, if e.Crosses (S : Set V) then pairEdgeWeight G w e else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ G.edgeFinset) fun e _ he ↦ ?_
    split_ifs
    · exact pairEdgeWeight_eq_zero_of_not_mem_edgeFinset he
    · rfl
  rw [hsub, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  classical
  rw [Finset.mem_filter] at he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : G.Adj u v := by simpa [mem_edgeFinset, mem_edgeSet] using he.1
    exact pairEdgeWeight_of_adj hadj

/-- `cutBoundary G w S` equals the single sum over ordered boundary arcs `(u, v)` with
`u ∈ S`, `v ∈ G.neighborFinset u`, and `v ∉ S`. -/
theorem cutBoundary_eq_sum_neighborFinset (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommMonoid R] (S : Finset V)
    [DecidablePred fun v : V ↦ v ∈ S] :
    cutBoundary G w S =
      ∑ u ∈ S, ∑ v ∈ G.neighborFinset u with v ∉ S, w s(u, v) := by
  classical
  rw [cutBoundary_eq_sum_edgeFinset]
  let crossPairs : Finset (Σ _ : V, V) :=
    S.sigma fun u ↦ (G.neighborFinset u).filter (fun v ↦ v ∉ S)
  have hsum :
      (∑ x ∈ crossPairs, w s(x.1, x.2)) =
        ∑ e ∈ G.edgeFinset with e.Crosses (S : Set V), w e := by
    refine Finset.sum_bij (fun x _ ↦ s(x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [crossPairs, Finset.mem_sigma, Finset.mem_filter, mem_neighborFinset] at hx
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.crosses_mk_iff,
        Finset.mem_coe]
      exact ⟨hx.2.1, Or.inl ⟨hx.1, hx.2.2⟩⟩
    · intro x hx y hy hxy
      simp only [crossPairs, Finset.mem_sigma, Finset.mem_filter, mem_neighborFinset] at hx hy
      rcases x with ⟨ux, vx⟩
      rcases y with ⟨uy, vy⟩
      dsimp only at hx hy hxy ⊢
      rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨_, h2⟩
      · subst h1; subst h2; rfl
      · exfalso; exact hx.2.2 (h2 ▸ hy.1)
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.crosses_mk_iff,
          Finset.mem_coe] at he
        rcases he with ⟨hadj, ⟨huS, hvS⟩ | ⟨hvS, huS⟩⟩
        · refine ⟨⟨u, v⟩, ?_, rfl⟩
          simp only [crossPairs, Finset.mem_sigma, Finset.mem_filter, mem_neighborFinset]
          exact ⟨huS, hadj, hvS⟩
        · refine ⟨⟨v, u⟩, ?_, Sym2.eq_swap⟩
          simp only [crossPairs, Finset.mem_sigma, Finset.mem_filter, mem_neighborFinset]
          exact ⟨hvS, hadj.symm, huS⟩
    · intro _ _; rfl
  rw [← hsum]
  exact Finset.sum_sigma S (fun u ↦ (G.neighborFinset u).filter (fun v ↦ v ∉ S))
    (fun x ↦ w s(x.1, x.2))

/-- Splitting the subset volume of `S` into its boundary weight plus twice the internal edge
weights summed across `u ∈ S, v ∈ N(u) ∩ S`. -/
theorem cutBoundary_add_internal_eq_subsetVolume (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommMonoid R] (S : Finset V)
    [DecidablePred fun v : V ↦ v ∈ S] :
    cutBoundary G w S + (∑ u ∈ S, ∑ v ∈ G.neighborFinset u with v ∈ S, w s(u, v)) =
      subsetVolume G w S := by
  classical
  rw [cutBoundary_eq_sum_neighborFinset, subsetVolume_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [add_comm, weightedDeg_def,
    Finset.sum_filter_add_sum_filter_not (G.neighborFinset u) (fun v ↦ v ∈ S)]

/-- For nonnegative edge weights, $\mathrm{cut}(\partial S) \le \mathrm{vol}(S)$. -/
theorem cutBoundary_le_subsetVolume (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → R} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (S : Finset V) :
    cutBoundary G w S ≤ subsetVolume G w S := by
  classical
  rw [← cutBoundary_add_internal_eq_subsetVolume G w S]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_)
  exact hw u v ((G.mem_neighborFinset u v).mp (Finset.mem_filter.mp hv).1)

/-- For nonnegative edge weights, $\mathrm{cut}(\partial S) \le
\min\{\mathrm{vol}(S), \mathrm{vol}(S^c)\}$. -/
theorem cutBoundary_le_min_subsetVolume_compl [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → R} [LinearOrder R] [AddCommMonoid R]
    [IsOrderedAddMonoid R] (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (S : Finset V) :
    cutBoundary G w S ≤ min (subsetVolume G w S) (subsetVolume G w Sᶜ) := by
  refine le_min (cutBoundary_le_subsetVolume G hw S) ?_
  rw [← cutBoundary_compl]
  exact cutBoundary_le_subsetVolume G hw Sᶜ

end EdgeWeights

/-! ### 2. $k$-Way Labelings, Proper Partitions, and Cut Value Identities -/

section PartitionsAndCuts

variable {V R : Type*} {k : ℕ}

/-- The `p`-th cut segment $S_p = \{v \in V \mid \mathrm{lab}(v) = p\}$ induced by a labeling
`label : V → Fin k`. -/
@[expose]
def segment [Fintype V] (label : V → Fin k) (p : Fin k) : Finset V :=
  Finset.univ.filter fun v ↦ label v = p

lemma segment_def [Fintype V] (label : V → Fin k) (p : Fin k) :
    segment label p = Finset.univ.filter fun v ↦ label v = p := rfl

@[simp, grind =]
lemma mem_segment_iff [Fintype V] (label : V → Fin k) (p : Fin k) (v : V) :
    v ∈ segment label p ↔ label v = p := by
  simp [segment_def]

lemma disjoint_segment_of_ne [Fintype V] (label : V → Fin k) {p q : Fin k} (hpq : p ≠ q) :
    Disjoint (segment label p) (segment label q) :=
  Finset.disjoint_left.mpr fun v hp hq ↦ hpq ((mem_segment_iff label p v).mp hp ▸
    (mem_segment_iff label q v).mp hq)

lemma biUnion_segment_eq_univ [DecidableEq V] [Fintype V] (label : V → Fin k) :
    Finset.univ.biUnion (segment label) = Finset.univ := by
  ext v
  simp [segment_def]

lemma sum_segment_eq_univ [Fintype V] {M : Type*} [AddCommMonoid M] (label : V → Fin k)
    (f : V → M) :
    ∑ p : Fin k, ∑ v ∈ segment label p, f v = ∑ v : V, f v := by
  classical
  have h := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin k))) (t := segment label)
    (fun p _ q _ hpq ↦ disjoint_segment_of_ne label hpq) (f := f)
  simpa [biUnion_segment_eq_univ] using h.symm

lemma sum_card_segment_eq_card [Fintype V] (label : V → Fin k) :
    ∑ p : Fin k, (segment label p).card = Fintype.card V := by
  have h := sum_segment_eq_univ label (fun _ : V ↦ (1 : ℕ))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] using h

lemma sum_subsetVolume_segment_eq_totalVolume (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [AddCommMonoid R] (label : V → Fin k) :
    ∑ p : Fin k, subsetVolume G w (segment label p) = subsetVolume G w Finset.univ := by
  simpa only [subsetVolume_def] using sum_segment_eq_univ label (weightedDeg G w)

lemma compl_segment_eq_biUnion [DecidableEq V] [Fintype V] (label : V → Fin k) (p : Fin k) :
    (segment label p)ᶜ = (Finset.univ.erase p).biUnion (segment label) := by
  ext v
  simp [segment_def, Finset.mem_erase, ne_comm]

lemma card_segment_pos_and_compl_pos [DecidableEq V] [Fintype V] (hk : 2 ≤ k)
    {label : V → Fin k} (hsurj : Function.Surjective label) (p : Fin k) :
    0 < (segment label p).card ∧ 0 < (segment label p)ᶜ.card := by
  obtain ⟨u, hu⟩ := hsurj p
  have hne : ∃ q : Fin k, q ≠ p := by
    rcases eq_or_ne p ⟨0, by omega⟩ with hp0 | hp0
    · refine ⟨⟨1, by omega⟩, Fin.ne_of_val_ne ?_⟩
      rw [hp0]
      simp
    · exact ⟨⟨0, by omega⟩, hp0.symm⟩
  obtain ⟨q, hqp⟩ := hne
  obtain ⟨v, hv⟩ := hsurj q
  refine ⟨Finset.card_pos.mpr ⟨u, (mem_segment_iff label p u).mpr hu⟩, Finset.card_pos.mpr ?_⟩
  refine ⟨v, Finset.mem_compl.mpr ?_⟩
  simp [mem_segment_iff, hv, hqp]

lemma segment_zero_compl_finTwo [DecidableEq V] [Fintype V] (label : V → Fin 2) :
    (segment label 0)ᶜ = segment label 1 := by
  ext v
  simp only [Finset.mem_compl, mem_segment_iff]
  by_cases h0 : label v = 0
  · simp [h0]
  · have h1 : label v = 1 := by omega
    simp [h1]

lemma segment_one_compl_finTwo [DecidableEq V] [Fintype V] (label : V → Fin 2) :
    (segment label 1)ᶜ = segment label 0 := by
  ext v
  simp only [Finset.mem_compl, mem_segment_iff]
  by_cases h0 : label v = 0
  · simp [h0]
  · have h1 : label v = 1 := by omega
    simp [h1]

/-- A labeling `label : V → Fin k` defines a proper $k$-CUT in $\mathbb{E}$ when every segment
$S_p$ ($p \in \mathrm{Fin}\,k$) is nonempty. -/
def IsProperCut [Fintype V] (label : V → Fin k) : Prop :=
  ∀ p : Fin k, (segment label p).Nonempty

lemma isProperCut_def [Fintype V] (label : V → Fin k) :
    IsProperCut label = ∀ p : Fin k, (segment label p).Nonempty := by rfl

@[grind =]
lemma isProperCut_iff [Fintype V] (label : V → Fin k) :
    IsProperCut label ↔ ∀ p : Fin k, (segment label p).Nonempty := Iff.rfl

/-- Properness of a $k$-way vertex labeling is equivalent to surjectivity onto `Fin k`. -/
theorem isProperCut_iff_surjective [Fintype V] (label : V → Fin k) :
    IsProperCut label ↔ Function.Surjective label := by
  simp [isProperCut_iff, Finset.Nonempty, segment_def, Function.Surjective]

/-- A finite vertex type `V` admits a proper $k$-CUT (with `0 < k`) if and only if
`k ≤ Fintype.card V`. -/
theorem exists_isProperCut_iff [Fintype V] (hk : 0 < k) :
    (∃ label : V → Fin k, IsProperCut label) ↔ k ≤ Fintype.card V := by
  constructor
  · rintro ⟨label, hprop⟩
    have hsurj : Function.Surjective label := (isProperCut_iff_surjective label).mp hprop
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective label hsurj
  · intro hcard
    have hfin : Fintype.card (Fin k) ≤ Fintype.card V := by simpa using hcard
    obtain ⟨f⟩ := Function.Embedding.nonempty_iff_card_le.mpr hfin
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let g := Function.invFun f
    have hg : Function.Surjective g := Function.invFun_surjective f.injective
    exact ⟨g, (isProperCut_iff_surjective g).mpr hg⟩

/-- Indicator deciding whether an unordered pair `{u, v}` crosses distinct segments under
`label`. -/
@[expose]
def crossesCutBool (label : V → Fin k) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ decide (label u ≠ label v), fun u v ↦ by
    simp only [ne_comm]⟩ e

@[simp, grind =]
lemma crossesCutBool_mk (label : V → Fin k) (u v : V) :
    crossesCutBool label s(u, v) = decide (label u ≠ label v) := rfl

/-- The edge cut $E(\vec{S})$ of `G` consisting of edges joining distinct segments under `label`. -/
@[expose]
def multiCutEdges (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (label : V → Fin k) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ crossesCutBool label e

lemma multiCutEdges_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (label : V → Fin k) :
    multiCutEdges G label = G.edgeFinset.filter fun e ↦ crossesCutBool label e := rfl

@[simp, grind =]
lemma mem_multiCutEdges_mk_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (label : V → Fin k) (u v : V) :
    s(u, v) ∈ multiCutEdges G label ↔ G.Adj u v ∧ label u ≠ label v := by
  simp [multiCutEdges_def]

/-- Total cut weight $\mathrm{cut}(\vec{S}) = \sum_{\{u, v\} \in E(\vec{S})} w_{uv}$. -/
@[expose]
def cutValue (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [AddCommMonoid R] (label : V → Fin k) : R :=
  ∑ e ∈ multiCutEdges G label, w e

lemma cutValue_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [AddCommMonoid R] (label : V → Fin k) :
    cutValue G w label = ∑ e ∈ multiCutEdges G label, w e := rfl

lemma cutValue_nonneg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w : Sym2 V → R} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin k) :
    0 ≤ cutValue G w label := by
  refine Finset.sum_nonneg fun e he ↦ ?_
  induction e using Sym2.inductionOn with
  | _ u v => exact hw u v ((mem_multiCutEdges_mk_iff G label u v).mp he).1

/-- Double-counting identity in any `AddCommMonoid`:
$2 \cdot \mathrm{cut}(\vec{S}) = \sum_{p} \mathrm{cut}(\partial S_p)$. -/
theorem two_nsmul_cutValue_eq_sum_cutBoundary (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [AddCommMonoid R] (label : V → Fin k) :
    2 • cutValue G w label = ∑ p : Fin k, cutBoundary G w (segment label p) := by
  classical
  have hbound : ∀ p : Fin k,
      cutBoundary G w (segment label p) =
        ∑ e ∈ G.edgeFinset, if e.Crosses (segment label p : Set V) then w e else 0 := by
    intro p
    rw [cutBoundary_eq_sum_edgeFinset, Finset.sum_filter]
  simp_rw [hbound]
  rw [Finset.sum_comm, cutValue_def, multiCutEdges_def, two_nsmul, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [crossesCutBool_mk, decide_eq_true_eq, Sym2.crosses_mk_iff, Finset.mem_coe,
      mem_segment_iff]
    by_cases huv : label u = label v
    · simp [huv]
    · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte]
      have heq : (∑ p : Fin k,
          if label u = p ∧ label v ≠ p ∨ label v = p ∧ label u ≠ p then w s(u, v) else 0) =
          ∑ p : Fin k, ((if p = label u then w s(u, v) else 0) +
            (if p = label v then w s(u, v) else 0)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpu : p = label u <;> by_cases hpv : p = label v
        · exfalso; exact huv (hpu.symm.trans hpv)
        · subst hpu; simp [huv, Ne.symm huv]
        · subst hpv; simp [huv, hpu]
        · simp [hpu, hpv, Ne.symm hpu, Ne.symm hpv]
      rw [heq, Finset.sum_add_distrib]
      simp

/-- Semiring form of the double-counting identity:
$2 \cdot \mathrm{cut}(\vec{S}) = \sum_{p} \mathrm{cut}(\partial S_p)$. -/
theorem two_mul_cutValue_eq_sum_cutBoundary (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [Semiring R] (label : V → Fin k) :
    2 * cutValue G w label = ∑ p : Fin k, cutBoundary G w (segment label p) := by
  simpa [two_nsmul, two_mul] using two_nsmul_cutValue_eq_sum_cutBoundary G w label

/-- Real-valued boundary sum identity:
$\frac{1}{2} \sum_{p} \mathrm{cut}(\partial S_p) = \mathrm{cut}(\vec{S})$. -/
theorem half_sum_cutBoundary_eq_cutValue (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) (label : V → Fin k) :
    (1 / 2 : ℝ) * ∑ p : Fin k, cutBoundary G w (segment label p) = cutValue G w label := by
  rw [← two_mul_cutValue_eq_sum_cutBoundary G w label]
  ring

/-- Volume-minus-boundary sum identity used in Judicious-$k$-Partition lower bounds:
$\sum_p (\mathrm{vol}(S_p) - \mathrm{cut}(\partial S_p)) =
  \mathrm{vol}(V) - 2\,\mathrm{cut}(\vec{S})$. -/
theorem sum_subsetVolume_sub_cutBoundary_eq (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (w : Sym2 V → R) [Ring R] (label : V → Fin k) :
    ∑ p : Fin k, (subsetVolume G w (segment label p) - cutBoundary G w (segment label p)) =
      subsetVolume G w Finset.univ - 2 * cutValue G w label := by
  rw [Finset.sum_sub_distrib, sum_subsetVolume_segment_eq_totalVolume,
    two_mul_cutValue_eq_sum_cutBoundary]

/-- Upper bound $\mathrm{cut}(\vec{S}) \le \frac{1}{2} \mathrm{vol}(V)$ for nonnegative edge
weights. -/
theorem cutValue_le_half_totalVolume (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (label : V → Fin k) :
    cutValue G w label ≤ (1 / 2 : ℝ) * subsetVolume G w Finset.univ := by
  have h1 : cutValue G w label = (1 / 2 : ℝ) * ∑ p : Fin k, cutBoundary G w (segment label p) :=
    (half_sum_cutBoundary_eq_cutValue G w label).symm
  have h2 : ∑ p : Fin k, cutBoundary G w (segment label p) ≤
      ∑ p : Fin k, subsetVolume G w (segment label p) :=
    Finset.sum_le_sum fun p _ ↦ cutBoundary_le_subsetVolume G hw (segment label p)
  rw [sum_subsetVolume_segment_eq_totalVolume] at h2
  linarith

end PartitionsAndCuts

/-! ### 3. Transfer Neighborhoods, Metrics, and Induced Partitions -/

section MovesAndMetrics

variable {V R : Type*} {k : ℕ}

/-- Single-vertex transfer $I \circ (v \to S_q)$ updating vertex `v`'s segment label to `q`. -/
@[expose]
def moveVertex [DecidableEq V] (label : V → Fin k) (v : V) (q : Fin k) : V → Fin k :=
  Function.update label v q

lemma moveVertex_def [DecidableEq V] (label : V → Fin k) (v : V) (q : Fin k) :
    moveVertex label v q = Function.update label v q := rfl

@[simp, grind =]
lemma moveVertex_self [DecidableEq V] (label : V → Fin k) (v : V) (q : Fin k) :
    moveVertex label v q v = q := by
  simp [moveVertex_def]

@[simp, grind =]
lemma moveVertex_of_ne [DecidableEq V] (label : V → Fin k) {u v : V} (h : u ≠ v) (q : Fin k) :
    moveVertex label v q u = label u := by
  simp [moveVertex_def, h]

@[simp]
lemma moveVertex_same_label [DecidableEq V] (label : V → Fin k) (v : V) :
    moveVertex label v (label v) = label := by
  simp [moveVertex_def]

lemma moveVertex_comm [DecidableEq V] (label : V → Fin k) {u v : V} (huv : u ≠ v)
    (qu qv : Fin k) :
    moveVertex (moveVertex label u qu) v qv = moveVertex (moveVertex label v qv) u qu := by
  ext x
  by_cases hxu : x = u
  · subst hxu; simp [huv]
  · by_cases hxv : x = v
    · subst hxv; simp [huv.symm]
    · simp [hxu, hxv]

/-- Sequential double-vertex transfer $I \circ (u \to S_{q_u}) \circ (v \to S_{q_v})$. -/
@[expose]
def movePair [DecidableEq V] (label : V → Fin k) (u : V) (qu : Fin k) (v : V) (qv : Fin k) :
    V → Fin k :=
  moveVertex (moveVertex label u qu) v qv

lemma movePair_def [DecidableEq V] (label : V → Fin k) (u : V) (qu : Fin k) (v : V)
    (qv : Fin k) :
    movePair label u qu v qv = moveVertex (moveVertex label u qu) v qv := rfl

lemma movePair_apply_of_ne [DecidableEq V] (label : V → Fin k) {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (qu qv : Fin k) :
    movePair label u qu v qv x = label x := by
  simp [movePair_def, hxv, hxu]

/-- Exact criterion for a single-vertex transfer to preserve `IsProperCut`: when `q ≠ label v`,
moving `v` out of `segment label (label v)` keeps all segments nonempty if and only if
`2 ≤ (segment label (label v)).card`. -/
theorem isProperCut_moveVertex_iff [DecidableEq V] [Fintype V] {label : V → Fin k}
    (hprop : IsProperCut label) {v : V} {q : Fin k} (hq : q ≠ label v) :
    IsProperCut (moveVertex label v q) ↔ 2 ≤ (segment label (label v)).card := by
  constructor
  · intro hnext
    obtain ⟨w, hw⟩ := hnext (label v)
    rw [mem_segment_iff] at hw
    have hwv : w ≠ v := by
      rintro rfl
      rw [moveVertex_self] at hw
      exact hq hw
    have hw_old : w ∈ segment label (label v) := by
      rw [mem_segment_iff]; rwa [moveVertex_of_ne label hwv] at hw
    have hv_old : v ∈ segment label (label v) := (mem_segment_iff label (label v) v).mpr rfl
    exact Finset.one_lt_card.mpr ⟨w, hw_old, v, hv_old, hwv⟩
  · intro hcard r
    simp only [Finset.Nonempty, mem_segment_iff]
    by_cases hrq : r = q
    · exact ⟨v, hrq ▸ moveVertex_self label v q⟩
    · by_cases hrp : r = label v
      · subst hrp
        obtain ⟨w, hws, z, hzs, hwz⟩ := Finset.one_lt_card.mp hcard
        by_cases hwv : w = v
        · refine ⟨z, ?_⟩
          have hzv : z ≠ v := by rintro rfl; exact hwz hwv
          rw [moveVertex_of_ne label hzv]
          exact (mem_segment_iff label (label v) z).mp hzs
        · refine ⟨w, ?_⟩
          rw [moveVertex_of_ne label hwv]
          exact (mem_segment_iff label (label v) w).mp hws
      · obtain ⟨w, hw⟩ := hprop r
        rw [mem_segment_iff] at hw
        have hwv : w ≠ v := fun h ↦ hrp (h ▸ hw.symm)
        exact ⟨w, by rw [moveVertex_of_ne label hwv]; exact hw⟩

/-- Number of vertices on which two $k$-way labelings assign different segment labels, defining the
$j$-th order neighborhood $E^{(j)}(I) = \{J \in \mathbb{E} \mid \mathrm{diff}(I, J) = j\}$. -/
@[expose]
def cutDiffCount [Fintype V] (l₁ l₂ : V → Fin k) : ℕ :=
  (Finset.univ.filter fun v ↦ l₁ v ≠ l₂ v).card

lemma cutDiffCount_def [Fintype V] (l₁ l₂ : V → Fin k) :
    cutDiffCount l₁ l₂ = (Finset.univ.filter fun v ↦ l₁ v ≠ l₂ v).card := rfl

@[simp, grind =]
lemma cutDiffCount_self [Fintype V] (l : V → Fin k) : cutDiffCount l l = 0 := by
  simp [cutDiffCount_def]

lemma cutDiffCount_comm [Fintype V] (l₁ l₂ : V → Fin k) :
    cutDiffCount l₁ l₂ = cutDiffCount l₂ l₁ := by
  simp only [cutDiffCount_def, ne_comm]

lemma cutDiffCount_eq_zero_iff [Fintype V] (l₁ l₂ : V → Fin k) :
    cutDiffCount l₁ l₂ = 0 ↔ l₁ = l₂ := by
  simp [cutDiffCount_def, Finset.filter_eq_empty_iff, funext_iff]

lemma cutDiffCount_moveVertex_eq_one [DecidableEq V] [Fintype V] (label : V → Fin k) (v : V)
    {q : Fin k} (hq : q ≠ label v) :
    cutDiffCount label (moveVertex label v q) = 1 := by
  have hfilt : (Finset.univ.filter fun u ↦ label u ≠ moveVertex label v q u) = {v} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases huv : u = v
    · subst huv; simpa using hq.symm
    · simp [huv, moveVertex_of_ne]
  rw [cutDiffCount_def, hfilt, Finset.card_singleton]

lemma cutDiffCount_movePair_eq_two [DecidableEq V] [Fintype V] (label : V → Fin k)
    {u v : V} (huv : u ≠ v) {qu qv : Fin k} (hqu : qu ≠ label u) (hqv : qv ≠ label v) :
    cutDiffCount label (movePair label u qu v qv) = 2 := by
  have hfilt : (Finset.univ.filter fun x ↦ label x ≠ movePair label u qu v qv x) = {u, v} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hxu : x = u
    · subst hxu
      have hne : label x ≠ movePair label x qu v qv x := by
        rw [movePair_def, moveVertex_of_ne _ huv, moveVertex_self]
        exact hqu.symm
      simp [hne]
    · by_cases hxv : x = v
      · subst hxv
        have hne : label x ≠ movePair label u qu x qv x := by
          rw [movePair_def, moveVertex_self]
          exact hqv.symm
        simp [hne]
      · simp [hxu, hxv, movePair_apply_of_ne]
  rw [cutDiffCount_def, hfilt, Finset.card_pair huv]

/-- Cut symmetric-difference distance $\mathrm{dist}_C(I_1, I_2) =
|E(I_1) \mathbin{\triangle} E(I_2)|$ counting edges in exactly one of the two cuts. -/
@[expose]
def cutEdgeDist (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (l₁ l₂ : V → Fin k) : ℕ :=
  (symmDiff (multiCutEdges G l₁) (multiCutEdges G l₂)).card

lemma cutEdgeDist_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (l₁ l₂ : V → Fin k) :
    cutEdgeDist G l₁ l₂ = (symmDiff (multiCutEdges G l₁) (multiCutEdges G l₂)).card := rfl

@[simp, grind =]
lemma cutEdgeDist_self (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (l : V → Fin k) :
    cutEdgeDist G l l = 0 := by
  simp [cutEdgeDist_def]

lemma cutEdgeDist_comm (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (l₁ l₂ : V → Fin k) :
    cutEdgeDist G l₁ l₂ = cutEdgeDist G l₂ l₁ := by
  rw [cutEdgeDist_def, symmDiff_comm, cutEdgeDist_def]

lemma cutEdgeDist_eq_zero_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (l₁ l₂ : V → Fin k) :
    cutEdgeDist G l₁ l₂ = 0 ↔ multiCutEdges G l₁ = multiCutEdges G l₂ := by
  rw [cutEdgeDist_def, Finset.card_eq_zero, Finset.symmDiff_eq_empty]

/-- Triangle inequality for `cutEdgeDist`. -/
theorem cutEdgeDist_triangle (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (l₁ l₂ l₃ : V → Fin k) :
    cutEdgeDist G l₁ l₃ ≤ cutEdgeDist G l₁ l₂ + cutEdgeDist G l₂ l₃ := by
  rw [cutEdgeDist_def, cutEdgeDist_def, cutEdgeDist_def]
  have hsub : symmDiff (multiCutEdges G l₁) (multiCutEdges G l₃) ⊆
      symmDiff (multiCutEdges G l₁) (multiCutEdges G l₂) ∪
        symmDiff (multiCutEdges G l₂) (multiCutEdges G l₃) :=
    symmDiff_triangle (multiCutEdges G l₁) (multiCutEdges G l₂) (multiCutEdges G l₃)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Induced vertex labeling $I[S]$ obtained by restricting `label : V → Fin k` to subtype
`S : Set V`. -/
@[expose]
def induceLabel (S : Set V) (label : V → Fin k) (v : S) : Fin k :=
  label v.val

lemma induceLabel_def (S : Set V) (label : V → Fin k) (v : S) :
    induceLabel S label v = label v.val := rfl

/-- Induced pair weight on `Sym2 S` pulled back along `Subtype.val`. -/
@[expose]
def induceWeight (S : Set V) (w : Sym2 V → R) (e : Sym2 S) : R :=
  w (e.map Subtype.val)

lemma induceWeight_def (S : Set V) (w : Sym2 V → R) (e : Sym2 S) :
    induceWeight S w e = w (e.map Subtype.val) := rfl

@[simp, grind =]
lemma induceWeight_mk (S : Set V) (w : Sym2 V → R) (u v : S) :
    induceWeight S w s(u, v) = w s(u.val, v.val) := rfl

lemma cutValue_induce_eq [DecidableEq V] (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : Sym2 V → R) [AddCommMonoid R] (S : Finset V) (label : V → Fin k) :
    cutValue (G.induce (S : Set V)) (induceWeight (S : Set V) w)
        (induceLabel (S : Set V) label) =
      ∑ e ∈ multiCutEdges G label with ∀ x ∈ e, x ∈ S, w e := by
  classical
  rw [cutValue_def]
  refine Finset.sum_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_ ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [mem_multiCutEdges_mk_iff, induce_adj, induceLabel_def] at he
      simp only [Finset.mem_filter, Sym2.map_mk, mem_multiCutEdges_mk_iff]
      refine ⟨he, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact u.property
      · exact v.property
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Finset.mem_filter, mem_multiCutEdges_mk_iff] at he
      have hu : u ∈ S := he.2 u (by simp)
      have hv : v ∈ S := he.2 v (by simp)
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp [Sym2.map_mk]⟩
      simp only [mem_multiCutEdges_mk_iff, induce_adj, induceLabel_def]
      exact he.1
  · intro e _
    induction e using Sym2.inductionOn with
    | _ u v => rfl

end MovesAndMetrics

/-! ### 4. Concrete Separation and Identity Witnesses on `Fin 4` -/

section Witnesses

/-- Nontrivial witness on $K_4$: the balanced $2$-cut `fun v ↦ if v.1 < 2 then 0 else 1` is a
proper $2$-cut satisfying `2 * cutValue = ∑ cutBoundary = 8`. -/
theorem exists_cutValue_identity_finFour :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (l : Fin 4 → Fin 2),
      IsProperCut l ∧ cutValue G (fun _ ↦ (1 : ℕ)) l = 4 ∧
      ∑ p : Fin 2, cutBoundary G (fun _ ↦ (1 : ℕ)) (segment l p) = 8 := by
  let l : Fin 4 → Fin 2 := fun v ↦ if v.val < 2 then 0 else 1
  have hval : cutValue (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℕ)) l = 4 := by decide
  refine ⟨⊤, inferInstance, l, ?_, hval, ?_⟩
  · rw [isProperCut_iff_surjective]
    intro p
    fin_cases p
    · exact ⟨0, by simp [l]⟩
    · exact ⟨2, by simp [l]⟩
  · rw [← two_mul_cutValue_eq_sum_cutBoundary, hval]
    norm_num

/-- Negative witness on `Fin 4`: a constant labeling fails `IsProperCut` even though a single
move turns it into a proper $2$-cut. -/
theorem exists_not_isProperCut_finFour :
    ∃ l : Fin 4 → Fin 2, ¬ IsProperCut l ∧ IsProperCut (moveVertex l 0 1) := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_, (isProperCut_iff_surjective _).mpr fun p ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h 1
    simp at hv
  · fin_cases p
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

end Witnesses

end PaperLib.SimpleGraph

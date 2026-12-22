/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Spectral Radius Inequalities and Graph-Operation Perturbations

This module develops fundamental spectral-radius upper bounds and graph-operation perturbation
theorems for finite simple graphs on `SimpleGraph V` and `SimpleGraph.adjSpectralRadius`:

1. The **Hong–Shu–Fang (2001) / Nikiforov (2002)** upper bound on the adjacency spectral radius
   in terms of vertex count, edge count, and minimum degree.
2. **Bilinear and quadratic perturbation comparisons** between adjacency matrices on a common
   vertex set, edge-difference formulas over `edgeFinset`, and **strict induced-subgraph
   monotonicity** for connected finite simple graphs.
3. The **Wu–Xiao–Hong (2005) edge-rotation theorem** (`SimpleGraph.rotateEdges`), showing strict
   increase of the spectral radius when rotating edges from a lower-weight vertex to a
   higher-weight vertex of a Perron eigenvector.
4. The **Kelmans (1981) transformation** (`SimpleGraph.kelmans`), **Csikvári's (2009)**
   non-decreasing theorem for arbitrary finite simple graphs, and the **Liu–Lai–Das (2019)**
   strict-increase criteria for connected graphs, together with concrete `[Nontrivial]` witnesses.

## Main declarations

- **Hong–Shu–Fang / Nikiforov**: `SimpleGraph.adjSpectralRadius_sq_sub_le_of_forall_le_degree`,
  `SimpleGraph.le_eight_mul_card_edgeFinset_of_forall_le_degree`,
  `SimpleGraph.adjSpectralRadius_le_hongShuFang`,
  `SimpleGraph.adjSpectralRadius_le_hongShuFang_of_minDegree`.
- **Perturbations & induced subgraphs**: `SimpleGraph.adjSpectralRadius_sub_mul_dotProduct`,
  `SimpleGraph.adjSpectralRadius_lt_of_dotProduct_sub_pos`,
  `SimpleGraph.adjSpectralRadius_lt_of_quad_sub_pos`, `SimpleGraph.dotProduct_adjMatrix_sub_mulVec`,
  `SimpleGraph.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset`,
  `SimpleGraph.dotProduct_adjMatrix_sub_mulVec_eq_sum_sdiff_edgeFinset`,
  `SimpleGraph.dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset`,
  `SimpleGraph.Connected.adjSpectralRadius_induce_lt_of_ssubset`,
  `SimpleGraph.Connected.card_sub_one_lt_adjSpectralRadius_of_isClique`.
- **Wu–Xiao–Hong rotation**: `SimpleGraph.rotateEdges` (and `_def`, `_adj`, `_self`, `_empty`,
  `_neighborSet_u`, `_neighborSet_v`, `_card_edgeFinset`),
  `SimpleGraph.dotProduct_adjMatrix_rotateEdges_sub_mulVec_self`,
  `SimpleGraph.adjSpectralRadius_lt_rotateEdges`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_rotateEdges`.
- **Kelmans, Csikvári & Liu–Lai–Das**: `SimpleGraph.kelmans` (and `_def`, `_adj`, `_self`,
  `_adj_of_ne`, `_adj_u_v`, `_neighborSet_u`, `_neighborSet_v`, `_eq_self_iff`, `kelmansSymmIso`,
  `_card_edgeFinset`), `SimpleGraph.adjSpectralRadius_le_kelmans`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_kelmans`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_kelmans_of_not_iso`.
- **Witnesses**: `SimpleGraph.adjSpectralRadius_eq_hongShuFang_top_fin_three`,
  `SimpleGraph.adjSpectralRadius_pathGraph_four_lt_kelmans`,
  `SimpleGraph.kelmans_pathGraph_three_ne_self_and_iso_and_adjSpectralRadius_eq`.

## References

* Vladimir I. Benediktovich, *Spectral conditions of pancyclicity for t-tough graphs*,
  arXiv:2406.17089 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Hong–Shu–Fang / Nikiforov Spectral Radius Upper Bound -/

section HongShuFang

variable {V : Type*} [Fintype V]

/-- **Hong–Shu–Fang (2001) / Nikiforov (2002) quadratic spectral bound**: if every vertex of a
finite simple graph `G` has degree at least `r`, then
`ρ(G)^2 - (r - 1) ρ(G) ≤ 2 |E(G)| - (|V| - 1) r`. -/
theorem adjSpectralRadius_sq_sub_le_of_forall_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : ∀ v : V, r ≤ G.degree v) :
    G.adjSpectralRadius ^ 2 - ((r : ℝ) - 1) * G.adjSpectralRadius ≤
      2 * (G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * (r : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty]
    simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_sub, neg_mul, sub_neg_eq_add,
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty G.edgeFinset)]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  · obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    set ρ : ℝ := G.adjSpectralRadius
    set S : ℝ := ∑ i : V, x i
    have hS_pos : 0 < S := by
      have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
      obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hx_ne
      exact lt_of_lt_of_le ((hx_nn w₀).lt_of_ne' hw₀)
        (Finset.single_le_sum (fun w _ ↦ hx_nn w) (Finset.mem_univ w₀))
    have hrow : ∀ u : V, ∑ v ∈ G.neighborFinset u, x v = ρ * x u := fun u ↦ by
      simpa [adjMatrix_mulVec_apply] using congrFun heig u
    have hdx : ∑ j : V, (G.degree j : ℝ) * x j = ρ * S := by
      calc ∑ j : V, (G.degree j : ℝ) * x j
          = ∑ j : V, ∑ _k ∈ G.neighborFinset j, x j := Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ = ∑ k : V, ∑ j ∈ G.neighborFinset k, x j := by
              simp_rw [neighborFinset_eq_filter, Finset.sum_filter]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                simp only [adj_comm]
        _ = ∑ k : V, ρ * x k := Finset.sum_congr rfl fun k _ ↦ hrow k
        _ = ρ * S := (Finset.mul_sum _ _ _).symm
    have h2e : (∑ j : V, (G.degree j : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hnbr_deg : ∀ i : V,
        ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ) ≤
          2 * (G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * (r : ℝ) +
            ((r : ℝ) - 1) * (G.degree i : ℝ) := fun i ↦ by
      let closed : Finset V := insert i (G.neighborFinset i)
      let rest : Finset V := Finset.univ \ closed
      have hnotMem : i ∉ G.neighborFinset i := by simp
      have hcard_closed : closed.card = G.degree i + 1 := by
        rw [Finset.card_insert_of_notMem hnotMem, card_neighborFinset_eq_degree]
      have hcard_rest : rest.card + closed.card = Fintype.card V := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ closed), Finset.card_univ]
        exact Nat.sub_add_cancel (Finset.card_le_univ closed)
      have hcard_rest_real :
          (rest.card : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree i : ℝ) := by
        have h1 : (rest.card : ℝ) + ((G.degree i : ℝ) + 1) = (Fintype.card V : ℝ) := by
          exact_mod_cast (hcard_closed ▸ hcard_rest)
        linarith
      have hsum_split :=
        (Finset.sum_sdiff (s₁ := closed) (s₂ := Finset.univ) (Finset.subset_univ _)
          (f := fun j ↦ (G.degree j : ℝ))).symm
      rw [Finset.sum_insert hnotMem] at hsum_split
      have hrest_ge : (rest.card : ℝ) * (r : ℝ) ≤ ∑ j ∈ rest, (G.degree j : ℝ) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum (s := rest) fun j _ ↦ Nat.cast_le (α := ℝ).mpr (hr j)
      rw [hcard_rest_real] at hrest_ge; linarith
    have hlhs :
        ∑ i : V, x i * (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) = ρ ^ 2 * S := by
      calc ∑ i : V, x i * (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ))
          = ∑ i : V, ∑ j ∈ G.neighborFinset i, x i * (G.degree j : ℝ) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ j : V, ∑ i ∈ G.neighborFinset j, x i * (G.degree j : ℝ) := by
              simp_rw [neighborFinset_eq_filter, Finset.sum_filter]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                simp only [adj_comm]
        _ = ∑ j : V, (G.degree j : ℝ) * (∑ i ∈ G.neighborFinset j, x i) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = ∑ j : V, (G.degree j : ℝ) * (ρ * x j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]
        _ = ρ * ∑ j : V, (G.degree j : ℝ) * x j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ρ ^ 2 * S := by rw [hdx]; ring
    have hmul :
        ρ ^ 2 * S ≤
          (2 * (G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * (r : ℝ)) * S +
            ((r : ℝ) - 1) * (ρ * S) := by
      calc ρ ^ 2 * S
          = ∑ i : V, x i * (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) := hlhs.symm
        _ ≤ ∑ i : V, x i * (2 * (G.edgeFinset.card : ℝ) -
              ((Fintype.card V : ℝ) - 1) * (r : ℝ) + ((r : ℝ) - 1) * (G.degree i : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hnbr_deg i) (hx_nn i)
        _ = (2 * (G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * (r : ℝ)) * S +
              ((r : ℝ) - 1) * ∑ i : V, (G.degree i : ℝ) * x i := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              rw [← Finset.sum_mul, mul_comm S, Finset.mul_sum]
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [hdx]
    exact le_of_mul_le_mul_right (by linarith : (ρ ^ 2 - ((r : ℝ) - 1) * ρ) * S ≤ _) hS_pos

/-- Exact algebraic edge lower bound equivalent to the Hong–Shu–Fang / Nikiforov spectral
inequality: if `∀ v, r ≤ G.degree v`, then
`(2 ρ(G) - (r - 1))^2 - (r + 1)^2 + 4 |V| r ≤ 8 |E(G)|`. -/
theorem le_eight_mul_card_edgeFinset_of_forall_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : ∀ v : V, r ≤ G.degree v) :
    (2 * G.adjSpectralRadius - ((r : ℝ) - 1)) ^ 2 - ((r : ℝ) + 1) ^ 2 +
        4 * (Fintype.card V : ℝ) * (r : ℝ) ≤
      8 * (G.edgeFinset.card : ℝ) := by
  have h := adjSpectralRadius_sq_sub_le_of_forall_le_degree hr
  nlinarith

/-- **Hong–Shu–Fang (2001) / Nikiforov (2002) spectral radius upper bound**: if every vertex of
a finite simple graph `G` has degree at least `r`, then
`ρ(G) ≤ (r - 1 + √((r + 1)^2 + 4 (2 |E(G)| - |V| r))) / 2`. -/
theorem adjSpectralRadius_le_hongShuFang {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : ∀ v : V, r ≤ G.degree v) :
    G.adjSpectralRadius ≤
      ((r : ℝ) - 1 + Real.sqrt (((r : ℝ) + 1) ^ 2 +
        4 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) * (r : ℝ)))) / 2 := by
  have hsq :
      (2 * G.adjSpectralRadius - ((r : ℝ) - 1)) ^ 2 ≤
        ((r : ℝ) + 1) ^ 2 +
          4 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) * (r : ℝ)) := by
    linarith [le_eight_mul_card_edgeFinset_of_forall_le_degree hr]
  linarith [Real.le_sqrt_of_sq_le hsq]

/-- Minimum-degree form of the Hong–Shu–Fang / Nikiforov spectral radius upper bound:
if `r ≤ G.minDegree`, then `ρ(G) ≤ (r - 1 + √((r + 1)^2 + 4 (2 |E(G)| - |V| r))) / 2`. -/
theorem adjSpectralRadius_le_hongShuFang_of_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : r ≤ G.minDegree) :
    G.adjSpectralRadius ≤
      ((r : ℝ) - 1 + Real.sqrt (((r : ℝ) + 1) ^ 2 +
        4 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) * (r : ℝ)))) / 2 :=
  adjSpectralRadius_le_hongShuFang fun v ↦ hr.trans (G.minDegree_le_degree v)

end HongShuFang

/-! ### 2. Perturbation Comparisons and Induced-Subgraph Strict Monotonicity -/

section PerturbationAndInduce

variable {V : Type*} [Fintype V]

/-- Bilinear spectral-radius difference identity for two finite simple graphs `G` and `H` on a
common vertex type `V` with eigenvectors `x` and `y` for their spectral radii:
`(ρ(H) - ρ(G)) (y ⬝ᵥ x) = y ⬝ᵥ ((A(H) - A(G)) *ᵥ x)`. -/
theorem adjSpectralRadius_sub_mul_dotProduct {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {x y : V → ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hy : H.adjMatrix ℝ *ᵥ y = H.adjSpectralRadius • y) :
    (H.adjSpectralRadius - G.adjSpectralRadius) * (y ⬝ᵥ x) =
      y ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_smul, smul_eq_mul]
  have hsym : y ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) = H.adjSpectralRadius * (y ⬝ᵥ x) := by
    rw [(H.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hy, dotProduct_smul, smul_eq_mul,
      dotProduct_comm]
  rw [hsym]
  ring

/-- Bilinear strict spectral-radius comparison: if strictly positive eigenvectors `x` of `A(G)`
and `y` of `A(H)` satisfy `0 < y ⬝ᵥ ((A(H) - A(G)) *ᵥ x)`, then `ρ(G) < ρ(H)`. -/
theorem adjSpectralRadius_lt_of_dotProduct_sub_pos {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {x y : V → ℝ} (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i)
    (hx : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hy : H.adjMatrix ℝ *ᵥ y = H.adjSpectralRadius • y)
    (hpos : 0 < y ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x)) :
    G.adjSpectralRadius < H.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp at hpos
  · obtain ⟨i₀⟩ := hV
    have hyx_pos : 0 < y ⬝ᵥ x := by
      rw [dotProduct]
      exact lt_of_lt_of_le (mul_pos (hy_pos i₀) (hx_pos i₀))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hy_pos i).le (hx_pos i).le)
          (Finset.mem_univ i₀))
    rw [← adjSpectralRadius_sub_mul_dotProduct hx hy] at hpos
    linarith [pos_of_mul_pos_left hpos hyx_pos.le]

/-- Quadratic strict spectral-radius comparison: if a nonzero eigenvector `x` of `A(G)` for `ρ(G)`
satisfies `0 < x ⬝ᵥ ((A(H) - A(G)) *ᵥ x)`, then `ρ(G) < ρ(H)`. -/
theorem adjSpectralRadius_lt_of_quad_sub_pos {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {x : V → ℝ} (hx_ne : x ≠ 0)
    (hx : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hpos : 0 < x ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x)) :
    G.adjSpectralRadius < H.adjSpectralRadius := by
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
  rw [Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_smul, smul_eq_mul] at hpos
  have hray := H.adjSpectralRadius_dotProduct_mulVec_le x
  exact lt_of_mul_lt_mul_right (by linarith : G.adjSpectralRadius * (x ⬝ᵥ x) < _) hxx_pos.le

/-- Explicit double-sum expansion of the bilinear adjacency-difference form
`y ⬝ᵥ ((A(H) - A(G)) *ᵥ x)`. -/
theorem dotProduct_adjMatrix_sub_mulVec (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (x y : V → ℝ) :
    y ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      ∑ u : V, ∑ v : V,
        ((if H.Adj u v then (1 : ℝ) else 0) - (if G.Adj u v then 1 else 0)) * (y u * x v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, adjMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Edge-sum formula for `y ⬝ᵥ (A(G) *ᵥ x)` over `G.edgeFinset`. -/
theorem dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V → ℝ) :
    y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun a b ↦ y a * x b + y b * x a, fun _ _ ↦ add_comm _ _⟩ e := by
  classical
  have hdart : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ d : G.Dart, y d.fst * x d.snd := by
    calc y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)
        = ∑ u : V, ∑ v ∈ G.neighborFinset u, y u * x v := by
            simp only [dotProduct, adjMatrix_mulVec_apply, Finset.mul_sum]
      _ = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
            y p.1 * x p.2 := by
            rw [Finset.sum_filter, Finset.sum_product]
            exact Finset.sum_congr rfl fun u _ ↦ by
              rw [neighborFinset_eq_filter, Finset.sum_filter]
      _ = ∑ d : G.Dart, y d.fst * x d.snd := by
            refine (Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
              (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
              (fun d _ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  rw [hdart, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := Dart.edge) (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    let d : G.Dart := ⟨(a, b), mem_edgeFinset.mp he⟩
    have hfib : Finset.univ.filter (fun d' : G.Dart ↦ d'.edge = s(a, b)) = {d, d.symm} := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact G.dart_edge_eq_iff d' d
    rw [hfib, Finset.sum_pair d.symm_ne.symm]
    simp [d]

/-- Edge-switching bilinear perturbation formula: `y ⬝ᵥ ((A(H) - A(G)) *ᵥ x)` equals the
symmetric bilinear weights over added edges minus deleted edges. -/
theorem dotProduct_adjMatrix_sub_mulVec_eq_sum_sdiff_edgeFinset [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (x y : V → ℝ) :
    y ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      (∑ e ∈ H.edgeFinset \ G.edgeFinset,
          Sym2.lift ⟨fun a b ↦ y a * x b + y b * x a, fun _ _ ↦ add_comm _ _⟩ e) -
        ∑ e ∈ G.edgeFinset \ H.edgeFinset,
          Sym2.lift ⟨fun a b ↦ y a * x b + y b * x a, fun _ _ ↦ add_comm _ _⟩ e := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ y a * x b + y b * x a, fun _ _ ↦ add_comm _ _⟩
  rw [Matrix.sub_mulVec, dotProduct_sub,
    H.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset x y,
    G.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset x y]
  change (∑ e ∈ H.edgeFinset, f e) - (∑ e ∈ G.edgeFinset, f e) =
    (∑ e ∈ H.edgeFinset \ G.edgeFinset, f e) - ∑ e ∈ G.edgeFinset \ H.edgeFinset, f e
  have hH : ∑ e ∈ H.edgeFinset, f e =
      (∑ e ∈ H.edgeFinset \ G.edgeFinset, f e) +
        ∑ e ∈ H.edgeFinset ∩ G.edgeFinset, f e := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter H.edgeFinset G.edgeFinset),
      Finset.sdiff_union_inter]
  have hG : ∑ e ∈ G.edgeFinset, f e =
      (∑ e ∈ G.edgeFinset \ H.edgeFinset, f e) +
        ∑ e ∈ H.edgeFinset ∩ G.edgeFinset, f e := by
    rw [Finset.inter_comm,
      ← Finset.sum_union (Finset.disjoint_sdiff_inter G.edgeFinset H.edgeFinset),
      Finset.sdiff_union_inter]
  linarith

/-- Edge-switching quadratic perturbation formula: `x ⬝ᵥ ((A(H) - A(G)) *ᵥ x)` equals twice
the edge-product difference over added minus deleted edges. -/
theorem dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (x : V → ℝ) :
    x ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * ((∑ e ∈ H.edgeFinset \ G.edgeFinset,
          Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e) -
        ∑ e ∈ G.edgeFinset \ H.edgeFinset,
          Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e) := by
  rw [dotProduct_adjMatrix_sub_mulVec_eq_sum_sdiff_edgeFinset G H x x]
  have hterm : ∀ e : Sym2 V,
      Sym2.lift ⟨fun a b ↦ x a * x b + x b * x a, fun _ _ ↦ add_comm _ _⟩ e =
        2 * Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e := fun e ↦ by
    induction e using Sym2.ind with | _ a b => simp only [Sym2.lift_mk]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

omit [Fintype V] in
private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V}, G.Walk u v → u ∈ S → v ∉ S → ∃ a ∈ S, ∃ b ∉ S, G.Adj a b
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := w) huw p, hu, hv => by
      by_cases hw : w ∈ S
      · exact exists_adj_mem_notMem_of_walk p hw hv
      · exact ⟨u, hu, w, hw, huw⟩

/-- Strict spectral-radius monotonicity for proper nonempty induced subgraphs of a connected
finite simple graph: if `G` is connected, `S.Nonempty`, and `S ≠ Set.univ`, then
`(G.induce S).adjSpectralRadius < G.adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_induce_lt_of_ssubset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (hSne : S.Nonempty) (hSlt : S ≠ Set.univ) :
    (G.induce S).adjSpectralRadius < G.adjSpectralRadius := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun a b ↦ a ∈ S ∧ b ∈ S ∧ G.Adj a b
      symm := ⟨fun _ _ ⟨ha, hb, hab⟩ ↦ ⟨hb, ha, hab.symm⟩⟩
      loopless := ⟨fun a ⟨_, _, haa⟩ ↦ G.loopless.irrefl a haa⟩ }
  have hHG_lt : H < G := by
    refine lt_of_le_of_ne (fun _ _ ⟨_, _, hab⟩ ↦ hab) fun heq ↦ ?_
    obtain ⟨u, hu⟩ := hSne
    have hv_ex : ∃ v : V, v ∉ S := by
      by_contra hall; push Not at hall
      exact hSlt (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hv_ex
    obtain ⟨p⟩ := hG u v
    obtain ⟨a, _, b, hb, hab⟩ := exists_adj_mem_notMem_of_walk p hu hv
    exact hb (heq.symm ▸ hab : H.Adj a b).2.1
  let f : G.induce S →g H := ⟨Subtype.val, fun {a b} hab ↦ ⟨a.property, b.property, hab⟩⟩
  exact lt_of_le_of_lt (f.adjSpectralRadius_le_of_injective Subtype.val_injective)
    (hG.adjSpectralRadius_lt_of_lt_right hHG_lt)

/-- Strict clique lower bound for a connected finite simple graph: if `S` is a nonempty proper
clique of a connected graph `G`, then `|S| - 1 < ρ(G)`. -/
theorem Connected.card_sub_one_lt_adjSpectralRadius_of_isClique {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Finset V} (hSne : S.Nonempty)
    (hSlt : S.card < Fintype.card V) (hclique : G.IsClique (S : Set V)) :
    (S.card : ℝ) - 1 < G.adjSpectralRadius := by
  classical
  have hS_ne : (S : Set V).Nonempty := hSne
  have hS_ne_univ : (S : Set V) ≠ Set.univ := fun huniv ↦ by
    have hfin : S = Finset.univ := by ext v; simp [← Finset.mem_coe, huniv]
    subst hfin; exact hSlt.ne Finset.card_univ
  have hlt := hG.adjSpectralRadius_induce_lt_of_ssubset hS_ne hS_ne_univ
  have : Nonempty (S : Set V) := hS_ne.to_subtype
  let e : G.induce (S : Set V) ≃g (⊤ : SimpleGraph (S : Set V)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.refl_apply, top_adj, comap_adj, Function.Embedding.coe_subtype]
        exact ⟨fun hne ↦ hclique a.property b.property (Subtype.coe_ne_coe.mpr hne),
          fun hab hne ↦ G.loopless.irrefl a.val (congrArg Subtype.val hne ▸ hab)⟩ }
  have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  have htop : (G.induce (S : Set V)).adjSpectralRadius = (S.card : ℝ) - 1 := by
    rw [e.adjSpectralRadius_eq, adjSpectralRadius_top, hcard]
  linarith

end PerturbationAndInduce

/-! ### 3. Wu–Xiao–Hong Edge-Rotation Theorem (2005) -/

section RotateEdges

variable {V : Type*}

/-- Edge rotation of `G` moving the edges incident to `v` with opposite endpoint in
`T := S ∩ (G.neighborSet v \ insert u (G.neighborSet u))` to edges incident to `u`.
When `u = v` or `S = ∅`, `T = ∅` and `G.rotateEdges u v S = G`. -/
def rotateEdges (G : SimpleGraph V) (u v : V) (S : Set V) : SimpleGraph V where
  Adj x y :=
    (G.Adj x y ∧
      ¬ ((x = v ∧ y ∈ S ∧ G.Adj v y ∧ y ≠ u ∧ ¬ G.Adj u y) ∨
         (y = v ∧ x ∈ S ∧ G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x))) ∨
    (x = u ∧ y ∈ S ∧ G.Adj v y ∧ y ≠ u ∧ ¬ G.Adj u y) ∨
    (y = u ∧ x ∈ S ∧ G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hadj, hndel⟩ | hadd | hadd
    · exact Or.inl ⟨hadj.symm, fun h ↦ hndel h.symm⟩
    · exact Or.inr (Or.inr hadd)
    · exact Or.inr (Or.inl hadd)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, _⟩ | ⟨rfl, _, _, hne, _⟩ | ⟨rfl, _, _, hne, _⟩
    · exact G.loopless.irrefl x hadj
    · exact hne rfl
    · exact hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.rotateEdges` adjacency. -/
theorem rotateEdges_def (G : SimpleGraph V) (u v : V) (S : Set V) :
    (G.rotateEdges u v S).Adj = fun x y ↦
      (G.Adj x y ∧
        ¬ ((x = v ∧ y ∈ S ∧ G.Adj v y ∧ y ≠ u ∧ ¬ G.Adj u y) ∨
           (y = v ∧ x ∈ S ∧ G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x))) ∨
      (x = u ∧ y ∈ S ∧ G.Adj v y ∧ y ≠ u ∧ ¬ G.Adj u y) ∨
      (y = u ∧ x ∈ S ∧ G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x) :=
  rfl

/-- Characterization of adjacency in `G.rotateEdges u v S`. -/
@[simp, grind =]
theorem rotateEdges_adj (G : SimpleGraph V) (u v : V) (S : Set V) (x y : V) :
    (G.rotateEdges u v S).Adj x y ↔
      (G.Adj x y ∧
        ¬ ((x = v ∧ y ∈ S ∧ G.Adj v y ∧ y ≠ u ∧ ¬ G.Adj u y) ∨
           (y = v ∧ x ∈ S ∧ G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x))) ∨
      (x = u ∧ y ∈ S ∧ G.Adj v y ∧ y ≠ u ∧ ¬ G.Adj u y) ∨
      (y = u ∧ x ∈ S ∧ G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x) :=
  Iff.rfl

/-- Rotating edges from a vertex to itself leaves the graph unchanged. -/
@[simp]
theorem rotateEdges_self (G : SimpleGraph V) (u : V) (S : Set V) :
    G.rotateEdges u u S = G := by
  ext x y; simp only [rotateEdges_adj]; tauto

/-- Rotating an empty set of edges leaves the graph unchanged. -/
@[simp]
theorem rotateEdges_empty (G : SimpleGraph V) (u v : V) :
    G.rotateEdges u v ∅ = G := by
  ext x y; simp

/-- Neighborhood of the target vertex `u` after edge rotation. -/
theorem rotateEdges_neighborSet_u (G : SimpleGraph V) (u v : V) (S : Set V) :
    (G.rotateEdges u v S).neighborSet u =
      G.neighborSet u ∪ (S ∩ (G.neighborSet v \ insert u (G.neighborSet u))) := by
  ext w
  simp only [mem_neighborSet, rotateEdges_adj, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
    Set.mem_insert_iff, not_or]
  constructor
  · rintro (⟨huw, _⟩ | ⟨_, hwS, hvw, hwu, hnuw⟩ | ⟨rfl, _, _, hne, _⟩)
    · exact Or.inl huw
    · exact Or.inr ⟨hwS, hvw, hwu, hnuw⟩
    · exact absurd rfl hne
  · rintro (huw | ⟨hwS, hvw, hwu, hnuw⟩)
    · refine Or.inl ⟨huw, ⟨fun ⟨_, _, _, _, hnuw⟩ ↦ hnuw huw, ?_⟩⟩
      exact fun ⟨_, _, _, hne, _⟩ ↦ hne rfl
    · exact Or.inr (Or.inl ⟨trivial, hwS, hvw, hwu, hnuw⟩)

/-- Neighborhood of the source vertex `v` after edge rotation. -/
theorem rotateEdges_neighborSet_v (G : SimpleGraph V) (u v : V) (S : Set V) :
    (G.rotateEdges u v S).neighborSet v =
      G.neighborSet v \ (S ∩ (G.neighborSet v \ insert u (G.neighborSet u))) := by
  ext w
  simp only [mem_neighborSet, rotateEdges_adj, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_insert_iff,
    not_or]
  constructor
  · rintro (⟨hvw, hndel1, _⟩ | ⟨rfl, _, hvw, _, hnuw⟩ | ⟨_, _, hvv, _, _⟩)
    · exact ⟨hvw, fun ⟨hwS, _, hwu, hnuw⟩ ↦ hndel1 ⟨trivial, hwS, hvw, hwu, hnuw⟩⟩
    · exact absurd hvw hnuw
    · exact absurd hvv (G.loopless.irrefl v)
  · rintro ⟨hvw, hnT⟩
    exact Or.inl ⟨hvw, ⟨fun ⟨_, hwS, _, hwu, hnuw⟩ ↦ hnT ⟨hwS, hvw, hwu, hnuw⟩,
      fun ⟨_, _, hvv, _, _⟩ ↦ G.loopless.irrefl v hvv⟩⟩

private lemma sym2_mk_injOn {p : V} {s : Set V} (hs : ∀ a ∈ s, a ≠ p) :
    Set.InjOn (fun w ↦ s(p, w)) s := fun a ha b _ hab ↦ by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
  rcases hab with ⟨_, rfl⟩ | ⟨_, h⟩
  · rfl
  · exact absurd h (hs a ha)

private lemma rotateEdges_edgeFinset_sdiff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (u v : V) (S : Set V) [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v S).Adj]
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    (G.rotateEdges u v S).edgeFinset \ G.edgeFinset =
      (Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))).image (fun w ↦ s(u, w)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, rotateEdges_adj, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_sdiff,
      mem_neighborSet, Set.mem_insert_iff, not_or, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨hrot, hnab⟩
      rcases hrot with
        ⟨hab, _⟩ | ⟨rfl, hbS, hvb, hbu, hnub⟩ | ⟨rfl, haS, hva, hau, hnua⟩
      · exact absurd hab hnab
      · exact ⟨b, ⟨hbS, hvb, hbu, hnub⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, ⟨haS, hva, hau, hnua⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨hwS, hvw, hwu, hnuw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨Or.inr (Or.inl ⟨rfl, hwS, hvw, hwu, hnuw⟩), hnuw⟩
      · exact ⟨Or.inr (Or.inr ⟨rfl, hwS, hvw, hwu, hnuw⟩), fun h ↦ hnuw h.symm⟩

private lemma edgeFinset_sdiff_rotateEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (u v : V) (S : Set V) [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v S).Adj]
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    G.edgeFinset \ (G.rotateEdges u v S).edgeFinset =
      (Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))).image (fun w ↦ s(v, w)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, rotateEdges_adj, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_sdiff,
      mem_neighborSet, Set.mem_insert_iff, not_or, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨hab, hnrot1, _, _⟩
      by_contra hnot
      refine hnrot1 ⟨hab, ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
      · rcases h1 with ⟨rfl, hbS, hvb, hbu, hnub⟩
        exact hnot ⟨b, ⟨hbS, hvb, hbu, hnub⟩, Or.inl ⟨rfl, rfl⟩⟩
      · rcases h2 with ⟨rfl, haS, hva, hau, hnua⟩
        exact hnot ⟨a, ⟨haS, hva, hau, hnua⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨hwS, hvw, hwu, hnuw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hvw,
          ⟨fun ⟨_, hndel, _⟩ ↦ hndel ⟨rfl, hwS, hvw, hwu, hnuw⟩,
           fun ⟨rfl, _, _, _, _⟩ ↦ hnuw hvw, fun ⟨rfl, _, _, _, _⟩ ↦ hwu rfl⟩⟩
      · exact ⟨hvw.symm,
          ⟨fun ⟨_, _, hndel⟩ ↦ hndel ⟨rfl, hwS, hvw, hwu, hnuw⟩,
           fun ⟨rfl, _, _, _, _⟩ ↦ hwu rfl, fun ⟨rfl, _, _, _, _⟩ ↦ hnuw hvw⟩⟩

private lemma rotateEdges_injOn_u [Fintype V] (G : SimpleGraph V) (u v : V) (S : Set V)
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    Set.InjOn (fun w ↦ s(u, w))
      ((Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)) : Finset V) : Set V) :=
  sym2_mk_injOn fun _ ha ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_insert_iff, not_or] at ha
    exact ha.2.2.1

private lemma rotateEdges_injOn_v [Fintype V] (G : SimpleGraph V) (u v : V) (S : Set V)
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    Set.InjOn (fun w ↦ s(v, w))
      ((Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)) : Finset V) : Set V) :=
  sym2_mk_injOn fun _ ha ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_sdiff, mem_neighborSet] at ha
    exact ha.2.1.ne'

/-- Edge rotation preserves the number of edges of a finite simple graph. -/
theorem rotateEdges_card_edgeFinset [Fintype V] (G : SimpleGraph V) (u v : V) (S : Set V)
    [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v S).Adj] :
    (G.rotateEdges u v S).edgeFinset.card = G.edgeFinset.card := by
  classical
  have hcard_eq : ((G.rotateEdges u v S).edgeFinset \ G.edgeFinset).card =
      (G.edgeFinset \ (G.rotateEdges u v S).edgeFinset).card := by
    rw [rotateEdges_edgeFinset_sdiff G u v S, edgeFinset_sdiff_rotateEdges G u v S,
      Finset.card_image_of_injOn (rotateEdges_injOn_u G u v S),
      Finset.card_image_of_injOn (rotateEdges_injOn_v G u v S)]
  have h1 := Finset.card_sdiff_add_card_inter (G.rotateEdges u v S).edgeFinset G.edgeFinset
  have h2 := Finset.card_sdiff_add_card_inter G.edgeFinset (G.rotateEdges u v S).edgeFinset
  rw [Finset.inter_comm] at h2
  omega

/-- Exact quadratic-form perturbation formula for edge rotation `G.rotateEdges u v S`. -/
theorem dotProduct_adjMatrix_rotateEdges_sub_mulVec_self [Fintype V] (G : SimpleGraph V)
    (u v : V) (S : Set V) [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v S).Adj]
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] (x : V → ℝ) :
    x ⬝ᵥ (((G.rotateEdges u v S).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * (x u - x v) *
        ∑ w ∈ Finset.univ.filter (fun w ↦
          w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))), x w := by
  classical
  rw [dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset,
    rotateEdges_edgeFinset_sdiff G u v S, edgeFinset_sdiff_rotateEdges G u v S,
    Finset.sum_image (rotateEdges_injOn_u G u v S),
    Finset.sum_image (rotateEdges_injOn_v G u v S)]
  simp only [Sym2.lift_mk, ← Finset.mul_sum]
  ring

/-- **Wu–Xiao–Hong (2005) edge-rotation theorem (positive-eigenvector form)**: if `x` is a
strictly positive eigenvector of `A(G)` for `ρ(G)` with `x v ≤ x u`, and `S` is a nonempty
subset of `G.neighborSet v \ insert u (G.neighborSet u)`, then
`G.adjSpectralRadius < (G.rotateEdges u v S).adjSpectralRadius`. -/
theorem adjSpectralRadius_lt_rotateEdges [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {S : Set V} [DecidableRel (G.rotateEdges u v S).Adj] {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hvu : x v ≤ x u) (hS : S ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hS_ne : S.Nonempty) :
    G.adjSpectralRadius < (G.rotateEdges u v S).adjSpectralRadius := by
  classical
  let H := G.rotateEdges u v S
  let Tfin : Finset V := Finset.univ.filter fun w ↦
    w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))
  obtain ⟨w₀, hw₀S⟩ := hS_ne
  have : Nonempty V := ⟨w₀⟩
  have hw₀T : w₀ ∈ Tfin :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, ⟨hw₀S, hS hw₀S⟩⟩
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨w₀, (hx_pos w₀).ne'⟩
  have hsum_pos : 0 < ∑ w ∈ Tfin, x w :=
    lt_of_lt_of_le (hx_pos w₀) (Finset.single_le_sum (fun w _ ↦ (hx_pos w).le) hw₀T)
  have hquad : x ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * (x u - x v) * ∑ w ∈ Tfin, x w :=
    dotProduct_adjMatrix_rotateEdges_sub_mulVec_self G u v S x
  rcases hvu.lt_or_eq with hlt | heq
  · exact adjSpectralRadius_lt_of_quad_sub_pos hx_ne hx_eig
      (hquad ▸ mul_pos (mul_pos two_pos (sub_pos.mpr hlt)) hsum_pos)
  · have hdiff0 : x ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) = 0 := by
      rw [hquad, heq, sub_self, mul_zero, zero_mul]
    have hHquad : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius * (x ⬝ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul] at hdiff0
      linarith
    refine lt_of_le_of_ne (H.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne hHquad.ge)
      fun hρeq ↦ ?_
    have hH_att : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) =
        (H.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (x ⬝ᵥ x) := by
      rw [← H.adjSpectralRadius_eq_maxEigenvalue, ← hρeq, hHquad]
    have hHeig : H.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
      rw [hρeq, H.adjSpectralRadius_eq_maxEigenvalue]
      exact (H.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hH_att
    have hrow_eq : (H.adjMatrix ℝ *ᵥ x) u = (G.adjMatrix ℝ *ᵥ x) u := by rw [hHeig, hx_eig]
    rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply] at hrow_eq
    have hnbr_u : H.neighborFinset u = G.neighborFinset u ∪ Tfin := by
      ext w
      simpa [H, Tfin, mem_neighborFinset] using Set.ext_iff.mp (G.rotateEdges_neighborSet_u u v S) w
    have hdisj : Disjoint (G.neighborFinset u) Tfin := by
      rw [Finset.disjoint_left]
      intro w hwu hwT
      simp only [Tfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_insert_iff, not_or] at hwT
      rw [mem_neighborFinset] at hwu
      exact hwT.2.2.2 hwu
    rw [hnbr_u, Finset.sum_union hdisj] at hrow_eq
    linarith

/-- **Wu–Xiao–Hong (2005) edge-rotation theorem (connected form)**: if `G` is connected, `x` is
a nonzero nonnegative eigenvector of `A(G)` for `ρ(G)` with `x v ≤ x u`, and `S` is a nonempty
subset of `G.neighborSet v \ insert u (G.neighborSet u)`, then
`G.adjSpectralRadius < (G.rotateEdges u v S).adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_lt_rotateEdges [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} {S : Set V}
    [DecidableRel (G.rotateEdges u v S).Adj] {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hvu : x v ≤ x u) (hS : S ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hS_ne : S.Nonempty) :
    G.adjSpectralRadius < (G.rotateEdges u v S).adjSpectralRadius :=
  SimpleGraph.adjSpectralRadius_lt_rotateEdges
    (hG.pos_of_adjMatrix_mulVec_eq_smul hx_nn hx_ne hx_eig) hx_eig hvu hS hS_ne

end RotateEdges

/-! ### 4. Kelmans Transformation (1981), Csikvári (2009), and Liu–Lai–Das (2019) -/

section Kelmans

variable {V : Type*}

/-- The **Kelmans transformation** `G.kelmans u v` of `G` with respect to `(u, v)`: rotates every
edge `s(v, w)` with `w ∈ G.neighborSet v \ insert u (G.neighborSet u)` to `s(u, w)`. -/
def kelmans (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G.rotateEdges u v (G.neighborSet v \ insert u (G.neighborSet u))

/-- Definitional unfolding of `SimpleGraph.kelmans`. -/
theorem kelmans_def (G : SimpleGraph V) (u v : V) :
    G.kelmans u v = G.rotateEdges u v (G.neighborSet v \ insert u (G.neighborSet u)) :=
  rfl

/-- Characterization of adjacency in `G.kelmans u v`. -/
@[simp, grind =]
theorem kelmans_adj (G : SimpleGraph V) (u v x y : V) :
    (G.kelmans u v).Adj x y ↔
      (G.Adj x y ∧
        ¬ ((x = v ∧ G.Adj v y ∧ y ≠ u ∧ ¬ G.Adj u y) ∨
           (y = v ∧ G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x))) ∨
      (x = u ∧ G.Adj v y ∧ y ≠ u ∧ ¬ G.Adj u y) ∨
      (y = u ∧ G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x) := by
  rw [kelmans_def, rotateEdges_adj]
  simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_insert_iff, not_or]
  have hdup : ∀ (p q : Prop), (p ∧ q ∧ q) ↔ (p ∧ q) := fun _ _ ↦ by tauto
  simp only [hdup]

/-- Applying the Kelmans transformation to a vertex with itself leaves the graph unchanged. -/
@[simp]
theorem kelmans_self (G : SimpleGraph V) (u : V) :
    G.kelmans u u = G :=
  G.rotateEdges_self u _

/-- Adjacency between vertices outside `{u, v}` is unaffected by the Kelmans transformation. -/
theorem kelmans_adj_of_ne (G : SimpleGraph V) {u v x y : V}
    (hx_u : x ≠ u) (hx_v : x ≠ v) (hy_u : y ≠ u) (hy_v : y ≠ v) :
    (G.kelmans u v).Adj x y ↔ G.Adj x y := by
  simp [kelmans_adj, hx_u, hx_v, hy_u, hy_v]

/-- Adjacency between `u` and `v` is preserved by `G.kelmans u v`. -/
theorem kelmans_adj_u_v (G : SimpleGraph V) (u v : V) :
    (G.kelmans u v).Adj u v ↔ G.Adj u v := by
  simp only [kelmans_adj]
  constructor
  · rintro (⟨huv, _⟩ | ⟨_, hvv, _, _⟩ | ⟨_, _, hne, _⟩)
    · exact huv
    · exact absurd hvv (G.loopless.irrefl v)
    · exact absurd rfl hne
  · intro huv
    exact Or.inl ⟨huv, fun hbad ↦ hbad.elim
      (fun ⟨huv', _, _, _⟩ ↦ G.loopless.irrefl u (huv' ▸ huv))
      (fun ⟨_, _, hne, _⟩ ↦ hne rfl)⟩

/-- Neighborhood of `u` in `G.kelmans u v`: `N_G(u) ∪ (N_G(v) \ {u})`. -/
theorem kelmans_neighborSet_u (G : SimpleGraph V) (u v : V) :
    (G.kelmans u v).neighborSet u = G.neighborSet u ∪ (G.neighborSet v \ {u}) := by
  rw [kelmans_def, rotateEdges_neighborSet_u, Set.inter_self]
  ext w
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  by_cases h : w ∈ G.neighborSet u <;> simp [h]

/-- Neighborhood of `v` in `G.kelmans u v`: `N_G(v) ∩ insert u (N_G(u))`. -/
theorem kelmans_neighborSet_v (G : SimpleGraph V) (u v : V) :
    (G.kelmans u v).neighborSet v = G.neighborSet v ∩ insert u (G.neighborSet u) := by
  rw [kelmans_def, rotateEdges_neighborSet_v, Set.inter_self]
  ext w
  simp only [Set.mem_sdiff, Set.mem_inter_iff]
  by_cases h : w ∈ insert u (G.neighborSet u) <;> simp [h]

/-- `G.kelmans u v = G` if and only if `G.neighborSet v ⊆ insert u (G.neighborSet u)`. -/
theorem kelmans_eq_self_iff (G : SimpleGraph V) (u v : V) :
    G.kelmans u v = G ↔ G.neighborSet v ⊆ insert u (G.neighborSet u) := by
  constructor
  · intro heq w hw
    have hmem : w ∈ (G.kelmans u v).neighborSet v := heq.symm ▸ hw
    rw [kelmans_neighborSet_v] at hmem
    exact hmem.2
  · intro hsub
    rw [kelmans_def, Set.sdiff_eq_empty.mpr hsub, rotateEdges_empty]

private lemma kelmans_adj_u_of_ne (G : SimpleGraph V) {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (G.kelmans u v).Adj u w ↔ G.Adj u w ∨ G.Adj v w := by
  simpa [mem_neighborSet, hwu, hwv] using Set.ext_iff.mp (G.kelmans_neighborSet_u u v) w

private lemma kelmans_adj_v_of_ne (G : SimpleGraph V) {u v w : V} (hwu : w ≠ u) :
    (G.kelmans u v).Adj v w ↔ G.Adj v w ∧ G.Adj u w := by
  simpa [mem_neighborSet, hwu] using Set.ext_iff.mp (G.kelmans_neighborSet_v u v) w

/-- Swapping `u` and `v` gives a canonical graph isomorphism `G.kelmans u v ≃g G.kelmans v u`. -/
def kelmansSymmIso [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    G.kelmans u v ≃g G.kelmans v u where
  toEquiv := Equiv.swap u v
  map_rel_iff' := fun {x y} ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hxu : x = u
      · subst x; by_cases hyv : y = v
        · subst y
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, kelmans_adj_u_v, G.adj_comm]
        · by_cases hyu : y = u
          · subst y; simp
          · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyu hyv,
              kelmans_adj_u_of_ne G hyv hyu, kelmans_adj_u_of_ne G hyu hyv, or_comm]
      · by_cases hxv : x = v
        · subst x; by_cases hyu : y = u
          · subst y
            simp only [Equiv.swap_apply_right, Equiv.swap_apply_left]
            rw [(G.kelmans v u).adj_comm u v, (G.kelmans u v).adj_comm v u,
              kelmans_adj_u_v G v u, kelmans_adj_u_v G u v, G.adj_comm v u]
          · by_cases hyv : y = v
            · subst y; simp
            · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyu hyv,
                kelmans_adj_v_of_ne G hyv, kelmans_adj_v_of_ne G hyu, and_comm]
        · by_cases hyu : y = u
          · subst y
            simp only [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_left,
              adj_comm (G := G.kelmans v u), adj_comm (G := G.kelmans u v),
              kelmans_adj_u_of_ne G hxv hxu, kelmans_adj_u_of_ne G hxu hxv, or_comm]
          · by_cases hyv : y = v
            · subst y
              simp only [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_right,
                adj_comm (G := G.kelmans v u), adj_comm (G := G.kelmans u v),
                kelmans_adj_v_of_ne G hxv, kelmans_adj_v_of_ne G hxu, and_comm]
            · simp only [Equiv.swap_apply_of_ne_of_ne hxu hxv,
                Equiv.swap_apply_of_ne_of_ne hyu hyv,
                kelmans_adj_of_ne G hxv hxu hyv hyu, kelmans_adj_of_ne G hxu hxv hyu hyv]

/-- Forward action of `SimpleGraph.kelmansSymmIso`. -/
@[simp]
theorem kelmansSymmIso_apply [DecidableEq V] (G : SimpleGraph V) (u v x : V) :
    G.kelmansSymmIso u v x = Equiv.swap u v x :=
  rfl

/-- Inverse action of `SimpleGraph.kelmansSymmIso`. -/
@[simp]
theorem kelmansSymmIso_symm_apply [DecidableEq V] (G : SimpleGraph V) (u v x : V) :
    (G.kelmansSymmIso u v).symm x = Equiv.swap u v x :=
  rfl

/-- The Kelmans transformation preserves the number of edges of a finite simple graph. -/
theorem kelmans_card_edgeFinset [Fintype V] (G : SimpleGraph V) (u v : V)
    [DecidableRel G.Adj] [DecidableRel (G.kelmans u v).Adj] :
    (G.kelmans u v).edgeFinset.card = G.edgeFinset.card := by
  let S := G.neighborSet v \ insert u (G.neighborSet u)
  let _ : DecidableRel (G.rotateEdges u v S).Adj := ‹DecidableRel (G.kelmans u v).Adj›
  exact G.rotateEdges_card_edgeFinset u v S

private lemma adjSpectralRadius_le_kelmans_of_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} [DecidableRel (G.kelmans a b).Adj] {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hba : x b ≤ x a) :
    G.adjSpectralRadius ≤ (G.kelmans a b).adjSpectralRadius := by
  classical
  let S := G.neighborSet b \ insert a (G.neighborSet a)
  let _ : DecidableRel (G.rotateEdges a b S).Adj := ‹DecidableRel (G.kelmans a b).Adj›
  have hcongr : (G.kelmans a b).adjMatrix ℝ = (G.rotateEdges a b S).adjMatrix ℝ := by
    ext i j; rw [adjMatrix_apply, adjMatrix_apply]; rfl
  have hquad := dotProduct_adjMatrix_rotateEdges_sub_mulVec_self G a b S x
  have hnn : 0 ≤ x ⬝ᵥ (((G.kelmans a b).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
    rw [hcongr, hquad]
    exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hba))
      (Finset.sum_nonneg fun w _ ↦ hx_nn w)
  rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul] at hnn
  exact (G.kelmans a b).le_adjSpectralRadius_of_dotProduct_mulVec hx_ne (by linarith)

/-- **Csikvári's theorem (2009)**: for any finite simple graph `G` and any vertices `u, v : V`,
the Kelmans transformation does not decrease the adjacency spectral radius:
`G.adjSpectralRadius ≤ (G.kelmans u v).adjSpectralRadius`. -/
theorem adjSpectralRadius_le_kelmans [Fintype V] (G : SimpleGraph V) (u v : V)
    [DecidableRel G.Adj] [DecidableRel (G.kelmans u v).Adj] :
    G.adjSpectralRadius ≤ (G.kelmans u v).adjSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty, adjSpectralRadius_isEmpty]
  · obtain ⟨x, hx_nn, hx1, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    rcases le_total (x v) (x u) with hvu | huv
    · exact adjSpectralRadius_le_kelmans_of_le hx_nn hx_ne hx_eig hvu
    · rw [(G.kelmansSymmIso u v).adjSpectralRadius_eq (H := G.kelmans v u)]
      exact adjSpectralRadius_le_kelmans_of_le hx_nn hx_ne hx_eig huv

private lemma adjSpectralRadius_lt_kelmans_of_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} [DecidableRel (G.kelmans a b).Adj] {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hba : x b ≤ x a) (hb : (G.neighborSet b \ insert a (G.neighborSet a)).Nonempty) :
    G.adjSpectralRadius < (G.kelmans a b).adjSpectralRadius := by
  let S := G.neighborSet b \ insert a (G.neighborSet a)
  let _ : DecidableRel (G.rotateEdges a b S).Adj := ‹DecidableRel (G.kelmans a b).Adj›
  have hlt := SimpleGraph.adjSpectralRadius_lt_rotateEdges (G := G) (u := a) (v := b) (S := S)
    hx_pos hx_eig hba Set.Subset.rfl hb
  have heq : (G.rotateEdges a b S).adjSpectralRadius = (G.kelmans a b).adjSpectralRadius :=
    adjSpectralRadius_congr _ _
  exact heq ▸ hlt

/-- **Liu–Lai–Das (2019) strict Kelmans theorem (neighborhood form)**: if `G` is connected and
both `G.neighborSet v \ insert u (G.neighborSet u)` and
`G.neighborSet u \ insert v (G.neighborSet v)` are nonempty, then
`G.adjSpectralRadius < (G.kelmans u v).adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_lt_kelmans [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} [DecidableRel (G.kelmans u v).Adj]
    (hv : (G.neighborSet v \ insert u (G.neighborSet u)).Nonempty)
    (hu : (G.neighborSet u \ insert v (G.neighborSet v)).Nonempty) :
    G.adjSpectralRadius < (G.kelmans u v).adjSpectralRadius := by
  classical
  obtain ⟨x, hx_pos, -, hx_eig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  rcases le_total (x v) (x u) with hvu | huv
  · exact adjSpectralRadius_lt_kelmans_of_le hx_pos hx_eig hvu hv
  · rw [(G.kelmansSymmIso u v).adjSpectralRadius_eq (H := G.kelmans v u)]
    exact adjSpectralRadius_lt_kelmans_of_le hx_pos hx_eig huv hu

/-- **Liu–Lai–Das (2019) strict Kelmans theorem (isomorphism form)**: if `G` is connected and
`G.kelmans u v` is not isomorphic to `G`, then
`G.adjSpectralRadius < (G.kelmans u v).adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_lt_kelmans_of_not_iso [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} [DecidableRel (G.kelmans u v).Adj]
    (hnot : ¬ Nonempty (G ≃g G.kelmans u v)) :
    G.adjSpectralRadius < (G.kelmans u v).adjSpectralRadius := by
  classical
  have hv : (G.neighborSet v \ insert u (G.neighborSet u)).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]; intro hempty
    have heq : G.kelmans u v = G := (G.kelmans_eq_self_iff u v).mpr (Set.sdiff_eq_empty.mp hempty)
    exact hnot ⟨{ toEquiv := Equiv.refl V, map_rel_iff' := by simp [heq] }⟩
  have hu : (G.neighborSet u \ insert v (G.neighborSet v)).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]; intro hempty
    have heq : G.kelmans v u = G := (G.kelmans_eq_self_iff v u).mpr (Set.sdiff_eq_empty.mp hempty)
    exact hnot ⟨{ toEquiv := (G.kelmansSymmIso v u).toEquiv
                  map_rel_iff' := fun {a b} ↦ by
                    simpa [heq] using (G.kelmansSymmIso v u).map_rel_iff (a := a) (b := b) }⟩
  exact hG.adjSpectralRadius_lt_kelmans hv hu

end Kelmans

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Hong–Shu–Fang sharpness witness on `⊤ : SimpleGraph (Fin 3)` (`K₃`) with `r = 2`:
equality holds in `SimpleGraph.adjSpectralRadius_le_hongShuFang`. -/
theorem adjSpectralRadius_eq_hongShuFang_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).adjSpectralRadius =
      ((2 : ℝ) - 1 + Real.sqrt (((2 : ℝ) + 1) ^ 2 +
        4 * (2 * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) -
          (Fintype.card (Fin 3) : ℝ) * (2 : ℝ)))) / 2 := by
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  rw [adjSpectralRadius_completeGraph_fin_three, hcard, Fintype.card_fin]
  have h9 : ((2 : ℝ) + 1) ^ 2 + 4 * (2 * ((3 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) * 2) = 3 ^ 2 := by
    norm_num
  rw [h9, Real.sqrt_sq (by norm_num)]; norm_num

/-- Strict Kelmans increase witness on `pathGraph 4` (`P₄`) with `u = 1, v = 2` (transforming
`P₄` into the star `K_{1, 3}`): `(pathGraph 4).adjSpectralRadius <
((pathGraph 4).kelmans 1 2).adjSpectralRadius`. -/
theorem adjSpectralRadius_pathGraph_four_lt_kelmans
    [DecidableRel ((pathGraph 4).kelmans 1 2).Adj] :
    (pathGraph 4).adjSpectralRadius < ((pathGraph 4).kelmans 1 2).adjSpectralRadius :=
  (connected_pathGraph_add_one 3).adjSpectralRadius_lt_kelmans
    ⟨3, by simp [mem_neighborSet, pathGraph_adj]⟩
    ⟨0, by simp [mem_neighborSet, pathGraph_adj]⟩

/-- Sharpness witness for non-isomorphism in Liu–Lai–Das on `pathGraph 3` (`P₃`) with
`u = 0, v = 1`: `(pathGraph 3).kelmans 0 1 ≠ pathGraph 3`, yet
`Nonempty (pathGraph 3 ≃g (pathGraph 3).kelmans 0 1)` and the spectral radius is unchanged. -/
theorem kelmans_pathGraph_three_ne_self_and_iso_and_adjSpectralRadius_eq
    [DecidableRel ((pathGraph 3).kelmans 0 1).Adj] :
    (pathGraph 3).kelmans 0 1 ≠ pathGraph 3 ∧
      Nonempty (pathGraph 3 ≃g (pathGraph 3).kelmans 0 1) ∧
      ((pathGraph 3).kelmans 0 1).adjSpectralRadius = (pathGraph 3).adjSpectralRadius := by
  have hne : (pathGraph 3).kelmans 0 1 ≠ pathGraph 3 := fun heq ↦ by
    have hadj : ((pathGraph 3).kelmans 0 1).Adj 0 2 := by simp [kelmans_adj, pathGraph_adj]
    rw [heq] at hadj; simp [pathGraph_adj] at hadj
  have h10 : (pathGraph 3).kelmans 1 0 = pathGraph 3 := by
    rw [kelmans_eq_self_iff]; intro w hw
    simp only [mem_neighborSet, pathGraph_adj, Set.mem_insert_iff] at hw ⊢; omega
  let e : pathGraph 3 ≃g (pathGraph 3).kelmans 0 1 :=
    { toEquiv := ((pathGraph 3).kelmansSymmIso 1 0).toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simpa [h10] using ((pathGraph 3).kelmansSymmIso 1 0).map_rel_iff (a := a) (b := b) }
  exact ⟨hne, ⟨e⟩, e.adjSpectralRadius_eq.symm⟩

end Witnesses

end SimpleGraph

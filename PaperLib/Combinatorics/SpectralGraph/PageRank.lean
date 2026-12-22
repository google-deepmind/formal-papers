/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# PageRank and the Google Matrix on Simple Graphs

This module develops the Brin–Page Google matrix and PageRank stationary distribution on finite
simple graphs under standard Lean axioms. Dangling (isolated) vertices transition uniformly across
the vertex set, while non-isolated vertices step uniformly to an adjacent neighbor, and damping
factor `α ∈ [0, 1)` mixes the random walk with uniform teleportation.

## Main declarations

- **Operators and PageRank vector**: `SimpleGraph.stochasticWalkMatrix`,
  `SimpleGraph.stochasticWalkMatrix_def`, `SimpleGraph.stochasticWalkMatrix_apply`,
  `SimpleGraph.googleMatrix`, `SimpleGraph.googleMatrix_def`, `SimpleGraph.googleMatrix_apply`,
  `SimpleGraph.pageRankStep`, `SimpleGraph.pageRankStep_def`, `SimpleGraph.pageRankStep_apply`,
  `SimpleGraph.pageRankVec`, `SimpleGraph.pageRankVec_def`.
- **Row stochasticity**: `SimpleGraph.stochasticWalkMatrix_nonneg`,
  `SimpleGraph.sum_stochasticWalkMatrix_eq_one`,
  `SimpleGraph.stochasticWalkMatrix_eq_normWalkMatrix`, `SimpleGraph.googleMatrix_nonneg`,
  `SimpleGraph.googleMatrix_pos`, `SimpleGraph.sum_googleMatrix_eq_one`.
- **Stationarity, uniqueness, bounds, and geometric convergence**:
  `SimpleGraph.pageRankVec_fixedPoint`,
  `SimpleGraph.googleMatrix_transpose_mulVec_pageRankVec`,
  `SimpleGraph.eq_pageRankVec_of_pageRankStep_eq`, `SimpleGraph.le_pageRankVec`,
  `SimpleGraph.pageRankVec_pos`, `SimpleGraph.pageRankVec_nonneg`,
  `SimpleGraph.sum_pageRankVec_eq_one`, `SimpleGraph.pageRankVec_le_one_sub`,
  `SimpleGraph.pageRankVec_lt_one`, `SimpleGraph.l1_dist_iterate_pageRankStep_le`.
- **Regular graphs and witnesses**: `SimpleGraph.IsRegularOfDegree.pageRankVec_eq`,
  `SimpleGraph.pageRankVec_top_fin_two`, `SimpleGraph.pageRankVec_pathGraph_three`,
  `SimpleGraph.pageRankVec_pathGraph_three_center_gt`,
  `SimpleGraph.exists_pageRankVec_ne_uniform`.

## References

* Yassine Abbahaddou, Fragkiskos D. Malliaros, Johannes F. Lutzeyer, Michalis Vazirgiannis,
  *Centrality Graph Shift Operators for Graph Neural Networks*, arXiv:2411.04655 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Matrix

namespace SimpleGraph

section Definitions

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Dangling-completed row-stochastic walk matrix of a finite simple graph `G`: non-isolated
vertices step uniformly to a neighbor, while isolated vertices jump uniformly across `V`. -/
noncomputable def stochasticWalkMatrix : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if G.degree u = 0 then (Fintype.card V : ℝ)⁻¹
    else if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0

theorem stochasticWalkMatrix_def :
    G.stochasticWalkMatrix =
      Matrix.of fun u v ↦
        if G.degree u = 0 then (Fintype.card V : ℝ)⁻¹
        else if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0 := by
  rfl

@[simp]
theorem stochasticWalkMatrix_apply (u v : V) :
    G.stochasticWalkMatrix u v =
      if G.degree u = 0 then (Fintype.card V : ℝ)⁻¹
      else if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0 := by
  rfl

/-- Google matrix `G_α = α P(G) + ((1 - α) / |V|) J` of a finite simple graph `G` with damping
factor `α`. -/
noncomputable def googleMatrix (α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ α * G.stochasticWalkMatrix u v + (1 - α) / (Fintype.card V : ℝ)

theorem googleMatrix_def (α : ℝ) :
    G.googleMatrix α =
      Matrix.of fun u v ↦ α * G.stochasticWalkMatrix u v + (1 - α) / (Fintype.card V : ℝ) := by
  rfl

@[simp]
theorem googleMatrix_apply (α : ℝ) (u v : V) :
    G.googleMatrix α u v = α * G.stochasticWalkMatrix u v + (1 - α) / (Fintype.card V : ℝ) := by
  rfl

/-- Affine PageRank step operator `T_{G,α}(p)_v = α ∑_u P(G)_{u,v} p_u + (1 - α) / |V|`. -/
noncomputable def pageRankStep (α : ℝ) (p : V → ℝ) : V → ℝ :=
  fun v ↦ α * (∑ u : V, G.stochasticWalkMatrix u v * p u) + (1 - α) / (Fintype.card V : ℝ)

theorem pageRankStep_def (α : ℝ) (p : V → ℝ) :
    G.pageRankStep α p =
      fun v ↦
        α * (∑ u : V, G.stochasticWalkMatrix u v * p u) + (1 - α) / (Fintype.card V : ℝ) := by
  rfl

@[simp]
theorem pageRankStep_apply (α : ℝ) (p : V → ℝ) (v : V) :
    G.pageRankStep α p v =
      α * (∑ u : V, G.stochasticWalkMatrix u v * p u) + (1 - α) / (Fintype.card V : ℝ) := by
  rfl

/-- PageRank stationary vector `π_{G,α}` for damping factor `0 ≤ α < 1` on a nonempty vertex set
(and `0` outside that parameter regime), defined via the convergent Neumann series of `P(G)ᵀ`
iterated on the uniform distribution `(Fintype.card V : ℝ)⁻¹`. -/
noncomputable def pageRankVec (α : ℝ) : V → ℝ :=
  fun v ↦
    if (0 ≤ α ∧ α < 1) ∧ 0 < Fintype.card V then
      (1 - α) *
        ∑' k : ℕ,
          α ^ k *
            (((fun p : V → ℝ ↦ G.stochasticWalkMatrixᵀ *ᵥ p)^[k]
              fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) v)
    else 0

theorem pageRankVec_def (α : ℝ) :
    G.pageRankVec α =
      fun v ↦
        if (0 ≤ α ∧ α < 1) ∧ 0 < Fintype.card V then
          (1 - α) *
            ∑' k : ℕ,
              α ^ k *
                (((fun p : V → ℝ ↦ G.stochasticWalkMatrixᵀ *ᵥ p)^[k]
                  fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) v)
        else 0 := by
  rfl

end Definitions

section Stochasticity

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every entry of the dangling-completed stochastic walk matrix is nonnegative. -/
theorem stochasticWalkMatrix_nonneg (u v : V) : 0 ≤ G.stochasticWalkMatrix u v := by
  rw [stochasticWalkMatrix_apply]
  split_ifs <;> positivity

/-- Every row of `stochasticWalkMatrix` sums to `1` on a nonempty vertex set. -/
theorem sum_stochasticWalkMatrix_eq_one [Nonempty V] (u : V) :
    ∑ v : V, G.stochasticWalkMatrix u v = 1 := by
  by_cases hdeg : G.degree u = 0
  · simp only [stochasticWalkMatrix_apply, hdeg, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_inv_cancel₀ hcard
  · have hdegR : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
    calc
      ∑ v : V, G.stochasticWalkMatrix u v
          = ∑ v : V, if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0 := by
            refine sum_congr rfl fun v _ ↦ ?_
            simp [stochasticWalkMatrix_apply, hdeg]
      _ = ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ)⁻¹ := by
            rw [← sum_filter]
            refine sum_congr ?_ fun _ _ ↦ rfl
            ext v
            simp [mem_neighborFinset]
      _ = (G.degree u : ℝ) * (G.degree u : ℝ)⁻¹ := by
            rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hdegR

/-- On a graph without isolated vertices, `stochasticWalkMatrix` agrees with `normWalkMatrix`. -/
theorem stochasticWalkMatrix_eq_normWalkMatrix (hdeg : ∀ u : V, 0 < G.degree u) :
    G.stochasticWalkMatrix = G.normWalkMatrix := by
  ext u v
  have hne : G.degree u ≠ 0 := (hdeg u).ne'
  simp [stochasticWalkMatrix_apply, normWalkMatrix_apply, hne]

/-- For `α ∈ [0, 1]`, every entry of the Google matrix is nonnegative. -/
theorem googleMatrix_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (u v : V) :
    0 ≤ G.googleMatrix α u v := by
  rw [googleMatrix_apply]
  have h1 : 0 ≤ α * G.stochasticWalkMatrix u v :=
    mul_nonneg hα₀ (G.stochasticWalkMatrix_nonneg u v)
  have h2 : 0 ≤ (1 - α) / (Fintype.card V : ℝ) :=
    div_nonneg (sub_nonneg.mpr hα₁) (Nat.cast_nonneg _)
  linarith

/-- For `α ∈ [0, 1)` on a nonempty vertex set, every entry of the Google matrix is strictly
positive. -/
theorem googleMatrix_pos [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (u v : V) :
    0 < G.googleMatrix α u v := by
  rw [googleMatrix_apply]
  have h1 : 0 ≤ α * G.stochasticWalkMatrix u v :=
    mul_nonneg hα₀ (G.stochasticWalkMatrix_nonneg u v)
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : 0 < (1 - α) / (Fintype.card V : ℝ) := div_pos (sub_pos.mpr hα₁) hcard
  linarith

/-- Every row of the Google matrix sums to `1` on a nonempty vertex set. -/
theorem sum_googleMatrix_eq_one [Nonempty V] (α : ℝ) (u : V) :
    ∑ v : V, G.googleMatrix α u v = 1 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ∑ v : V, G.googleMatrix α u v
        = (∑ v : V, α * G.stochasticWalkMatrix u v) +
            ∑ _v : V, (1 - α) / (Fintype.card V : ℝ) := by
          simp only [googleMatrix_apply, sum_add_distrib]
    _ = α * (∑ v : V, G.stochasticWalkMatrix u v) +
          (Fintype.card V : ℝ) * ((1 - α) / (Fintype.card V : ℝ)) := by
          rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    _ = α * 1 + (1 - α) := by
          rw [G.sum_stochasticWalkMatrix_eq_one u, mul_div_cancel₀ _ hcard]
    _ = 1 := by ring

end Stochasticity

section MainTheorem

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def prWalkIter (k : ℕ) : V → ℝ :=
  (fun p : V → ℝ ↦ G.stochasticWalkMatrixᵀ *ᵥ p)^[k] fun _ : V ↦ (Fintype.card V : ℝ)⁻¹

private lemma prWalkIter_zero : G.prWalkIter 0 = fun _ : V ↦ (Fintype.card V : ℝ)⁻¹ :=
  rfl

private lemma prWalkIter_succ (k : ℕ) (v : V) :
    G.prWalkIter (k + 1) v = ∑ u : V, G.stochasticWalkMatrix u v * G.prWalkIter k u := by
  rw [prWalkIter, Function.iterate_succ_apply']
  simp only [prWalkIter, mulVec, dotProduct, transpose_apply]

private lemma prWalkIter_nonneg (k : ℕ) (v : V) : 0 ≤ G.prWalkIter k v := by
  induction k generalizing v with
  | zero =>
    rw [prWalkIter_zero]
    positivity
  | succ k ih =>
    rw [prWalkIter_succ]
    exact sum_nonneg fun u _ ↦ mul_nonneg (G.stochasticWalkMatrix_nonneg u v) (ih u)

private lemma sum_prWalkIter_eq_one [Nonempty V] (k : ℕ) :
    ∑ v : V, G.prWalkIter k v = 1 := by
  induction k with
  | zero =>
    rw [prWalkIter_zero, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  | succ k ih =>
    calc
      ∑ v : V, G.prWalkIter (k + 1) v
          = ∑ v : V, ∑ u : V, G.stochasticWalkMatrix u v * G.prWalkIter k u := by
            refine sum_congr rfl fun v _ ↦ G.prWalkIter_succ k v
      _ = ∑ u : V, (∑ v : V, G.stochasticWalkMatrix u v) * G.prWalkIter k u := by
            rw [sum_comm]
            refine sum_congr rfl fun u _ ↦ (sum_mul _ _ _).symm
      _ = ∑ u : V, G.prWalkIter k u := by
            refine sum_congr rfl fun u _ ↦ ?_
            rw [G.sum_stochasticWalkMatrix_eq_one u, one_mul]
      _ = 1 := ih

private lemma prWalkIter_le_one [Nonempty V] (k : ℕ) (v : V) : G.prWalkIter k v ≤ 1 := by
  rw [← G.sum_prWalkIter_eq_one k]
  exact single_le_sum (fun u _ ↦ G.prWalkIter_nonneg k u) (mem_univ v)

private lemma summable_prSeries [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (v : V) :
    Summable (fun k : ℕ ↦ α ^ k * G.prWalkIter k v) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hα₀ hα₁) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hα₀,
    abs_of_nonneg (G.prWalkIter_nonneg k v)]
  exact mul_le_of_le_one_right (pow_nonneg hα₀ k) (G.prWalkIter_le_one k v)

private lemma pageRankVec_eq_tsum [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (v : V) :
    G.pageRankVec α v = (1 - α) * ∑' k : ℕ, α ^ k * G.prWalkIter k v := by
  have hcond : (0 ≤ α ∧ α < 1) ∧ 0 < Fintype.card V := ⟨⟨hα₀, hα₁⟩, Fintype.card_pos⟩
  simp only [pageRankVec, hcond]
  rfl

/-- Lower bound on PageRank from the uniform teleportation term `(1 - α) / |V|`. -/
theorem le_pageRankVec [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (v : V) :
    (1 - α) / (Fintype.card V : ℝ) ≤ G.pageRankVec α v := by
  rw [G.pageRankVec_eq_tsum hα₀ hα₁ v]
  have hsum := (G.summable_prSeries hα₀ hα₁ v).tsum_eq_zero_add
  rw [hsum, mul_add]
  have hzero :
      (1 - α) * (α ^ 0 * G.prWalkIter 0 v) = (1 - α) / (Fintype.card V : ℝ) := by
    rw [pow_zero, one_mul, prWalkIter_zero]
    ring
  have htail : 0 ≤ ∑' k : ℕ, α ^ (k + 1) * G.prWalkIter (k + 1) v :=
    tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hα₀ _) (G.prWalkIter_nonneg _ v)
  have hmul : 0 ≤ (1 - α) * ∑' k : ℕ, α ^ (k + 1) * G.prWalkIter (k + 1) v :=
    mul_nonneg (sub_nonneg.mpr hα₁.le) htail
  linarith

/-- Every PageRank entry is strictly positive when `0 ≤ α < 1` and `V` is nonempty. -/
theorem pageRankVec_pos [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (v : V) :
    0 < G.pageRankVec α v := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact (div_pos (sub_pos.mpr hα₁) hcard).trans_le (G.le_pageRankVec hα₀ hα₁ v)

/-- Every PageRank entry is nonnegative. -/
theorem pageRankVec_nonneg (α : ℝ) (v : V) : 0 ≤ G.pageRankVec α v := by
  by_cases h : (0 ≤ α ∧ α < 1) ∧ 0 < Fintype.card V
  · rcases h with ⟨⟨hα₀, hα₁⟩, hcard⟩
    have : Nonempty V := Fintype.card_pos_iff.mp hcard
    exact (G.pageRankVec_pos hα₀ hα₁ v).le
  · simp [pageRankVec, h]

/-- The PageRank vector sums to `1` when `0 ≤ α < 1` on a nonempty vertex set. -/
theorem sum_pageRankVec_eq_one [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∑ v : V, G.pageRankVec α v = 1 := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.ne'
  calc
    ∑ v : V, G.pageRankVec α v
        = (1 - α) * ∑ v : V, ∑' k : ℕ, α ^ k * G.prWalkIter k v := by
          rw [mul_sum]
          refine sum_congr rfl fun v _ ↦ G.pageRankVec_eq_tsum hα₀ hα₁ v
    _ = (1 - α) * ∑' k : ℕ, ∑ v : V, α ^ k * G.prWalkIter k v := by
          rw [Summable.tsum_finsetSum fun v _ ↦ G.summable_prSeries hα₀ hα₁ v]
    _ = (1 - α) * ∑' k : ℕ, α ^ k := by
          congr 1
          refine tsum_congr fun k ↦ ?_
          rw [← mul_sum, G.sum_prWalkIter_eq_one k, mul_one]
    _ = (1 - α) * (1 - α)⁻¹ := by rw [tsum_geometric_of_lt_one hα₀ hα₁]
    _ = 1 := mul_inv_cancel₀ h1

/-- The PageRank vector is a fixed point of `pageRankStep`. -/
theorem pageRankVec_fixedPoint [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    G.pageRankStep α (G.pageRankVec α) = G.pageRankVec α := by
  ext v
  rw [pageRankStep_apply, G.pageRankVec_eq_tsum hα₀ hα₁ v]
  have hsplit := (G.summable_prSeries hα₀ hα₁ v).tsum_eq_zero_add
  rw [hsplit, mul_add]
  have hzero : (1 - α) * (α ^ 0 * G.prWalkIter 0 v) = (1 - α) / (Fintype.card V : ℝ) := by
    rw [pow_zero, one_mul, prWalkIter_zero]
    ring
  have htail :
      (1 - α) * (∑' k : ℕ, α ^ (k + 1) * G.prWalkIter (k + 1) v) =
        α * ∑ u : V, G.stochasticWalkMatrix u v * G.pageRankVec α u := by
    have hterm :
        (fun k : ℕ ↦ α ^ (k + 1) * G.prWalkIter (k + 1) v) =
          fun k : ℕ ↦ α * ∑ u : V, G.stochasticWalkMatrix u v * (α ^ k * G.prWalkIter k u) := by
      ext k
      rw [pow_succ', G.prWalkIter_succ k v, mul_assoc, mul_sum]
      refine congrArg (α * ·) (sum_congr rfl fun u _ ↦ ?_)
      ring
    rw [hterm, tsum_mul_left,
      Summable.tsum_finsetSum fun u _ ↦ (G.summable_prSeries hα₀ hα₁ u).mul_left _]
    calc
      (1 - α) * (α * ∑ u : V, ∑' k : ℕ, G.stochasticWalkMatrix u v * (α ^ k * G.prWalkIter k u))
          = α * ∑ u : V,
              G.stochasticWalkMatrix u v * ((1 - α) * ∑' k : ℕ, α ^ k * G.prWalkIter k u) := by
            rw [← mul_assoc, mul_comm (1 - α) α, mul_assoc, mul_sum]
            refine congrArg (α * ·) (sum_congr rfl fun u _ ↦ ?_)
            rw [tsum_mul_left]
            ring
      _ = α * ∑ u : V, G.stochasticWalkMatrix u v * G.pageRankVec α u := by
            refine congrArg (α * ·) (sum_congr rfl fun u _ ↦ ?_)
            rw [G.pageRankVec_eq_tsum hα₀ hα₁ u]
  linarith

/-- The PageRank vector is a stationary distribution of the Google matrix:
`G_α(G)ᵀ *ᵥ π_{G,α} = π_{G,α}`. -/
theorem googleMatrix_transpose_mulVec_pageRankVec [Nonempty V] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (G.googleMatrix α)ᵀ *ᵥ G.pageRankVec α = G.pageRankVec α := by
  ext v
  calc
    ((G.googleMatrix α)ᵀ *ᵥ G.pageRankVec α) v
        = ∑ u : V,
            (α * G.stochasticWalkMatrix u v + (1 - α) / (Fintype.card V : ℝ)) *
              G.pageRankVec α u := by
          simp only [mulVec, dotProduct, transpose_apply, googleMatrix_apply]
    _ = (∑ u : V, α * (G.stochasticWalkMatrix u v * G.pageRankVec α u)) +
          ∑ u : V, ((1 - α) / (Fintype.card V : ℝ)) * G.pageRankVec α u := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun u _ ↦ ?_
          ring
    _ = α * (∑ u : V, G.stochasticWalkMatrix u v * G.pageRankVec α u) +
          ((1 - α) / (Fintype.card V : ℝ)) * ∑ u : V, G.pageRankVec α u := by
          rw [← mul_sum, ← mul_sum]
    _ = G.pageRankStep α (G.pageRankVec α) v := by
          rw [G.sum_pageRankVec_eq_one hα₀ hα₁, mul_one, pageRankStep_apply]
    _ = G.pageRankVec α v := congrFun (G.pageRankVec_fixedPoint hα₀ hα₁) v

private lemma l1_pageRankStep_sub_le [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (p q : V → ℝ) :
    ∑ v : V, |G.pageRankStep α p v - G.pageRankStep α q v| ≤ α * ∑ u : V, |p u - q u| := by
  have hdiff :
      ∀ v : V,
        G.pageRankStep α p v - G.pageRankStep α q v =
          α * ∑ u : V, G.stochasticWalkMatrix u v * (p u - q u) := by
    intro v
    have hsub :
        (∑ u : V, G.stochasticWalkMatrix u v * p u) -
            (∑ u : V, G.stochasticWalkMatrix u v * q u) =
          ∑ u : V, G.stochasticWalkMatrix u v * (p u - q u) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      ring
    calc
      G.pageRankStep α p v - G.pageRankStep α q v
          = α * ((∑ u : V, G.stochasticWalkMatrix u v * p u) -
              (∑ u : V, G.stochasticWalkMatrix u v * q u)) := by
            rw [pageRankStep_apply, pageRankStep_apply]
            ring
      _ = α * ∑ u : V, G.stochasticWalkMatrix u v * (p u - q u) := by rw [hsub]
  calc
    ∑ v : V, |G.pageRankStep α p v - G.pageRankStep α q v|
        = ∑ v : V, α * |∑ u : V, G.stochasticWalkMatrix u v * (p u - q u)| := by
          refine sum_congr rfl fun v _ ↦ ?_
          rw [hdiff v, abs_mul, abs_of_nonneg hα₀]
    _ ≤ ∑ v : V, α * ∑ u : V, G.stochasticWalkMatrix u v * |p u - q u| := by
          refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ hα₀
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun u _ ↦ ?_))
          rw [abs_mul, abs_of_nonneg (G.stochasticWalkMatrix_nonneg u v)]
    _ = α * ∑ u : V, (∑ v : V, G.stochasticWalkMatrix u v) * |p u - q u| := by
          rw [← mul_sum, sum_comm]
          refine congrArg (α * ·) (sum_congr rfl fun u _ ↦ (sum_mul _ _ _).symm)
    _ = α * ∑ u : V, |p u - q u| := by
          refine congrArg (α * ·) (sum_congr rfl fun u _ ↦ ?_)
          rw [G.sum_stochasticWalkMatrix_eq_one u, one_mul]

/-- Geometric `ℓ¹` contraction of power iteration `T_{G,α}^m(p)` toward `pageRankVec`. -/
theorem l1_dist_iterate_pageRankStep_le [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (p : V → ℝ) (m : ℕ) :
    ∑ v : V, |((G.pageRankStep α)^[m] p) v - G.pageRankVec α v| ≤
      α ^ m * ∑ v : V, |p v - G.pageRankVec α v| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hfp := G.pageRankVec_fixedPoint hα₀ hα₁
    calc
      ∑ v : V, |G.pageRankStep α ((G.pageRankStep α)^[m] p) v - G.pageRankVec α v|
          = ∑ v : V,
              |G.pageRankStep α ((G.pageRankStep α)^[m] p) v -
                G.pageRankStep α (G.pageRankVec α) v| := by
            refine sum_congr rfl fun v _ ↦ ?_
            rw [congrFun hfp v]
      _ ≤ α * ∑ v : V, |((G.pageRankStep α)^[m] p) v - G.pageRankVec α v| :=
            G.l1_pageRankStep_sub_le hα₀ _ _
      _ ≤ α * (α ^ m * ∑ v : V, |p v - G.pageRankVec α v|) :=
            mul_le_mul_of_nonneg_left ih hα₀
      _ = α ^ (m + 1) * ∑ v : V, |p v - G.pageRankVec α v| := by
            rw [pow_succ', mul_assoc]

/-- Uniqueness of PageRank: any fixed point of `pageRankStep` for `0 ≤ α < 1` equals
`pageRankVec`. -/
theorem eq_pageRankVec_of_pageRankStep_eq [Nonempty V] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {p : V → ℝ} (hp : G.pageRankStep α p = p) :
    p = G.pageRankVec α := by
  have hle := G.l1_dist_iterate_pageRankStep_le hα₀ hα₁ p 1
  simp only [Function.iterate_one, hp, pow_one] at hle
  have hnonneg : ∀ v : V, 0 ≤ |p v - G.pageRankVec α v| := fun v ↦ abs_nonneg _
  have hsum_zero : ∑ v : V, |p v - G.pageRankVec α v| = 0 := by
    have hsum_nn : 0 ≤ ∑ v : V, |p v - G.pageRankVec α v| := sum_nonneg fun v _ ↦ hnonneg v
    nlinarith
  have hall := (sum_eq_zero_iff_of_nonneg fun v _ ↦ hnonneg v).mp hsum_zero
  ext v
  exact sub_eq_zero.mp (abs_eq_zero.mp (hall v (mem_univ v)))

/-- On any graph with at least `2` vertices and `0 ≤ α < 1`, every PageRank entry is at most
`1 - (1 - α) / |V|`. -/
theorem pageRankVec_le_one_sub {α : ℝ} (hcard : 2 ≤ Fintype.card V) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (v : V) :
    G.pageRankVec α v ≤ 1 - (1 - α) / (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_ne v
  have hpair : ({v, u} : Finset V) ⊆ univ := subset_univ _
  have htwo :
      G.pageRankVec α v + G.pageRankVec α u ≤ ∑ x : V, G.pageRankVec α x := by
    calc
      G.pageRankVec α v + G.pageRankVec α u
          = ∑ x ∈ ({v, u} : Finset V), G.pageRankVec α x := by
            rw [sum_pair huv.symm]
      _ ≤ ∑ x : V, G.pageRankVec α x :=
            sum_le_sum_of_subset_of_nonneg hpair fun x _ _ ↦ G.pageRankVec_nonneg α x
  rw [G.sum_pageRankVec_eq_one hα₀ hα₁] at htwo
  have hu_le : (1 - α) / (Fintype.card V : ℝ) ≤ G.pageRankVec α u :=
    G.le_pageRankVec hα₀ hα₁ u
  linarith

/-- On any graph with at least `2` vertices and `0 ≤ α < 1`, every PageRank entry is strictly less
than `1`. -/
theorem pageRankVec_lt_one {α : ℝ} (hcard : 2 ≤ Fintype.card V) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (v : V) :
    G.pageRankVec α v < 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < (1 - α) / (Fintype.card V : ℝ) := div_pos (sub_pos.mpr hα₁) hcard_pos
  linarith [G.pageRankVec_le_one_sub hcard hα₀ hα₁ v]

end MainTheorem

section RegularAndWitnesses

/-- On any `d`-regular finite simple graph on a nonempty vertex set, the PageRank vector is
uniformly `(Fintype.card V : ℝ)⁻¹`. -/
theorem IsRegularOfDegree.pageRankVec_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    G.pageRankVec α = fun _ : V ↦ (Fintype.card V : ℝ)⁻¹ := by
  symm
  refine G.eq_pageRankVec_of_pageRankStep_eq hα₀ hα₁ ?_
  ext v
  rw [pageRankStep_apply]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcol : ∑ u : V, G.stochasticWalkMatrix u v = 1 := by
    by_cases hd0 : d = 0
    · subst hd0
      simp only [stochasticWalkMatrix_apply, hd _, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcard
    · have hsymm : ∀ u : V, G.stochasticWalkMatrix u v = G.stochasticWalkMatrix v u := by
        intro u
        simp only [stochasticWalkMatrix_apply, hd u, hd v, hd0, ↓reduceIte]
        by_cases hadj : G.Adj u v
        · simp [hadj, hadj.symm]
        · have hsym : ¬ G.Adj v u := fun h ↦ hadj h.symm
          simp [hadj, hsym]
      calc
        ∑ u : V, G.stochasticWalkMatrix u v
            = ∑ u : V, G.stochasticWalkMatrix v u := sum_congr rfl fun u _ ↦ hsymm u
        _ = 1 := G.sum_stochasticWalkMatrix_eq_one v
  calc
    α * (∑ u : V, G.stochasticWalkMatrix u v * (Fintype.card V : ℝ)⁻¹) +
        (1 - α) / (Fintype.card V : ℝ)
        = α * ((∑ u : V, G.stochasticWalkMatrix u v) * (Fintype.card V : ℝ)⁻¹) +
            (1 - α) * (Fintype.card V : ℝ)⁻¹ := by
          rw [← sum_mul, div_eq_mul_inv]
    _ = α * (Fintype.card V : ℝ)⁻¹ + (1 - α) * (Fintype.card V : ℝ)⁻¹ := by
          rw [hcol, one_mul]
    _ = (Fintype.card V : ℝ)⁻¹ := by ring

/-- On `K_2` (`⊤ : SimpleGraph (Fin 2)`), both vertices have PageRank `1 / 2`. -/
theorem pageRankVec_top_fin_two {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (v : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).pageRankVec α v = 1 / 2 := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    intro u
    fin_cases u <;> decide
  have h := congrFun (hreg.pageRankVec_eq hα₀ hα₁) v
  norm_num at h ⊢
  exact h

/-- Explicit PageRank vector `![5 / 18, 4 / 9, 5 / 18]` on `pathGraph 3` at damping factor
`α = 1 / 2`. -/
theorem pageRankVec_pathGraph_three :
    (pathGraph 3).pageRankVec (1 / 2) = ![5 / 18, 4 / 9, 5 / 18] := by
  symm
  refine (pathGraph 3).eq_pageRankVec_of_pageRankStep_eq (by norm_num) (by norm_num) ?_
  have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  have hdeg2 : (pathGraph 3).degree 2 = 1 := by decide
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h10 : (pathGraph 3).Adj 1 0 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have h21 : (pathGraph 3).Adj 2 1 := by simp [pathGraph_adj]
  have h02 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
  have h20 : ¬ (pathGraph 3).Adj 2 0 := by simp [pathGraph_adj]
  ext v
  rw [pageRankStep_apply, Fin.sum_univ_three]
  fin_cases v <;>
    simp [stochasticWalkMatrix_apply, hdeg0, hdeg1, hdeg2, h01, h10, h12, h21, h02, h20] <;>
    norm_num

/-- On `pathGraph 3` at damping factor `α = 1 / 2`, the center vertex `1` has strictly larger
PageRank than both endpoints `0` and `2`. -/
theorem pageRankVec_pathGraph_three_center_gt :
    (pathGraph 3).pageRankVec (1 / 2) 0 < (pathGraph 3).pageRankVec (1 / 2) 1 ∧
      (pathGraph 3).pageRankVec (1 / 2) 2 < (pathGraph 3).pageRankVec (1 / 2) 1 := by
  rw [pageRankVec_pathGraph_three]
  norm_num

/-- On the `3`-vertex path `pathGraph 3` at damping factor `α = 1 / 2`, the PageRank vector is
non-uniform. -/
theorem exists_pageRankVec_ne_uniform :
    (pathGraph 3).pageRankVec (1 / 2) ≠ fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by
  intro hunif
  have hlt := pageRankVec_pathGraph_three_center_gt.1
  rw [hunif] at hlt
  exact lt_irrefl (1 / 3 : ℝ) hlt

end RegularAndWitnesses

end SimpleGraph

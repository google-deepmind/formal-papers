/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Signless Laplacian Perron Eigenvectors, Rayleigh Equality, and Difference Identities

This module extends the connected Perron–Frobenius theory of `SimpleGraph.signlessLapMatrix`
(`Q(G) = D(G) + A(G)`) with uniqueness of the strictly positive unit Perron eigenvector, existence
of a max-`1` strictly positive Perron eigenvector, the Rayleigh equality criterion, strict
edge-addition monotonicity on connected graphs, and the coordinatewise eigenvalue and two-vertex
difference identities, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Perron eigenvector uniqueness and normalization (`SimpleGraph.Connected`)**:
  `SimpleGraph.Connected.existsUnique_pos_unit_eigenvector_signlessLapSpectralRadius`,
  `SimpleGraph.Connected.exists_max_one_pos_eigenvector_signlessLapSpectralRadius`.
- **Rayleigh equality, edge-addition strict monotonicity, and difference identities**:
  `SimpleGraph.mulVec_eq_signlessLapSpectralRadius_smul_of_dotProduct`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_lt_sup_edge`,
  `SimpleGraph.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply`,
  `SimpleGraph.signlessLapMatrix_mulVec_eq_smul_diff_apply`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.signlessLapSpectralRadius_pathGraph_three_witness`,
  `SimpleGraph.exists_distinct_unit_nonneg_eigenvectors_bot_fin_two`.

## References

* Peng-Li Zhang, Lihua Feng, Weijun Liu, Xiao-Dong Zhang, *The Q-index and connectivity of
  graphs*, arXiv:2109.07656 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Perron Eigenvector Uniqueness and Max-One Normalization -/

section ConnectedPerronEigenvector

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every connected finite simple graph admits a unique strictly positive unit eigenvector for its
signless Laplacian spectral radius `G.signlessLapSpectralRadius`. -/
theorem Connected.existsUnique_pos_unit_eigenvector_signlessLapSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃! v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
      G.signlessLapMatrix ℝ *ᵥ v = G.signlessLapSpectralRadius • v := by
  obtain ⟨v, hv_pos, hv1, hv_eig⟩ :=
    hG.exists_pos_unit_eigenvector_signlessLapSpectralRadius
  refine ⟨v, ⟨hv_pos, hv1, hv_eig⟩, ?_⟩
  rintro w ⟨hw_pos, hw1, hw_eig⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · ext i
    have hv_sq : v i * v i = 1 :=
      (Fintype.sum_eq_single i fun j hj ↦ absurd (Subsingleton.elim j i) hj).symm.trans hv1
    have hw_sq : w i * w i = 1 :=
      (Fintype.sum_eq_single i fun j hj ↦ absurd (Subsingleton.elim j i) hj).symm.trans hw1
    nlinarith [hv_pos i, hw_pos i]
  · have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    obtain ⟨c, hc_pos, hwc⟩ :=
      hG.isIrreducible_signlessLapMatrix.exists_pos_eq_smul_of_mulVec_eq_smul
        hv_pos hv_eig hw_nn hw_ne hw_eig
    have hc_sq : c * c = 1 := by
      have hdot := congrArg (fun u : V → ℝ ↦ u ⬝ᵥ u) hwc
      rw [hw1, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv1, mul_one] at hdot
      exact hdot.symm
    have hc1 : c = 1 := by nlinarith [hc_pos]
    rw [hwc, hc1, one_smul]

/-- Every connected finite simple graph admits a strictly positive eigenvector `x` for
`G.signlessLapSpectralRadius` normalized so that `max_i x_i = 1`. -/
theorem Connected.exists_max_one_pos_eigenvector_signlessLapSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ (∀ i, x i ≤ 1) ∧ (∃ i, x i = 1) ∧
      G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_pos, -, heig⟩ := hG.exists_pos_unit_eigenvector_signlessLapSpectralRadius
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hm_pos : 0 < v i₀ := hv_pos i₀
  let x : V → ℝ := (v i₀)⁻¹ • v
  refine ⟨x, fun i ↦ mul_pos (inv_pos.mpr hm_pos) (hv_pos i), fun i ↦ ?_, ⟨i₀, ?_⟩, ?_⟩
  · calc x i = (v i₀)⁻¹ * v i := rfl
      _ ≤ (v i₀)⁻¹ * v i₀ := mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i))
          (inv_pos.mpr hm_pos).le
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'
  · exact inv_mul_cancel₀ hm_pos.ne'
  · rw [Matrix.mulVec_smul, heig, smul_comm]

end ConnectedPerronEigenvector

/-! ### 2. Rayleigh Equality, Edge Addition, and Eigenvector Differences -/

section RayleighAndDifference

variable {V : Type*} [Fintype V]

/-- If a vector `v` attains equality in the signless Laplacian Rayleigh upper bound
`v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) = G.signlessLapSpectralRadius * (v ⬝ᵥ v)`, then `v` is an
eigenvector of `G.signlessLapMatrix ℝ` with eigenvalue `G.signlessLapSpectralRadius`. -/
theorem mulVec_eq_signlessLapSpectralRadius_smul_of_dotProduct [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V → ℝ}
    (hv : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) = G.signlessLapSpectralRadius * (v ⬝ᵥ v)) :
    G.signlessLapMatrix ℝ *ᵥ v = G.signlessLapSpectralRadius • v := by
  rcases isEmpty_or_nonempty V with hV | hV
  · ext i
    exact isEmptyElim i
  · rw [G.signlessLapSpectralRadius_eq_maxEigenvalue] at hv ⊢
    exact (G.isSymm_signlessLapMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hv

/-- Adding any non-edge `s(u, v)` (`u ≠ v`, `¬ G.Adj u v`) to a connected finite simple graph `G`
strictly increases its signless Laplacian spectral radius. -/
theorem Connected.signlessLapSpectralRadius_lt_sup_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj] :
    G.signlessLapSpectralRadius <
      (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).signlessLapSpectralRadius :=
  hG.signlessLapSpectralRadius_lt_of_lt_left (G.lt_sup_edge u v huv hadj)

/-- Coordinatewise eigenvalue equation for `G.signlessLapMatrix ℝ *ᵥ z = r • z`:
`(r - G.degree i) * z i = ∑ u ∈ G.neighborFinset i, z u`. -/
theorem signlessLapMatrix_mulVec_eq_smul_sub_degree_apply [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℝ} {z : V → ℝ} (hz : G.signlessLapMatrix ℝ *ᵥ z = r • z) (i : V) :
    (r - (G.degree i : ℝ)) * z i = ∑ u ∈ G.neighborFinset i, z u := by
  have hrow := congrFun hz i
  rw [signlessLapMatrix_mulVec_apply, Finset.sum_add_distrib, Finset.sum_const,
    card_neighborFinset_eq_degree, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul] at hrow
  linarith

/-- Two-vertex eigenvector difference identity for `G.signlessLapMatrix ℝ *ᵥ z = r • z`:
`(r - G.degree i) * (z i - z j) = (G.degree i - G.degree j) * z j +`
`∑ k ∈ N(i) \ N(j), z k - ∑ l ∈ N(j) \ N(i), z l`. -/
theorem signlessLapMatrix_mulVec_eq_smul_diff_apply [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℝ} {z : V → ℝ} (hz : G.signlessLapMatrix ℝ *ᵥ z = r • z)
    (i j : V) :
    (r - (G.degree i : ℝ)) * (z i - z j) =
      ((G.degree i : ℝ) - (G.degree j : ℝ)) * z j +
        ∑ k ∈ G.neighborFinset i \ G.neighborFinset j, z k -
        ∑ l ∈ G.neighborFinset j \ G.neighborFinset i, z l := by
  have hi := G.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hz i
  have hj := G.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hz j
  have hsi : ∑ k ∈ G.neighborFinset i, z k =
      ∑ k ∈ G.neighborFinset i \ G.neighborFinset j, z k +
        ∑ k ∈ G.neighborFinset i ∩ G.neighborFinset j, z k := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hsj : ∑ l ∈ G.neighborFinset j, z l =
      ∑ l ∈ G.neighborFinset j \ G.neighborFinset i, z l +
        ∑ l ∈ G.neighborFinset i ∩ G.neighborFinset j, z l := by
    rw [Finset.inter_comm (G.neighborFinset i) (G.neighborFinset j),
      ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  linarith

end RayleighAndDifference

/-! ### 3. Concrete `[Nontrivial]` and Connectedness-Sharpness Witnesses -/

section Witnesses

/-- Concrete connected non-regular `[Nontrivial]` witness on `Fin 3`: `pathGraph 3` (`P₃`) has
signless Laplacian spectral radius `3` and admits a strictly positive max-`1` Perron eigenvector
`(1/2, 1, 1/2)`. -/
theorem signlessLapSpectralRadius_pathGraph_three_witness :
    (pathGraph 3).signlessLapSpectralRadius = 3 ∧
      ∃ x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, x i ≤ 1) ∧ (∃ i, x i = 1) ∧
        (pathGraph 3).signlessLapMatrix ℝ *ᵥ x = (pathGraph 3).signlessLapSpectralRadius • x := by
  let x : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_le : ∀ i, x i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_max : ∃ i, x i = 1 := ⟨1, by norm_num [x]⟩
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ (hx_pos i).le
  have hx_ne : x ≠ 0 := fun h0 ↦ (hx_pos 1).ne' (congrFun h0 1)
  have heig : (pathGraph 3).signlessLapMatrix ℝ *ᵥ x = (3 : ℝ) • x := by
    ext i
    fin_cases i <;> dsimp only <;>
      simp only [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    · change ∑ u ∈ (pathGraph 3).neighborFinset 0, (x 0 + x u) = 3 * x 0
      have hnb : (pathGraph 3).neighborFinset 0 = {1} := by decide
      rw [hnb, Finset.sum_singleton]
      norm_num [x]
    · change ∑ u ∈ (pathGraph 3).neighborFinset 1, (x 1 + x u) = 3 * x 1
      have hnb : (pathGraph 3).neighborFinset 1 = {0, 2} := by decide
      rw [hnb, Finset.sum_pair (by decide)]
      norm_num [x]
    · change ∑ u ∈ (pathGraph 3).neighborFinset 2, (x 2 + x u) = 3 * x 2
      have hnb : (pathGraph 3).neighborFinset 2 = {1} := by decide
      rw [hnb, Finset.sum_singleton]
      norm_num [x]
  have hq : (pathGraph 3).signlessLapSpectralRadius = 3 :=
    ((connected_pathGraph_add_one 2).eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul
      hx_nn hx_ne heig).symm
  refine ⟨hq, x, hx_pos, hx_le, hx_max, ?_⟩
  rw [hq]
  exact heig

/-- Connectedness sharpness witness for Perron eigenvector uniqueness: on `Fin 2`, the disconnected
edgeless graph `⊥` has two distinct nonnegative unit eigenvectors `(1, 0)` and `(0, 1)` for its
signless Laplacian spectral radius `0`. -/
theorem exists_distinct_unit_nonneg_eigenvectors_bot_fin_two :
    ∃ v w : Fin 2 → ℝ, v ≠ w ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ w i) ∧ v ⬝ᵥ v = 1 ∧ w ⬝ᵥ w = 1 ∧
      (⊥ : SimpleGraph (Fin 2)).signlessLapMatrix ℝ *ᵥ v =
        (⊥ : SimpleGraph (Fin 2)).signlessLapSpectralRadius • v ∧
      (⊥ : SimpleGraph (Fin 2)).signlessLapMatrix ℝ *ᵥ w =
        (⊥ : SimpleGraph (Fin 2)).signlessLapSpectralRadius • w := by
  let v : Fin 2 → ℝ := ![1, 0]
  let w : Fin 2 → ℝ := ![0, 1]
  refine ⟨v, w, fun h ↦ by have := congrFun h 0; norm_num [v, w] at this,
    fun i ↦ by fin_cases i <;> norm_num [v],
    fun i ↦ by fin_cases i <;> norm_num [w], ?_, ?_, ?_, ?_⟩
  · simp [v, dotProduct, Fin.sum_univ_two]
  · simp [w, dotProduct, Fin.sum_univ_two]
  · simp [signlessLapMatrix_bot, signlessLapSpectralRadius_bot]
  · simp [signlessLapMatrix_bot, signlessLapSpectralRadius_bot]

end Witnesses

end SimpleGraph

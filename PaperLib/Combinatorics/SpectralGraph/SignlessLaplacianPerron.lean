/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Signless Laplacian Perron–Frobenius Theory and Equitable Quotient Spectral Radius

This module develops Perron–Frobenius positivity and strict subgraph monotonicity for the signless
Laplacian spectral radius `SimpleGraph.signlessLapSpectralRadius` (`q(G)`), together with an
equitable partition spectral-radius bridge `Matrix.IsEquitablePartition.realSpectralRadius_eq`.

## Main declarations

- **Equitable partition bridge (`Matrix`)**: `Matrix.IsEquitablePartition.nonneg_quotient`,
  `Matrix.IsEquitablePartition.spectrum_subset`,
  `Matrix.IsEquitablePartition.realSpectralRadius_eq`.
- **Connected Perron–Frobenius and monotonicity (`SimpleGraph`)**:
  `SimpleGraph.Connected.isIrreducible_signlessLapMatrix`,
  `SimpleGraph.Connected.pos_of_signlessLapMatrix_mulVec_eq_smul`,
  `SimpleGraph.Connected.eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul`,
  `SimpleGraph.Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius`,
  `SimpleGraph.Hom.signlessLapSpectralRadius_le_of_injective`,
  `SimpleGraph.signlessLapSpectralRadius_induce_le`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_right`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_left`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_lt_of_lt_right`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_lt_of_lt_left`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_eq_iff_bijective_and_adj_iff`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_coe_lt_of_ne_top`,
  `SimpleGraph.signlessLapSpectralRadius_induce_connectedComponent_le`,
  `SimpleGraph.exists_connectedComponent_signlessLapSpectralRadius_eq`.
- **Sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.exists_not_connected_signlessLapSpectralRadius_eq_of_lt`,
  `SimpleGraph.exists_empty_hom_injective_signlessLapSpectralRadius_eq`.

## References

* Zhe Wei, Zhenzhen Lou, Changxiang He, *Signless Laplacian spectral conditions: Forbidden
  $4$-cycle and star embeddings*, arXiv:2601.17726 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

/-! ### 1. Equitable Partition Spectral Radius Bridge -/

namespace Matrix

section EquitableSpectralRadius

/-- An equitable quotient matrix `M` of an entrywise nonnegative matrix `A` under a surjective
partition `π` is entrywise nonnegative. -/
theorem IsEquitablePartition.nonneg_quotient {n k R : Type*} [Fintype n] [DecidableEq k]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {π : n → k} (hπ : Function.Surjective π) {M : Matrix k k R} {A : Matrix n n R}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hEq : IsEquitablePartition π M A) (a b : k) :
    0 ≤ M a b := by
  obtain ⟨i, rfl⟩ := hπ a
  rw [← hEq i b]
  exact Finset.sum_nonneg fun j _ ↦ hA_nn i j

/-- Every eigenvalue in the field spectrum of an equitable quotient matrix `M` under a surjective
partition `π : n → k` lies in the spectrum of `A`. -/
theorem IsEquitablePartition.spectrum_subset {n k K : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Field K]
    {π : n → k} (hπ : Function.Surjective π) {M : Matrix k k K} {A : Matrix n n K}
    (hEq : IsEquitablePartition π M A) :
    spectrum K M ⊆ spectrum K A := by
  intro μ hμ
  rw [mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
  exact hEq.isRoot_charpoly hπ hμ

private lemma realSpectralRadius_eq_of_charpoly_eq {k : Type*} [Fintype k] [DecidableEq k]
    {B C : Matrix k k ℝ} (hcp : B.charpoly = C.charpoly) :
    B.realSpectralRadius = C.realSpectralRadius := by
  have hspec :
      spectrum ℂ (B.map Complex.ofRealHom : Matrix k k ℂ) =
        spectrum ℂ (C.map Complex.ofRealHom : Matrix k k ℂ) := by
    ext μ; simp only [mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hcp]
  rw [realSpectralRadius_def, realSpectralRadius_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

/-- **Equitable partition spectral-radius invariance**: for an entrywise nonnegative real Hermitian
matrix `A` on a nonempty finite index type `n` with surjective equitable partition `π : n → k` and
quotient matrix `M`, `A.realSpectralRadius = M.realSpectralRadius`. -/
theorem IsEquitablePartition.realSpectralRadius_eq {n k : Type*}
    [Fintype n] [Nonempty n] [Fintype k] [DecidableEq k]
    {π : n → k} (hπ : Function.Surjective π) {M : Matrix k k ℝ} {A : Matrix n n ℝ}
    (hEq : IsEquitablePartition π M A) (hA : A.IsHermitian) (hA_nn : ∀ i j, 0 ≤ A i j) :
    A.realSpectralRadius = M.realSpectralRadius := by
  have : Nonempty k := Nonempty.map π ‹Nonempty n›
  let S : Matrix k k ℝ := symmetrizedEquitableQuotient π M
  have hS_symm : S.IsSymm := hEq.isSymm_symmetrizedEquitableQuotient hA
  have hS_nn : ∀ a b : k, 0 ≤ S a b := fun a b ↦ by
    dsimp only [S]; rw [symmetrizedEquitableQuotient_apply]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hEq.nonneg_quotient hπ hA_nn a b))
      (Real.sqrt_nonneg _)
  have hS_rad : S.realSpectralRadius = M.realSpectralRadius :=
    realSpectralRadius_eq_of_charpoly_eq (charpoly_symmetrizedEquitableQuotient hπ M)
  rw [hA.isSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hA_nn,
    ← hEq.maxEigenvalue_symmetrizedEquitableQuotient hπ hA hA_nn,
    ← hS_symm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hS_nn]
  exact hS_rad

end EquitableSpectralRadius

end Matrix

/-! ### 2. Connected Signless Laplacian Perron–Frobenius Positivity and Monotonicity -/

namespace SimpleGraph

section ConnectedPerronFrobenius

private lemma pow_apply_le_pow_apply_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ k : ℕ, ∀ i j : V, (A ^ k) i j ≤ (B ^ k) i j
  | 0, i, j => by simp
  | k + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hAm : 0 ≤ (A ^ k) i m := Matrix.pow_apply_nonneg hA k i m
    have hBmj : 0 ≤ B m j := (hA m j).trans (hAB m j)
    exact mul_le_mul (pow_apply_le_pow_apply_of_le hA hAB k i m) (hAB m j) (hA m j)
      (hAm.trans (pow_apply_le_pow_apply_of_le hA hAB k i m))

/-- For any connected finite simple graph on a nontrivial vertex type, `G.signlessLapMatrix ℝ` is
an irreducible nonnegative matrix. -/
theorem Connected.isIrreducible_signlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.signlessLapMatrix ℝ).IsIrreducible := by
  have hA_nn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hAB : ∀ i j : V, G.adjMatrix ℝ i j ≤ G.signlessLapMatrix ℝ i j := fun i j ↦ by
    rw [signlessLapMatrix_def, Matrix.add_apply]
    have hdeg_nn : 0 ≤ G.degMatrix ℝ i j := by
      by_cases hij : i = j <;> simp [degMatrix, hij]
    linarith
  rw [Matrix.isIrreducible_iff_exists_pow_pos G.signlessLapMatrix_apply_nonneg]
  have hirr := (Matrix.isIrreducible_iff_exists_pow_pos hA_nn).mp hG.isIrreducible_adjMatrix
  intro i j; obtain ⟨k, hk_pos, hk⟩ := hirr i j
  exact ⟨k, hk_pos, lt_of_lt_of_le hk (pow_apply_le_pow_apply_of_le hA_nn hAB k i j)⟩

variable {V : Type*} [Fintype V]

/-- Every nonzero nonnegative eigenvector of the signless Laplacian matrix of a connected finite
simple graph has strictly positive entries. -/
theorem Connected.pos_of_signlessLapMatrix_mulVec_eq_smul [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ w = r • w) (i : V) :
    0 < w i := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    exact Subsingleton.elim i j ▸ (hw j).lt_of_ne' hj
  · exact hG.isIrreducible_signlessLapMatrix.pos_of_mulVec_eq_smul hw hw0 heig i

/-- Every nonzero nonnegative eigenvector of the signless Laplacian matrix of a connected finite
simple graph corresponds to the eigenvalue `G.signlessLapSpectralRadius`. -/
theorem Connected.eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ w = r • w) :
    r = G.signlessLapSpectralRadius := by
  have : Nonempty V := hG.nonempty
  have hw_pos : ∀ i, 0 < w i := hG.pos_of_signlessLapMatrix_mulVec_eq_smul hw hw0 heig
  rw [G.signlessLapSpectralRadius_def]
  exact (Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.signlessLapMatrix_apply_nonneg
    hw_pos heig).symm

/-- Every connected finite simple graph admits a strictly positive unit eigenvector for its
signless Laplacian spectral radius `G.signlessLapSpectralRadius`. -/
theorem Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
      G.signlessLapMatrix ℝ *ᵥ v = G.signlessLapSpectralRadius • v := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  exact ⟨v, hG.pos_of_signlessLapMatrix_mulVec_eq_smul hv_nn hv_ne heig, hv1, heig⟩

/-- Signless Laplacian spectral-radius monotonicity under injective graph homomorphisms: if
`f : H →g G` is injective between finite simple graphs, then
`H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius`. -/
theorem Hom.signlessLapSpectralRadius_le_of_injective {W : Type*} [Fintype W]
    {H : SimpleGraph V} {G : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H →g G) (hf : Function.Injective f) :
    H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [signlessLapSpectralRadius_isEmpty]
    exact signlessLapSpectralRadius_nonneg G
  · obtain ⟨v, _, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    let w : W → ℝ := Function.extend f v (fun _ ↦ 0)
    have hw_apply : ∀ u : V, w (f u) = v u := fun u ↦ hf.extend_apply v (fun _ ↦ 0) u
    have hw_notMem : ∀ y : W, y ∉ Set.range f → w y = 0 :=
      fun y hy ↦ Function.extend_apply' v (fun _ ↦ 0) y hy
    have hw_dot : w ⬝ᵥ w = 1 := by
      let fEmb : V ↪ W := ⟨f, hf⟩
      have hfilt : Finset.univ.filter (· ∈ Set.range f) = Finset.univ.map fEmb := by
        ext x; simp [fEmb, Finset.mem_map, Finset.mem_filter, eq_comm]
      rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range f),
        Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ Set.range f))
          (fun y hy ↦ by rw [hw_notMem y (Finset.mem_filter.mp hy).2, mul_zero]),
        add_zero, hfilt, Finset.sum_map]
      simpa [fEmb, hw_apply, dotProduct] using hv1
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_dot
    have hH_ray : H.signlessLapSpectralRadius = v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hle_ray : v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) ≤ w ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ w) := by
      rw [H.dotProduct_signlessLapMatrix_mulVec, G.dotProduct_signlessLapMatrix_mulVec]
      refine div_le_div_of_nonneg_right ?_ two_pos.le
      let fEmb : V ↪ W := ⟨f, hf⟩
      let S : Finset W := Finset.univ.map fEmb
      calc ∑ u : V, ∑ u' : V, (if H.Adj u u' then (v u + v u') ^ 2 else 0)
          ≤ ∑ u : V, ∑ u' : V,
              (if G.Adj (f u) (f u') then (w (f u) + w (f u')) ^ 2 else 0) :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun u' _ ↦ by
                split_ifs with h1 h2
                · rw [hw_apply, hw_apply]
                · exact absurd (f.map_rel h1) h2
                · exact sq_nonneg _
                · exact le_rfl
        _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (w x + w y) ^ 2 else 0) := by
              rw [Finset.sum_map]
              exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_map]; rfl
        _ ≤ ∑ x : W, ∑ y ∈ S, (if G.Adj x y then (w x + w y) ^ 2 else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        _ ≤ ∑ x : W, ∑ y : W, (if G.Adj x y then (w x + w y) ^ 2 else 0) :=
              Finset.sum_le_sum fun _ _ ↦
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
                  split_ifs <;> positivity
    exact G.le_signlessLapSpectralRadius_of_dotProduct_mulVec hw_ne
      (by rw [hw_dot, mul_one, hH_ray]; exact hle_ray)

/-- Signless Laplacian spectral-radius monotonicity under passing to an induced subgraph on
`S : Set V`. -/
theorem signlessLapSpectralRadius_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius :=
  (Embedding.induce S).toHom.signlessLapSpectralRadius_le_of_injective Subtype.val_injective

private lemma dotProduct_signlessLapMatrix_mulVec_le_of_le [DecidableEq V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) (x : V → ℝ) :
    x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
  rw [H.dotProduct_signlessLapMatrix_mulVec, G.dotProduct_signlessLapMatrix_mulVec]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    two_pos.le
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hHG h1) h2
  · exact sq_nonneg _
  · exact le_rfl

/-- **Strict monotonicity equality criterion (connected supergraph)**: if `H ≤ G` and `G` is
connected, then `H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ H = G`. -/
theorem Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_right {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H ≤ G) :
    H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ H = G := by
  classical
  refine ⟨fun heq ↦ ?_, fun h_eq ↦ ?_⟩
  · have : Nonempty V := hG.nonempty
    obtain ⟨v, hv_nn, hv1, heigH⟩ := H.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hH_ray : v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) = G.signlessLapSpectralRadius := by
      rw [heigH, dotProduct_smul, smul_eq_mul, hv1, mul_one, heq]
    have hHG_le := dotProduct_signlessLapMatrix_mulVec_le_of_le hHG v
    have hG_ray : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) ≤ G.signlessLapSpectralRadius := by
      simpa [hv1] using G.signlessLapSpectralRadius_dotProduct_mulVec_le v
    have hG_att : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) =
        (G.isSymm_signlessLapMatrix ℝ).maxEigenvalue * (v ⬝ᵥ v) := by
      rw [← G.signlessLapSpectralRadius_eq_maxEigenvalue, hv1, mul_one]
      exact le_antisymm hG_ray (hH_ray ▸ hHG_le)
    have heigG : G.signlessLapMatrix ℝ *ᵥ v = G.signlessLapSpectralRadius • v := by
      rw [G.signlessLapSpectralRadius_eq_maxEigenvalue]
      exact (G.isSymm_signlessLapMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hG_att
    have hv_pos : ∀ i, 0 < v i := hG.pos_of_signlessLapMatrix_mulVec_eq_smul hv_nn hv_ne heigG
    have hdiff_zero :
        ∑ i : V, ∑ j : V,
          ((if G.Adj i j then (v i + v j) ^ 2 else 0) -
            (if H.Adj i j then (v i + v j) ^ 2 else 0)) = 0 := by
      have hsub :
          v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) - v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) = 0 := by
        rw [heigG, dotProduct_smul, smul_eq_mul, hv1, mul_one, hH_ray, sub_self]
      rw [G.dotProduct_signlessLapMatrix_mulVec, H.dotProduct_signlessLapMatrix_mulVec] at hsub
      have hmul2 :
          (∑ i : V, ∑ j : V, if G.Adj i j then (v i + v j) ^ 2 else 0) -
            (∑ i : V, ∑ j : V, if H.Adj i j then (v i + v j) ^ 2 else 0) = 0 := by
        linarith
      simpa only [Finset.sum_sub_distrib] using hmul2
    have hterm_nn : ∀ i j : V,
        0 ≤ (if G.Adj i j then (v i + v j) ^ 2 else 0) -
          (if H.Adj i j then (v i + v j) ^ 2 else 0) := fun i j ↦ by
      split_ifs with h1 h2 h2
      · rw [sub_self]
      · rw [sub_zero]
        exact sq_nonneg _
      · exact absurd (hHG h2) h1
      · rw [sub_self]
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hterm_nn i j).mp hdiff_zero
    ext i j
    refine ⟨fun hij ↦ hHG hij, fun hij ↦ ?_⟩
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn i k).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    by_contra hnH
    simp only [hij, ↓reduceIte, hnH, sub_zero] at hcol
    exact (sq_pos_of_pos (add_pos (hv_pos i) (hv_pos j))).ne' hcol
  · cases h_eq; exact signlessLapSpectralRadius_congr _ _

/-- **Strict monotonicity equality criterion (connected subgraph)**: if `H ≤ G` and `H` is
connected, then `H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ H = G`. -/
theorem Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_left {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hH : H.Connected) (hHG : H ≤ G) :
    H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ H = G :=
  (hH.mono hHG).signlessLapSpectralRadius_eq_iff_eq_of_le_right hHG

/-- Strict subgraph monotonicity of `SimpleGraph.signlessLapSpectralRadius` when the supergraph `G`
is connected: `H < G → H.signlessLapSpectralRadius < G.signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_lt_of_lt_right {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H < G) :
    H.signlessLapSpectralRadius < G.signlessLapSpectralRadius :=
  (signlessLapSpectralRadius_mono hHG.le).lt_of_ne
    (mt (hG.signlessLapSpectralRadius_eq_iff_eq_of_le_right hHG.le).mp hHG.ne)

/-- Strict subgraph monotonicity of `SimpleGraph.signlessLapSpectralRadius` when the subgraph `H`
is connected: `H < G → H.signlessLapSpectralRadius < G.signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_lt_of_lt_left {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hH : H.Connected) (hHG : H < G) :
    H.signlessLapSpectralRadius < G.signlessLapSpectralRadius :=
  (hH.mono hHG.le).signlessLapSpectralRadius_lt_of_lt_right hHG

end ConnectedPerronFrobenius

section ProperSubgraph

private lemma signlessLapSpectralRadius_map_of_injective {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {f : W → V} (hf : Function.Injective f)
    [DecidableRel (H.map f).Adj] :
    (H.map f).signlessLapSpectralRadius = H.signlessLapSpectralRadius := by
  classical
  let fEmb : W ↪ V := ⟨f, hf⟩
  rcases isEmpty_or_nonempty W with hW | hW
  · have hnadj : ∀ x y : V, ¬ (H.map f).Adj x y := fun x y ⟨_, u, _, _, _, _⟩ ↦ isEmptyElim u
    rw [H.signlessLapSpectralRadius_isEmpty]
    have hmat : (H.map f).signlessLapMatrix ℝ = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hdeg : (H.map f).degree i = 0 := by
          rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro y hy
          exact hnadj i y ((mem_neighborFinset _ i y).mp hy)
        simp [hdeg]
      · simp [hij, hnadj i j]
    rw [signlessLapSpectralRadius_def, hmat, Matrix.realSpectralRadius_zero]
  · have hH_le : H.signlessLapSpectralRadius ≤ (H.map f).signlessLapSpectralRadius :=
      Hom.signlessLapSpectralRadius_le_of_injective
        ⟨f, fun {u v} huv ↦ (map_adj' f H (f u) (f v)).mpr ⟨hf.ne huv.ne, u, v, huv, rfl, rfl⟩⟩
        hf
    refine le_antisymm ?_ hH_le
    have : Nonempty V := hW.map f
    obtain ⟨w, _, hw1, heig⟩ := (H.map f).exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    let v : W → ℝ := fun u ↦ w (f u)
    have hdot_le : v ⬝ᵥ v ≤ w ⬝ᵥ w :=
      (Finset.sum_map Finset.univ fEmb (fun x ↦ w x * w x)).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
          mul_self_nonneg (w x))
    have hquad_eq :
        w ⬝ᵥ ((H.map f).signlessLapMatrix ℝ *ᵥ w) = v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) := by
      rw [(H.map f).dotProduct_signlessLapMatrix_mulVec, H.dotProduct_signlessLapMatrix_mulVec]
      congr 1
      have hadj_iff : ∀ u u' : W, (H.map f).Adj (f u) (f u') ↔ H.Adj u u' := fun u u' ↦
        ⟨fun h ↦ by
          obtain ⟨_, a, b, hab, ha, hb⟩ := (map_adj' f H (f u) (f u')).mp h
          rw [← hf ha, ← hf hb]; exact hab,
         fun h ↦ (map_adj' f H (f u) (f u')).mpr ⟨hf.ne h.ne, u, u', h, rfl, rfl⟩⟩
      have hfilt_eq : Finset.univ.filter (· ∈ Set.range f) = Finset.univ.map fEmb := by
        ext x; simp [fEmb, Finset.mem_map, Finset.mem_filter, eq_comm]
      have houtside : ∀ x y : V, (x ∉ Set.range f ∨ y ∉ Set.range f) →
          (if (H.map f).Adj x y then (w x + w y) ^ 2 else 0) = 0 := fun x y hxy ↦ by
        split_ifs with hadj
        · obtain ⟨_, u, u', _, rfl, rfl⟩ := (map_adj' f H x y).mp hadj
          exact hxy.elim (fun h ↦ absurd ⟨u, rfl⟩ h) (fun h ↦ absurd ⟨u', rfl⟩ h)
        · rfl
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range f),
        Finset.sum_eq_zero (fun x hx ↦ Finset.sum_eq_zero fun y _ ↦
          houtside x y (Or.inl (Finset.mem_filter.mp hx).2)), add_zero, hfilt_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range f),
        Finset.sum_eq_zero (fun y hy ↦ houtside (fEmb u) y (Or.inr (Finset.mem_filter.mp hy).2)),
        add_zero, hfilt_eq, Finset.sum_map]
      exact Finset.sum_congr rfl fun u' _ ↦ by
        simp only [fEmb, Function.Embedding.coeFn_mk, hadj_iff u u', v]
    have hray :
        (H.map f).signlessLapSpectralRadius = w ⬝ᵥ ((H.map f).signlessLapMatrix ℝ *ᵥ w) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
    have hH_ray := H.signlessLapSpectralRadius_dotProduct_mulVec_le v
    have hmul := mul_le_mul_of_nonneg_left hdot_le H.signlessLapSpectralRadius_nonneg
    rw [hw1, mul_one] at hmul; linarith

/-- For an injective graph homomorphism `f : H →g G` from a nonempty finite graph `H` into a
connected finite graph `G`, `H.signlessLapSpectralRadius = G.signlessLapSpectralRadius` if and only
if `f` is bijective and preserves non-adjacency as well as adjacency
(`∀ u v, H.Adj u v ↔ G.Adj (f u) (f v)`). -/
theorem Connected.signlessLapSpectralRadius_eq_iff_bijective_and_adj_iff
    {W V : Type*} [Fintype W] [Fintype V] [Nonempty W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hG : G.Connected) (f : H →g G) (hf : Function.Injective f) :
    H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔
      Function.Bijective f ∧ ∀ u v : W, H.Adj u v ↔ G.Adj (f u) (f v) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨hbij, hadj⟩ ↦ ?_⟩
  · have hle : H.map f ≤ G := fun _ _ hxy ↦
      let ⟨_, _, _, huv, ha, hb⟩ := (map_adj' f H _ _).mp hxy
      ha ▸ hb ▸ f.map_adj huv
    have hmap_eq : H.map f = G :=
      (hG.signlessLapSpectralRadius_eq_iff_eq_of_le_right hle).mp
        ((signlessLapSpectralRadius_map_of_injective hf).trans heq)
    have hsurj : Function.Surjective f := fun x ↦ by
      rcases subsingleton_or_nontrivial V with _ | _
      · exact ⟨‹Nonempty W›.some, Subsingleton.elim _ _⟩
      · obtain ⟨z, hzx⟩ := exists_ne x
        obtain ⟨y, hy⟩ : ∃ y, G.Adj x y := by
          obtain ⟨w⟩ := hG x z
          cases w with | nil => exact absurd rfl hzx | cons hadj _ => exact ⟨_, hadj⟩
        obtain ⟨_, u, _, _, rfl, _⟩ := (map_adj' f H x y).mp (hmap_eq.symm ▸ hy)
        exact ⟨u, rfl⟩
    refine ⟨⟨hf, hsurj⟩, fun u v ↦ ⟨fun huv ↦ f.map_adj huv, fun huv ↦ ?_⟩⟩
    obtain ⟨_, u', v', hu'v', hu', hv'⟩ :=
      (map_adj' f H (f u) (f v)).mp (hmap_eq.symm ▸ huv)
    rwa [← hf hu', ← hf hv']
  · exact Iso.signlessLapSpectralRadius_eq
      { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {a b} ↦ (hadj a b).symm }

/-- Strict signless Laplacian spectral-radius monotonicity for proper subgraphs: if `f : H →g G` is
an injective graph homomorphism from a nonempty finite graph `H` into a connected finite graph `G`
that is not a graph isomorphism, then
`H.signlessLapSpectralRadius < G.signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso
    {W V : Type*} [Fintype W] [Fintype V] [Nonempty W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hG : G.Connected) (f : H →g G) (hf : Function.Injective f)
    (hnot : ¬ (Function.Bijective f ∧ ∀ u v : W, H.Adj u v ↔ G.Adj (f u) (f v))) :
    H.signlessLapSpectralRadius < G.signlessLapSpectralRadius :=
  (f.signlessLapSpectralRadius_le_of_injective hf).lt_of_ne
    (mt (hG.signlessLapSpectralRadius_eq_iff_bijective_and_adj_iff f hf).mp hnot)

/-- Strict signless Laplacian spectral-radius monotonicity for `SimpleGraph.Subgraph`: if
`H : G.Subgraph` has nonempty vertex set (`Nonempty H.verts`) and `H ≠ ⊤` in a connected finite
simple graph `G`, then `H.coe.signlessLapSpectralRadius < G.signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_coe_lt_of_ne_top
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {H : G.Subgraph} [Fintype H.verts] [DecidableRel H.coe.Adj] [Nonempty H.verts]
    (hne : H ≠ ⊤) :
    H.coe.signlessLapSpectralRadius < G.signlessLapSpectralRadius := by
  refine hG.signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso
    H.hom Subgraph.hom_injective ?_
  rintro ⟨hbij, hadj⟩
  apply hne
  ext x y
  · exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦
      let ⟨⟨u, hu⟩, hux⟩ := hbij.2 x
      (show u = x from hux) ▸ hu⟩
  · exact ⟨fun hxy ↦ H.adj_sub hxy, fun hxy ↦ by
      obtain ⟨⟨u, hu⟩, rfl⟩ := hbij.2 x
      obtain ⟨⟨v, hv⟩, rfl⟩ := hbij.2 y
      exact (hadj ⟨u, hu⟩ ⟨v, hv⟩).mpr hxy⟩

/-- The signless Laplacian spectral radius of any induced connected component of `G` is at most
`G.signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_induce_connectedComponent_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) [Fintype C.supp]
    [DecidableRel (G.induce C.supp).Adj] :
    (G.induce C.supp).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius :=
  G.signlessLapSpectralRadius_induce_le C.supp

/-- Every nonempty finite simple graph `G` admits a connected component `C` whose induced subgraph
is connected and attains the full signless Laplacian spectral radius `G.signlessLapSpectralRadius`.
-/
theorem exists_connectedComponent_signlessLapSpectralRadius_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ C : G.ConnectedComponent, (G.induce C.supp).Connected ∧
      (G.induce C.supp).signlessLapSpectralRadius = G.signlessLapSpectralRadius := by
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
  let C : G.ConnectedComponent := G.connectedComponentMk v₀
  have hC_conn : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  refine ⟨C, hC_conn, ?_⟩
  let y : C.supp → ℝ := fun u ↦ x u.val
  have hy_nn : ∀ u : C.supp, 0 ≤ y u := fun u ↦ hx_nn u.val
  have hy_ne : y ≠ 0 := fun h0 ↦
    hv₀ (congrFun h0 ⟨v₀, ConnectedComponent.connectedComponentMk_mem⟩)
  have hy_eig : (G.induce C.supp).signlessLapMatrix ℝ *ᵥ y =
      G.signlessLapSpectralRadius • y := by
    ext u
    have hmap : ((G.induce C.supp).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ =
        G.neighborFinset u.val := by
      ext w'
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset, Subtype.exists]
      exact ⟨fun ⟨_, _, hw, rfl⟩ ↦ hw, fun h ↦ ⟨w', C.mem_supp_of_adj_mem_supp u.property h, h,
          rfl⟩⟩
    have hrow := congrFun heig u.val
    rw [signlessLapMatrix_mulVec_apply, ← hmap, Finset.sum_map, Pi.smul_apply, smul_eq_mul] at hrow
    rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    exact hrow
  exact (hC_conn.eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul hy_nn hy_ne hy_eig).symm

end ProperSubgraph

/-! ### 3. Sharpness Witnesses -/

section Witnesses

private lemma walk_mem_of_adj_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u v : V, G.Adj u v → u ∈ S → v ∈ S) :
    ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S
  | _, _, .nil, ha => ha
  | _, _, .cons hab p, ha => walk_mem_of_adj_closed hclosed p (hclosed _ _ hab ha)

/-- Connectedness is necessary for strict subgraph monotonicity of
`SimpleGraph.signlessLapSpectralRadius`: on `Fin 4`, `H = K₂ ⊔ K₁ ⊔ K₁ < G = K₂ ⊔ K₂` has
disconnected `G` and equal signless Laplacian spectral radius `2`. -/
theorem exists_not_connected_signlessLapSpectralRadius_eq_of_lt :
    ∃ (H G : SimpleGraph (Fin 4)) (dH : DecidableRel H.Adj) (dG : DecidableRel G.Adj),
      ¬ G.Connected ∧ H < G ∧
        @signlessLapSpectralRadius _ _ H dH = @signlessLapSpectralRadius _ _ G dG := by
  let H : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
      symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  let _ : DecidableRel H.Adj := fun a b ↦ inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ _))
  let _ : DecidableRel G.Adj := fun a b ↦
    inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ _))
  have hnc : ¬ G.Connected := fun hconn ↦ by
    have h02 := walk_mem_of_adj_closed (S := {a : Fin 4 | a = 0 ∨ a = 1}) (fun u v huv hu ↦ by
      rcases hu with rfl | rfl <;> rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact Or.inr h2 | exact Or.inl h2 | cases h1) (hconn 0 2).some (Or.inl rfl)
    rcases h02 with h | h <;> simp at h
  have hle : H ≤ G := fun _ _ huv ↦ huv.elim Or.inl (Or.inr ∘ Or.inl)
  have hlt : H < G := lt_of_le_of_ne hle fun heq ↦ by
    have hadj : G.Adj 2 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [← heq] at hadj; rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hG_reg : G.IsRegularOfDegree 1 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> simp only [Finset.card_eq_one]
    · exact ⟨1, by ext x; fin_cases x <;> simp [G]⟩
    · exact ⟨0, by ext x; fin_cases x <;> simp [G]⟩
    · exact ⟨3, by ext x; fin_cases x <;> simp [G]⟩
    · exact ⟨2, by ext x; fin_cases x <;> simp [G]⟩
  have hG_eq : G.signlessLapSpectralRadius = 2 := by simpa using hG_reg.signlessLapSpectralRadius_eq
  have hH_ge : 2 ≤ H.signlessLapSpectralRadius := by
    let v : Fin 4 → ℝ := ![1, 1, 0, 0]
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [v] at this
    refine H.le_signlessLapSpectralRadius_of_dotProduct_mulVec hv_ne ?_
    have hv1 : v ⬝ᵥ v = 2 := by simp only [v, dotProduct, Fin.sum_univ_four]; norm_num
    have hHv : v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) = 4 := by
      rw [H.dotProduct_signlessLapMatrix_mulVec]; simp [v, H, Fin.sum_univ_four]; norm_num
    rw [hv1, hHv]; norm_num
  exact ⟨H, G, inferInstance, inferInstance, hnc, hlt,
    by linarith [signlessLapSpectralRadius_mono hle]⟩

/-- Sharpness witness for `[Nonempty W]` in strict subgraph monotonicity of
`SimpleGraph.signlessLapSpectralRadius`: the empty graph embeds injectively and non-surjectively
into the connected single-vertex graph `⊥ : SimpleGraph (Fin 1)` with equal signless Laplacian
spectral radius `0`. -/
theorem exists_empty_hom_injective_signlessLapSpectralRadius_eq :
    ∃ (f : (⊥ : SimpleGraph Empty) →g (⊥ : SimpleGraph (Fin 1))),
      Function.Injective f ∧ ¬ Function.Surjective f ∧
        (⊥ : SimpleGraph Empty).signlessLapSpectralRadius =
          (⊥ : SimpleGraph (Fin 1)).signlessLapSpectralRadius :=
  ⟨{ toFun := Empty.elim, map_rel' := fun {a} ↦ Empty.elim a },
    fun a ↦ Empty.elim a,
    fun hsurj ↦ Empty.elim (hsurj 0).choose,
    by rw [signlessLapSpectralRadius_isEmpty, signlessLapSpectralRadius_bot]⟩

end Witnesses

end SimpleGraph

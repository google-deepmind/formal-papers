/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SkewSpectrum.SkewAdjacency
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.Data.Matrix.DotProduct

/-!
# Skew Spectral Radius, Variational Characterization, and Strict Edge-Deletion Monotonicity

This module develops the spectral radius theory of real skew-symmetric matrices and the maximum
skew spectral radius `SimpleGraph.skewSpectralRadius` ($\rho_s(G)$) of finite simple graphs
directly on top of `Matrix.realSpectralRadius`.

For a real skew-symmetric matrix $S$ ($S^\top = -S$), its block symmetric lift
`Matrix.skewSymmBlockMatrix S = fromBlocks 0 S (-S) 0` bridges `Matrix.realSpectralRadius` with
`Matrix.IsSymm.maxEigenvalue` and the bilinear Rayleigh quotient
$2 x^\top S y \le \rho(S)(x^\top x + y^\top y)$. Applying this variational framework to the
finite nonempty family of skew adjacency matrices of a finite simple graph $G$ yields the
adjacency upper bound $\rho_s(G) \le \rho(G)$, similarity and isomorphism invariance, subgraph
monotonicity, and Cavers et al.'s strict edge-deletion inequality $\rho_s(G - e) < \rho_s(G)$ for
connected graphs.

## Main declarations

* **Symmetric block lift and spectral bridges (`Matrix`)**: `Matrix.skewSymmBlockMatrix`,
  `Matrix.skewSymmBlockMatrix_def`, `Matrix.isSymm_skewSymmBlockMatrix`,
  `Matrix.skewSymmBlockMatrix_mul_self`, `Matrix.skewSymmBlockMatrix_mulVec_sumElim`,
  `Matrix.sumElim_dotProduct_skewSymmBlockMatrix_mulVec`,
  
  `Matrix.two_mul_dotProduct_mulVec_eq_sum_sub`,
  `Matrix.norm_le_realSpectralRadius_of_isRoot_charpoly`,
  `Matrix.realSpectralRadius_eq_of_charpoly_eq`, `Matrix.realSpectralRadius_neg`,
  `Matrix.realSpectralRadius_reindex`, `Matrix.realSpectralRadius_conj_of_mul_eq_one`,
  `Matrix.realSpectralRadius_orthogonal_conj`, `Matrix.realSpectralRadius_sign_diagonal_conj`,
  `Matrix.re_eq_zero_of_isRoot_charpoly_of_transpose_eq_neg`,
  `Matrix.realSpectralRadius_eq_maxEigenvalue_skewSymmBlockMatrix`,
  `Matrix.realSpectralRadius_sq_eq_maxEigenvalue_transpose_mul_self`,
  `Matrix.realSpectralRadius_eq_sqrt_maxEigenvalue_transpose_mul_self`,
  `Matrix.isRoot_charpoly_I_mul_realSpectralRadius`,
  `Matrix.isRoot_charpoly_neg_I_mul_realSpectralRadius`,
  `Matrix.isRoot_charpoly_I_mul_realSpectralRadius_or_neg`,
  `Matrix.exists_isRoot_charpoly_and_norm_eq_realSpectralRadius`.
* **Bilinear Rayleigh characterization (`Matrix`)**:
  `Matrix.two_mul_dotProduct_mulVec_le_realSpectralRadius`,
  `Matrix.two_mul_dotProduct_mulVec_eq_realSpectralRadius_iff`,
  `Matrix.exists_unit_pair_realSpectralRadius`,
  `Matrix.le_realSpectralRadius_of_le_two_mul_dotProduct_mulVec`,
  `Matrix.realSpectralRadius_le_of_forall_two_mul_dotProduct_mulVec_le`.
* **Maximum skew spectral radius (`SimpleGraph`)**: `SimpleGraph.skewAdjMatrixFinset`,
  `SimpleGraph.mem_skewAdjMatrixFinset`, `SimpleGraph.skewAdjMatrixFinset_nonempty`,
  `SimpleGraph.skewSpectralRadius`, `SimpleGraph.skewSpectralRadius_def`,
  `SimpleGraph.IsSkewAdjMatrix.realSpectralRadius_le`,
  `SimpleGraph.exists_isSkewAdjMatrix_realSpectralRadius_eq`,
  `SimpleGraph.skewSpectralRadius_le_iff`, `SimpleGraph.skewSpectralRadius_nonneg`,
  `SimpleGraph.skewSpectralRadius_bot`, `SimpleGraph.skewSpectralRadius_isEmpty`,
  `SimpleGraph.Iso.skewSpectralRadius_eq`,
  `SimpleGraph.IsSkewAdjMatrix.realSpectralRadius_le_adjSpectralRadius`,
  `SimpleGraph.skewSpectralRadius_le_adjSpectralRadius`,
  `SimpleGraph.IsSkewAdjMatrix.realSpectralRadius_eq_skewSpectralRadius_of_forall_eq`,
  `SimpleGraph.IsSkewAdjMatrix.realSpectralRadius_eq_skewSpectralRadius_of_forall_charpoly_eq`.
* **Subgraph and strict edge-deletion monotonicity (`SimpleGraph`)**:
  `SimpleGraph.extendSkewAdjMatrix`, `SimpleGraph.extendSkewAdjMatrix_def`,
  `SimpleGraph.isSkewAdjMatrix_extendSkewAdjMatrix`,
  `SimpleGraph.two_mul_dotProduct_mulVec_extendSkewAdjMatrix_sub`,
  `SimpleGraph.skewSpectralRadius_mono`,
  `SimpleGraph.Connected.eq_of_le_of_skewSpectralRadius_eq`,
  `SimpleGraph.Connected.skewSpectralRadius_eq_iff_eq_of_le`,
  `SimpleGraph.Connected.skewSpectralRadius_lt_of_lt`,
  `SimpleGraph.Connected.skewSpectralRadius_deleteEdges_singleton_lt`,
  `SimpleGraph.skewSpectralRadius_top_fin_two`, `SimpleGraph.skewSpectralRadius_bot_fin_two`,
  `SimpleGraph.exists_lt_skewSpectralRadius_eq_of_not_connected`.
-/

@[expose] public section

open scoped NNReal ENNReal Matrix

/-! ### 1. Symmetric Block Lift and Spectral Bridges for Skew-Symmetric Matrices -/

namespace Matrix

section SkewSymmBlockMatrix

variable {V : Type*} {R : Type*}

/-- The `2 × 2` block symmetric lift `fromBlocks 0 S (-S) 0` on `V ⊕ V` associated with a square
matrix `S : Matrix V V R`. When `Sᵀ = -S`, this block matrix is symmetric. -/
def skewSymmBlockMatrix [Zero R] [Neg R] (S : Matrix V V R) : Matrix (V ⊕ V) (V ⊕ V) R :=
  fromBlocks 0 S (-S) 0

/-- Definitional unfolding of `Matrix.skewSymmBlockMatrix`. -/
theorem skewSymmBlockMatrix_def [Zero R] [Neg R] (S : Matrix V V R) :
    S.skewSymmBlockMatrix = fromBlocks 0 S (-S) 0 :=
  rfl

@[simp, grind =]
theorem skewSymmBlockMatrix_apply_inl_inl [Zero R] [Neg R] (S : Matrix V V R) (i j : V) :
    S.skewSymmBlockMatrix (Sum.inl i) (Sum.inl j) = 0 :=
  rfl

@[simp, grind =]
theorem skewSymmBlockMatrix_apply_inl_inr [Zero R] [Neg R] (S : Matrix V V R) (i j : V) :
    S.skewSymmBlockMatrix (Sum.inl i) (Sum.inr j) = S i j :=
  rfl

@[simp, grind =]
theorem skewSymmBlockMatrix_apply_inr_inl [Zero R] [Neg R] (S : Matrix V V R) (i j : V) :
    S.skewSymmBlockMatrix (Sum.inr i) (Sum.inl j) = -S i j :=
  rfl

@[simp, grind =]
theorem skewSymmBlockMatrix_apply_inr_inr [Zero R] [Neg R] (S : Matrix V V R) (i j : V) :
    S.skewSymmBlockMatrix (Sum.inr i) (Sum.inr j) = 0 :=
  rfl

/-- If `Sᵀ = -S`, then the block lift `S.skewSymmBlockMatrix` is symmetric. -/
theorem isSymm_skewSymmBlockMatrix [Zero R] [InvolutiveNeg R] {S : Matrix V V R}
    (hS : Sᵀ = -S) : S.skewSymmBlockMatrix.IsSymm := by
  rw [IsSymm, skewSymmBlockMatrix_def, fromBlocks_transpose, transpose_zero, transpose_neg, hS,
    neg_neg]

/-- If `Sᵀ = -S`, then `S.skewSymmBlockMatrix ^ 2 = fromBlocks (Sᵀ * S) 0 0 (Sᵀ * S)`. -/
theorem skewSymmBlockMatrix_mul_self [Fintype V] [Ring R] {S : Matrix V V R} (hS : Sᵀ = -S) :
    S.skewSymmBlockMatrix * S.skewSymmBlockMatrix = fromBlocks (Sᵀ * S) 0 0 (Sᵀ * S) := by
  rw [skewSymmBlockMatrix_def, fromBlocks_multiply]
  simp [hS]

/-- Action of `S.skewSymmBlockMatrix` on `Sum.elim x y`. -/
theorem skewSymmBlockMatrix_mulVec_sumElim [Fintype V] [Ring R] (S : Matrix V V R)
    (x y : V → R) :
    S.skewSymmBlockMatrix *ᵥ Sum.elim x y = Sum.elim (S *ᵥ y) (-(S *ᵥ x)) := by
  rw [skewSymmBlockMatrix_def, fromBlocks_mulVec]
  simp [Matrix.neg_mulVec]

/-- For a skew-symmetric matrix `Sᵀ = -S` over a commutative ring, the quadratic form of
`S.skewSymmBlockMatrix` on `Sum.elim x y` equals `2 * (x ⬝ᵥ (S *ᵥ y))`. -/
theorem sumElim_dotProduct_skewSymmBlockMatrix_mulVec [Fintype V] [CommRing R]
    {S : Matrix V V R} (hS : Sᵀ = -S) (x y : V → R) :
    Sum.elim x y ⬝ᵥ (S.skewSymmBlockMatrix *ᵥ Sum.elim x y) = 2 * (x ⬝ᵥ (S *ᵥ y)) := by
  have h2 : y ⬝ᵥ (-(S *ᵥ x)) = x ⬝ᵥ (S *ᵥ y) := by
    rw [dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose, hS, Matrix.neg_mulVec,
      neg_dotProduct, neg_neg, dotProduct_comm]
  rw [skewSymmBlockMatrix_mulVec_sumElim, sumElim_dotProduct_sumElim, h2, two_mul]

/-- Skew-symmetric bilinear expansion: for `Sᵀ = -S` over a commutative ring,
`2 * (x ⬝ᵥ (S *ᵥ y)) = ∑ i, ∑ j, S i j * (x i * y j - x j * y i)`. -/
theorem two_mul_dotProduct_mulVec_eq_sum_sub [Fintype V] [CommRing R] {S : Matrix V V R}
    (hS : Sᵀ = -S) (x y : V → R) :
    2 * (x ⬝ᵥ (S *ᵥ y)) = ∑ i : V, ∑ j : V, S i j * (x i * y j - x j * y i) := by
  have hswap : ∑ i : V, ∑ j : V, S i j * (x j * y i) =
      -(∑ i : V, ∑ j : V, S i j * (x i * y j)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : S j i = -S i j := by
      simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i) j
    rw [hji]
    ring
  have hxy : x ⬝ᵥ (S *ᵥ y) = ∑ i : V, ∑ j : V, S i j * (x i * y j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc 2 * (x ⬝ᵥ (S *ᵥ y))
      = (∑ i : V, ∑ j : V, S i j * (x i * y j)) -
          (-(∑ i : V, ∑ j : V, S i j * (x i * y j))) := by rw [hxy]; ring
    _ = (∑ i : V, ∑ j : V, S i j * (x i * y j)) -
          (∑ i : V, ∑ j : V, S i j * (x j * y i)) := by rw [hswap]
    _ = ∑ i : V, ∑ j : V, S i j * (x i * y j - x j * y i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

end SkewSymmBlockMatrix

section RealSpectralRadiusInvariance

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Every complex root `z` of the characteristic polynomial of a real square matrix `A` has
modulus at most `A.realSpectralRadius`. -/
theorem norm_le_realSpectralRadius_of_isRoot_charpoly [DecidableEq V] {A : Matrix V V ℝ}
    {z : ℂ} (hz : (A.charpoly.map Complex.ofRealHom).IsRoot z) :
    ‖z‖ ≤ A.realSpectralRadius := by
  have hmem : z ∈ spectrum ℂ (A.map Complex.ofRealHom : Matrix V V ℂ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
    exact hz
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal A.realSpectralRadius := by
    rw [A.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hmem le_rfl
  rw [ENNReal.coe_nnreal_eq, coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff A.realSpectralRadius_nonneg).mp hle

/-- Two finite real square matrices with equal characteristic polynomials have equal real spectral
radii. -/
theorem realSpectralRadius_eq_of_charpoly_eq [DecidableEq V] [DecidableEq W]
    {A : Matrix V V ℝ} {B : Matrix W W ℝ} (h : A.charpoly = B.charpoly) :
    A.realSpectralRadius = B.realSpectralRadius := by
  have hspec : spectrum ℂ (A.map Complex.ofRealHom : Matrix V V ℂ) =
      spectrum ℂ (B.map Complex.ofRealHom : Matrix W W ℂ) := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.charpoly_map, Matrix.charpoly_map, h]
  rw [realSpectralRadius_def, realSpectralRadius_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

/-- Negating a real square matrix preserves `Matrix.realSpectralRadius`. -/
@[simp, grind =]
theorem realSpectralRadius_neg (A : Matrix V V ℝ) :
    (-A).realSpectralRadius = A.realSpectralRadius := by
  classical
  have hspec : spectrum ℂ ((-A).map Complex.ofRealHom : Matrix V V ℂ) =
      Neg.neg '' spectrum ℂ (A.map Complex.ofRealHom : Matrix V V ℂ) := by
    ext z
    simp only [Set.mem_image]
    constructor
    · intro hz
      refine ⟨-z, ?_, neg_neg z⟩
      obtain ⟨v, hv, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
      refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, ?_⟩
      have hmap : ((-A).map Complex.ofRealHom : Matrix V V ℂ) =
          -(A.map Complex.ofRealHom : Matrix V V ℂ) := by
        ext i j; simp
      rw [hmap, Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hAv
      exact hAv
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hw
      refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, ?_⟩
      have hmap : ((-A).map Complex.ofRealHom : Matrix V V ℂ) =
          -(A.map Complex.ofRealHom : Matrix V V ℂ) := by
        ext i j; simp
      rw [hmap, Matrix.neg_mulVec, hAv, neg_smul]
  rw [realSpectralRadius_def, realSpectralRadius_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec, iSup_image]
  simp only [eNorm_neg]

/-- Reindexing a real square matrix along an equivalence `e : V ≃ W` preserves
`Matrix.realSpectralRadius`. -/
theorem realSpectralRadius_reindex (e : V ≃ W) (A : Matrix V V ℝ) :
    (Matrix.reindex e e A).realSpectralRadius = A.realSpectralRadius := by
  classical
  exact realSpectralRadius_eq_of_charpoly_eq (Matrix.charpoly_reindex e A)

/-- Similarity invariance of `Matrix.realSpectralRadius`: if `P * Q = 1`, then
`(P * A * Q).realSpectralRadius = A.realSpectralRadius`. -/
theorem realSpectralRadius_conj_of_mul_eq_one [DecidableEq V] (A : Matrix V V ℝ)
    {P Q : Matrix V V ℝ} (hPQ : P * Q = 1) :
    (P * A * Q).realSpectralRadius = A.realSpectralRadius := by
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  refine realSpectralRadius_eq_of_charpoly_eq ?_
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-- Orthogonal similarity invariance of `Matrix.realSpectralRadius`: if `Pᵀ * P = 1`, then
`(P * A * Pᵀ).realSpectralRadius = A.realSpectralRadius`. -/
theorem realSpectralRadius_orthogonal_conj [DecidableEq V] (A : Matrix V V ℝ) {P : Matrix V V ℝ}
    (hP : Pᵀ * P = 1) :
    (P * A * Pᵀ).realSpectralRadius = A.realSpectralRadius :=
  realSpectralRadius_conj_of_mul_eq_one A (mul_eq_one_comm.mp hP)

/-- Sign-diagonal similarity invariance of `Matrix.realSpectralRadius`: if `d v ∈ {1, -1}` for all
`v`, then `(diagonal d * A * (diagonal d)⁻¹).realSpectralRadius = A.realSpectralRadius`. -/
theorem realSpectralRadius_sign_diagonal_conj [DecidableEq V] (A : Matrix V V ℝ)
    {d : V → ℝ} (hd : ∀ v, d v = 1 ∨ d v = -1) :
    (diagonal d * A * (diagonal d)⁻¹).realSpectralRadius = A.realSpectralRadius := by
  rw [inv_diagonal_eq_self hd]
  exact realSpectralRadius_conj_of_mul_eq_one A (diagonal_mul_diagonal_eq_one hd)

end RealSpectralRadiusInvariance

section SkewSymmSpectralBridge

variable {V : Type*} [Fintype V]

private lemma mulVec_ofReal_complex_split (S : Matrix V V ℝ) (x y : V → ℝ) :
    (S.map Complex.ofRealHom : Matrix V V ℂ) *ᵥ
        (fun i ↦ (x i : ℂ) + Complex.I * (y i : ℂ)) =
      fun i ↦ ((S *ᵥ x) i : ℂ) + Complex.I * ((S *ᵥ y) i : ℂ) := by
  ext i
  simp only [mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe]
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

private lemma block_eigenvector_of_complex_eigenvector {S : Matrix V V ℝ}
    {b : ℝ} {v : V → ℂ} (hv : v ≠ 0)
    (hSv : (S.map Complex.ofRealHom : Matrix V V ℂ) *ᵥ v = (Complex.I * (b : ℂ)) • v) :
    let x : V → ℝ := fun i ↦ (v i).re
    let y : V → ℝ := fun i ↦ (v i).im
    Sum.elim x y ≠ 0 ∧ Sum.elim x (-y) ≠ 0 ∧
      S.skewSymmBlockMatrix *ᵥ Sum.elim x y = b • Sum.elim x y ∧
      S.skewSymmBlockMatrix *ᵥ Sum.elim x (-y) = (-b) • Sum.elim x (-y) := by
  intro x y
  have hv_eq : v = fun i ↦ (x i : ℂ) + Complex.I * (y i : ℂ) := by
    ext i
    simp [x, y, mul_comm Complex.I]
  have hsplit := mulVec_ofReal_complex_split S x y
  rw [← hv_eq, hSv] at hsplit
  have hre : S *ᵥ x = (-b) • y := by
    ext i
    have hi := congrArg Complex.re (congrFun hsplit i)
    simp [x, y] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have him : S *ᵥ y = b • x := by
    ext i
    have hi := congrArg Complex.im (congrFun hsplit i)
    simp [x, y] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hxy_ne : Sum.elim x y ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    intro h0
    exact hi (Complex.ext (congrFun h0 (Sum.inl i)) (congrFun h0 (Sum.inr i)))
  have hxny_ne : Sum.elim x (-y) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    intro h0
    exact hi (Complex.ext (congrFun h0 (Sum.inl i)) (neg_eq_zero.mp (congrFun h0 (Sum.inr i))))
  refine ⟨hxy_ne, hxny_ne, ?_, ?_⟩
  · rw [skewSymmBlockMatrix_mulVec_sumElim, him, hre, neg_smul, neg_neg]
    ext (i | i) <;> simp
  · rw [skewSymmBlockMatrix_mulVec_sumElim, Matrix.mulVec_neg, him, hre, neg_smul, neg_neg]
    ext (i | i) <;> simp

private lemma complex_eigenvector_of_block_eigenvector [DecidableEq V] {S : Matrix V V ℝ}
    {r : ℝ} {u : V ⊕ V → ℝ} (hu : u ≠ 0)
    (hMu : S.skewSymmBlockMatrix *ᵥ u = r • u) :
    (Complex.I * (r : ℂ)) ∈ spectrum ℂ (S.map Complex.ofRealHom : Matrix V V ℂ) ∧
      (-(Complex.I * (r : ℂ))) ∈ spectrum ℂ (S.map Complex.ofRealHom : Matrix V V ℂ) := by
  let x : V → ℝ := u ∘ Sum.inl
  let y : V → ℝ := u ∘ Sum.inr
  have hu_eq : u = Sum.elim x y := by ext (i | i) <;> rfl
  rw [hu_eq, skewSymmBlockMatrix_mulVec_sumElim] at hMu
  have hSy : S *ᵥ y = r • x := by ext i; simpa using congrFun hMu (Sum.inl i)
  have hSx : S *ᵥ x = (-r) • y := by
    ext i
    have hi := congrFun hMu (Sum.inr i)
    simp only [Sum.elim_inr, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hpair_ne : ∃ i, x i ≠ 0 ∨ y i ≠ 0 := by
    obtain ⟨i | i, ha⟩ := Function.ne_iff.mp hu
    · exact ⟨i, Or.inl ha⟩
    · exact ⟨i, Or.inr ha⟩
  have hmem : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ((s : ℂ) * (Complex.I * (r : ℂ))) ∈
        spectrum ℂ (S.map Complex.ofRealHom : Matrix V V ℂ) := fun s hs ↦ by
    let v : V → ℂ := fun i ↦ (x i : ℂ) + Complex.I * ((s • y) i : ℂ)
    have hv : v ≠ 0 := by
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      obtain ⟨i, hi | hi⟩ := hpair_ne
      · intro h0
        exact hi (by simpa [v] using congrArg Complex.re (congrFun h0 i))
      · intro h0
        have him : s * y i = 0 := by
          simpa [v] using congrArg Complex.im (congrFun h0 i)
        exact mul_ne_zero hs0 hi him
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, ?_⟩
    rw [mulVec_ofReal_complex_split S x (s • y)]
    ext i
    simp only [Matrix.mulVec_smul, hSx, hSy, Pi.smul_apply, smul_eq_mul, v]
    rcases hs with rfl | rfl <;> push_cast <;> ring_nf <;> simp [Complex.I_sq]
  exact ⟨by simpa using hmem 1 (Or.inl rfl), by simpa using hmem (-1) (Or.inr rfl)⟩

private lemma re_eq_zero_of_mem_spectrum_of_transpose_eq_neg [DecidableEq V] {S : Matrix V V ℝ}
    (hS : Sᵀ = -S) {z : ℂ}
    (hz : z ∈ spectrum ℂ (S.map Complex.ofRealHom : Matrix V V ℂ)) :
    z.re = 0 := by
  obtain ⟨v, hv, hSv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
  let Sℂ : Matrix V V ℂ := S.map Complex.ofRealHom
  have hSℂ_conj : Sℂᴴ = -Sℂ := by
    ext i j
    have hji : S j i = -S i j := by
      simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i) j
    simp [Sℂ, conjTranspose_apply, hji]
  have hquad1 : star v ⬝ᵥ (Sℂ *ᵥ v) = z * (star v ⬝ᵥ v) := by
    rw [hSv, dotProduct_smul, smul_eq_mul]
  have hquad2 : star (star v ⬝ᵥ (Sℂ *ᵥ v)) = -(star v ⬝ᵥ (Sℂ *ᵥ v)) := by
    calc star (star v ⬝ᵥ (Sℂ *ᵥ v))
        = star (Sℂ *ᵥ v) ⬝ᵥ v := (star_dotProduct (Sℂ *ᵥ v) v).symm
      _ = (star v ᵥ* Sℂᴴ) ⬝ᵥ v := by rw [star_mulVec]
      _ = (star v ᵥ* (-Sℂ)) ⬝ᵥ v := by rw [hSℂ_conj]
      _ = -(star v ⬝ᵥ (Sℂ *ᵥ v)) := by
            rw [Matrix.vecMul_neg, neg_dotProduct, dotProduct_mulVec]
  have hvv_star : star (star v ⬝ᵥ v) = star v ⬝ᵥ v :=
    (star_dotProduct v v).symm
  have hvv_ne : star v ⬝ᵥ v ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ) < ∑ i : V, ‖v i‖ ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have hre : (star v ⬝ᵥ v).re = ∑ i : V, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h0, Complex.zero_re] at hre
    linarith
  have hsum : (star z + z) * (star v ⬝ᵥ v) = 0 := by
    rw [hquad1, star_mul', hvv_star] at hquad2
    linear_combination hquad2
  have hzsum : star z + z = 0 := (mul_eq_zero.mp hsum).resolve_right hvv_ne
  have hre := congrArg Complex.re hzsum
  simp only [Complex.add_re, RCLike.star_def, Complex.conj_re, Complex.zero_re] at hre
  linarith

/-- Every complex eigenvalue of a real skew-symmetric matrix (`Sᵀ = -S`) is purely imaginary. -/
theorem re_eq_zero_of_isRoot_charpoly_of_transpose_eq_neg [DecidableEq V] {S : Matrix V V ℝ}
    (hS : Sᵀ = -S) {z : ℂ} (hz : (S.charpoly.map Complex.ofRealHom).IsRoot z) :
    z.re = 0 := by
  have hmem : z ∈ spectrum ℂ (S.map Complex.ofRealHom : Matrix V V ℂ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
    exact hz
  exact re_eq_zero_of_mem_spectrum_of_transpose_eq_neg hS hmem

/-- On a nonempty finite index type, the real spectral radius of a real skew-symmetric matrix
`Sᵀ = -S` equals the largest eigenvalue of its symmetric block lift `S.skewSymmBlockMatrix`. -/
theorem realSpectralRadius_eq_maxEigenvalue_skewSymmBlockMatrix [Nonempty V] {S : Matrix V V ℝ}
    (hS : Sᵀ = -S) :
    S.realSpectralRadius = (isSymm_skewSymmBlockMatrix hS).maxEigenvalue := by
  classical
  let hM := isSymm_skewSymmBlockMatrix hS
  have hM_nonneg : 0 ≤ hM.maxEigenvalue := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let x : V → ℝ := Pi.single v₀ 1
    have hxx : x ⬝ᵥ x = 1 := by simp [x, dotProduct, Pi.single_apply]
    have hle := hM.dotProduct_mulVec_le_maxEigenvalue_mul (Sum.elim x 0)
    rw [sumElim_dotProduct_skewSymmBlockMatrix_mulVec hS, sumElim_dotProduct_sumElim,
      Matrix.mulVec_zero, dotProduct_zero, mul_zero, dotProduct_zero, add_zero, hxx, mul_one] at hle
    exact hle
  refine le_antisymm ?_ ?_
  · have hof : ENNReal.ofReal S.realSpectralRadius ≤ ENNReal.ofReal hM.maxEigenvalue := by
      rw [S.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
      refine iSup₂_le fun z hz ↦ ?_
      have hz_re : z.re = 0 := re_eq_zero_of_mem_spectrum_of_transpose_eq_neg hS hz
      have hz_eq : z = Complex.I * (z.im : ℂ) := by
        apply Complex.ext <;> simp [hz_re]
      obtain ⟨v, hv, hSv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
      rw [hz_eq] at hSv
      obtain ⟨hxy_ne, hxny_ne, heig1, heig2⟩ := block_eigenvector_of_complex_eigenvector hv hSv
      have h1 : z.im ≤ hM.maxEigenvalue :=
        (hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hxy_ne heig1).2
      have h2 : -z.im ≤ hM.maxEigenvalue :=
        (hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hxny_ne heig2).2
      have hnorm : ‖z‖ ≤ hM.maxEigenvalue := by
        rw [hz_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith, h1⟩
      rw [eNorm_eq_nnNorm, ENNReal.coe_nnreal_eq, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal hnorm
    exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp hof
  · obtain ⟨u, hu1, hMu⟩ := hM.exists_unit_eigenvector_maxEigenvalue
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
    have hmem := (complex_eigenvector_of_block_eigenvector hu_ne hMu).1
    have hle : (‖Complex.I * (hM.maxEigenvalue : ℂ)‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal S.realSpectralRadius := by
      rw [S.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le _ hmem le_rfl
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hM_nonneg] at hle
    exact (ENNReal.ofReal_le_ofReal_iff S.realSpectralRadius_nonneg).mp hle

/-- On a nonempty finite index type, the square of `S.realSpectralRadius` for a real skew-symmetric
matrix `Sᵀ = -S` equals the largest eigenvalue of the symmetric positive semidefinite matrix
`Sᵀ * S`. -/
theorem realSpectralRadius_sq_eq_maxEigenvalue_transpose_mul_self [Nonempty V] {S : Matrix V V ℝ}
    (hS : Sᵀ = -S) :
    S.realSpectralRadius ^ 2 = (isSymm_transpose_mul_self S).maxEigenvalue := by
  let hM := isSymm_skewSymmBlockMatrix hS
  let hSTS := isSymm_transpose_mul_self S
  rw [realSpectralRadius_eq_maxEigenvalue_skewSymmBlockMatrix hS]
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu1, hMu⟩ := hM.exists_unit_eigenvector_maxEigenvalue
    have hM2u : (S.skewSymmBlockMatrix * S.skewSymmBlockMatrix) *ᵥ u =
        (hM.maxEigenvalue ^ 2) • u := by
      rw [← mulVec_mulVec, hMu, mulVec_smul, hMu, smul_smul, sq]
    rw [skewSymmBlockMatrix_mul_self hS, fromBlocks_mulVec] at hM2u
    let x : V → ℝ := u ∘ Sum.inl
    let y : V → ℝ := u ∘ Sum.inr
    have hx_eig : (Sᵀ * S) *ᵥ x = (hM.maxEigenvalue ^ 2) • x := by
      ext i
      simpa [x] using congrFun hM2u (Sum.inl i)
    have hy_eig : (Sᵀ * S) *ᵥ y = (hM.maxEigenvalue ^ 2) • y := by
      ext i
      simpa [y] using congrFun hM2u (Sum.inr i)
    have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      push Not at h
      have hu0 : u = 0 := by
        ext (i | i)
        · exact congrFun h.1 i
        · exact congrFun h.2 i
      simp [hu0] at hu1
    rcases hne with hx | hy
    · exact (hSTS.eigenvalue_mem_Icc_of_mulVec_eq_smul hx hx_eig).2
    · exact (hSTS.eigenvalue_mem_Icc_of_mulVec_eq_smul hy hy_eig).2
  · obtain ⟨v, hv1, hv_eig⟩ := hSTS.exists_unit_eigenvector_maxEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hμ_nonneg : 0 ≤ hSTS.maxEigenvalue := by
      have hquad : hSTS.maxEigenvalue = (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by
        calc hSTS.maxEigenvalue
            = v ⬝ᵥ ((Sᵀ * S) *ᵥ v) := by
                rw [hv_eig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
          _ = v ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ v)) := by rw [mulVec_mulVec]
          _ = (v ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ v) := dotProduct_mulVec v Sᵀ (S *ᵥ v)
          _ = (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by rw [← mulVec_transpose, transpose_transpose]
      rw [hquad]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rcases hμ_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0]; exact sq_nonneg _
    · let t : ℝ := Real.sqrt hSTS.maxEigenvalue
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hpos
      have ht_sq : t ^ 2 = hSTS.maxEigenvalue := Real.sq_sqrt hμ_nonneg
      let u : V ⊕ V → ℝ := Sum.elim (t • v) (-(S *ᵥ v))
      have hu_ne : u ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
        intro h0
        have hi0 := congrFun h0 (Sum.inl i)
        simp only [u, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi0
        exact mul_ne_zero ht_pos.ne' hi hi0
      have hMu : S.skewSymmBlockMatrix *ᵥ u = t • u := by
        rw [skewSymmBlockMatrix_mulVec_sumElim]
        have h1 : S *ᵥ (-(S *ᵥ v)) = t • (t • v) := by
          calc S *ᵥ (-(S *ᵥ v))
              = ((-S) * S) *ᵥ v := by rw [Matrix.mulVec_neg, ← Matrix.neg_mulVec, mulVec_mulVec]
            _ = (Sᵀ * S) *ᵥ v := by rw [hS]
            _ = hSTS.maxEigenvalue • v := hv_eig
            _ = (t * t) • v := by rw [← sq, ht_sq]
            _ = t • (t • v) := by rw [smul_smul]
        have h2 : -(S *ᵥ (t • v)) = t • (-(S *ᵥ v)) := by
          rw [mulVec_smul, smul_neg]
        rw [h1, h2]
        ext (i | i) <;> simp [u]
      have ht_le : t ≤ hM.maxEigenvalue :=
        (hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hMu).2
      rw [← ht_sq]
      exact pow_le_pow_left₀ ht_pos.le ht_le 2

/-- On a nonempty finite index type, `S.realSpectralRadius` for a real skew-symmetric matrix
`Sᵀ = -S` equals `Real.sqrt (isSymm_transpose_mul_self S).maxEigenvalue`. -/
theorem realSpectralRadius_eq_sqrt_maxEigenvalue_transpose_mul_self [Nonempty V]
    {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    S.realSpectralRadius = Real.sqrt (isSymm_transpose_mul_self S).maxEigenvalue := by
  rw [← realSpectralRadius_sq_eq_maxEigenvalue_transpose_mul_self hS,
    Real.sqrt_sq S.realSpectralRadius_nonneg]

/-- On a nonempty finite index type, `Complex.I * S.realSpectralRadius` is a complex root of the
characteristic polynomial of any real skew-symmetric matrix `Sᵀ = -S`. -/
theorem isRoot_charpoly_I_mul_realSpectralRadius [DecidableEq V] [Nonempty V]
    {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    (S.charpoly.map Complex.ofRealHom).IsRoot (Complex.I * (S.realSpectralRadius : ℂ)) := by
  let hM := isSymm_skewSymmBlockMatrix hS
  obtain ⟨u, hu1, hMu⟩ := hM.exists_unit_eigenvector_maxEigenvalue
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  have hmem := (complex_eigenvector_of_block_eigenvector hu_ne hMu).1
  rw [realSpectralRadius_eq_maxEigenvalue_skewSymmBlockMatrix hS]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hmem
  exact hmem

/-- On a nonempty finite index type, `-(Complex.I * S.realSpectralRadius)` is a complex root of
the characteristic polynomial of any real skew-symmetric matrix `Sᵀ = -S`. -/
theorem isRoot_charpoly_neg_I_mul_realSpectralRadius [DecidableEq V] [Nonempty V]
    {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    (S.charpoly.map Complex.ofRealHom).IsRoot (-(Complex.I * (S.realSpectralRadius : ℂ))) := by
  let hM := isSymm_skewSymmBlockMatrix hS
  obtain ⟨u, hu1, hMu⟩ := hM.exists_unit_eigenvector_maxEigenvalue
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  have hmem := (complex_eigenvector_of_block_eigenvector hu_ne hMu).2
  rw [realSpectralRadius_eq_maxEigenvalue_skewSymmBlockMatrix hS]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hmem
  exact hmem

/-- On a nonempty finite index type, either `Complex.I * S.realSpectralRadius` or
`-(Complex.I * S.realSpectralRadius)` is a complex root of the characteristic polynomial of a real
skew-symmetric matrix `Sᵀ = -S`. -/
theorem isRoot_charpoly_I_mul_realSpectralRadius_or_neg [DecidableEq V] [Nonempty V]
    {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    (S.charpoly.map Complex.ofRealHom).IsRoot (Complex.I * (S.realSpectralRadius : ℂ)) ∨
      (S.charpoly.map Complex.ofRealHom).IsRoot (-(Complex.I * (S.realSpectralRadius : ℂ))) :=
  Or.inl (isRoot_charpoly_I_mul_realSpectralRadius hS)

/-- On a nonempty finite index type, every real skew-symmetric matrix `Sᵀ = -S` admits a complex
characteristic-polynomial root `z` attaining `‖z‖ = S.realSpectralRadius`. -/
theorem exists_isRoot_charpoly_and_norm_eq_realSpectralRadius [DecidableEq V] [Nonempty V]
    {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    ∃ z : ℂ,
      (S.charpoly.map Complex.ofRealHom).IsRoot z ∧ ‖z‖ = S.realSpectralRadius := by
  refine ⟨Complex.I * (S.realSpectralRadius : ℂ),
    isRoot_charpoly_I_mul_realSpectralRadius hS, ?_⟩
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg S.realSpectralRadius_nonneg]

end SkewSymmSpectralBridge

/-! ### 2. Bilinear Rayleigh Quotient Characterization -/

section BilinearRayleigh

variable {V : Type*} [Fintype V]

/-- Bilinear Rayleigh upper bound for a real skew-symmetric matrix `Sᵀ = -S`:
`2 * (x ⬝ᵥ (S *ᵥ y)) ≤ S.realSpectralRadius * (x ⬝ᵥ x + y ⬝ᵥ y)`. -/
theorem two_mul_dotProduct_mulVec_le_realSpectralRadius {S : Matrix V V ℝ} (hS : Sᵀ = -S)
    (x y : V → ℝ) :
    2 * (x ⬝ᵥ (S *ᵥ y)) ≤ S.realSpectralRadius * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [realSpectralRadius_eq_maxEigenvalue_skewSymmBlockMatrix hS,
      ← sumElim_dotProduct_skewSymmBlockMatrix_mulVec hS, ← sumElim_dotProduct_sumElim]
    exact (isSymm_skewSymmBlockMatrix hS).dotProduct_mulVec_le_maxEigenvalue_mul (Sum.elim x y)

/-- Equality characterization in the bilinear Rayleigh bound for a real skew-symmetric matrix
`Sᵀ = -S`: `2 * (x ⬝ᵥ (S *ᵥ y)) = S.realSpectralRadius * (x ⬝ᵥ x + y ⬝ᵥ y)` holds if and only
if `S *ᵥ y = S.realSpectralRadius • x` and `-(S *ᵥ x) = S.realSpectralRadius • y`. -/
theorem two_mul_dotProduct_mulVec_eq_realSpectralRadius_iff {S : Matrix V V ℝ} (hS : Sᵀ = -S)
    (x y : V → ℝ) :
    2 * (x ⬝ᵥ (S *ᵥ y)) = S.realSpectralRadius * (x ⬝ᵥ x + y ⬝ᵥ y) ↔
      S *ᵥ y = S.realSpectralRadius • x ∧ -(S *ᵥ x) = S.realSpectralRadius • y := by
  constructor
  · intro heq
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨funext fun i ↦ isEmptyElim i, funext fun i ↦ isEmptyElim i⟩
    · let hM := isSymm_skewSymmBlockMatrix hS
      rw [realSpectralRadius_eq_maxEigenvalue_skewSymmBlockMatrix hS] at heq ⊢
      have hquad : Sum.elim x y ⬝ᵥ (S.skewSymmBlockMatrix *ᵥ Sum.elim x y) =
          hM.maxEigenvalue * (Sum.elim x y ⬝ᵥ Sum.elim x y) := by
        rw [sumElim_dotProduct_skewSymmBlockMatrix_mulVec hS, sumElim_dotProduct_sumElim]
        exact heq
      have hMeig := hM.mulVec_eq_maxEigenvalue_smul_of_dotProduct hquad
      rw [skewSymmBlockMatrix_mulVec_sumElim] at hMeig
      refine ⟨?_, ?_⟩
      · ext i; simpa using congrFun hMeig (Sum.inl i)
      · ext i; simpa using congrFun hMeig (Sum.inr i)
  · rintro ⟨h1, h2⟩
    have hsum : 2 * (x ⬝ᵥ (S *ᵥ y)) = x ⬝ᵥ (S *ᵥ y) + y ⬝ᵥ (-(S *ᵥ x)) := by
      rw [← sumElim_dotProduct_skewSymmBlockMatrix_mulVec hS, skewSymmBlockMatrix_mulVec_sumElim,
        sumElim_dotProduct_sumElim]
    rw [hsum, h1, h2, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_add]

/-- Attainment of `S.realSpectralRadius` on a nonempty finite index type by a Euclidean unit pair
`(x, y)` (`x ⬝ᵥ x + y ⬝ᵥ y = 1`). -/
theorem exists_unit_pair_realSpectralRadius [Nonempty V] {S : Matrix V V ℝ} (hS : Sᵀ = -S) :
    ∃ x y : V → ℝ,
      x ⬝ᵥ x + y ⬝ᵥ y = 1 ∧
      2 * (x ⬝ᵥ (S *ᵥ y)) = S.realSpectralRadius ∧
      S *ᵥ y = S.realSpectralRadius • x ∧
      -(S *ᵥ x) = S.realSpectralRadius • y := by
  let hM := isSymm_skewSymmBlockMatrix hS
  obtain ⟨u, hu1, hMu⟩ := hM.exists_unit_eigenvector_maxEigenvalue
  let x : V → ℝ := u ∘ Sum.inl
  let y : V → ℝ := u ∘ Sum.inr
  have hu_eq : u = Sum.elim x y := by ext (i | i) <;> rfl
  rw [hu_eq] at hu1 hMu
  have hxy : x ⬝ᵥ x + y ⬝ᵥ y = 1 := by simpa [sumElim_dotProduct_sumElim] using hu1
  rw [skewSymmBlockMatrix_mulVec_sumElim] at hMu
  have hSy : S *ᵥ y = S.realSpectralRadius • x := by
    rw [realSpectralRadius_eq_maxEigenvalue_skewSymmBlockMatrix hS]
    ext i
    simpa using congrFun hMu (Sum.inl i)
  have hSx : -(S *ᵥ x) = S.realSpectralRadius • y := by
    rw [realSpectralRadius_eq_maxEigenvalue_skewSymmBlockMatrix hS]
    ext i
    simpa using congrFun hMu (Sum.inr i)
  have h2 : 2 * (x ⬝ᵥ (S *ᵥ y)) = S.realSpectralRadius := by
    have heq := (two_mul_dotProduct_mulVec_eq_realSpectralRadius_iff hS x y).mpr ⟨hSy, hSx⟩
    rwa [hxy, mul_one] at heq
  exact ⟨x, y, hxy, h2, hSy, hSx⟩

/-- Bilinear Rayleigh lower bound: if `x ≠ 0 ∨ y ≠ 0` and
`r * (x ⬝ᵥ x + y ⬝ᵥ y) ≤ 2 * (x ⬝ᵥ (S *ᵥ y))`, then `r ≤ S.realSpectralRadius`. -/
theorem le_realSpectralRadius_of_le_two_mul_dotProduct_mulVec {S : Matrix V V ℝ} (hS : Sᵀ = -S)
    {x y : V → ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) {r : ℝ}
    (hr : r * (x ⬝ᵥ x + y ⬝ᵥ y) ≤ 2 * (x ⬝ᵥ (S *ᵥ y))) :
    r ≤ S.realSpectralRadius := by
  have hpos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    have hx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hy0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rcases hxy with hx | hy
    · have hxp : 0 < x ⬝ᵥ x := by
        simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx
      linarith
    · have hyp : 0 < y ⬝ᵥ y := by
        simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := y)).mpr hy
      linarith
  exact le_of_mul_le_mul_right
    (hr.trans (two_mul_dotProduct_mulVec_le_realSpectralRadius hS x y)) hpos

/-- Bilinear Rayleigh upper bound criterion: if `0 ≤ r` and
`2 * (x ⬝ᵥ (S *ᵥ y)) ≤ r * (x ⬝ᵥ x + y ⬝ᵥ y)` for all `x, y : V → ℝ`, then
`S.realSpectralRadius ≤ r`. -/
theorem realSpectralRadius_le_of_forall_two_mul_dotProduct_mulVec_le {S : Matrix V V ℝ}
    (hS : Sᵀ = -S) {r : ℝ} (hr0 : 0 ≤ r)
    (h : ∀ x y : V → ℝ, 2 * (x ⬝ᵥ (S *ᵥ y)) ≤ r * (x ⬝ᵥ x + y ⬝ᵥ y)) :
    S.realSpectralRadius ≤ r := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rwa [realSpectralRadius_isEmpty]
  · obtain ⟨x, y, hxy, h2, -, -⟩ := exists_unit_pair_realSpectralRadius hS
    have hr := h x y
    rwa [h2, hxy, mul_one] at hr

end BilinearRayleigh

end Matrix

/-! ### 3. Maximum Skew Spectral Radius of Finite Simple Graphs -/

namespace SimpleGraph

section SkewSpectralRadiusBasic

variable {V : Type*} [Fintype V]

/-- The finite set of all real skew adjacency matrices of a finite simple graph `G`. -/
noncomputable def skewAdjMatrixFinset (G : SimpleGraph V) : Finset (Matrix V V ℝ) :=
  G.finite_setOf_isSkewAdjMatrix.toFinset

/-- Definitional unfolding of `SimpleGraph.skewAdjMatrixFinset`. -/
theorem skewAdjMatrixFinset_def (G : SimpleGraph V) :
    G.skewAdjMatrixFinset = G.finite_setOf_isSkewAdjMatrix.toFinset :=
  rfl

/-- Membership in `SimpleGraph.skewAdjMatrixFinset`. -/
@[simp, grind =]
theorem mem_skewAdjMatrixFinset {G : SimpleGraph V} {S : Matrix V V ℝ} :
    S ∈ G.skewAdjMatrixFinset ↔ G.IsSkewAdjMatrix S :=
  Set.Finite.mem_toFinset G.finite_setOf_isSkewAdjMatrix

/-- Every finite simple graph has a nonempty `Finset` of real skew adjacency matrices. -/
theorem skewAdjMatrixFinset_nonempty (G : SimpleGraph V) :
    G.skewAdjMatrixFinset.Nonempty :=
  ⟨G.defaultSkewAdjMatrix, mem_skewAdjMatrixFinset.mpr G.isSkewAdjMatrix_defaultSkewAdjMatrix⟩

/-- The **maximum skew spectral radius** `ρ_s(G)` of a finite simple graph `G`, defined as the
maximum of `Matrix.realSpectralRadius S` over all real skew adjacency matrices `S` of `G`. -/
noncomputable def skewSpectralRadius (G : SimpleGraph V) : ℝ :=
  G.skewAdjMatrixFinset.sup' G.skewAdjMatrixFinset_nonempty Matrix.realSpectralRadius

/-- Definitional unfolding of `SimpleGraph.skewSpectralRadius`. -/
theorem skewSpectralRadius_def (G : SimpleGraph V) :
    G.skewSpectralRadius =
      G.skewAdjMatrixFinset.sup' G.skewAdjMatrixFinset_nonempty Matrix.realSpectralRadius :=
  rfl

/-- Every skew adjacency matrix `S` of `G` satisfies
`S.realSpectralRadius ≤ G.skewSpectralRadius`. -/
theorem IsSkewAdjMatrix.realSpectralRadius_le {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) :
    S.realSpectralRadius ≤ G.skewSpectralRadius :=
  Finset.le_sup' Matrix.realSpectralRadius (mem_skewAdjMatrixFinset.mpr hS)

/-- Attainment of `SimpleGraph.skewSpectralRadius`: there exists a real skew adjacency matrix `S`
of `G` with `S.realSpectralRadius = G.skewSpectralRadius`. -/
theorem exists_isSkewAdjMatrix_realSpectralRadius_eq (G : SimpleGraph V) :
    ∃ S : Matrix V V ℝ,
      G.IsSkewAdjMatrix S ∧ S.realSpectralRadius = G.skewSpectralRadius := by
  obtain ⟨S, hS_mem, hS_max⟩ :=
    Finset.exists_mem_eq_sup' G.skewAdjMatrixFinset_nonempty Matrix.realSpectralRadius
  exact ⟨S, mem_skewAdjMatrixFinset.mp hS_mem, hS_max.symm⟩

/-- Upper-bound characterization of `SimpleGraph.skewSpectralRadius`. -/
theorem skewSpectralRadius_le_iff {G : SimpleGraph V} {r : ℝ} :
    G.skewSpectralRadius ≤ r ↔ ∀ S, G.IsSkewAdjMatrix S → S.realSpectralRadius ≤ r := by
  rw [skewSpectralRadius_def, Finset.sup'_le_iff]
  simp only [mem_skewAdjMatrixFinset]

/-- Nonnegativity of `SimpleGraph.skewSpectralRadius`. -/
theorem skewSpectralRadius_nonneg (G : SimpleGraph V) : 0 ≤ G.skewSpectralRadius :=
  (G.defaultSkewAdjMatrix.realSpectralRadius_nonneg).trans
    G.isSkewAdjMatrix_defaultSkewAdjMatrix.realSpectralRadius_le

/-- The edgeless graph `⊥` on any finite vertex type has maximum skew spectral radius `0`. -/
@[simp]
theorem skewSpectralRadius_bot : (⊥ : SimpleGraph V).skewSpectralRadius = 0 := by
  refine le_antisymm ?_ (skewSpectralRadius_nonneg ⊥)
  rw [skewSpectralRadius_le_iff]
  intro S hS
  rw [isSkewAdjMatrix_bot_iff.mp hS, Matrix.realSpectralRadius_zero]

/-- On an empty vertex type, the maximum skew spectral radius is `0`. -/
@[simp]
theorem skewSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.skewSpectralRadius = 0 := by
  refine le_antisymm ?_ G.skewSpectralRadius_nonneg
  rw [skewSpectralRadius_le_iff]
  intro S _
  rw [S.realSpectralRadius_isEmpty]

/-- Isomorphic finite simple graphs have equal maximum skew spectral radii. -/
theorem Iso.skewSpectralRadius_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.skewSpectralRadius = H.skewSpectralRadius := by
  refine le_antisymm ?_ ?_
  · rw [skewSpectralRadius_le_iff]
    intro S hS
    rw [← Matrix.realSpectralRadius_reindex e.toEquiv S]
    exact (e.isSkewAdjMatrix_reindex hS).realSpectralRadius_le
  · rw [skewSpectralRadius_le_iff]
    intro T hT
    rw [← Matrix.realSpectralRadius_reindex e.symm.toEquiv T]
    exact (e.symm.isSkewAdjMatrix_reindex hT).realSpectralRadius_le

/-- Every skew adjacency matrix `S` of a finite simple graph `G` satisfies
`S.realSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem IsSkewAdjMatrix.realSpectralRadius_le_adjSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) :
    S.realSpectralRadius ≤ G.adjSpectralRadius := by
  refine Matrix.realSpectralRadius_le_of_forall_two_mul_dotProduct_mulVec_le hS.transpose_eq_neg
    G.adjSpectralRadius_nonneg fun x y ↦ ?_
  let c : V → ℝ := fun i ↦ Real.sqrt (x i ^ 2 + y i ^ 2)
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦ Real.sqrt_nonneg _
  have hcc : c ⬝ᵥ c = x ⬝ᵥ x + y ⬝ᵥ y := by
    simp only [dotProduct, c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.mul_self_sqrt (by positivity)]
    ring
  have hterm : ∀ i j : V, S i j * (x i * y j - x j * y i) ≤
      c i * (G.adjMatrix ℝ i j * c j) := fun i j ↦ by
    have hdet : |x i * y j - x j * y i| ≤ c i * c j := by
      have hsq : (x i * y j - x j * y i) ^ 2 ≤ (c i * c j) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (x i * x j + y i * y j)]
      exact (abs_le_of_sq_le_sq hsq (mul_nonneg (hc_nonneg i) (hc_nonneg j)))
    calc S i j * (x i * y j - x j * y i)
        ≤ |S i j * (x i * y j - x j * y i)| := le_abs_self _
      _ = |S i j| * |x i * y j - x j * y i| := abs_mul _ _
      _ ≤ |S i j| * (c i * c j) := mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
      _ = c i * (G.adjMatrix ℝ i j * c j) := by rw [hS.abs_apply i j]; ring
  calc 2 * (x ⬝ᵥ (S *ᵥ y))
      = ∑ i : V, ∑ j : V, S i j * (x i * y j - x j * y i) :=
          Matrix.two_mul_dotProduct_mulVec_eq_sum_sub hS.transpose_eq_neg x y
    _ ≤ ∑ i : V, ∑ j : V, c i * (G.adjMatrix ℝ i j * c j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ G.adjSpectralRadius * (c ⬝ᵥ c) := G.adjSpectralRadius_dotProduct_mulVec_le c
    _ = G.adjSpectralRadius * (x ⬝ᵥ x + y ⬝ᵥ y) := by rw [hcc]

/-- The maximum skew spectral radius of any finite simple graph is bounded above by its adjacency
spectral radius: `G.skewSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem skewSpectralRadius_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.skewSpectralRadius ≤ G.adjSpectralRadius :=
  skewSpectralRadius_le_iff.mpr fun _ hS ↦ hS.realSpectralRadius_le_adjSpectralRadius

/-- If all skew adjacency matrices of `G` have the same real spectral radius as `S`, then
`S.realSpectralRadius = G.skewSpectralRadius`. -/
theorem IsSkewAdjMatrix.realSpectralRadius_eq_skewSpectralRadius_of_forall_eq
    {G : SimpleGraph V} {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    (hall : ∀ T, G.IsSkewAdjMatrix T → T.realSpectralRadius = S.realSpectralRadius) :
    S.realSpectralRadius = G.skewSpectralRadius :=
  le_antisymm hS.realSpectralRadius_le
    (skewSpectralRadius_le_iff.mpr fun T hT ↦ (hall T hT).le)

/-- If all skew adjacency matrices of `G` are cospectral with `S`, then
`S.realSpectralRadius = G.skewSpectralRadius`. -/
theorem IsSkewAdjMatrix.realSpectralRadius_eq_skewSpectralRadius_of_forall_charpoly_eq
    [DecidableEq V] {G : SimpleGraph V} {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S)
    (hall : ∀ T, G.IsSkewAdjMatrix T → T.charpoly = S.charpoly) :
    S.realSpectralRadius = G.skewSpectralRadius :=
  hS.realSpectralRadius_eq_skewSpectralRadius_of_forall_eq fun T hT ↦
    Matrix.realSpectralRadius_eq_of_charpoly_eq (hall T hT)

end SkewSpectralRadiusBasic

/-! ### 4. Subgraph and Strict Edge-Deletion Monotonicity -/

section SubgraphMonotonicity

variable {V : Type*}

/-- Extend a skew adjacency matrix `S` of a subgraph `H ≤ G` to a skew adjacency matrix of `G` by
aligning the orientation of each new edge `(i, j) ∈ E(G) \ E(H)` with the sign of
`x i * y j - x j * y i`, breaking zero ties antisymmetrically via `G.defaultSkewAdjMatrix`. -/
noncomputable def extendSkewAdjMatrix (H G : SimpleGraph V) (S : Matrix V V ℝ)
    (x y : V → ℝ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if H.Adj i j then S i j
    else if G.Adj i j then
      if 0 < x i * y j - x j * y i then 1
      else if x i * y j - x j * y i < 0 then -1
      else G.defaultSkewAdjMatrix i j
    else 0

/-- Definitional unfolding of `SimpleGraph.extendSkewAdjMatrix`. -/
theorem extendSkewAdjMatrix_def (H G : SimpleGraph V) (S : Matrix V V ℝ) (x y : V → ℝ) :
    extendSkewAdjMatrix H G S x y =
      Matrix.of (fun i j ↦
        @ite _ (H.Adj i j) (Classical.propDecidable _) (S i j)
          (@ite _ (G.Adj i j) (Classical.propDecidable _)
            (if 0 < x i * y j - x j * y i then 1
             else if x i * y j - x j * y i < 0 then -1
             else G.defaultSkewAdjMatrix i j)
            0)) :=
  rfl

/-- On an edge of `H`, `SimpleGraph.extendSkewAdjMatrix H G S x y` agrees with `S`. -/
@[simp]
theorem extendSkewAdjMatrix_of_adj_left {H G : SimpleGraph V} (S : Matrix V V ℝ) (x y : V → ℝ)
    {i j : V} (hij : H.Adj i j) :
    extendSkewAdjMatrix H G S x y i j = S i j := by
  classical
  simp [extendSkewAdjMatrix, hij]

/-- On a non-edge of `G` (for `H ≤ G`), `SimpleGraph.extendSkewAdjMatrix H G S x y` vanishes. -/
@[simp]
theorem extendSkewAdjMatrix_of_not_adj_right {H G : SimpleGraph V} (hHG : H ≤ G)
    (S : Matrix V V ℝ) (x y : V → ℝ) {i j : V} (hij : ¬ G.Adj i j) :
    extendSkewAdjMatrix H G S x y i j = 0 := by
  classical
  have hH : ¬ H.Adj i j := fun h ↦ hij (hHG h)
  simp [extendSkewAdjMatrix, hH, hij]

/-- Extending a skew adjacency matrix of `H ≤ G` via `SimpleGraph.extendSkewAdjMatrix` produces a
skew adjacency matrix of `G`. -/
theorem isSkewAdjMatrix_extendSkewAdjMatrix {H G : SimpleGraph V} (hHG : H ≤ G)
    {S : Matrix V V ℝ} (hS : H.IsSkewAdjMatrix S) (x y : V → ℝ) :
    G.IsSkewAdjMatrix (extendSkewAdjMatrix H G S x y) := by
  classical
  have hD := G.isSkewAdjMatrix_defaultSkewAdjMatrix
  refine ⟨?_, fun i j hij ↦ ?_,
    fun i j hij ↦ extendSkewAdjMatrix_of_not_adj_right hHG S x y hij⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    by_cases hH : H.Adj i j
    · rw [extendSkewAdjMatrix_of_adj_left S x y hH.symm,
        extendSkewAdjMatrix_of_adj_left S x y hH, hS.apply_symm]
    · have hH' : ¬ H.Adj j i := fun h ↦ hH h.symm
      by_cases hG : G.Adj i j
      · have hG' : G.Adj j i := hG.symm
        simp only [extendSkewAdjMatrix, Matrix.of_apply, hH, hH', hG, hG', ↓reduceIte]
        set d : ℝ := x i * y j - x j * y i
        have hdj : x j * y i - x i * y j = -d := by ring
        rw [hdj]
        rcases lt_trichotomy 0 d with hdpos | hd0 | hdneg
        · have h1 : ¬ 0 < -d := by linarith
          have h2 : -d < 0 := by linarith
          simp [hdpos, h1, h2]
        · rw [← hd0]
          simp [hD.apply_symm i j]
        · have h1 : 0 < -d := by linarith
          have h2 : ¬ 0 < d := by linarith
          simp [hdneg, h1, h2]
      · have hG' : ¬ G.Adj j i := fun h ↦ hG h.symm
        rw [extendSkewAdjMatrix_of_not_adj_right hHG S x y hG',
          extendSkewAdjMatrix_of_not_adj_right hHG S x y hG, neg_zero]
  · by_cases hH : H.Adj i j
    · rw [extendSkewAdjMatrix_of_adj_left S x y hH]
      exact hS.eq_one_or_neg_one_of_adj hH
    · simp only [extendSkewAdjMatrix, Matrix.of_apply, hH, hij, ↓reduceIte]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact hD.eq_one_or_neg_one_of_adj hij

/-- Difference of bilinear Rayleigh forms between `extendSkewAdjMatrix H G S x y` and `S`:
it equals the sum of `|x i * y j - x j * y i|` over all newly oriented directed edges
`(i, j)` of `G` outside `H`. -/
theorem two_mul_dotProduct_mulVec_extendSkewAdjMatrix_sub [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) {S : Matrix V V ℝ} (hS : H.IsSkewAdjMatrix S) (x y : V → ℝ) :
    2 * (x ⬝ᵥ (extendSkewAdjMatrix H G S x y *ᵥ y)) - 2 * (x ⬝ᵥ (S *ᵥ y)) =
      ∑ i : V, ∑ j : V,
        if G.Adj i j ∧ ¬ H.Adj i j then |x i * y j - x j * y i| else 0 := by
  have hT := isSkewAdjMatrix_extendSkewAdjMatrix hHG hS x y
  rw [Matrix.two_mul_dotProduct_mulVec_eq_sum_sub hT.transpose_eq_neg,
    Matrix.two_mul_dotProduct_mulVec_eq_sum_sub hS.transpose_eq_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hH : H.Adj i j
  · simp [hH]
  · rw [hS.eq_zero_of_not_adj hH, zero_mul, sub_zero]
    by_cases hG : G.Adj i j
    · simp only [extendSkewAdjMatrix, Matrix.of_apply, hH, hG, not_false_eq_true, and_self,
        ↓reduceIte]
      set d : ℝ := x i * y j - x j * y i
      rcases lt_trichotomy 0 d with hdpos | hd0 | hdneg
      · simp [hdpos, abs_of_pos hdpos]
      · rw [← hd0]
        simp
      · have hnot : ¬ 0 < d := by linarith
        simp [hnot, hdneg, abs_of_neg hdneg]
    · simp [extendSkewAdjMatrix_of_not_adj_right hHG S x y hG, hG]

/-- Subgraph monotonicity of `SimpleGraph.skewSpectralRadius`: if `H ≤ G`, then
`H.skewSpectralRadius ≤ G.skewSpectralRadius`. -/
theorem skewSpectralRadius_mono [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    H.skewSpectralRadius ≤ G.skewSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [skewSpectralRadius_isEmpty, skewSpectralRadius_isEmpty]
  · obtain ⟨S, hS, hS_eq⟩ := H.exists_isSkewAdjMatrix_realSpectralRadius_eq
    obtain ⟨x, y, hxy, h2S, -, -⟩ :=
      Matrix.exists_unit_pair_realSpectralRadius hS.transpose_eq_neg
    let T := extendSkewAdjMatrix H G S x y
    have hT : G.IsSkewAdjMatrix T := isSkewAdjMatrix_extendSkewAdjMatrix hHG hS x y
    have hdiff_nonneg : 0 ≤ 2 * (x ⬝ᵥ (T *ᵥ y)) - 2 * (x ⬝ᵥ (S *ᵥ y)) := by
      rw [two_mul_dotProduct_mulVec_extendSkewAdjMatrix_sub hHG hS x y]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    have hT_le : 2 * (x ⬝ᵥ (T *ᵥ y)) ≤ T.realSpectralRadius := by
      have h := Matrix.two_mul_dotProduct_mulVec_le_realSpectralRadius hT.transpose_eq_neg x y
      rwa [hxy, mul_one] at h
    linarith [hT.realSpectralRadius_le]

private lemma eq_zero_of_flip_edge [Fintype V] {G : SimpleGraph V} {T : Matrix V V ℝ}
    (hT : G.IsSkewAdjMatrix T) {x y : V → ℝ}
    (hxy : x ⬝ᵥ x + y ⬝ᵥ y = 1)
    (hmax : 2 * (x ⬝ᵥ (T *ᵥ y)) = G.skewSpectralRadius)
    {a b : V} (hab : G.Adj a b) (hdet : x a * y b - x b * y a = 0) :
    x a = 0 ∧ y a = 0 ∧ x b = 0 ∧ y b = 0 := by
  classical
  let T' : Matrix V V ℝ := Matrix.of fun i j ↦
    if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then -T i j else T i j
  have hab_ne : a ≠ b := hab.ne
  have hT' : G.IsSkewAdjMatrix T' := by
    refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, T', Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rw [hT.apply_symm]
      · exact absurd (h1.elim (fun ⟨h, h'⟩ ↦ Or.inr ⟨h', h⟩) (fun ⟨h, h'⟩ ↦ Or.inl ⟨h', h⟩)) h2
      · exact absurd (h2.elim (fun ⟨h, h'⟩ ↦ Or.inr ⟨h', h⟩) (fun ⟨h, h'⟩ ↦ Or.inl ⟨h', h⟩)) h1
      · exact hT.apply_symm i j
    · simp only [T', Matrix.of_apply]
      split_ifs
      · rcases hT.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h]
      · exact hT.eq_one_or_neg_one_of_adj hij
    · simp only [T', Matrix.of_apply]
      split_ifs <;> simp [hT.eq_zero_of_not_adj hij]
  have h2_eq : 2 * (x ⬝ᵥ (T' *ᵥ y)) = G.skewSpectralRadius := by
    have hdiff : 2 * (x ⬝ᵥ (T' *ᵥ y)) - 2 * (x ⬝ᵥ (T *ᵥ y)) = 0 := by
      rw [Matrix.two_mul_dotProduct_mulVec_eq_sum_sub hT'.transpose_eq_neg,
        Matrix.two_mul_dotProduct_mulVec_eq_sum_sub hT.transpose_eq_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [T', Matrix.of_apply]
      split_ifs with h
      · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · simp only [hi, hj, hdet, mul_zero, sub_self]
        · have hdet' : x b * y a - x a * y b = 0 := by linarith
          simp only [hi, hj, hdet', mul_zero, sub_self]
      · ring
    linarith
  have hT_rad : T.realSpectralRadius = G.skewSpectralRadius := by
    have h1 := Matrix.two_mul_dotProduct_mulVec_le_realSpectralRadius hT.transpose_eq_neg x y
    rw [hmax, hxy, mul_one] at h1
    exact le_antisymm hT.realSpectralRadius_le h1
  have hT'_rad : T'.realSpectralRadius = G.skewSpectralRadius := by
    have h1 := Matrix.two_mul_dotProduct_mulVec_le_realSpectralRadius hT'.transpose_eq_neg x y
    rw [h2_eq, hxy, mul_one] at h1
    exact le_antisymm hT'.realSpectralRadius_le h1
  have hTeig := (Matrix.two_mul_dotProduct_mulVec_eq_realSpectralRadius_iff hT.transpose_eq_neg
    x y).mp (by rw [hmax, hT_rad, hxy, mul_one])
  have hT'eig := (Matrix.two_mul_dotProduct_mulVec_eq_realSpectralRadius_iff hT'.transpose_eq_neg
    x y).mp (by rw [h2_eq, hT'_rad, hxy, mul_one])
  have hrow_cancel : ∀ (p q : V) (hpq : G.Adj p q)
      (hflip : T' p q = -T p q) (hother : ∀ j, j ≠ q → T' p j = T p j)
      (v : V → ℝ), T *ᵥ v = T' *ᵥ v → v q = 0 := fun p q hpq hflip hother v hv ↦ by
    have hp_zero : ∑ j : V, (T p j - T' p j) * v j = 0 := by
      have hp := congrFun hv p
      simp only [Matrix.mulVec, dotProduct] at hp
      have hsub : ∑ j : V, T p j * v j - ∑ j : V, T' p j * v j = 0 := sub_eq_zero.mpr hp
      rw [← Finset.sum_sub_distrib] at hsub
      simpa [sub_mul] using hsub
    rw [Finset.sum_eq_single q] at hp_zero
    · rw [hflip, sub_neg_eq_add, ← two_mul] at hp_zero
      exact (mul_eq_zero.mp hp_zero).resolve_left
        (mul_ne_zero two_ne_zero (hT.ne_zero_of_adj hpq))
    · intro j _ hjq
      rw [hother j hjq, sub_self, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ q) hnot
  have hother_a : ∀ j, j ≠ b → T' a j = T a j := fun j hjb ↦ by
    simp only [T', Matrix.of_apply, hjb, hab_ne, and_false, false_and, or_self, ↓reduceIte]
  have hother_b : ∀ j, j ≠ a → T' b j = T b j := fun j hja ↦ by
    simp only [T', Matrix.of_apply, hja, hab_ne.symm, and_false, false_and, or_self, ↓reduceIte]
  have hy_eq : T *ᵥ y = T' *ᵥ y := by rw [hTeig.1, hT'eig.1, hT_rad, hT'_rad]
  have hx_eq : T *ᵥ x = T' *ᵥ x :=
    neg_inj.mp (by rw [hTeig.2, hT'eig.2, hT_rad, hT'_rad])
  exact ⟨hrow_cancel b a hab.symm (by simp [T']) hother_b x hx_eq,
    hrow_cancel b a hab.symm (by simp [T']) hother_b y hy_eq,
    hrow_cancel a b hab (by simp [T']) hother_a x hx_eq,
    hrow_cancel a b hab (by simp [T']) hother_a y hy_eq⟩

private lemma walk_eq_zero_of_flip_edge [Fintype V] {G : SimpleGraph V} {T : Matrix V V ℝ}
    (hT : G.IsSkewAdjMatrix T) {x y : V → ℝ}
    (hxy : x ⬝ᵥ x + y ⬝ᵥ y = 1)
    (hmax : 2 * (x ⬝ᵥ (T *ᵥ y)) = G.skewSpectralRadius) :
    ∀ {a b : V}, G.Walk a b → x a = 0 ∧ y a = 0 → x b = 0 ∧ y b = 0
  | _, _, .nil, ha => ha
  | a, _, .cons (v := c) hab w, ⟨hxa, hya⟩ => by
      have hdet : x a * y c - x c * y a = 0 := by rw [hxa, hya]; ring
      obtain ⟨-, -, hxc, hyc⟩ := eq_zero_of_flip_edge hT hxy hmax hab hdet
      exact walk_eq_zero_of_flip_edge hT hxy hmax w ⟨hxc, hyc⟩

/-- **Strict subgraph monotonicity equality criterion**: if `H ≤ G`, `G` is connected, and
`H.skewSpectralRadius = G.skewSpectralRadius`, then `H = G`. -/
theorem Connected.eq_of_le_of_skewSpectralRadius_eq [Fintype V] {H G : SimpleGraph V}
    (hG : G.Connected) (hHG : H ≤ G) (heq : H.skewSpectralRadius = G.skewSpectralRadius) :
    H = G := by
  classical
  by_contra hne
  have hex : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra hall
    push Not at hall
    exact hne (le_antisymm hHG fun u v huv ↦ hall u v huv)
  obtain ⟨u, v, huvG, huvH⟩ := hex
  have : Nonempty V := hG.nonempty
  obtain ⟨S, hS, hS_eq⟩ := H.exists_isSkewAdjMatrix_realSpectralRadius_eq
  obtain ⟨x, y, hxy, h2S, -, -⟩ :=
    Matrix.exists_unit_pair_realSpectralRadius hS.transpose_eq_neg
  let T := extendSkewAdjMatrix H G S x y
  have hT : G.IsSkewAdjMatrix T := isSkewAdjMatrix_extendSkewAdjMatrix hHG hS x y
  have hT_le : 2 * (x ⬝ᵥ (T *ᵥ y)) ≤ G.skewSpectralRadius := by
    have h1 := Matrix.two_mul_dotProduct_mulVec_le_realSpectralRadius hT.transpose_eq_neg x y
    rw [hxy, mul_one] at h1
    exact h1.trans hT.realSpectralRadius_le
  have hdiff_nonneg : 0 ≤ 2 * (x ⬝ᵥ (T *ᵥ y)) - 2 * (x ⬝ᵥ (S *ᵥ y)) := by
    rw [two_mul_dotProduct_mulVec_extendSkewAdjMatrix_sub hHG hS x y]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have hmax : 2 * (x ⬝ᵥ (T *ᵥ y)) = G.skewSpectralRadius := by linarith
  have hsum_zero : ∑ i : V, ∑ j : V,
      (if G.Adj i j ∧ ¬ H.Adj i j then |x i * y j - x j * y i| else 0) = 0 := by
    rw [← two_mul_dotProduct_mulVec_extendSkewAdjMatrix_sub hHG hS x y]
    linarith
  have hrow_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact abs_nonneg _; exact le_rfl]).mp
    hsum_zero u (Finset.mem_univ u)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    split_ifs <;> [exact abs_nonneg _; exact le_rfl]).mp hrow_zero v (Finset.mem_univ v)
  simp only [huvG, huvH, not_false_eq_true, and_self, ↓reduceIte, abs_eq_zero] at hterm_zero
  obtain ⟨hxu, hyu, -, -⟩ := eq_zero_of_flip_edge hT hxy hmax huvG hterm_zero
  have hall_zero : ∀ z : V, x z = 0 ∧ y z = 0 := fun z ↦ by
    obtain ⟨w⟩ := hG u z
    exact walk_eq_zero_of_flip_edge hT hxy hmax w ⟨hxu, hyu⟩
  have hdot0 : x ⬝ᵥ x + y ⬝ᵥ y = 0 := by
    simp only [dotProduct]
    have hx0 : ∑ z : V, x z * x z = 0 := Finset.sum_eq_zero fun z _ ↦ by simp [(hall_zero z).1]
    have hy0 : ∑ z : V, y z * y z = 0 := Finset.sum_eq_zero fun z _ ↦ by simp [(hall_zero z).2]
    rw [hx0, hy0, add_zero]
  linarith

/-- If `H ≤ G` and `G` is connected, then
`H.skewSpectralRadius = G.skewSpectralRadius ↔ H = G`. -/
theorem Connected.skewSpectralRadius_eq_iff_eq_of_le [Fintype V] {H G : SimpleGraph V}
    (hG : G.Connected) (hHG : H ≤ G) :
    H.skewSpectralRadius = G.skewSpectralRadius ↔ H = G :=
  ⟨hG.eq_of_le_of_skewSpectralRadius_eq hHG, fun h ↦ h ▸ rfl⟩

/-- Strict subgraph monotonicity of `SimpleGraph.skewSpectralRadius` for a connected supergraph
`G`: if `H < G`, then `H.skewSpectralRadius < G.skewSpectralRadius`. -/
theorem Connected.skewSpectralRadius_lt_of_lt [Fintype V] {H G : SimpleGraph V}
    (hG : G.Connected) (hHG : H < G) :
    H.skewSpectralRadius < G.skewSpectralRadius :=
  (skewSpectralRadius_mono hHG.le).lt_of_ne
    (mt (hG.eq_of_le_of_skewSpectralRadius_eq hHG.le) hHG.ne)

/-- **Strict edge-deletion monotonicity**: deleting any edge `e ∈ G.edgeSet` from a connected
finite simple graph `G` strictly decreases its maximum skew spectral radius. -/
theorem Connected.skewSpectralRadius_deleteEdges_singleton_lt [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).skewSpectralRadius < G.skewSpectralRadius := by
  refine hG.skewSpectralRadius_lt_of_lt (lt_of_le_of_ne (G.deleteEdges_le {e}) ?_)
  intro hEq
  have hnot : e ∉ (G.deleteEdges {e}).edgeSet := by
    rw [edgeSet_deleteEdges]
    exact fun h ↦ h.2 (Set.mem_singleton e)
  exact hnot (hEq.symm ▸ he)

end SubgraphMonotonicity

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Positive `[Nontrivial]` witness: on `Fin 2`, the complete graph `⊤` (`K₂`) has maximum skew
spectral radius `1`. -/
theorem skewSpectralRadius_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).skewSpectralRadius = 1 := by
  refine le_antisymm ?_ ?_
  · exact ((⊤ : SimpleGraph (Fin 2)).skewSpectralRadius_le_adjSpectralRadius).trans_eq
      adjSpectralRadius_top_fin_two
  · let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then -1 else 0
    have hS : (⊤ : SimpleGraph (Fin 2)).IsSkewAdjMatrix S := isSkewAdjMatrix_top_fin_two
    let x : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0
      norm_num [x] at this
    have hray : (1 : ℝ) * (x ⬝ᵥ x + y ⬝ᵥ y) ≤ 2 * (x ⬝ᵥ (S *ᵥ y)) := by
      simp only [x, y, S, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
    exact (Matrix.le_realSpectralRadius_of_le_two_mul_dotProduct_mulVec hS.transpose_eq_neg
      (Or.inl hx_ne) hray).trans hS.realSpectralRadius_le

/-- Zero-edge `[Nontrivial]` witness: on `Fin 2`, the edgeless graph `⊥` has maximum skew spectral
radius `0`. -/
theorem skewSpectralRadius_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).skewSpectralRadius = 0 :=
  skewSpectralRadius_bot

/-- Sharpness of connectedness for strict subgraph monotonicity: on `Fin 4`, adding a disjoint
edge (`K₂ ⊔ K₁ ⊔ K₁ < K₂ ⊔ K₂`) preserves the maximum skew spectral radius `1`. -/
theorem exists_lt_skewSpectralRadius_eq_of_not_connected :
    ∃ H G : SimpleGraph (Fin 4), H < G ∧ H.skewSpectralRadius = G.skewSpectralRadius := by
  let H : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
      symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  have hHG_le : H ≤ G := fun _ _ huv ↦ huv.elim Or.inl (Or.inr ∘ Or.inl)
  refine ⟨H, G, ?_, ?_⟩
  · refine lt_of_le_of_ne hHG_le fun heq ↦ ?_
    have hadj : G.Adj 2 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [← heq] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · have hH_ge : (1 : ℝ) ≤ H.skewSpectralRadius := by
      let S : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
      have hS : H.IsSkewAdjMatrix S := by
        refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
        · fin_cases i <;> fin_cases j <;> simp_all [H, S]
        · fin_cases i <;> fin_cases j <;> simp_all [H, S]
      let x : Fin 4 → ℝ := ![1, 0, 0, 0]
      let y : Fin 4 → ℝ := ![0, 1, 0, 0]
      have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [x] at this
      have hray : (1 : ℝ) * (x ⬝ᵥ x + y ⬝ᵥ y) ≤ 2 * (x ⬝ᵥ (S *ᵥ y)) := by
        simp only [x, y, S, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.of_apply]
        norm_num
      exact (Matrix.le_realSpectralRadius_of_le_two_mul_dotProduct_mulVec hS.transpose_eq_neg
        (Or.inl hx_ne) hray).trans hS.realSpectralRadius_le
    have hG_le : G.skewSpectralRadius ≤ 1 := by
      rw [skewSpectralRadius_le_iff]
      intro T hT
      refine Matrix.realSpectralRadius_le_of_forall_two_mul_dotProduct_mulVec_le
        hT.transpose_eq_neg zero_le_one fun x y ↦ ?_
      rw [Matrix.two_mul_dotProduct_mulVec_eq_sum_sub hT.transpose_eq_neg, one_mul]
      have h01 : T 0 1 = 1 ∨ T 0 1 = -1 := hT.eq_one_or_neg_one_of_adj (Or.inl ⟨rfl, rfl⟩)
      have h23 : T 2 3 = 1 ∨ T 2 3 = -1 :=
        hT.eq_one_or_neg_one_of_adj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hzero : ∀ i j : Fin 4, ¬ G.Adj i j → T i j = 0 :=
        fun i j h ↦ hT.eq_zero_of_not_adj h
      have hsum : ∑ i : Fin 4, ∑ j : Fin 4, T i j * (x i * y j - x j * y i) =
          2 * T 0 1 * (x 0 * y 1 - x 1 * y 0) + 2 * T 2 3 * (x 2 * y 3 - x 3 * y 2) := by
        simp only [Fin.sum_univ_four, hT.diag_zero, hT.apply_symm 0 1, hT.apply_symm 2 3,
          hzero 0 2 (by simp [G]), hzero 0 3 (by simp [G]), hzero 1 2 (by simp [G]),
          hzero 1 3 (by simp [G]), hzero 2 0 (by simp [G]), hzero 2 1 (by simp [G]),
          hzero 3 0 (by simp [G]), hzero 3 1 (by simp [G])]
        ring
      rw [hsum]
      simp only [dotProduct, Fin.sum_univ_four]
      rcases h01 with h01 | h01 <;> rcases h23 with h23 | h23 <;> rw [h01, h23] <;>
        nlinarith [sq_nonneg (x 0 - y 1), sq_nonneg (x 0 + y 1),
          sq_nonneg (x 1 - y 0), sq_nonneg (x 1 + y 0),
          sq_nonneg (x 2 - y 3), sq_nonneg (x 2 + y 3),
          sq_nonneg (x 3 - y 2), sq_nonneg (x 3 + y 2)]
    linarith [skewSpectralRadius_mono hHG_le]

end Witnesses

end SimpleGraph

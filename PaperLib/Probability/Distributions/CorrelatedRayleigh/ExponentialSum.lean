/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.CorrelatedRayleigh.Moments
public import PaperLib.Probability.Distributions.ExponentialSumCdf
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Kalyani–Karthik Exponential-Sum Law for Correlated Exponential Random Variables

This module formalizes the exact distribution of the sum `∑ k : Fin M, X_k` of correlated
exponential random variables `X ~ ProbabilityTheory.corrExpMeasure μ lam` (Kalyani–Karthik 2012),
identifying it with the independent exponential sum `ProbabilityTheory.expSumMeasure δ` whose
scales `δ k` are the eigenvalues of `F * E` (equivalently of its positive definite symmetrization
`F^{1/2} * E * F^{1/2}`), where `F = Matrix.diagonal μ` and `E = corrExpCorrMatrix lam` has entries
`E i j = 1` on the diagonal and `|lam i| * |lam j| = √(lam i ^ 2 * lam j ^ 2)` off the diagonal.

## Main declarations

* `ProbabilityTheory.corrExpCorrMatrix`, `ProbabilityTheory.corrExpCorrMatrix_def`,
  `ProbabilityTheory.corrExpCorrMatrix_apply`,
  `ProbabilityTheory.corrExpCorrMatrix_apply_self`,
  `ProbabilityTheory.corrExpCorrMatrix_apply_of_ne`,
  `ProbabilityTheory.corrExpCorrMatrix_eq_diagonal_add`,
  `ProbabilityTheory.corrExpCorrMatrix_isHermitian`,
  `ProbabilityTheory.corrExpCorrMatrix_posDef`,
  `ProbabilityTheory.det_corrExpCorrMatrix_pos`.
* `ProbabilityTheory.corrScaledSymMatrix`, `ProbabilityTheory.corrScaledSymMatrix_def`,
  `ProbabilityTheory.corrScaledSymMatrix_isHermitian`,
  `ProbabilityTheory.corrScaledSymMatrix_posDef`, `ProbabilityTheory.corrScaledSymMatrix_smul`.
* `ProbabilityTheory.corrSumEigenvalue`, `ProbabilityTheory.corrSumEigenvalue_def`,
  `ProbabilityTheory.corrSumEigenvalue_pos`, `ProbabilityTheory.prod_corrSumEigenvalue_eq_det`,
  `ProbabilityTheory.charpoly_diagonal_mul_corrExpCorrMatrix`,
  `ProbabilityTheory.exists_eigenvector_diagonal_mul_corrExpCorrMatrix`,
  `ProbabilityTheory.det_one_sub_smul_diagonal_mul_corrExpCorrMatrix`,
  `ProbabilityTheory.prod_corrSumEigenvalue_smul`,
  `ProbabilityTheory.sum_inv_corrSumEigenvalue_smul`.
* `ProbabilityTheory.map_sum_corrExpMeasure_eq_expSumMeasure`,
  `ProbabilityTheory.cdf_sum_corrExpMeasure_eq_lauricellaPhi2`,
  `ProbabilityTheory.corrExpMeasure_real_sum_lt_eq_lauricellaPhi2`,
  `ProbabilityTheory.map_sum_corrExpMeasure_zero_lam`,
  `ProbabilityTheory.exists_corrExpSum_lauricellaPhi2`,
  `ProbabilityTheory.not_posDef_corrExpCorrMatrix_const_one`.

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated
  Rayleigh Fading Channels*, arXiv:2209.14767 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Matrix Unitary
open scoped BigOperators ENNReal Nat NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Rank-One Correlation Matrix and Positive Definite Symmetrization -/

section CorrelationMatrices

/-- The `M × M` correlation matrix `E` with diagonal entries `1` and off-diagonal entries
`|lam i| * |lam j| = √(lam i ^ 2 * lam j ^ 2)`. -/
def corrExpCorrMatrix {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else |lam i| * |lam j|

/-- Unfolding identity for `corrExpCorrMatrix`. -/
theorem corrExpCorrMatrix_def {M : ℕ} (lam : Fin M → ℝ) :
    corrExpCorrMatrix lam = Matrix.of fun i j ↦ if i = j then 1 else |lam i| * |lam j| := by
  unfold corrExpCorrMatrix; rfl

/-- Entrywise evaluation of `corrExpCorrMatrix`. -/
@[simp, grind =]
theorem corrExpCorrMatrix_apply {M : ℕ} (lam : Fin M → ℝ) (i j : Fin M) :
    corrExpCorrMatrix lam i j = if i = j then 1 else |lam i| * |lam j| := by
  unfold corrExpCorrMatrix; rfl

/-- Diagonal entries of `corrExpCorrMatrix` equal `1`. -/
theorem corrExpCorrMatrix_apply_self {M : ℕ} (lam : Fin M → ℝ) (i : Fin M) :
    corrExpCorrMatrix lam i i = 1 := by
  rw [corrExpCorrMatrix_apply, ite_eq_left rfl]

/-- Off-diagonal entries of `corrExpCorrMatrix` equal `|lam i| * |lam j|`. -/
theorem corrExpCorrMatrix_apply_of_ne {M : ℕ} (lam : Fin M → ℝ) {i j : Fin M} (hij : i ≠ j) :
    corrExpCorrMatrix lam i j = |lam i| * |lam j| := by
  rw [corrExpCorrMatrix_apply, ite_eq_right hij]

/-- Rank-one decomposition `corrExpCorrMatrix lam = diagonal (1 - lam ^ 2) + |lam| |lam|ᵀ`. -/
theorem corrExpCorrMatrix_eq_diagonal_add {M : ℕ} (lam : Fin M → ℝ) :
    corrExpCorrMatrix lam =
      Matrix.diagonal (fun k ↦ 1 - lam k ^ 2) +
        Matrix.vecMulVec (fun k ↦ |lam k|) (fun k ↦ |lam k|) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [corrExpCorrMatrix_apply_self, Matrix.add_apply, Matrix.diagonal_apply_eq,
      Matrix.vecMulVec_apply, abs_mul_abs_self]
    ring
  · simp [hij, Matrix.vecMulVec]

/-- `corrExpCorrMatrix lam` is symmetric (`IsHermitian` over `ℝ`). -/
theorem corrExpCorrMatrix_isHermitian {M : ℕ} (lam : Fin M → ℝ) :
    (corrExpCorrMatrix lam).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, corrExpCorrMatrix_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · exact mul_comm _ _

private lemma one_sub_sq_pos_loc {l : ℝ} (hl : |l| < 1) : 0 < 1 - l ^ 2 := by
  rw [← sq_abs l]; nlinarith [abs_nonneg l]

/-- Positive definiteness of `corrExpCorrMatrix lam` whenever `∀ k, |lam k| < 1`. -/
theorem corrExpCorrMatrix_posDef {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, |lam k| < 1) :
    (corrExpCorrMatrix lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (corrExpCorrMatrix_isHermitian lam) fun x hx ↦ ?_
  have hne : ∃ i₀ : Fin M, x i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  have hquad : star x ⬝ᵥ (corrExpCorrMatrix lam *ᵥ x) =
      (∑ i : Fin M, (1 - lam i ^ 2) * x i ^ 2) + (∑ i : Fin M, |lam i| * x i) ^ 2 := by
    rw [corrExpCorrMatrix_eq_diagonal_add, Matrix.add_mulVec, dotProduct_add]
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    have h1 : ∑ i : Fin M, x i * ((1 - lam i ^ 2) * x i) =
        ∑ i : Fin M, (1 - lam i ^ 2) * x i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i : Fin M, x i * (Matrix.vecMulVec (fun k ↦ |lam k|) (fun k ↦ |lam k|) *ᵥ x) i =
        (∑ i : Fin M, |lam i| * x i) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
  rw [hquad]
  have hsum_pos : 0 < ∑ i : Fin M, (1 - lam i ^ 2) * x i ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (one_sub_sq_pos_loc (hlam i)).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (one_sub_sq_pos_loc (hlam i₀)) (sq_pos_of_ne_zero hi₀)⟩
  linarith [sq_nonneg (∑ i : Fin M, |lam i| * x i)]

/-- Strict positivity of `(corrExpCorrMatrix lam).det` whenever `∀ k, |lam k| < 1`. -/
theorem det_corrExpCorrMatrix_pos {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, |lam k| < 1) :
    0 < (corrExpCorrMatrix lam).det :=
  (corrExpCorrMatrix_posDef hlam).det_pos

/-- Symmetrized scaled correlation matrix `F^{1/2} * E * F^{1/2}`, where
`F^{1/2} = Matrix.diagonal (fun k ↦ √(μ k))` and `E = corrExpCorrMatrix lam`. -/
def corrScaledSymMatrix {M : ℕ} (μ lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun k ↦ √(μ k)) * corrExpCorrMatrix lam * Matrix.diagonal (fun k ↦ √(μ k))

/-- Unfolding identity for `corrScaledSymMatrix`. -/
theorem corrScaledSymMatrix_def {M : ℕ} (μ lam : Fin M → ℝ) :
    corrScaledSymMatrix μ lam =
      Matrix.diagonal (fun k ↦ √(μ k)) * corrExpCorrMatrix lam *
        Matrix.diagonal (fun k ↦ √(μ k)) := by
  unfold corrScaledSymMatrix; rfl

/-- `corrScaledSymMatrix μ lam` is symmetric (`IsHermitian` over `ℝ`). -/
theorem corrScaledSymMatrix_isHermitian {M : ℕ} (μ lam : Fin M → ℝ) :
    (corrScaledSymMatrix μ lam).IsHermitian := by
  rw [corrScaledSymMatrix_def]
  have hD : (Matrix.diagonal (fun k ↦ √(μ k)))ᴴ = Matrix.diagonal (fun k ↦ √(μ k)) := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h3
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  let D := Matrix.diagonal (fun k ↦ √(μ k))
  have hD' : Dᴴ = D := hD
  calc (D * corrExpCorrMatrix lam * D)ᴴ
      = Dᴴ * (corrExpCorrMatrix lam)ᴴ * Dᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = D * corrExpCorrMatrix lam * D := by
          rw [hD', (corrExpCorrMatrix_isHermitian lam).eq]

/-- Positive definiteness of `corrScaledSymMatrix μ lam` when `∀ k, 0 < μ k` and
`∀ k, |lam k| < 1`. -/
theorem corrScaledSymMatrix_posDef {M : ℕ} {μ lam : Fin M → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) :
    (corrScaledSymMatrix μ lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (corrScaledSymMatrix_isHermitian μ lam) fun x hx ↦ ?_
  let D := Matrix.diagonal (fun k ↦ √(μ k))
  have hDx : D *ᵥ x ≠ 0 := by
    intro h0; apply hx; ext k
    have hk := congrFun h0 k
    simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply] at hk
    exact (mul_eq_zero.mp hk).resolve_left (Real.sqrt_pos.mpr (hμ k)).ne'
  have hD_symm : Dᵀ = D := by
    dsimp only [D]; ext i j
    rw [Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h3
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  have hquad : star x ⬝ᵥ (corrScaledSymMatrix μ lam *ᵥ x) =
      star (D *ᵥ x) ⬝ᵥ (corrExpCorrMatrix lam *ᵥ (D *ᵥ x)) := by
    simp only [star_trivial]
    rw [corrScaledSymMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, ← Matrix.mulVec_transpose, hD_symm]
  rw [hquad]
  exact (corrExpCorrMatrix_posDef hlam).dotProduct_mulVec_pos hDx

/-- Linear scaling of `corrScaledSymMatrix` under nonnegative scale multiplication `c ≥ 0`. -/
@[simp]
theorem corrScaledSymMatrix_smul {M : ℕ} {c : ℝ} (hc : 0 ≤ c) (μ lam : Fin M → ℝ) :
    corrScaledSymMatrix (fun k ↦ c * μ k) lam = c • corrScaledSymMatrix μ lam := by
  ext i j
  rw [corrScaledSymMatrix_def, Matrix.smul_apply, corrScaledSymMatrix_def,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul, Real.sqrt_mul hc, Real.sqrt_mul hc]
  calc √c * √(μ i) * corrExpCorrMatrix lam i j * (√c * √(μ j))
      = (√c * √c) * (√(μ i) * corrExpCorrMatrix lam i j * √(μ j)) := by ring
    _ = c * (√(μ i) * corrExpCorrMatrix lam i j * √(μ j)) := by rw [Real.mul_self_sqrt hc]

end CorrelationMatrices

/-! ### 2. Eigenvalues, Characteristic Polynomial, and Matrix Determinant Lemma -/

section SpectralAndDeterminant

/-- Eigenvalues `δ k` of the symmetrized matrix `corrScaledSymMatrix μ lam` (equivalently of
`Matrix.diagonal μ * corrExpCorrMatrix lam`). -/
def corrSumEigenvalue {M : ℕ} (μ lam : Fin M → ℝ) (k : Fin M) : ℝ :=
  (corrScaledSymMatrix_isHermitian μ lam).eigenvalues k

/-- Unfolding identity for `corrSumEigenvalue`. -/
theorem corrSumEigenvalue_def {M : ℕ} (μ lam : Fin M → ℝ) (k : Fin M) :
    corrSumEigenvalue μ lam k = (corrScaledSymMatrix_isHermitian μ lam).eigenvalues k := by
  unfold corrSumEigenvalue; rfl

/-- Strict positivity of every eigenvalue `corrSumEigenvalue μ lam k` when `∀ k, 0 < μ k` and
`∀ k, |lam k| < 1`. -/
theorem corrSumEigenvalue_pos {M : ℕ} {μ lam : Fin M → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin M) :
    0 < corrSumEigenvalue μ lam k := by
  rw [corrSumEigenvalue_def]
  exact (corrScaledSymMatrix_posDef hμ hlam).eigenvalues_pos k

private lemma diag_sqrt_mul_diag_sqrt {M : ℕ} {μ : Fin M → ℝ} (hμ : ∀ k, 0 ≤ μ k) :
    Matrix.diagonal (fun k ↦ √(μ k)) * Matrix.diagonal (fun k ↦ √(μ k)) = Matrix.diagonal μ := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; exact Real.mul_self_sqrt (hμ _)
  · simp

/-- Determinant of `F * E = Matrix.diagonal μ * corrExpCorrMatrix lam` equals the product of
`corrSumEigenvalue μ lam`. -/
theorem prod_corrSumEigenvalue_eq_det {M : ℕ} {μ lam : Fin M → ℝ} (hμ : ∀ k, 0 ≤ μ k) :
    ∏ k : Fin M, corrSumEigenvalue μ lam k = (Matrix.diagonal μ * corrExpCorrMatrix lam).det := by
  have hS_det : ∏ k : Fin M, corrSumEigenvalue μ lam k = (corrScaledSymMatrix μ lam).det := by
    simpa only [corrSumEigenvalue_def, RCLike.ofReal_real_eq_id, id_eq] using
      (corrScaledSymMatrix_isHermitian μ lam).det_eq_prod_eigenvalues.symm
  rw [hS_det, corrScaledSymMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul, diag_sqrt_mul_diag_sqrt hμ]

/-- Every `corrSumEigenvalue μ lam k` is an eigenvalue of
`Matrix.diagonal μ * corrExpCorrMatrix lam` with an explicit nonzero eigenvector whenever
`∀ k, 0 < μ k`. -/
theorem exists_eigenvector_diagonal_mul_corrExpCorrMatrix {M : ℕ} {μ lam : Fin M → ℝ}
    (hμ : ∀ k, 0 < μ k) (k : Fin M) :
    ∃ v : Fin M → ℝ, v ≠ 0 ∧
      (Matrix.diagonal μ * corrExpCorrMatrix lam) *ᵥ v = corrSumEigenvalue μ lam k • v := by
  let hS := corrScaledSymMatrix_isHermitian μ lam
  let D := Matrix.diagonal (fun j ↦ √(μ j))
  let u : Fin M → ℝ := ⇑(hS.eigenvectorBasis k)
  have hu_norm : ‖hS.eigenvectorBasis k‖ = 1 := hS.eigenvectorBasis.orthonormal.1 k
  have hu_ne : u ≠ 0 := by
    intro h0
    have hbasis0 : hS.eigenvectorBasis k = 0 := by
      ext j; exact congrFun h0 j
    simp [hbasis0] at hu_norm
  have hu_eig : corrScaledSymMatrix μ lam *ᵥ u = corrSumEigenvalue μ lam k • u := by
    simpa only [corrSumEigenvalue_def] using hS.mulVec_eigenvectorBasis k
  refine ⟨D *ᵥ u, ?_, ?_⟩
  · intro h0; apply hu_ne; ext j
    have hj := congrFun h0 j
    simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left (Real.sqrt_pos.mpr (hμ j)).ne'
  · calc (Matrix.diagonal μ * corrExpCorrMatrix lam) *ᵥ (D *ᵥ u)
        = (D * D * corrExpCorrMatrix lam) *ᵥ (D *ᵥ u) := by
            rw [diag_sqrt_mul_diag_sqrt fun j ↦ (hμ j).le]
      _ = D *ᵥ ((D * corrExpCorrMatrix lam * D) *ᵥ u) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = D *ᵥ (corrScaledSymMatrix μ lam *ᵥ u) := by rw [← corrScaledSymMatrix_def]
      _ = D *ᵥ (corrSumEigenvalue μ lam k • u) := by rw [hu_eig]
      _ = corrSumEigenvalue μ lam k • (D *ᵥ u) := Matrix.mulVec_smul _ _ _

/-- Characteristic polynomial of `Matrix.diagonal μ * corrExpCorrMatrix lam` equals
`∏ k, (X - C (corrSumEigenvalue μ lam k))` whenever `∀ k, 0 ≤ μ k`. -/
theorem charpoly_diagonal_mul_corrExpCorrMatrix {M : ℕ} {μ lam : Fin M → ℝ} (hμ : ∀ k, 0 ≤ μ k) :
    (Matrix.diagonal μ * corrExpCorrMatrix lam).charpoly =
      ∏ k : Fin M, (Polynomial.X - Polynomial.C (corrSumEigenvalue μ lam k)) := by
  conv_lhs => rw [← diag_sqrt_mul_diag_sqrt hμ, Matrix.mul_assoc]
  rw [Matrix.charpoly_mul_comm, ← corrScaledSymMatrix_def,
    (corrScaledSymMatrix_isHermitian μ lam).charpoly_eq]
  simp only [corrSumEigenvalue_def, RCLike.ofReal_real_eq_id, id_eq]

/-- Weinstein–Aronszajn identity: for `∀ k, 0 ≤ μ k` and any `s : ℝ`,
`det (1 - s • (diagonal μ * corrExpCorrMatrix lam)) = ∏ k, (1 - s * corrSumEigenvalue μ lam k)`. -/
theorem det_one_sub_smul_diagonal_mul_corrExpCorrMatrix {M : ℕ} {μ lam : Fin M → ℝ}
    (hμ : ∀ k, 0 ≤ μ k) (s : ℝ) :
    (1 - s • (Matrix.diagonal μ * corrExpCorrMatrix lam)).det =
      ∏ k : Fin M, (1 - s * corrSumEigenvalue μ lam k) := by
  let D := Matrix.diagonal (fun k ↦ √(μ k))
  let hS := corrScaledSymMatrix_isHermitian μ lam
  have hcomm : (1 - s • (Matrix.diagonal μ * corrExpCorrMatrix lam)).det =
      (1 - s • corrScaledSymMatrix μ lam).det := by
    have h1 : 1 - s • (Matrix.diagonal μ * corrExpCorrMatrix lam) =
        1 + D * ((-s) • (D * corrExpCorrMatrix lam)) := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, diag_sqrt_mul_diag_sqrt hμ,
        neg_smul, ← sub_eq_add_neg]
    have h2 : 1 - s • corrScaledSymMatrix μ lam =
        1 + ((-s) • (D * corrExpCorrMatrix lam)) * D := by
      rw [Matrix.smul_mul, corrScaledSymMatrix_def, neg_smul, ← sub_eq_add_neg]
    rw [h1, h2, Matrix.det_one_add_mul_comm]
  rw [hcomm]
  let U : Matrix (Fin M) (Fin M) ℝ := (hS.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  have hd_spec : Matrix.diagonal (RCLike.ofReal (K := ℝ) ∘ hS.eigenvalues) =
      Matrix.diagonal (corrSumEigenvalue μ lam) := by
    ext i j; simp [Matrix.diagonal_apply, corrSumEigenvalue_def]
  have hspec : corrScaledSymMatrix μ lam =
      U * Matrix.diagonal (corrSumEigenvalue μ lam) * star U := by
    have hs := hS.spectral_theorem
    rw [conjStarAlgAut_apply, hd_spec] at hs
    exact hs
  have hU_unit : U * star U = 1 := by simp [U]
  have hU_det : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, hU_unit, Matrix.det_one]
  have hfac : 1 - s • corrScaledSymMatrix μ lam =
      U * Matrix.diagonal (fun k ↦ 1 - s * corrSumEigenvalue μ lam k) * star U := by
    rw [hspec]
    calc 1 - s • (U * Matrix.diagonal (corrSumEigenvalue μ lam) * star U)
        = U * 1 * star U -
            (U * (s • Matrix.diagonal (corrSumEigenvalue μ lam))) * star U := by
            rw [Matrix.mul_one, hU_unit, ← smul_mul_assoc, ← mul_smul_comm]
      _ = U * (1 - Matrix.diagonal (fun k ↦ s * corrSumEigenvalue μ lam k)) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.diagonal_smul]; rfl
      _ = U * Matrix.diagonal (fun k ↦ 1 - s * corrSumEigenvalue μ lam k) * star U := by
            congr 2; ext i j
            simp [Matrix.one_apply, Matrix.diagonal_apply]
            split_ifs <;> ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hU_det, one_mul, Matrix.det_diagonal]

private lemma det_diagonal_add_vecMulVec_local {M : ℕ} (d u v : Fin M → ℝ) (hd : ∀ k, d k ≠ 0) :
    (Matrix.diagonal d + Matrix.vecMulVec u v).det =
      (∏ k : Fin M, d k) * (1 + ∑ k : Fin M, v k * (u k / d k)) := by
  have hfac : Matrix.diagonal d + Matrix.vecMulVec u v =
      Matrix.diagonal d *
        (1 + Matrix.replicateCol Unit (fun k ↦ u k / d k) * Matrix.replicateRow Unit v) := by
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
    simp only [Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton, mul_add]
    split_ifs with hij
    · subst hij; simp [mul_one, ← mul_assoc, mul_div_cancel₀ _ (hd _)]
    · simp [mul_zero, ← mul_assoc, mul_div_cancel₀ _ (hd i)]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct]

private lemma det_one_sub_smul_diagonal_mul_corrExpCorrMatrix_eq_mgf_denom {M : ℕ}
    {μ lam : Fin M → ℝ} {s : ℝ} (hs1 : ∀ k, 1 - s * μ k * (1 - lam k ^ 2) ≠ 0) :
    (1 - s • (Matrix.diagonal μ * corrExpCorrMatrix lam)).det =
      (∏ k : Fin M, (1 - s * μ k * (1 - lam k ^ 2))) *
        (1 - ∑ k : Fin M, (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2))) := by
  have hmat : 1 - s • (Matrix.diagonal μ * corrExpCorrMatrix lam) =
      Matrix.diagonal (fun k ↦ 1 - s * μ k * (1 - lam k ^ 2)) +
        Matrix.vecMulVec (fun k ↦ (-s * μ k) * |lam k|) (fun k ↦ |lam k|) := by
    rw [corrExpCorrMatrix_eq_diagonal_add, Matrix.mul_add, smul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.vecMulVec_apply]
    split_ifs with h
    · subst h; ring
    · ring
  rw [hmat, det_diagonal_add_vecMulVec_local _ _ _ hs1]
  congr 1
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnum : |lam k| * ((-s * μ k) * |lam k|) = -(s * μ k * lam k ^ 2) := by
    calc |lam k| * ((-s * μ k) * |lam k|) = (-s * μ k) * (|lam k| * |lam k|) := by ring
      _ = (-s * μ k) * lam k ^ 2 := by rw [← sq, sq_abs]
      _ = -(s * μ k * lam k ^ 2) := by ring
  calc |lam k| * (-s * μ k * |lam k| / (1 - s * μ k * (1 - lam k ^ 2)))
      = (|lam k| * ((-s * μ k) * |lam k|)) / (1 - s * μ k * (1 - lam k ^ 2)) := by ring
    _ = -(s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2)) := by rw [hnum]
    _ = -(s * μ k * lam k ^ 2 / (1 - s * μ k * (1 - lam k ^ 2))) := neg_div _ _

/-- Product scaling identity for `corrSumEigenvalue` under positive scaling `0 ≤ c`:
`∏ k, corrSumEigenvalue (c * μ) lam k = c ^ M * ∏ k, corrSumEigenvalue μ lam k`. -/
theorem prod_corrSumEigenvalue_smul {M : ℕ} {c : ℝ} (hc : 0 ≤ c) {μ lam : Fin M → ℝ}
    (hμ : ∀ k, 0 ≤ μ k) :
    ∏ k : Fin M, corrSumEigenvalue (fun j ↦ c * μ j) lam k =
      c ^ M * ∏ k : Fin M, corrSumEigenvalue μ lam k := by
  have hmat : Matrix.diagonal (fun j ↦ c * μ j) * corrExpCorrMatrix lam =
      c • (Matrix.diagonal μ * corrExpCorrMatrix lam) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [prod_corrSumEigenvalue_eq_det (fun k ↦ mul_nonneg hc (hμ k)),
    prod_corrSumEigenvalue_eq_det hμ, hmat, Matrix.det_smul, Fintype.card_fin]

/-- Inverse-sum scaling identity for `corrSumEigenvalue` under strict positive scaling `0 < c`:
`∑ k, (corrSumEigenvalue (c * μ) lam k)⁻¹ = c⁻¹ * ∑ k, (corrSumEigenvalue μ lam k)⁻¹`. -/
theorem sum_inv_corrSumEigenvalue_smul {M : ℕ} {c : ℝ} (hc : 0 < c) {μ lam : Fin M → ℝ} :
    ∑ k : Fin M, (corrSumEigenvalue (fun j ↦ c * μ j) lam k)⁻¹ =
      c⁻¹ * ∑ k : Fin M, (corrSumEigenvalue μ lam k)⁻¹ := by
  let hS := corrScaledSymMatrix_isHermitian μ lam
  let hcS := corrScaledSymMatrix_isHermitian (fun j ↦ c * μ j) lam
  let U : Matrix (Fin M) (Fin M) ℝ := (hS.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  have hU_char : (corrScaledSymMatrix (fun j ↦ c * μ j) lam).charpoly =
      ∏ k : Fin M, (Polynomial.X - Polynomial.C (c * corrSumEigenvalue μ lam k)) := by
    have hd_spec : Matrix.diagonal (RCLike.ofReal (K := ℝ) ∘ hS.eigenvalues) =
        Matrix.diagonal (corrSumEigenvalue μ lam) := by
      ext i j; simp [Matrix.diagonal_apply, corrSumEigenvalue_def]
    have hsm : corrScaledSymMatrix (fun j ↦ c * μ j) lam =
        conjStarAlgAut ℝ _ hS.eigenvectorUnitary
          (Matrix.diagonal (fun k ↦ c * corrSumEigenvalue μ lam k)) := by
      rw [corrScaledSymMatrix_smul hc.le, conjStarAlgAut_apply]
      calc c • corrScaledSymMatrix μ lam
          = c • (U * Matrix.diagonal (corrSumEigenvalue μ lam) * star U) := by
              have hs := hS.spectral_theorem
              rw [conjStarAlgAut_apply, hd_spec] at hs
              rw [hs]
        _ = U * (c • Matrix.diagonal (corrSumEigenvalue μ lam)) * star U := by
              rw [← smul_mul_assoc, ← mul_smul_comm]
        _ = U * Matrix.diagonal (fun k ↦ c * corrSumEigenvalue μ lam k) * star U := by
              rw [← Matrix.diagonal_smul]; rfl
    rw [hsm, conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp only [coe_star_mul_self, Matrix.one_mul]
    rw [Matrix.charpoly_diagonal]
  have hroots : Multiset.map (corrSumEigenvalue (fun j ↦ c * μ j) lam) Finset.univ.val =
      Multiset.map (fun k ↦ c * corrSumEigenvalue μ lam k) Finset.univ.val := by
    have h1 := hcS.roots_charpoly_eq_eigenvalues
    have h2 : (corrScaledSymMatrix (fun j ↦ c * μ j) lam).charpoly.roots =
        Multiset.map (fun k ↦ c * corrSumEigenvalue μ lam k) Finset.univ.val := by
      rw [hU_char, Polynomial.roots_prod]
      · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _
    have h3 : Multiset.map (RCLike.ofReal (K := ℝ) ∘ hcS.eigenvalues) Finset.univ.val =
        Multiset.map (fun k ↦ c * corrSumEigenvalue μ lam k) Finset.univ.val := by
      rw [← h1, h2]
    simpa [corrSumEigenvalue_def, RCLike.ofReal_real_eq_id] using h3
  have hsum := congrArg (fun ms : Multiset ℝ ↦ (ms.map (·⁻¹)).sum) hroots
  simp only [Multiset.map_map, Function.comp_def] at hsum
  change ∑ k : Fin M, (corrSumEigenvalue (fun j ↦ c * μ j) lam k)⁻¹ =
      ∑ k : Fin M, (c * corrSumEigenvalue μ lam k)⁻¹ at hsum
  calc ∑ k : Fin M, (corrSumEigenvalue (fun j ↦ c * μ j) lam k)⁻¹
      = ∑ k : Fin M, (c * corrSumEigenvalue μ lam k)⁻¹ := hsum
    _ = ∑ k : Fin M, c⁻¹ * (corrSumEigenvalue μ lam k)⁻¹ :=
          Finset.sum_congr rfl fun k _ ↦ mul_inv _ _
    _ = c⁻¹ * ∑ k : Fin M, (corrSumEigenvalue μ lam k)⁻¹ := by rw [← Finset.mul_sum]

end SpectralAndDeterminant

/-! ### 3. Kalyani–Karthik Exponential-Sum Law and Closed-Form CDF -/

section ExponentialSumLaw

private lemma one_sub_sq_pos {l : ℝ} (hl : |l| < 1) : 0 < 1 - l ^ 2 := by
  rw [← sq_abs l]; nlinarith [abs_nonneg l]

/-- **Kalyani–Karthik exponential-sum identity**: for `∀ k, 0 < μ k` and `∀ k, |lam k| < 1`,
the pushforward of `corrExpMeasure μ lam` along the coordinate sum `x ↦ ∑ k, x k` equals
`expSumMeasure (corrSumEigenvalue μ lam)`, the law of a sum of independent exponential random
variables with scales `corrSumEigenvalue μ lam k`. -/
theorem map_sum_corrExpMeasure_eq_expSumMeasure {M : ℕ} {μ lam : Fin M → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) :
    (corrExpMeasure μ lam).map (fun x : Fin M → ℝ ↦ ∑ k : Fin M, x k) =
      expSumMeasure (corrSumEigenvalue μ lam) := by
  let S : (Fin M → ℝ) → ℝ := fun x ↦ ∑ k : Fin M, x k
  have hS_meas : Measurable S := Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  let δ := corrSumEigenvalue μ lam
  have hδ : ∀ k, 0 < δ k := corrSumEigenvalue_pos hμ hlam
  let μSum := (corrExpMeasure μ lam).map S
  let νSum := expSumMeasure δ
  let _ : IsProbabilityMeasure (corrExpMeasure μ lam) := isProbabilityMeasure_corrExpMeasure hμ hlam
  let _ : IsProbabilityMeasure μSum :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure νSum := isProbabilityMeasure_expSumMeasure hδ
  have hμ_nn : ∀ᵐ y ∂μSum, 0 ≤ y := by
    rw [ae_map_iff hS_meas.aemeasurable measurableSet_Ici]
    filter_upwards [ae_nonneg_corrExpMeasure μ lam] with x hx
    exact Finset.sum_nonneg fun k _ ↦ (hx k).le
  have hν_nn : ∀ᵐ y ∂νSum, 0 ≤ y := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [νSum, expSumMeasure_def, finiteGammaConv_zero]
    · have h0 : νSum (Set.Iic 0) = 0 := by
        dsimp only [νSum]; rw [expSumMeasure_def]
        exact finiteGammaConv_Iic_zero hM _ _
      rw [ae_iff, show {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 by ext y; simp]
      exact measure_mono_null Set.Iio_subset_Iic_self h0
  let coeNN : ℝ≥0 → ℝ := NNReal.toReal
  let toNN : ℝ → ℝ≥0 := Real.toNNReal
  have hcoe_meas : Measurable coeNN := NNReal.continuous_coe.measurable
  have htoNN_meas : Measurable toNN := continuous_real_toNNReal.measurable
  have hback_μ : (μSum.map toNN).map coeNN = μSum := by
    dsimp only [coeNN, toNN]
    rw [Measure.map_map hcoe_meas htoNN_meas]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hμ_nn] with y hy
    exact Real.coe_toNNReal y hy
  have hback_ν : (νSum.map toNN).map coeNN = νSum := by
    dsimp only [coeNN, toNN]
    rw [Measure.map_map hcoe_meas htoNN_meas]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hν_nn] with y hy
    exact Real.coe_toNNReal y hy
  have hlap : μSum.map toNN = νSum.map toNN := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hexp_meas : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ))) (μSum.map toNN) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
    have hexp_meas_ν :
        AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ))) (νSum.map toNN) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
    rw [integral_map htoNN_meas.aemeasurable hexp_meas,
      integral_map htoNN_meas.aemeasurable hexp_meas_ν]
    have hL : ∫ y : ℝ, Real.exp (-t * ((toNN y : ℝ≥0) : ℝ)) ∂μSum =
        ∏ k : Fin M, (1 + t * δ k)⁻¹ := by
      have hcongr_μ : (fun y : ℝ ↦ Real.exp (-t * ((toNN y : ℝ≥0) : ℝ))) =ᵐ[μSum]
          fun y : ℝ ↦ Real.exp ((-t) * y) := by
        filter_upwards [hμ_nn] with y hy
        rw [Real.coe_toNNReal y hy, neg_mul]
      rw [integral_congr_ae hcongr_μ,
        integral_map hS_meas.aemeasurable (by fun_prop : AEStronglyMeasurable _ _)]
      have hs1 : ∀ k, (-t) * (μ k * (1 - lam k ^ 2)) < 1 := fun k ↦ by
        have hpos : 0 ≤ t * (μ k * (1 - lam k ^ 2)) :=
          mul_nonneg ht (mul_nonneg (hμ k).le (one_sub_sq_pos (hlam k)).le)
        linarith
      have hs2 : ∑ k : Fin M,
          ((-t) * μ k * lam k ^ 2) / (1 - (-t) * μ k * (1 - lam k ^ 2)) < 1 := by
        have hle0 : ∑ k : Fin M, ((-t) * μ k * lam k ^ 2) /
            (1 - (-t) * μ k * (1 - lam k ^ 2)) ≤ 0 :=
          Finset.sum_nonpos fun k _ ↦ by
            have hden : 0 < 1 - (-t) * μ k * (1 - lam k ^ 2) := by
              have h1 := hs1 k; linarith [mul_assoc (-t) (μ k) (1 - lam k ^ 2)]
            have hnum : (-t) * μ k * lam k ^ 2 ≤ 0 := by
              rw [neg_mul, neg_mul, neg_nonpos]
              exact mul_nonneg (mul_nonneg ht (hμ k).le) (sq_nonneg _)
            exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
        linarith
      have hmgf := mgf_sum_corrExpMeasure hμ hlam hs1 hs2
      rw [mgf] at hmgf
      have hs1_ne : ∀ k, 1 - (-t) * μ k * (1 - lam k ^ 2) ≠ 0 := fun k ↦ by
        have h1 := hs1 k; linarith [mul_assoc (-t) (μ k) (1 - lam k ^ 2)]
      have hdet1 :=
        det_one_sub_smul_diagonal_mul_corrExpCorrMatrix_eq_mgf_denom (lam := lam) hs1_ne
      have hdet2 :=
        det_one_sub_smul_diagonal_mul_corrExpCorrMatrix (lam := lam) (fun k ↦ (hμ k).le) (-t)
      rw [hmgf, ← hdet1, hdet2, Finset.prod_inv_distrib]
      congr 1
      exact Finset.prod_congr rfl fun k _ ↦ by ring
    have hR : ∫ y : ℝ, Real.exp (-t * ((toNN y : ℝ≥0) : ℝ)) ∂νSum =
        ∏ k : Fin M, (1 + t * δ k)⁻¹ := by
      have hcongr_ν : (fun y : ℝ ↦ Real.exp (-t * ((toNN y : ℝ≥0) : ℝ))) =ᵐ[νSum]
          fun y : ℝ ↦ Real.exp (-(t * y)) := by
        filter_upwards [hν_nn] with y hy
        rw [Real.coe_toNNReal y hy, neg_mul]
      rw [integral_congr_ae hcongr_ν, show νSum = finiteGammaConv M (fun _ ↦ 1)
          (fun i ↦ if hi : i < M then δ ⟨i, hi⟩ else 1) from expSumMeasure_def δ]
      let δ' : ℕ → ℝ := fun i ↦ if hi : i < M then δ ⟨i, hi⟩ else 1
      have hδ' : ∀ i, 0 < δ' i := fun i ↦ by
        dsimp only [δ']; split_ifs with hi
        · exact hδ ⟨i, hi⟩
        · exact one_pos
      have hlam_t : ∀ i ∈ Finset.range M, -(δ' i)⁻¹ < t := fun i _ ↦
        (neg_lt_zero.mpr (inv_pos.mpr (hδ' i))).trans_le ht
      rw [laplace_finiteGammaConv M (fun _ ↦ one_pos) hδ' hlam_t,
        ← Fin.prod_univ_eq_prod_range _ M]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [δ', k.isLt, ↓reduceDIte, rpow_neg_one]
    rw [hL, hR]
  change μSum = νSum
  rw [← hback_μ, hlap, hback_ν]

/-- **Kalyani–Karthik closed-form CDF** of the correlated exponential sum: for `0 < M`,
`∀ k, 0 < μ k`, `∀ k, |lam k| < 1`, and `y ≥ 0`,
`cdf ((corrExpMeasure μ lam).map (fun x ↦ ∑ k, x k)) y =`
`(y ^ M / ((Matrix.diagonal μ * corrExpCorrMatrix lam).det * M!)) *`
`Φ₂^(M)(1, …, 1; M + 1; -y / δ)`. -/
theorem cdf_sum_corrExpMeasure_eq_lauricellaPhi2 {M : ℕ} (hM : 0 < M) {μ lam : Fin M → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) {y : ℝ} (hy : 0 ≤ y) :
    cdf ((corrExpMeasure μ lam).map (fun x : Fin M → ℝ ↦ ∑ k : Fin M, x k)) y =
      (y ^ M / ((Matrix.diagonal μ * corrExpCorrMatrix lam).det * (M ! : ℝ))) *
        Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
          (fun k : Fin M ↦ -(y / corrSumEigenvalue μ lam k)) := by
  rw [map_sum_corrExpMeasure_eq_expSumMeasure hμ hlam,
    cdf_expSumMeasure_eq_lauricellaPhi2 hM (corrSumEigenvalue_pos hμ hlam) hy,
    prod_corrSumEigenvalue_eq_det (fun k ↦ (hμ k).le)]

/-- **Kalyani–Karthik Theorem 1** (measure-level open-ray form): for `0 < M`, `∀ k, 0 < μ k`,
`∀ k, |lam k| < 1`, and `y ≥ 0`,
`(corrExpMeasure μ lam).real {x | ∑ k, x k < y} =`
`(y ^ M / ((Matrix.diagonal μ * corrExpCorrMatrix lam).det * M!)) *`
`Φ₂^(M)(1, …, 1; M + 1; -y / δ)`. -/
theorem corrExpMeasure_real_sum_lt_eq_lauricellaPhi2 {M : ℕ} (hM : 0 < M) {μ lam : Fin M → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) {y : ℝ} (hy : 0 ≤ y) :
    (corrExpMeasure μ lam).real {x : Fin M → ℝ | ∑ k : Fin M, x k < y} =
      (y ^ M / ((Matrix.diagonal μ * corrExpCorrMatrix lam).det * (M ! : ℝ))) *
        Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
          (fun k : Fin M ↦ -(y / corrSumEigenvalue μ lam k)) := by
  have hS_meas : Measurable (fun x : Fin M → ℝ ↦ ∑ k : Fin M, x k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  rw [show {x : Fin M → ℝ | ∑ k : Fin M, x k < y} =
      (fun x : Fin M → ℝ ↦ ∑ k : Fin M, x k) ⁻¹' Set.Iio y by ext x; simp,
    measureReal_def, ← Measure.map_apply hS_meas measurableSet_Iio, ← measureReal_def,
    map_sum_corrExpMeasure_eq_expSumMeasure hμ hlam,
    measureReal_Iio_expSumMeasure_eq_cdf hM (corrSumEigenvalue_pos hμ hlam) y,
    cdf_expSumMeasure_eq_lauricellaPhi2 hM (corrSumEigenvalue_pos hμ hlam) hy,
    prod_corrSumEigenvalue_eq_det (fun k ↦ (hμ k).le)]

end ExponentialSumLaw

/-! ### 4. Zero-Correlation Reduction and Non-Vacuity / Sharpness Witnesses -/

section Witnesses

/-- At zero correlation `lam = 0`, `corrExpCorrMatrix 0 = 1`,
`corrScaledSymMatrix μ 0 = diagonal μ`, and the correlated sum law reduces to `expSumMeasure μ`. -/
theorem map_sum_corrExpMeasure_zero_lam {M : ℕ} {μ : Fin M → ℝ} (hμ : ∀ k, 0 < μ k) :
    (corrExpMeasure μ 0).map (fun x : Fin M → ℝ ↦ ∑ k : Fin M, x k) = expSumMeasure μ := by
  have hlam : ∀ k : Fin M, |(0 : Fin M → ℝ) k| < 1 := fun _ ↦ by simp
  have hE0 : corrExpCorrMatrix (0 : Fin M → ℝ) = 1 := by
    ext i j; simp [corrExpCorrMatrix_apply, Matrix.one_apply]
  have hlap : ∀ t : ℝ, 0 ≤ t →
      ∏ k : Fin M, (1 + t * corrSumEigenvalue μ 0 k)⁻¹ = ∏ k : Fin M, (1 + t * μ k)⁻¹ := by
    intro t ht
    have h1 := det_one_sub_smul_diagonal_mul_corrExpCorrMatrix (lam := (0 : Fin M → ℝ))
      (fun k ↦ (hμ k).le) (-t)
    rw [hE0, Matrix.mul_one] at h1
    have h2 : (1 - (-t) • Matrix.diagonal μ).det = ∏ k : Fin M, (1 + t * μ k) := by
      rw [neg_smul, sub_neg_eq_add, show 1 + t • Matrix.diagonal μ =
        Matrix.diagonal (fun k ↦ 1 + t * μ k) by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp]
      exact Matrix.det_diagonal
    have hprod : ∏ k : Fin M, (1 + t * corrSumEigenvalue μ 0 k) = ∏ k : Fin M, (1 + t * μ k) := by
      calc ∏ k : Fin M, (1 + t * corrSumEigenvalue μ 0 k)
          = ∏ k : Fin M, (1 - (-t) * corrSumEigenvalue μ 0 k) :=
              Finset.prod_congr rfl fun k _ ↦ by ring
        _ = (1 - (-t) • Matrix.diagonal μ).det := h1.symm
        _ = ∏ k : Fin M, (1 + t * μ k) := h2
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, hprod]
  let _ : IsProbabilityMeasure (corrExpMeasure μ 0) := isProbabilityMeasure_corrExpMeasure hμ hlam
  let _ : IsProbabilityMeasure (expSumMeasure (corrSumEigenvalue μ 0)) :=
    isProbabilityMeasure_expSumMeasure (corrSumEigenvalue_pos hμ hlam)
  let _ : IsProbabilityMeasure (expSumMeasure μ) := isProbabilityMeasure_expSumMeasure hμ
  rw [map_sum_corrExpMeasure_eq_expSumMeasure hμ hlam]
  have hν1_nn : ∀ᵐ y ∂expSumMeasure (corrSumEigenvalue μ 0), 0 ≤ y := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [expSumMeasure_def, finiteGammaConv_zero]
    · rw [ae_iff, show {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 by ext y; simp]
      exact measure_mono_null Set.Iio_subset_Iic_self
        (by rw [expSumMeasure_def]; exact finiteGammaConv_Iic_zero hM _ _)
  have hν2_nn : ∀ᵐ y ∂expSumMeasure μ, 0 ≤ y := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [expSumMeasure_def, finiteGammaConv_zero]
    · rw [ae_iff, show {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 by ext y; simp]
      exact measure_mono_null Set.Iio_subset_Iic_self
        (by rw [expSumMeasure_def]; exact finiteGammaConv_Iic_zero hM _ _)
  let coeNN : ℝ≥0 → ℝ := NNReal.toReal
  let toNN : ℝ → ℝ≥0 := Real.toNNReal
  have hback1 : ((expSumMeasure (corrSumEigenvalue μ 0)).map toNN).map coeNN =
      expSumMeasure (corrSumEigenvalue μ 0) := by
    dsimp only [coeNN, toNN]
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    exact (Measure.map_congr (by filter_upwards [hν1_nn] with y hy; exact Real.coe_toNNReal y hy)
      ).trans Measure.map_id
  have hback2 : ((expSumMeasure μ).map toNN).map coeNN = expSumMeasure μ := by
    dsimp only [coeNN, toNN]
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    exact (Measure.map_congr (by filter_upwards [hν2_nn] with y hy; exact Real.coe_toNNReal y hy)
      ).trans Measure.map_id
  have hmap_eq : (expSumMeasure (corrSumEigenvalue μ 0)).map toNN = (expSumMeasure μ).map toNN := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hm1 : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ)))
        ((expSumMeasure (corrSumEigenvalue μ 0)).map toNN) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ)))
        ((expSumMeasure μ).map toNN) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hm1,
      integral_map continuous_real_toNNReal.measurable.aemeasurable hm2]
    have hcongr1 : (fun y : ℝ ↦ Real.exp (-t * ((toNN y : ℝ≥0) : ℝ))) =ᵐ[
        expSumMeasure (corrSumEigenvalue μ 0)] fun y ↦ Real.exp (-(t * y)) := by
      filter_upwards [hν1_nn] with y hy; rw [Real.coe_toNNReal y hy, neg_mul]
    have hcongr2 : (fun y : ℝ ↦ Real.exp (-t * ((toNN y : ℝ≥0) : ℝ))) =ᵐ[
        expSumMeasure μ] fun y ↦ Real.exp (-(t * y)) := by
      filter_upwards [hν2_nn] with y hy; rw [Real.coe_toNNReal y hy, neg_mul]
    let δ' : ℕ → ℝ := fun i ↦ if hi : i < M then corrSumEigenvalue μ 0 ⟨i, hi⟩ else 1
    let μ' : ℕ → ℝ := fun i ↦ if hi : i < M then μ ⟨i, hi⟩ else 1
    have hδ' : ∀ i, 0 < δ' i := fun i ↦ by
      dsimp only [δ']; split_ifs with hi
      · exact corrSumEigenvalue_pos hμ hlam ⟨i, hi⟩
      · exact one_pos
    have hμ' : ∀ i, 0 < μ' i := fun i ↦ by
      dsimp only [μ']; split_ifs with hi
      · exact hμ ⟨i, hi⟩
      · exact one_pos
    rw [integral_congr_ae hcongr1, integral_congr_ae hcongr2,
      expSumMeasure_def, expSumMeasure_def,
      laplace_finiteGammaConv M (fun _ ↦ one_pos) hδ'
        (fun i _ ↦ (neg_lt_zero.mpr (inv_pos.mpr (hδ' i))).trans_le ht),
      laplace_finiteGammaConv M (fun _ ↦ one_pos) hμ'
        (fun i _ ↦ (neg_lt_zero.mpr (inv_pos.mpr (hμ' i))).trans_le ht),
      ← Fin.prod_univ_eq_prod_range _ M, ← Fin.prod_univ_eq_prod_range _ M]
    calc ∏ k : Fin M, (1 + t * δ' k) ^ (-(1 : ℝ))
        = ∏ k : Fin M, (1 + t * corrSumEigenvalue μ 0 k)⁻¹ :=
            Finset.prod_congr rfl fun k _ ↦ by simp [δ', k.isLt, rpow_neg_one]
      _ = ∏ k : Fin M, (1 + t * μ k)⁻¹ := hlap t ht
      _ = ∏ k : Fin M, (1 + t * μ' k) ^ (-(1 : ℝ)) :=
            Finset.prod_congr rfl fun k _ ↦ by simp [μ', k.isLt, rpow_neg_one]
  rw [← hback1, hmap_eq, hback2]

/-- Joint non-vacuity witness: there exists a non-independent `M = 2` correlated exponential
instance (`μ = 1, lam = 1/2`) whose correlation matrix `corrExpCorrMatrix lam` and symmetrized
matrix `corrScaledSymMatrix μ lam` are positive definite with positive `det` and strictly positive
closed-form sum CDF at `y = 1`. -/
theorem exists_corrExpSum_lauricellaPhi2 :
    ∃ μ lam : Fin 2 → ℝ,
      (∀ k, 0 < μ k) ∧ (∀ k, |lam k| < 1) ∧
      (corrExpCorrMatrix lam).PosDef ∧
      0 < (Matrix.diagonal μ * corrExpCorrMatrix lam).det ∧
      0 < (corrExpMeasure μ lam).real {x : Fin 2 → ℝ | ∑ k : Fin 2, x k < 1} := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1 / 2, fun _ ↦ one_pos, fun _ ↦ by norm_num,
    corrExpCorrMatrix_posDef fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [← prod_corrSumEigenvalue_eq_det (fun _ ↦ zero_le_one)]
    exact Finset.prod_pos fun k _ ↦ corrSumEigenvalue_pos (fun _ ↦ one_pos)
      (fun _ ↦ by norm_num) k
  · rw [corrExpMeasure_real_sum_lt_eq_lauricellaPhi2 zero_lt_two (fun _ ↦ one_pos)
      (fun _ ↦ by norm_num) zero_le_one,
      ← cdf_sum_corrExpMeasure_eq_lauricellaPhi2 zero_lt_two (fun _ ↦ one_pos)
        (fun _ ↦ by norm_num) zero_le_one,
      map_sum_corrExpMeasure_eq_expSumMeasure (fun _ ↦ one_pos) (fun _ ↦ by norm_num)]
    exact cdf_expSumMeasure_pos zero_lt_two (corrSumEigenvalue_pos (fun _ ↦ one_pos)
      (fun _ ↦ by norm_num)) one_pos

/-- Sharpness boundary witness: at full correlation `lam = fun _ ↦ 1` in dimension `M = 2`,
`corrExpCorrMatrix lam` has rank `1` and fails to be positive definite. -/
theorem not_posDef_corrExpCorrMatrix_const_one :
    ¬ (corrExpCorrMatrix (fun _ : Fin 2 ↦ (1 : ℝ))).PosDef := by
  intro hpos
  let x : Fin 2 → ℝ := ![1, -1]
  have hx : x ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [x] at h
  have hdot := hpos.dotProduct_mulVec_pos hx
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, corrExpCorrMatrix_apply, x] at hdot

end Witnesses

end ProbabilityTheory

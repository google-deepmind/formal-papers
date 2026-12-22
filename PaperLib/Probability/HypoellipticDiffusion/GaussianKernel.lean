module

public import PaperLib.Probability.HypoellipticDiffusion.DynkinSemigroup
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multivariate Gaussian Kernels, Change of Variables, and Derivative Bounds

This module develops the multivariate nondegenerate Gaussian density `gaussDensity m C y` for
positive-definite covariance matrices `C`, establishes the master affine change-of-variables formula
relating `gaussDensity m C` to `gaussianRefMeasure ι 1`, and proves explicit first/second
derivative formulas together with uniform and polynomially weighted `iteratedFDeriv` bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology
open scoped NNReal ENNReal ContDiff Matrix BigOperators

namespace ProbabilityTheory

/-! ### Section 1: Positive-Definite Matrix Factorization and Spectral Bounds -/

section PosDefSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Square-root factor `A = U * diag(√λ)` of a real positive-definite matrix `C`, satisfying
`A * Aᵀ = C`. -/
def posDefFactor {C : Matrix ι ι ℝ} (hC : C.PosDef) : Matrix ι ι ℝ :=
  (hC.1.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun i ↦ Real.sqrt (hC.1.eigenvalues i))

lemma posDefFactor_def {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    posDefFactor hC = (hC.1.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i ↦ Real.sqrt (hC.1.eigenvalues i)) := rfl

private lemma eigenvectorUnitary_mul_transpose {C : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    (hC.eigenvectorUnitary : Matrix ι ι ℝ) * (hC.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hC.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma eigenvectorUnitary_transpose_mul {C : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    (hC.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hC.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hC.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma spectral_decomp_real {C : Matrix ι ι ℝ} (hC : C.IsHermitian) :
    C = (hC.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hC.eigenvalues *
      (hC.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have h := hC.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at h
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id] using h

lemma posDef_inv_spectral_decomp {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    C⁻¹ = (hC.1.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹) *
      (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  set U : Matrix ι ι ℝ := (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU1 : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hC.1
  have hU2 : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hC.1
  refine Matrix.inv_eq_right_inv ?_
  calc C * (U * Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹) * Uᵀ)
      = (U * Matrix.diagonal hC.1.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹) * Uᵀ) := by
        rw [← spectral_decomp_real hC.1]
    _ = U * Matrix.diagonal hC.1.eigenvalues * (Uᵀ * U) *
          Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal hC.1.eigenvalues *
          Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹)) * Uᵀ := by
        rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * 1 * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        have h1 : (fun i ↦ hC.1.eigenvalues i * (hC.1.eigenvalues i)⁻¹) = fun _ ↦ 1 :=
          funext fun i ↦ mul_inv_cancel₀ (hC.eigenvalues_pos i).ne'
        rw [h1, Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, hU1]

lemma posDefFactor_mul_transpose {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    posDefFactor hC * (posDefFactor hC)ᵀ = C := by
  set U : Matrix ι ι ℝ := (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)
  set D := Matrix.diagonal (fun i ↦ Real.sqrt (hC.1.eigenvalues i))
  calc posDefFactor hC * (posDefFactor hC)ᵀ
      = (U * D) * (Dᵀ * Uᵀ) := by rw [posDefFactor_def, Matrix.transpose_mul]
    _ = U * (D * D) * Uᵀ := by
        rw [Matrix.diagonal_transpose]; simp only [D, Matrix.mul_assoc]
    _ = U * Matrix.diagonal hC.1.eigenvalues * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        have hsq : (fun i ↦ Real.sqrt (hC.1.eigenvalues i) * Real.sqrt (hC.1.eigenvalues i)) =
            hC.1.eigenvalues := funext fun i ↦ Real.mul_self_sqrt (hC.eigenvalues_pos i).le
        rw [hsq]
    _ = C := (spectral_decomp_real hC.1).symm

lemma posDefFactor_inv_eq {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    (posDefFactor hC)⁻¹ = Matrix.diagonal (fun i ↦ (Real.sqrt (hC.1.eigenvalues i))⁻¹) *
      (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  set U : Matrix ι ι ℝ := (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU1 : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hC.1
  refine Matrix.inv_eq_right_inv ?_
  calc posDefFactor hC *
          (Matrix.diagonal (fun i ↦ (Real.sqrt (hC.1.eigenvalues i))⁻¹) * Uᵀ)
      = U * (Matrix.diagonal (fun i ↦ Real.sqrt (hC.1.eigenvalues i)) *
          Matrix.diagonal (fun i ↦ (Real.sqrt (hC.1.eigenvalues i))⁻¹)) * Uᵀ := by
        rw [posDefFactor_def]; simp only [U, Matrix.mul_assoc]
    _ = U * 1 * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        have h1 : (fun i ↦ Real.sqrt (hC.1.eigenvalues i) *
            (Real.sqrt (hC.1.eigenvalues i))⁻¹) = fun _ ↦ 1 :=
          funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hC.eigenvalues_pos i)).ne'
        rw [h1, Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, hU1]

lemma posDefFactor_det_sq {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    (posDefFactor hC).det ^ 2 = C.det := by
  rw [sq]
  conv_lhs => rhs; rw [← Matrix.det_transpose (posDefFactor hC)]
  rw [← Matrix.det_mul, posDefFactor_mul_transpose]

lemma abs_posDefFactor_det {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    |(posDefFactor hC).det| = Real.sqrt C.det := by
  rw [← Real.sqrt_sq_eq_abs, posDefFactor_det_sq]

lemma posDefFactor_det_ne_zero {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    (posDefFactor hC).det ≠ 0 := by
  intro h0
  have := posDefFactor_det_sq hC
  rw [h0, zero_pow two_ne_zero] at this
  exact hC.det_pos.ne this

lemma posDefFactor_mul_inv {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    posDefFactor hC * (posDefFactor hC)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDefFactor_det_ne_zero hC))

lemma posDefFactor_inv_mul {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    (posDefFactor hC)⁻¹ * posDefFactor hC = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDefFactor_det_ne_zero hC))

lemma posDefFactor_transpose_mul_inv_mul {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    (posDefFactor hC)ᵀ * C⁻¹ * posDefFactor hC = 1 := by
  set A := posDefFactor hC
  have hmul : A * (Aᵀ * C⁻¹ * A) = A * 1 := by
    calc A * (Aᵀ * C⁻¹ * A) = (A * Aᵀ) * C⁻¹ * A := by simp only [Matrix.mul_assoc]
      _ = C * C⁻¹ * A := by rw [posDefFactor_mul_transpose]
      _ = 1 * A := by rw [Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')]
      _ = A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
  calc Aᵀ * C⁻¹ * A = 1 * (Aᵀ * C⁻¹ * A) := (Matrix.one_mul _).symm
    _ = A⁻¹ * A * (Aᵀ * C⁻¹ * A) := by rw [posDefFactor_inv_mul]
    _ = A⁻¹ * (A * (Aᵀ * C⁻¹ * A)) := by rw [Matrix.mul_assoc]
    _ = A⁻¹ * (A * 1) := by rw [hmul]
    _ = (A⁻¹ * A) * 1 := by rw [← Matrix.mul_assoc]
    _ = 1 := by rw [posDefFactor_inv_mul, Matrix.one_mul]

lemma dotProduct_inv_mulVec_posDefFactor {C : Matrix ι ι ℝ} (hC : C.PosDef) (z : ι → ℝ) :
    dotProduct ((posDefFactor hC).mulVec z) (C⁻¹.mulVec ((posDefFactor hC).mulVec z)) =
      dotProduct z z := by
  calc dotProduct ((posDefFactor hC).mulVec z) (C⁻¹.mulVec ((posDefFactor hC).mulVec z))
      = dotProduct z (((posDefFactor hC)ᵀ * C⁻¹ * posDefFactor hC).mulVec z) := by
        symm
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = dotProduct z z := by rw [posDefFactor_transpose_mul_inv_mul, Matrix.one_mulVec]

lemma dotProduct_posDefFactor_inv_mulVec {C : Matrix ι ι ℝ} (hC : C.PosDef) (v : ι → ℝ) :
    dotProduct ((posDefFactor hC)⁻¹.mulVec v) ((posDefFactor hC)⁻¹.mulVec v) =
      dotProduct v (C⁻¹.mulVec v) := by
  have hv : v = (posDefFactor hC).mulVec ((posDefFactor hC)⁻¹.mulVec v) := by
    rw [Matrix.mulVec_mulVec, posDefFactor_mul_inv, Matrix.one_mulVec]
  conv_rhs => rw [hv]
  exact (dotProduct_inv_mulVec_posDefFactor hC ((posDefFactor hC)⁻¹.mulVec v)).symm

omit [Fintype ι] [DecidableEq ι] in
private lemma posDef_transpose {C : Matrix ι ι ℝ} (hC : C.PosDef) : Cᵀ = C := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.1

private lemma posDef_inv_transpose {C : Matrix ι ι ℝ} (hC : C.PosDef) : (C⁻¹)ᵀ = C⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, posDef_transpose hC]

omit [DecidableEq ι] in
lemma minQuadForm_pos_of_posDef [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    0 < minQuadForm C := by
  obtain ⟨v, hv, hv_eq, _⟩ := exists_mem_unitSphere_minQuadForm C
  rw [← hv_eq]
  have hv_ne : v ≠ 0 := by
    intro h0; rw [mem_unitSphere_iff, h0, dotProduct_zero] at hv; exact zero_ne_one hv
  have hpos := hC.dotProduct_mulVec_pos hv_ne
  simpa [star_trivial] using hpos

lemma minQuadForm_le_eigenvalues [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.PosDef) (i : ι) :
    minQuadForm C ≤ hC.1.eigenvalues i := by
  let v : ι → ℝ := ⇑(hC.1.eigenvectorBasis i)
  have hv_unit : v ∈ unitSphere ι := by
    have hnorm := hC.1.eigenvectorBasis.orthonormal.1 i
    rw [mem_unitSphere_iff]
    have hsq : dotProduct v v = ‖hC.1.eigenvectorBasis i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, dotProduct, Real.norm_eq_abs, sq]
    rw [hsq, hnorm, one_pow]
  have heig : dotProduct v (C.mulVec v) = hC.1.eigenvalues i := by
    have h1 := hC.1.eigenvalues_eq i
    simpa [v, star_trivial, RCLike.re_to_real] using h1.symm
  rw [← heig]
  exact minQuadForm_le_of_mem_unitSphere C hv_unit

lemma minQuadForm_pow_le_det [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    (minQuadForm C) ^ Fintype.card ι ≤ C.det := by
  rw [hC.1.det_eq_prod_eigenvalues]
  calc (minQuadForm C) ^ Fintype.card ι
      = ∏ _i : ι, minQuadForm C := by simp [Finset.prod_const]
    _ ≤ ∏ i : ι, hC.1.eigenvalues i := Finset.prod_le_prod₀
        (fun _ _ ↦ (minQuadForm_pos_of_posDef hC).le)
        (fun i _ ↦ minQuadForm_le_eigenvalues hC i)

lemma eigenvalues_le_of_quad_le {C : Matrix ι ι ℝ} (hC : C.PosDef) {M : ℝ}
    (hM : ∀ v : ι → ℝ, dotProduct v (C.mulVec v) ≤ M * dotProduct v v) (i : ι) :
    hC.1.eigenvalues i ≤ M := by
  let v : ι → ℝ := ⇑(hC.1.eigenvectorBasis i)
  have hv_dot : dotProduct v v = 1 := by
    have hnorm := hC.1.eigenvectorBasis.orthonormal.1 i
    have hsq : dotProduct v v = ‖hC.1.eigenvectorBasis i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, Real.norm_eq_abs, sq]
    rw [hsq, hnorm, one_pow]
  have heig : dotProduct v (C.mulVec v) = hC.1.eigenvalues i := by
    have h1 := hC.1.eigenvalues_eq i
    simpa [v, star_trivial, RCLike.re_to_real] using h1.symm
  have hle := hM v
  rw [heig, hv_dot, mul_one] at hle
  exact hle

lemma det_le_pow_of_quad_le {C : Matrix ι ι ℝ} (hC : C.PosDef) {M : ℝ}
    (hM : ∀ v : ι → ℝ, dotProduct v (C.mulVec v) ≤ M * dotProduct v v) :
    C.det ≤ M ^ Fintype.card ι := by
  rw [hC.1.det_eq_prod_eigenvalues]
  calc ∏ i : ι, hC.1.eigenvalues i
      ≤ ∏ _i : ι, M := Finset.prod_le_prod₀ (fun i _ ↦ (hC.eigenvalues_pos i).le)
        (fun i _ ↦ eigenvalues_le_of_quad_le hC hM i)
    _ = M ^ Fintype.card ι := by simp [Finset.prod_const]

lemma dotProduct_eigenvectorUnitary_transpose_mulVec {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (v : ι → ℝ) :
    dotProduct ((hC.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec v)
      ((hC.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec v) = dotProduct v v := by
  set U : Matrix ι ι ℝ := (hC.eigenvectorUnitary : Matrix ι ι ℝ)
  calc dotProduct (Uᵀ.mulVec v) (Uᵀ.mulVec v)
      = dotProduct v ((U * Uᵀ).mulVec v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, dotProduct_comm]
    _ = dotProduct v v := by rw [eigenvectorUnitary_mul_transpose hC, Matrix.one_mulVec]

lemma dotProduct_inv_mulVec_le [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.PosDef) (v : ι → ℝ) :
    dotProduct v (C⁻¹.mulVec v) ≤ (minQuadForm C)⁻¹ * dotProduct v v := by
  set U : Matrix ι ι ℝ := (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)
  set w : ι → ℝ := Uᵀ.mulVec v
  have hquad : dotProduct v (C⁻¹.mulVec v) = ∑ i : ι, (hC.1.eigenvalues i)⁻¹ * (w i) ^ 2 := by
    rw [posDef_inv_spectral_decomp hC, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    change dotProduct w ((Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹)).mulVec w) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmin_pos : 0 < minQuadForm C := minQuadForm_pos_of_posDef hC
  rw [hquad, ← dotProduct_eigenvectorUnitary_transpose_mulVec hC.1 v]
  change ∑ i : ι, (hC.1.eigenvalues i)⁻¹ * (w i) ^ 2 ≤ (minQuadForm C)⁻¹ * dotProduct w w
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hmin_pos (minQuadForm_le_eigenvalues hC i))
    (sq_nonneg _)

lemma inv_mul_dotProduct_le_dotProduct_inv_mulVec {C : Matrix ι ι ℝ} (hC : C.PosDef) {M : ℝ}
    (hM : ∀ v : ι → ℝ, dotProduct v (C.mulVec v) ≤ M * dotProduct v v) (v : ι → ℝ) :
    M⁻¹ * dotProduct v v ≤ dotProduct v (C⁻¹.mulVec v) := by
  set U : Matrix ι ι ℝ := (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)
  set w : ι → ℝ := Uᵀ.mulVec v
  have hquad : dotProduct v (C⁻¹.mulVec v) = ∑ i : ι, (hC.1.eigenvalues i)⁻¹ * (w i) ^ 2 := by
    rw [posDef_inv_spectral_decomp hC, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    change dotProduct w ((Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹)).mulVec w) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad, ← dotProduct_eigenvectorUnitary_transpose_mulVec hC.1 v]
  change M⁻¹ * dotProduct w w ≤ ∑ i : ι, (hC.1.eigenvalues i)⁻¹ * (w i) ^ 2
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (hC.eigenvalues_pos i) (eigenvalues_le_of_quad_le hC hM i)) (sq_nonneg _)

lemma dotProduct_inv_mulVec_self_le [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.PosDef) (v : ι → ℝ) :
    dotProduct (C⁻¹.mulVec v) (C⁻¹.mulVec v) ≤ (minQuadForm C)⁻¹ ^ 2 * dotProduct v v := by
  set U : Matrix ι ι ℝ := (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)
  set w : ι → ℝ := Uᵀ.mulVec v
  have hU2 : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hC.1
  have hsq : dotProduct (C⁻¹.mulVec v) (C⁻¹.mulVec v) =
      ∑ i : ι, (hC.1.eigenvalues i)⁻¹ ^ 2 * (w i) ^ 2 := by
    have hmul : C⁻¹ * C⁻¹ = U * Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹ ^ 2) * Uᵀ := by
      calc C⁻¹ * C⁻¹
          = (U * Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹) * Uᵀ) *
              (U * Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹) * Uᵀ) := by
            rw [posDef_inv_spectral_decomp hC]
        _ = U * Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹) * (Uᵀ * U) *
              Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹) *
              Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹)) * Uᵀ := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹ ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hsqf : (fun i ↦ (hC.1.eigenvalues i)⁻¹ * (hC.1.eigenvalues i)⁻¹) =
                fun i ↦ (hC.1.eigenvalues i)⁻¹ ^ 2 := funext fun i ↦ (sq _).symm
            rw [hsqf]
    calc dotProduct (C⁻¹.mulVec v) (C⁻¹.mulVec v)
        = dotProduct v ((C⁻¹ * C⁻¹).mulVec v) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, posDef_inv_transpose hC,
            Matrix.mulVec_mulVec, dotProduct_comm]
      _ = dotProduct w ((Matrix.diagonal (fun i ↦ (hC.1.eigenvalues i)⁻¹ ^ 2)).mulVec w) := by
          rw [hmul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      _ = ∑ i : ι, (hC.1.eigenvalues i)⁻¹ ^ 2 * (w i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmin_pos : 0 < minQuadForm C := minQuadForm_pos_of_posDef hC
  rw [hsq, ← dotProduct_eigenvectorUnitary_transpose_mulVec hC.1 v]
  change ∑ i : ι, (hC.1.eigenvalues i)⁻¹ ^ 2 * (w i) ^ 2 ≤
    (minQuadForm C)⁻¹ ^ 2 * dotProduct w w
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr (hC.eigenvalues_pos i).le)
      (inv_anti₀ hmin_pos (minQuadForm_le_eigenvalues hC i)) 2) (sq_nonneg _)

lemma abs_inv_apply_le [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.PosDef) (i j : ι) :
    |C⁻¹ i j| ≤ (minQuadForm C)⁻¹ := by
  have hmin_pos : 0 < minQuadForm C := minQuadForm_pos_of_posDef hC
  have h1 := dotProduct_inv_mulVec_self_le hC (Pi.single j (1 : ℝ))
  have hdot : dotProduct (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hmul : C⁻¹.mulVec (Pi.single j (1 : ℝ)) i = C⁻¹ i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsq : (C⁻¹ i j) ^ 2 ≤ (minQuadForm C)⁻¹ ^ 2 := by
    rw [hdot, mul_one] at h1
    exact ((sq_le_dotProduct_self (C⁻¹.mulVec (Pi.single j (1 : ℝ))) i).trans h1).trans_eq' (by
      rw [hmul])
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (inv_nonneg.mpr hmin_pos.le)]
  exact Real.sqrt_le_sqrt hsq

lemma dotProduct_posDefFactor_mulVec_le {C : Matrix ι ι ℝ} (hC : C.PosDef) {M : ℝ}
    (hM : ∀ v : ι → ℝ, dotProduct v (C.mulVec v) ≤ M * dotProduct v v) (u : ι → ℝ) :
    dotProduct ((posDefFactor hC).mulVec u) ((posDefFactor hC).mulVec u) ≤ M * dotProduct u u := by
  set U : Matrix ι ι ℝ := (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU2 : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hC.1
  have hsq : dotProduct ((posDefFactor hC).mulVec u) ((posDefFactor hC).mulVec u) =
      ∑ i : ι, hC.1.eigenvalues i * (u i) ^ 2 := by
    have hmul : (posDefFactor hC)ᵀ * posDefFactor hC = Matrix.diagonal hC.1.eigenvalues := by
      calc (posDefFactor hC)ᵀ * posDefFactor hC
          = Matrix.diagonal (fun i ↦ Real.sqrt (hC.1.eigenvalues i)) * (Uᵀ * U) *
              Matrix.diagonal (fun i ↦ Real.sqrt (hC.1.eigenvalues i)) := by
            rw [posDefFactor_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
            simp only [U, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ Real.sqrt (hC.1.eigenvalues i)) *
              Matrix.diagonal (fun i ↦ Real.sqrt (hC.1.eigenvalues i)) := by
            rw [hU2, Matrix.mul_one]
        _ = Matrix.diagonal hC.1.eigenvalues := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i; exact Real.mul_self_sqrt (hC.eigenvalues_pos i).le
    calc dotProduct ((posDefFactor hC).mulVec u) ((posDefFactor hC).mulVec u)
        = dotProduct u (((posDefFactor hC)ᵀ * posDefFactor hC).mulVec u) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
            dotProduct_comm]
      _ = ∑ i : ι, hC.1.eigenvalues i * (u i) ^ 2 := by
          rw [hmul]; simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_of_quad_le hC hM i) (sq_nonneg _)

end PosDefSpectral

/-! ### Section 2: Multivariate Gaussian Density and Master Change-of-Variables -/

section GaussDensityCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multivariate Gaussian density on `ι → ℝ` with mean `m` and covariance matrix `C`. -/
def gaussDensity (m : ι → ℝ) (C : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.sqrt C.det)⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * dotProduct (y - m) (C⁻¹.mulVec (y - m)))

@[simp] lemma gaussDensity_apply (m : ι → ℝ) (C : Matrix ι ι ℝ) (y : ι → ℝ) :
    gaussDensity m C y =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.sqrt C.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * dotProduct (y - m) (C⁻¹.mulVec (y - m))) := rfl

lemma gaussDensity_pos {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef) (y : ι → ℝ) :
    0 < gaussDensity m C y := by
  rw [gaussDensity_apply]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdet : 0 < Real.sqrt C.det := Real.sqrt_pos.mpr hC.det_pos
  positivity

lemma gaussDensity_nonneg {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef) (y : ι → ℝ) :
    0 ≤ gaussDensity m C y := (gaussDensity_pos hC y).le

lemma gaussDensity_zero_smul_one {T : ℝ≥0} (hT : T ≠ 0) (y : ι → ℝ) :
    gaussDensity 0 ((T : ℝ) • (1 : Matrix ι ι ℝ)) y = gaussianRefDensity ι T y := by
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdet : ((T : ℝ) • (1 : Matrix ι ι ℝ)).det = (T : ℝ) ^ Fintype.card ι := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
  have hinv : ((T : ℝ) • (1 : Matrix ι ι ℝ))⁻¹ = (T : ℝ)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hT_pos.ne',
      one_smul]
  rw [gaussDensity_apply, gaussianRefDensity_eq_exp_halfSumSq hT, hdet, hinv, sub_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (pow_nonneg hT_pos.le _),
      ← Real.rpow_natCast (T : ℝ), ← Real.rpow_mul hT_pos.le,
      Real.mul_rpow h2pi.le hT_pos.le]
    congr 2; ring
  · congr 1
    rw [halfSumSq_apply]
    have hdot : dotProduct y y = ∑ i : ι, (y i) ^ 2 := by simp [dotProduct, sq]
    rw [hdot]; ring

/-- Factorization `gaussDensity m C y = (√(det C))⁻¹ * gaussianRefDensity ι 1 (A⁻¹ (y - m))`. -/
lemma gaussDensity_eq_inv_sqrt_det_mul_ref {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (y : ι → ℝ) :
    gaussDensity m C y = (Real.sqrt C.det)⁻¹ *
      gaussianRefDensity ι 1 ((posDefFactor hC)⁻¹.mulVec (y - m)) := by
  rw [gaussDensity_apply, gaussianRefDensity_eq_exp_halfSumSq one_ne_zero]
  simp only [NNReal.coe_one, mul_one, div_one, halfSumSq_apply]
  have hdot : ∑ i : ι, ((posDefFactor hC)⁻¹.mulVec (y - m) i) ^ 2 =
      dotProduct (y - m) (C⁻¹.mulVec (y - m)) := by
    have h1 : ∑ i : ι, ((posDefFactor hC)⁻¹.mulVec (y - m) i) ^ 2 =
        dotProduct ((posDefFactor hC)⁻¹.mulVec (y - m)) ((posDefFactor hC)⁻¹.mulVec (y - m)) := by
      simp [dotProduct, sq]
    rw [h1, dotProduct_posDefFactor_inv_mulVec hC]
  rw [hdot]
  have hexp : -(1 / 2 * dotProduct (y - m) (C⁻¹.mulVec (y - m))) =
      -(1 / 2 : ℝ) * dotProduct (y - m) (C⁻¹.mulVec (y - m)) := by ring
  rw [hexp]; ring

lemma gaussDensity_comp_affine {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef) (z : ι → ℝ) :
    |(posDefFactor hC).det| * gaussDensity m C (m + (posDefFactor hC).mulVec z) =
      gaussianRefDensity ι 1 z := by
  rw [abs_posDefFactor_det hC, gaussDensity_eq_inv_sqrt_det_mul_ref hC, add_sub_cancel_left,
    Matrix.mulVec_mulVec, posDefFactor_inv_mul hC, Matrix.one_mulVec, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hC.det_pos).ne', one_mul]

/-- Affine measurable equivalence `z ↦ m + A z` associated to `A = posDefFactor hC`. -/
private def posDefAffineEquiv (m : ι → ℝ) {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun z := m + (posDefFactor hC).mulVec z
  invFun y := (posDefFactor hC)⁻¹.mulVec (y - m)
  left_inv z := by
    dsimp only
    rw [add_sub_cancel_left, Matrix.mulVec_mulVec, posDefFactor_inv_mul hC, Matrix.one_mulVec]
  right_inv y := by
    dsimp only
    rw [Matrix.mulVec_mulVec, posDefFactor_mul_inv hC, Matrix.one_mulVec, add_sub_cancel]
  measurable_toFun := by
    have hc : Continuous (fun z : ι → ℝ ↦ m + (posDefFactor hC).mulVec z) := by
      refine continuous_const.add (continuous_pi fun i ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact hc.measurable
  measurable_invFun := by
    have hc : Continuous (fun y : ι → ℝ ↦ (posDefFactor hC)⁻¹.mulVec (y - m)) := by
      refine continuous_pi fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact hc.measurable

private lemma map_posDefAffineEquiv_volume (m : ι → ℝ) {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    Measure.map (posDefAffineEquiv m hC) (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal |(posDefFactor hC).det⁻¹| • (volume : Measure (ι → ℝ)) := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.mulVecLin (posDefFactor hC)
  have hdet : LinearMap.det L ≠ 0 := by
    rw [Matrix.det_mulVecLin]; exact posDefFactor_det_ne_zero hC
  have hL_meas : Measurable (fun z : ι → ℝ ↦ L z) :=
    (LinearMap.continuous_of_finiteDimensional L).measurable
  have hcomp : (posDefAffineEquiv m hC : (ι → ℝ) → (ι → ℝ)) = (m + ·) ∘ (fun z ↦ L z) := by
    ext z i; simp [posDefAffineEquiv, L]
  rw [hcomp, ← Measure.map_map (measurable_const_add m) hL_meas,
    Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet volume,
    Measure.map_smul _ (measurable_const_add m).aemeasurable,
    map_add_left_eq_self volume m, Matrix.det_mulVecLin]

private lemma volume_eq_smul_map_posDefAffineEquiv (m : ι → ℝ) {C : Matrix ι ι ℝ}
    (hC : C.PosDef) :
    (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal |(posDefFactor hC).det| •
        Measure.map (posDefAffineEquiv m hC) (volume : Measure (ι → ℝ)) := by
  rw [map_posDefAffineEquiv_volume m hC, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr (posDefFactor_det_ne_zero hC)),
    ENNReal.ofReal_one, one_smul]

/-- **Master change-of-variables integrability equivalence** for `gaussDensity m C`. -/
theorem integrable_mul_gaussDensity_iff {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (g : (ι → ℝ) → ℝ) :
    Integrable (fun y ↦ g y * gaussDensity m C y) volume ↔
      Integrable (fun z ↦ g (m + (posDefFactor hC).mulVec z)) (gaussianRefMeasure ι 1) := by
  have hpos : 0 < |(posDefFactor hC).det| := abs_pos.mpr (posDefFactor_det_ne_zero hC)
  have hvol := volume_eq_smul_map_posDefAffineEquiv m hC
  have h1 : Integrable (fun y ↦ g y * gaussDensity m C y) volume ↔
      Integrable (fun y ↦ g y * gaussDensity m C y)
        (Measure.map (posDefAffineEquiv m hC) volume) := by
    conv_lhs => rw [hvol]
    exact integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top
  rw [h1, (posDefAffineEquiv m hC).measurableEmbedding.integrable_map_iff]
  have h2 : Integrable (fun z ↦ g (m + (posDefFactor hC).mulVec z) *
      gaussDensity m C (m + (posDefFactor hC).mulVec z)) volume ↔
      Integrable (fun z ↦ |(posDefFactor hC).det| *
        (g (m + (posDefFactor hC).mulVec z) *
          gaussDensity m C (m + (posDefFactor hC).mulVec z))) volume :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpos.ne') _).symm
  change Integrable (fun z ↦ g (m + (posDefFactor hC).mulVec z) *
      gaussDensity m C (m + (posDefFactor hC).mulVec z)) volume ↔ _
  rw [h2, gaussianRefMeasure_eq_withDensity one_ne_zero,
    integrable_withDensity_iff
      ((contDiff_gaussianRefDensity 1).continuous.measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianRefDensity_nonneg 1 z), ← gaussDensity_comp_affine hC z]
  ring

/-- **Master change-of-variables integral identity** for `gaussDensity m C`. -/
theorem integral_mul_gaussDensity_eq {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (g : (ι → ℝ) → ℝ) :
    ∫ y, g y * gaussDensity m C y =
      ∫ z, g (m + (posDefFactor hC).mulVec z) ∂(gaussianRefMeasure ι 1) := by
  have hpos : 0 < |(posDefFactor hC).det| := abs_pos.mpr (posDefFactor_det_ne_zero hC)
  have hvol := volume_eq_smul_map_posDefAffineEquiv m hC
  calc ∫ y, g y * gaussDensity m C y
      = ∫ y, g y * gaussDensity m C y ∂(ENNReal.ofReal |(posDefFactor hC).det| •
          Measure.map (posDefAffineEquiv m hC) volume) := by rw [← hvol]
    _ = |(posDefFactor hC).det| *
          ∫ y, g y * gaussDensity m C y ∂(Measure.map (posDefAffineEquiv m hC) volume) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
    _ = |(posDefFactor hC).det| *
          ∫ z, g (m + (posDefFactor hC).mulVec z) *
            gaussDensity m C (m + (posDefFactor hC).mulVec z) := by
        rw [integral_map_equiv]; rfl
    _ = ∫ z, |(posDefFactor hC).det| * (g (m + (posDefFactor hC).mulVec z) *
          gaussDensity m C (m + (posDefFactor hC).mulVec z)) :=
        (integral_const_mul _ _).symm
    _ = ∫ z, (ENNReal.ofReal (gaussianRefDensity ι 1 z)).toReal •
          g (m + (posDefFactor hC).mulVec z) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianRefDensity_nonneg 1 z),
          ← gaussDensity_comp_affine hC z]
        ring
    _ = ∫ z, g (m + (posDefFactor hC).mulVec z) ∂(gaussianRefMeasure ι 1) := by
        rw [gaussianRefMeasure_eq_withDensity one_ne_zero,
          integral_withDensity_eq_integral_toReal_smul
            ((contDiff_gaussianRefDensity 1).continuous.measurable.ennreal_ofReal)
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]

theorem integrable_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    Integrable (gaussDensity m C) volume := by
  have h := (integrable_mul_gaussDensity_iff (m := m) hC (fun _ ↦ 1)).mpr (integrable_const (1 : ℝ))
  simpa only [one_mul] using h

theorem integral_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    ∫ y, gaussDensity m C y = 1 := by
  have h := integral_mul_gaussDensity_eq (m := m) hC (fun _ ↦ 1)
  simpa only [one_mul, integral_const, probReal_univ, smul_eq_mul] using h

omit [DecidableEq ι] in
lemma hasPolynomialGrowth_comp_affine {g : (ι → ℝ) → ℝ} (hg : HasPolynomialGrowth g)
    (m : ι → ℝ) (A : Matrix ι ι ℝ) :
    HasPolynomialGrowth (fun z : ι → ℝ ↦ g (m + A.mulVec z)) := by
  rw [hasPolynomialGrowth_iff] at hg ⊢
  obtain ⟨K, k, hK, hb⟩ := hg
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  have haff (z : ι → ℝ) : ‖m + A.mulVec z‖ ≤ (‖m‖ + ‖L‖) * (1 + ‖z‖) := by
    have hL : A.mulVec z = L z := rfl
    rw [hL]
    have h1 := norm_add_le m (L z)
    have h2 := L.le_opNorm z
    nlinarith [norm_nonneg m, norm_nonneg L, norm_nonneg z]
  let c : ℝ := 1 + ‖m‖ + ‖L‖
  have hc : 1 ≤ c := by dsimp only [c]; linarith [norm_nonneg m, norm_nonneg L]
  refine ⟨K * (1 + 2 ^ k * c ^ k), k, by positivity, fun z ↦ ?_⟩
  have hnorm : ‖m + A.mulVec z‖ ≤ c * (1 + ‖z‖) := by
    have := haff z
    dsimp only [c]
    nlinarith [norm_nonneg z]
  have hpow : 1 + ‖m + A.mulVec z‖ ^ k ≤ (1 + 2 ^ k * c ^ k) * (1 + ‖z‖ ^ k) := by
    have hle1 : ‖m + A.mulVec z‖ ^ k ≤ c ^ k * (1 + ‖z‖) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm k
    have hle2 : (1 + ‖z‖) ^ k ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
      have hmax : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
        linarith [le_max_left 1 ‖z‖, le_max_right 1 ‖z‖]
      have h3 : (1 + ‖z‖) ^ k ≤ 2 ^ k * (max 1 ‖z‖) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmax k
      have h4 : (max 1 ‖z‖) ^ k ≤ 1 + ‖z‖ ^ k := by
        rcases le_total 1 ‖z‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg z) k]
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h0 : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
    have hck : 0 ≤ c ^ k := by positivity
    nlinarith [hle1.trans (mul_le_mul_of_nonneg_left hle2 hck)]
  exact (hb _).trans (by
    calc K * (1 + ‖m + A.mulVec z‖ ^ k)
        ≤ K * ((1 + 2 ^ k * c ^ k) * (1 + ‖z‖ ^ k)) := mul_le_mul_of_nonneg_left hpow hK
      _ = K * (1 + 2 ^ k * c ^ k) * (1 + ‖z‖ ^ k) := by ring)

theorem integrable_mul_gaussDensity_of_hasPolynomialGrowth {m : ι → ℝ} {C : Matrix ι ι ℝ}
    (hC : C.PosDef) {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g) (hg_poly : HasPolynomialGrowth g) :
    Integrable (fun y ↦ g y * gaussDensity m C y) volume := by
  rw [integrable_mul_gaussDensity_iff hC]
  have hcomp_c : Continuous (fun z : ι → ℝ ↦ g (m + (posDefFactor hC).mulVec z)) := by
    refine hg_cont.comp (continuous_const.add (continuous_pi fun i ↦ ?_))
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  exact integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 hcomp_c
    (hasPolynomialGrowth_comp_affine hg_poly m (posDefFactor hC))

end GaussDensityCore

/-- Continuous linear functional `z ↦ dotProduct v z` on `ι → ℝ`. -/
def dualDotCLM {ι : Type*} [Fintype ι] (v : ι → ℝ) : StrongDual ℝ (ι → ℝ) :=
  (LinearMap.mk (AddHom.mk (fun z : ι → ℝ ↦ dotProduct v z)
    (fun _ _ ↦ dotProduct_add _ _ _)) (fun _ _ ↦ dotProduct_smul _ _ _)).toContinuousLinearMap

@[simp] lemma dualDotCLM_apply {ι : Type*} [Fintype ι] (v z : ι → ℝ) :
    dualDotCLM v z = dotProduct v z := rfl

/-! ### Section 3: Smoothness, Explicit Derivatives, and Uniform/Weighted `iteratedFDeriv` Bounds -/

section GaussDerivatives

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contDiff_gaussDensity (m : ι → ℝ) (C : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ (gaussDensity m C) := by
  have hquad : ContDiff ℝ ∞ (fun y : ι → ℝ ↦ dotProduct (y - m) (C⁻¹.mulVec (y - m))) := by
    simp only [dotProduct, Matrix.mulVec]
    refine ContDiff.sum fun i _ ↦ ?_
    refine ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).sub contDiff_const).mul ?_
    refine ContDiff.sum fun j _ ↦ ?_
    exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).sub contDiff_const)
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hquad))

theorem coordPartial_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : Cᵀ = C) (i : ι)
    (y : ι → ℝ) :
    coordPartial i (gaussDensity m C) y =
      -((C⁻¹.mulVec (y - m)) i) * gaussDensity m C y := by
  have hCinv : (C⁻¹)ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hC]
  rw [coordPartial_eq_deriv_update]
  have hquad : HasDerivAt
      (fun r : ℝ ↦ dotProduct (Function.update y i r - m) (C⁻¹.mulVec (Function.update y i r - m)))
      (2 * (C⁻¹.mulVec (y - m)) i) (y i) := by
    have hsum : (fun r : ℝ ↦ dotProduct (Function.update y i r - m)
          (C⁻¹.mulVec (Function.update y i r - m))) =
        fun r ↦ ∑ a : ι, ∑ b : ι, C⁻¹ a b * (Function.update y i r a - m a) *
          (Function.update y i r b - m b) := funext fun r ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum]
    have hcoord (a : ι) : HasDerivAt (fun r : ℝ ↦ Function.update y i r a - m a)
        (if a = i then 1 else 0) (y i) := by
      by_cases h : a = i
      · subst h; simp only [Function.update_self, ↓reduceIte]
        simpa using (hasDerivAt_id (y a)).sub_const (m a)
      · simp only [Function.update_of_ne h, h, ↓reduceIte]
        exact hasDerivAt_const _ _
    have hterm (a b : ι) : HasDerivAt
        (fun r : ℝ ↦ C⁻¹ a b * (Function.update y i r a - m a) *
          (Function.update y i r b - m b))
        (C⁻¹ a b * ((if a = i then 1 else 0) * (y b - m b) +
          (y a - m a) * (if b = i then 1 else 0))) (y i) := by
      have hm := (hcoord a).fun_mul (hcoord b)
      simp only [Function.update_eq_self] at hm
      simpa only [mul_assoc] using hm.const_mul (C⁻¹ a b)
    have htot := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦ hterm a b
    convert htot using 1
    have hs1 : ∑ a : ι, ∑ b : ι, C⁻¹ a b * ((if a = i then (1 : ℝ) else 0) * (y b - m b)) =
        (C⁻¹.mulVec (y - m)) i := by
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hs2 : ∑ a : ι, ∑ b : ι, C⁻¹ a b * ((y a - m a) * (if b = i then (1 : ℝ) else 0)) =
        (C⁻¹.mulVec (y - m)) i := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.mulVec, dotProduct, Pi.sub_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsym : C⁻¹ a i = C⁻¹ i a := by
        have := congrFun (congrFun hCinv a) i
        simpa [Matrix.transpose_apply] using this.symm
      rw [hsym]
    have hsplit : ∑ a : ι, ∑ b : ι, C⁻¹ a b *
          ((if a = i then (1 : ℝ) else 0) * (y b - m b) +
            (y a - m a) * (if b = i then (1 : ℝ) else 0)) =
        (∑ a : ι, ∑ b : ι, C⁻¹ a b * ((if a = i then (1 : ℝ) else 0) * (y b - m b))) +
        (∑ a : ι, ∑ b : ι, C⁻¹ a b * ((y a - m a) * (if b = i then (1 : ℝ) else 0))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hs1, hs2]; ring
  have hexp := (Real.hasDerivAt_exp _).comp (y i) (hquad.const_mul (-(1 / 2 : ℝ)))
  have hfull := hexp.const_mul ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.sqrt C.det)⁻¹)
  simp only [Function.comp_apply, Function.update_eq_self] at hfull
  rw [show (fun r : ℝ ↦ gaussDensity m C (Function.update y i r)) =
      fun r ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Real.sqrt C.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * dotProduct (Function.update y i r - m)
          (C⁻¹.mulVec (Function.update y i r - m))) from rfl,
    hfull.deriv, gaussDensity_apply]
  ring

theorem coordPartial_coordPartial_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : Cᵀ = C)
    (i j : ι) (y : ι → ℝ) :
    coordPartial j (coordPartial i (gaussDensity m C)) y =
      ((C⁻¹.mulVec (y - m)) j * (C⁻¹.mulVec (y - m)) i - C⁻¹ i j) * gaussDensity m C y := by
  have hfun : coordPartial i (gaussDensity m C) =
      fun z ↦ -((C⁻¹.mulVec (z - m)) i) * gaussDensity m C z :=
    funext fun z ↦ coordPartial_gaussDensity hC i z
  rw [hfun, coordPartial_eq_deriv_update]
  have hd1 : HasDerivAt (fun r : ℝ ↦ -((C⁻¹.mulVec (Function.update y j r - m)) i))
      (-C⁻¹ i j) (y j) := by
    have hrew : (fun r : ℝ ↦ -((C⁻¹.mulVec (Function.update y j r - m)) i)) =
        fun r ↦ -(∑ b : ι, C⁻¹ i b * (Function.update y j r b - m b)) :=
      funext fun r ↦ by simp [Matrix.mulVec, dotProduct]
    rw [hrew]
    have hsum : HasDerivAt (fun r : ℝ ↦ ∑ b : ι, C⁻¹ i b * (Function.update y j r b - m b))
        (∑ b : ι, C⁻¹ i b * (if b = j then (1 : ℝ) else 0)) (y j) := by
      refine HasDerivAt.fun_sum fun b _ ↦ ?_
      by_cases h : b = j
      · subst h; simp only [Function.update_self, ↓reduceIte]
        simpa using ((hasDerivAt_id (y b)).sub_const (m b)).const_mul (C⁻¹ i b)
      · simp only [Function.update_of_ne h, h, ↓reduceIte, mul_zero]
        exact hasDerivAt_const _ _
    convert hsum.neg using 1
    simp [mul_ite]
  have hd2 : HasDerivAt (fun r : ℝ ↦ gaussDensity m C (Function.update y j r))
      (-((C⁻¹.mulVec (y - m)) j) * gaussDensity m C y) (y j) := by
    have hdiff : DifferentiableAt ℝ (fun r : ℝ ↦ gaussDensity m C (Function.update y j r)) (y j) :=
      ((contDiff_gaussDensity m C).differentiable (by simp)).comp
        (differentiable_update_coord y j) |>.differentiableAt
    have hval : deriv (fun r : ℝ ↦ gaussDensity m C (Function.update y j r)) (y j) =
        -((C⁻¹.mulVec (y - m)) j) * gaussDensity m C y := by
      rw [← coordPartial_eq_deriv_update, coordPartial_gaussDensity hC j y]
    rw [← hval]; exact hdiff.hasDerivAt
  have hmul := hd1.fun_mul hd2
  simp only [Function.update_eq_self] at hmul
  rw [hmul.deriv]; ring

theorem vecFieldAct_gaussDensity {m : ι → ℝ} {C : Matrix ι ι ℝ} (hC : Cᵀ = C)
    (V : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) :
    vecFieldAct V (gaussDensity m C) y =
      -dotProduct (V y) (C⁻¹.mulVec (y - m)) * gaussDensity m C y := by
  have hd := ((contDiff_gaussDensity m C).differentiable (by simp)).differentiableAt (x := y)
  have hV : V y = ∑ i : ι, V y i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [vecFieldAct_eq_fderiv V hd]
  conv_lhs => rw [hV]
  rw [map_sum]
  have hterm (i : ι) : fderiv ℝ (gaussDensity m C) y (V y i • Pi.single i (1 : ℝ)) =
      V y i * coordPartial i (gaussDensity m C) y := by
    rw [map_smul, smul_eq_mul, coordPartial_apply,
      ← (hd.hasFDerivAt.hasLineDerivAt (Pi.single i (1 : ℝ))).lineDeriv]
  simp_rw [hterm, coordPartial_gaussDensity hC]
  simp only [dotProduct, mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma pow_mul_exp_neg_half_le (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ k * Real.exp (-(1 / 2 : ℝ) * r) ≤ 2 ^ k * (Nat.factorial k : ℝ) := by
  have hterm : (r / 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (r / 2) :=
    Real.pow_div_factorial_le_exp (r / 2) (by positivity) k
  have hfact : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (r / 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (r / 2) := by
    rwa [div_le_iff₀ hfact, mul_comm] at hterm
  have h2 : r ^ k ≤ 2 ^ k * (Nat.factorial k : ℝ) * Real.exp (r / 2) := by
    have hdiv : (r / 2) ^ k = r ^ k / 2 ^ k := div_pow r 2 k
    rw [hdiv, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)] at h1
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1 / 2 : ℝ) * r)).le
  have hexp : Real.exp (r / 2) * Real.exp (-(1 / 2 : ℝ) * r) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  calc r ^ k * Real.exp (-(1 / 2 : ℝ) * r)
      ≤ 2 ^ k * (Nat.factorial k : ℝ) * Real.exp (r / 2) * Real.exp (-(1 / 2 : ℝ) * r) := h3
    _ = 2 ^ k * (Nat.factorial k : ℝ) * (Real.exp (r / 2) * Real.exp (-(1 / 2 : ℝ) * r)) := by
        ring
    _ = 2 ^ k * (Nat.factorial k : ℝ) := by rw [hexp, mul_one]

/-- Bilinear map `x ↦ (v ↦ -dotProduct x v)` giving `fderiv ℝ (exp (-halfSumSq ·))`. -/
private def negDotBilin : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) :=
  (LinearMap.mk
    (AddHom.mk (fun x : ι → ℝ ↦ -(dualDotCLM x)) fun x₁ x₂ ↦ by
      ext v; simp [dualDotCLM_apply, add_dotProduct]; ring)
    fun c x ↦ by ext v; simp [dualDotCLM_apply, smul_dotProduct]).toContinuousLinearMap

omit [DecidableEq ι] in
private lemma fderiv_exp_neg_halfSumSq (u : ι → ℝ) :
    fderiv ℝ (fun x : ι → ℝ ↦ Real.exp (-halfSumSq x)) u =
      Real.exp (-halfSumSq u) • negDotBilin u := by
  have hq : HasFDerivAt (fun x : ι → ℝ ↦ -halfSumSq x) (negDotBilin u) u := by
    have hrew : (fun x : ι → ℝ ↦ -halfSumSq x) =
        fun x ↦ ∑ i : ι, (-(1 / 2 : ℝ)) * (x i) ^ 2 := funext fun x ↦ by
      rw [halfSumSq_apply, ← Finset.mul_sum]; ring
    rw [hrew]
    have hterm (i : ι) : HasFDerivAt (fun x : ι → ℝ ↦ (-(1 / 2 : ℝ)) * (x i) ^ 2)
        ((-u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) u := by
      have hp : HasFDerivAt (fun x : ι → ℝ ↦ x i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
      have hsq := ((hasDerivAt_pow 2 (u i)).const_mul (-(1 / 2 : ℝ))).comp_hasFDerivAt u hp
      have hcoeff : (-u i : ℝ) = -(1 / 2 : ℝ) * (↑(2 : ℕ) * u i ^ (2 - 1)) := by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      rw [hcoeff]
      exact hsq
    have htot := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    convert htot using 1
    ext v
    simp only [negDotBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      neg_apply, dualDotCLM_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hexp := (Real.hasDerivAt_exp (-halfSumSq u)).comp_hasFDerivAt u hq
  exact hexp.fderiv

omit [DecidableEq ι] in
private lemma norm_iteratedFDeriv_negDotBilin_le (k : ℕ) (u : ι → ℝ) :
    ‖iteratedFDeriv ℝ k (negDotBilin (ι := ι)) u‖ ≤ ‖negDotBilin (ι := ι)‖ * (1 + ‖u‖) := by
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (negDotBilin.le_opNorm u).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  | succ m =>
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
      exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg u])
    | succ r =>
      have h0 : iteratedFDeriv ℝ (r + 2) (negDotBilin (ι := ι)) u = 0 := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        have hf : fderiv ℝ (negDotBilin (ι := ι)) = fun _ ↦ negDotBilin :=
          funext fun _ ↦ negDotBilin.fderiv
        rw [hf, iteratedFDeriv_succ_const, Pi.zero_apply, map_zero]
      rw [h0, norm_zero]
      exact mul_nonneg (norm_nonneg _) (by linarith [norm_nonneg u])

omit [DecidableEq ι] in
/-- Polynomial-Gaussian bound on every `iteratedFDeriv` of `exp (-halfSumSq ·)`. -/
private lemma exists_norm_iteratedFDeriv_exp_neg_halfSumSq_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ι → ℝ,
      ‖iteratedFDeriv ℝ n (fun x : ι → ℝ ↦ Real.exp (-halfSumSq x)) u‖ ≤
        C * (1 + ‖u‖) ^ n * Real.exp (-halfSumSq u) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, fun u ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pow_zero,
        mul_one, one_mul]
    | succ m =>
      let f : (ι → ℝ) → ℝ := fun x ↦ Real.exp (-halfSumSq x)
      have hf_cd : ContDiff ℝ ∞ f :=
        Real.contDiff_exp.comp ((isAdmissibleObservable_halfSumSq (ι := ι)).contDiff.neg)
      have hB_cd : ContDiff ℝ ∞ (negDotBilin (ι := ι)) :=
        ContinuousLinearMap.contDiff (negDotBilin (ι := ι))
      have hC_ex : ∀ i : Fin (m + 1), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ι → ℝ,
          ‖iteratedFDeriv ℝ i.val f u‖ ≤ C * (1 + ‖u‖) ^ i.val * f u :=
        fun i ↦ ih i.val (Nat.lt_succ_of_le (Nat.le_of_lt_succ i.isLt))
      choose Cs hCs_nn hCs_bd using hC_ex
      refine ⟨∑ i : Fin (m + 1), (m.choose i.val : ℝ) * Cs i * ‖negDotBilin (ι := ι)‖,
        Finset.sum_nonneg fun i _ ↦ by have := hCs_nn i; positivity, fun u ↦ ?_⟩
      have hstep : ‖iteratedFDeriv ℝ (m + 1) f u‖ = ‖iteratedFDeriv ℝ m (fderiv ℝ f) u‖ := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
      rw [hstep]
      have hfderiv_eq : fderiv ℝ f = fun x ↦ f x • negDotBilin x :=
        funext fun x ↦ fderiv_exp_neg_halfSumSq x
      rw [hfderiv_eq]
      have hsmul := norm_iteratedFDeriv_smul_le hf_cd hB_cd u (n := m) (by simp)
      refine hsmul.trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
        (fun i ↦ (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f u‖ *
          ‖iteratedFDeriv ℝ (m - i) (negDotBilin (ι := ι)) u‖)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_le : i.val + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)
      have h1u : 1 ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
      have hpow_le : (1 + ‖u‖) ^ i.val * (1 + ‖u‖) ≤ (1 + ‖u‖) ^ (m + 1) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ h1u hi_le
      calc (m.choose i.val : ℝ) * ‖iteratedFDeriv ℝ i.val f u‖ *
              ‖iteratedFDeriv ℝ (m - i.val) (negDotBilin (ι := ι)) u‖
          ≤ (m.choose i.val : ℝ) * (Cs i * (1 + ‖u‖) ^ i.val * f u) *
              (‖negDotBilin (ι := ι)‖ * (1 + ‖u‖)) := by
            have h1 := hCs_bd i u
            have h2 := norm_iteratedFDeriv_negDotBilin_le (m - i.val) u
            have h3 : (0 : ℝ) ≤ m.choose i.val := Nat.cast_nonneg _
            have h4 : 0 ≤ Cs i * (1 + ‖u‖) ^ i.val * f u := by
              have := hCs_nn i; have := Real.exp_pos (-halfSumSq u); positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (norm_nonneg _)
              (mul_nonneg h3 h4)
        _ = (m.choose i.val : ℝ) * Cs i * ‖negDotBilin (ι := ι)‖ *
              ((1 + ‖u‖) ^ i.val * (1 + ‖u‖)) * f u := by ring
        _ ≤ (m.choose i.val : ℝ) * Cs i * ‖negDotBilin (ι := ι)‖ *
              (1 + ‖u‖) ^ (m + 1) * f u := by
            have h3 := hCs_nn i
            have hf_pos : 0 ≤ f u := (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hf_pos

omit [DecidableEq ι] in
/-- Schwartz-type uniform bound for `gaussianRefDensity ι 1`: for every derivative order `n` and
polynomial weight `p`, `(1 + u · u)^p * ‖D^n (gaussianRefDensity ι 1) u‖` is uniformly bounded. -/
theorem exists_weighted_norm_iteratedFDeriv_gaussianRefDensity_one_le (n p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ι → ℝ,
      (1 + dotProduct u u) ^ p * ‖iteratedFDeriv ℝ n (gaussianRefDensity ι 1) u‖ ≤ K := by
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_iteratedFDeriv_exp_neg_halfSumSq_le (ι := ι) n
  let c0 : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)
  have hc0 : 0 < c0 := by dsimp only [c0]; positivity
  let N : ℕ := p + n
  let K : ℝ := c0 * C * (2 ^ n * (2 ^ N * (1 + 2 ^ N * (Nat.factorial N : ℝ))))
  refine ⟨K, by positivity, fun u ↦ ?_⟩
  have hfun : gaussianRefDensity ι 1 = c0 • fun x ↦ Real.exp (-halfSumSq x) := funext fun x ↦ by
    rw [gaussianRefDensity_eq_exp_halfSumSq one_ne_zero]; simp [c0]
  have hcd_exp : ContDiff ℝ ∞ (fun x : ι → ℝ ↦ Real.exp (-halfSumSq x)) :=
    Real.contDiff_exp.comp ((isAdmissibleObservable_halfSumSq (ι := ι)).contDiff.neg)
  have hiter : iteratedFDeriv ℝ n (gaussianRefDensity ι 1) u =
      c0 • iteratedFDeriv ℝ n (fun x : ι → ℝ ↦ Real.exp (-halfSumSq x)) u := by
    rw [hfun]
    exact iteratedFDeriv_const_smul_apply (f := fun x : ι → ℝ ↦ Real.exp (-halfSumSq x))
      (hcd_exp.contDiffAt.of_le (by simp)) (a := c0) (i := n)
  rw [hiter, norm_smul, Real.norm_of_nonneg hc0.le]
  have hdot_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hnorm_le : ‖u‖ ≤ 1 + dotProduct u u := by
    have hsq : ‖u‖ ^ 2 ≤ dotProduct u u := norm_sq_le_dotProduct_self u
    nlinarith [sq_nonneg (‖u‖ - 1), norm_nonneg u]
  have h1u_le : 1 + ‖u‖ ≤ 2 * (1 + dotProduct u u) := by linarith
  have hhalf : -halfSumSq u = -(1 / 2 : ℝ) * dotProduct u u := by
    rw [halfSumSq_apply]
    have hdot : dotProduct u u = ∑ i : ι, (u i) ^ 2 := by simp [dotProduct, sq]
    rw [hdot]; ring
  have hpoly : (1 + dotProduct u u) ^ N ≤ 2 ^ N * (1 + (dotProduct u u) ^ N) := by
    have hmax : 1 + dotProduct u u ≤ 2 * max 1 (dotProduct u u) := by
      linarith [le_max_left 1 (dotProduct u u), le_max_right 1 (dotProduct u u)]
    have h3 : (1 + dotProduct u u) ^ N ≤ 2 ^ N * (max 1 (dotProduct u u)) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmax N
    have h4 : (max 1 (dotProduct u u)) ^ N ≤ 1 + (dotProduct u u) ^ N := by
      rcases le_total 1 (dotProduct u u) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hdot_nn N]
    exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hexp_le1 : Real.exp (-(1 / 2 : ℝ) * dotProduct u u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hexp_N : (dotProduct u u) ^ N * Real.exp (-(1 / 2 : ℝ) * dotProduct u u) ≤
      2 ^ N * (Nat.factorial N : ℝ) := pow_mul_exp_neg_half_le N hdot_nn
  have hmain : (1 + dotProduct u u) ^ p * (1 + ‖u‖) ^ n * Real.exp (-halfSumSq u) ≤
      2 ^ n * (2 ^ N * (1 + 2 ^ N * (Nat.factorial N : ℝ))) := by
    have h1 : (1 + ‖u‖) ^ n ≤ 2 ^ n * (1 + dotProduct u u) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1u_le n
    calc (1 + dotProduct u u) ^ p * (1 + ‖u‖) ^ n * Real.exp (-halfSumSq u)
        ≤ (1 + dotProduct u u) ^ p * (2 ^ n * (1 + dotProduct u u) ^ n) *
            Real.exp (-halfSumSq u) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.exp_pos _).le
      _ = 2 ^ n * ((1 + dotProduct u u) ^ N * Real.exp (-(1 / 2 : ℝ) * dotProduct u u)) := by
          rw [hhalf, pow_add]; ring
      _ ≤ 2 ^ n * (2 ^ N * (1 + (dotProduct u u) ^ N) *
            Real.exp (-(1 / 2 : ℝ) * dotProduct u u)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (by positivity)
      _ = 2 ^ n * (2 ^ N * (Real.exp (-(1 / 2 : ℝ) * dotProduct u u) +
            (dotProduct u u) ^ N * Real.exp (-(1 / 2 : ℝ) * dotProduct u u))) := by ring
      _ ≤ 2 ^ n * (2 ^ N * (1 + 2 ^ N * (Nat.factorial N : ℝ))) := by
          gcongr
  calc (1 + dotProduct u u) ^ p *
          (c0 * ‖iteratedFDeriv ℝ n (fun x : ι → ℝ ↦ Real.exp (-halfSumSq x)) u‖)
      ≤ (1 + dotProduct u u) ^ p * (c0 * (C * (1 + ‖u‖) ^ n * Real.exp (-halfSumSq u))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hC u) hc0.le) (by positivity)
    _ = c0 * C * ((1 + dotProduct u u) ^ p * (1 + ‖u‖) ^ n * Real.exp (-halfSumSq u)) := by ring
    _ ≤ c0 * C * (2 ^ n * (2 ^ N * (1 + 2 ^ N * (Nat.factorial N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = K := rfl

/-- Exact norm bound on `iteratedFDeriv ℝ n (gaussDensity m C) y` in terms of `minQuadForm C`
and a polynomial weight `(1 + y · y)^p`. -/
theorem exists_weighted_norm_iteratedFDeriv_gaussDensity_le [Nonempty ι] (n p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {m : ι → ℝ} {C : Matrix ι ι ℝ}, C.PosDef → ∀ {M : ℝ},
      0 < M → (∀ v : ι → ℝ, dotProduct v (C.mulVec v) ≤ M * dotProduct v v) →
      ∀ y : ι → ℝ,
        (1 + dotProduct y y) ^ p * ‖iteratedFDeriv ℝ n (gaussDensity m C) y‖ ≤
          K * (1 + dotProduct m m) ^ p * (1 + M) ^ p *
            (Real.sqrt (minQuadForm C))⁻¹ ^ (Fintype.card ι + n) := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    exists_weighted_norm_iteratedFDeriv_gaussianRefDensity_one_le (ι := ι) n p
  let d : ℕ := Fintype.card ι
  let K : ℝ := K₀ * (2 ^ p * (Real.sqrt (d : ℝ)) ^ n)
  refine ⟨K, by positivity, fun {m C} hC {M} hM_pos hM y ↦ ?_⟩
  set A := posDefFactor hC
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := (Matrix.toLin' A⁻¹).toContinuousLinearMap
  have hmin_pos : 0 < minQuadForm C := minQuadForm_pos_of_posDef hC
  have hL_opNorm : ‖L‖ ≤ Real.sqrt (d : ℝ) * (Real.sqrt (minQuadForm C))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v ↦ ?_
    have hsq : ‖L v‖ ^ 2 ≤ (d : ℝ) * (minQuadForm C)⁻¹ * ‖v‖ ^ 2 := by
      have h1 : ‖L v‖ ^ 2 ≤ dotProduct (A⁻¹.mulVec v) (A⁻¹.mulVec v) :=
        norm_sq_le_dotProduct_self (A⁻¹.mulVec v)
      have h2 : dotProduct (A⁻¹.mulVec v) (A⁻¹.mulVec v) = dotProduct v (C⁻¹.mulVec v) :=
        dotProduct_posDefFactor_inv_mulVec hC v
      have h3 : dotProduct v (C⁻¹.mulVec v) ≤ (minQuadForm C)⁻¹ * dotProduct v v :=
        dotProduct_inv_mulVec_le hC v
      have h4 : dotProduct v v ≤ (d : ℝ) * ‖v‖ ^ 2 := by
        calc dotProduct v v = ∑ i : ι, (v i) ^ 2 := by simp [dotProduct, sq]
          _ ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
          _ = (d : ℝ) * ‖v‖ ^ 2 := by simp [d]
      calc ‖L v‖ ^ 2 ≤ (minQuadForm C)⁻¹ * dotProduct v v := by linarith
        _ ≤ (minQuadForm C)⁻¹ * ((d : ℝ) * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hmin_pos.le)
        _ = (d : ℝ) * (minQuadForm C)⁻¹ * ‖v‖ ^ 2 := by ring
    have hrhs_sq : (Real.sqrt (d : ℝ) * (Real.sqrt (minQuadForm C))⁻¹ * ‖v‖) ^ 2 =
        (d : ℝ) * (minQuadForm C)⁻¹ * ‖v‖ ^ 2 := by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hmin_pos.le]
    rw [← Real.sqrt_sq (norm_nonneg (L v)),
      ← Real.sqrt_sq (show 0 ≤ Real.sqrt (d : ℝ) * (Real.sqrt (minQuadForm C))⁻¹ * ‖v‖ by
        positivity), hrhs_sq]
    exact Real.sqrt_le_sqrt hsq
  have hfun : gaussDensity m C =
      fun x ↦ (Real.sqrt C.det)⁻¹ •
        ((fun z ↦ gaussianRefDensity ι 1 (z + (-L m))) (L x)) := funext fun x ↦ by
    rw [gaussDensity_eq_inv_sqrt_det_mul_ref hC x, smul_eq_mul]
    congr 2
    change A⁻¹.mulVec (x - m) = L x + (-L m)
    rw [← sub_eq_add_neg, ← map_sub]; rfl
  have hiter_norm : ‖iteratedFDeriv ℝ n (gaussDensity m C) y‖ ≤
      (Real.sqrt C.det)⁻¹ * ‖iteratedFDeriv ℝ n (gaussianRefDensity ι 1) (A⁻¹.mulVec (y - m))‖ *
        ‖L‖ ^ n := by
    have hcd1 : ContDiff ℝ ∞ (fun z ↦ gaussianRefDensity ι 1 (z + (-L m))) :=
      (contDiff_gaussianRefDensity 1).comp (contDiff_id.add contDiff_const)
    have hcd2 : ContDiff ℝ ∞ (fun x ↦ (fun z ↦ gaussianRefDensity ι 1 (z + (-L m))) (L x)) :=
      hcd1.comp L.contDiff
    have h1 : iteratedFDeriv ℝ n (gaussDensity m C) y =
        (Real.sqrt C.det)⁻¹ •
          iteratedFDeriv ℝ n (fun x ↦ (fun z ↦ gaussianRefDensity ι 1 (z + (-L m))) (L x)) y := by
      rw [hfun]
      exact iteratedFDeriv_const_smul_apply
        (f := fun x ↦ (fun z ↦ gaussianRefDensity ι 1 (z + (-L m))) (L x))
        (a := (Real.sqrt C.det)⁻¹) (i := n) (hcd2.contDiffAt.of_le (by simp))
    have h2 : iteratedFDeriv ℝ n
          (fun x ↦ (fun z ↦ gaussianRefDensity ι 1 (z + (-L m))) (L x)) y =
        (iteratedFDeriv ℝ n (fun z ↦ gaussianRefDensity ι 1 (z + (-L m)))
          (L y)).compContinuousLinearMap (fun _ ↦ L) := L.iteratedFDeriv_comp_right hcd1 y (by simp)
    have h3 : iteratedFDeriv ℝ n (fun z ↦ gaussianRefDensity ι 1 (z + (-L m))) (L y) =
        iteratedFDeriv ℝ n (gaussianRefDensity ι 1) (L y + (-L m)) :=
      iteratedFDeriv_comp_add_right n (-L m) (L y)
    have harg : L y + (-L m) = A⁻¹.mulVec (y - m) := by
      rw [← sub_eq_add_neg, ← map_sub]; rfl
    rw [h1, h2, h3, harg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hcomp_le := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ n (gaussianRefDensity ι 1) (A⁻¹.mulVec (y - m))) (fun _ : Fin n ↦ L)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcomp_le
    exact (mul_le_mul_of_nonneg_left hcomp_le (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
      (by ring)
  have hsqrt_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = (Real.sqrt x) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]
  have hdet_inv : (Real.sqrt C.det)⁻¹ ≤ (Real.sqrt (minQuadForm C))⁻¹ ^ d := by
    have h1 := Real.sqrt_le_sqrt (minQuadForm_pow_le_det hC)
    rw [hsqrt_pow (minQuadForm C) hmin_pos.le d] at h1
    have h2 := inv_anti₀ (pow_pos (Real.sqrt_pos.mpr hmin_pos) d) h1
    rwa [inv_pow]
  set u : ι → ℝ := A⁻¹.mulVec (y - m)
  have hy_eq : y = m + A.mulVec u := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, posDefFactor_mul_inv hC, Matrix.one_mulVec, add_sub_cancel]
  have hyy : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  have hmm : 0 ≤ dotProduct m m := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (m i)
  have huu : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hy_dot : 1 + dotProduct y y ≤ 2 * (1 + dotProduct m m) * (1 + M) * (1 + dotProduct u u) := by
    have htri : dotProduct y y ≤ 2 * dotProduct m m + 2 * dotProduct (A.mulVec u) (A.mulVec u) := by
      rw [hy_eq]
      simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [sq_nonneg (m i - A.mulVec u i)]
    have hAu : dotProduct (A.mulVec u) (A.mulVec u) ≤ M * dotProduct u u :=
      dotProduct_posDefFactor_mulVec_le hC hM u
    nlinarith [mul_nonneg hmm huu, mul_nonneg hM_pos.le hmm, mul_nonneg hM_pos.le huu,
      mul_nonneg (mul_nonneg hM_pos.le hmm) huu]
  have hy_pow : (1 + dotProduct y y) ^ p ≤
      2 ^ p * (1 + dotProduct m m) ^ p * (1 + M) ^ p * (1 + dotProduct u u) ^ p := by
    have h := pow_le_pow_left₀ (by linarith) hy_dot p
    simpa only [mul_pow] using h
  have hL_pow : ‖L‖ ^ n ≤ (Real.sqrt (d : ℝ)) ^ n * (Real.sqrt (minQuadForm C))⁻¹ ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg L) hL_opNorm n
  calc (1 + dotProduct y y) ^ p * ‖iteratedFDeriv ℝ n (gaussDensity m C) y‖
      ≤ (2 ^ p * (1 + dotProduct m m) ^ p * (1 + M) ^ p * (1 + dotProduct u u) ^ p) *
          ((Real.sqrt C.det)⁻¹ * ‖iteratedFDeriv ℝ n (gaussianRefDensity ι 1) u‖ * ‖L‖ ^ n) :=
        mul_le_mul hy_pow hiter_norm (norm_nonneg _) (by positivity)
    _ = 2 ^ p * (1 + dotProduct m m) ^ p * (1 + M) ^ p *
          ((1 + dotProduct u u) ^ p * ‖iteratedFDeriv ℝ n (gaussianRefDensity ι 1) u‖) *
          ((Real.sqrt C.det)⁻¹ * ‖L‖ ^ n) := by ring
    _ ≤ 2 ^ p * (1 + dotProduct m m) ^ p * (1 + M) ^ p * K₀ *
          ((Real.sqrt (minQuadForm C))⁻¹ ^ d *
            ((Real.sqrt (d : ℝ)) ^ n * (Real.sqrt (minQuadForm C))⁻¹ ^ n)) := by
        have h1 := hK₀ u
        have h2 : (Real.sqrt C.det)⁻¹ * ‖L‖ ^ n ≤
            (Real.sqrt (minQuadForm C))⁻¹ ^ d *
              ((Real.sqrt (d : ℝ)) ^ n * (Real.sqrt (minQuadForm C))⁻¹ ^ n) :=
          mul_le_mul hdet_inv hL_pow (by positivity) (by positivity)
        have h3 : 0 ≤ (1 + dotProduct u u) ^ p *
            ‖iteratedFDeriv ℝ n (gaussianRefDensity ι 1) u‖ := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
          (by positivity)
    _ = K * (1 + dotProduct m m) ^ p * (1 + M) ^ p *
          (Real.sqrt (minQuadForm C))⁻¹ ^ (d + n) := by
        dsimp only [K]; rw [pow_add]; ring

/-- Uniform (independent of `y` and `m`) bound on `‖iteratedFDeriv ℝ n (gaussDensity m C) y‖`. -/
theorem exists_norm_iteratedFDeriv_gaussDensity_le [Nonempty ι] (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {m : ι → ℝ} {C : Matrix ι ι ℝ}, C.PosDef → ∀ y : ι → ℝ,
      ‖iteratedFDeriv ℝ n (gaussDensity m C) y‖ ≤
        K * (Real.sqrt (minQuadForm C))⁻¹ ^ (Fintype.card ι + n) := by
  obtain ⟨K, hK_nn, hK⟩ := exists_weighted_norm_iteratedFDeriv_gaussDensity_le (ι := ι) n 0
  refine ⟨K, hK_nn, fun {m C} hC y ↦ ?_⟩
  let M : ℝ := 1 + ∑ i : ι, hC.1.eigenvalues i
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : ι, hC.1.eigenvalues i := Finset.sum_nonneg fun i _ ↦ (hC.eigenvalues_pos i).le
    dsimp only [M]; linarith
  have hM : ∀ v : ι → ℝ, dotProduct v (C.mulVec v) ≤ M * dotProduct v v := fun v ↦ by
    set U : Matrix ι ι ℝ := (hC.1.eigenvectorUnitary : Matrix ι ι ℝ)
    set w : ι → ℝ := Uᵀ.mulVec v
    have hquad : dotProduct v (C.mulVec v) = ∑ i : ι, hC.1.eigenvalues i * (w i) ^ 2 := by
      conv_lhs => rw [spectral_decomp_real hC.1]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      change dotProduct w ((Matrix.diagonal hC.1.eigenvalues).mulVec w) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad, ← dotProduct_eigenvectorUnitary_transpose_mulVec hC.1 v]
    change ∑ i : ι, hC.1.eigenvalues i * (w i) ^ 2 ≤ M * dotProduct w w
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    have hle : hC.1.eigenvalues i ≤ M := by
      have h1 : hC.1.eigenvalues i ≤ ∑ j : ι, hC.1.eigenvalues j :=
        Finset.single_le_sum (fun j _ ↦ (hC.eigenvalues_pos j).le) (Finset.mem_univ i)
      dsimp only [M]; linarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  simpa only [pow_zero, one_mul, mul_one] using hK hC hM_pos hM y

end GaussDerivatives


end ProbabilityTheory

module

public import PaperLib.NumericalAnalysis.Collocation.SineInterpolation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectral Sine Antiderivative Space and First-Derivative Collocation Matrix

This module develops the discrete sine and cosine transform matrices, the symmetric positive
definite spectral inverse Dirichlet Laplacian `Θ_m` and its explicit inverse `Λ_m`, the
second-order trigonometric antiderivative triple `(ṽ_M, ũ_M, z̃_M)`, bijective parameter-to-grid
recovery on the half-period grid `[0, b]`, the interior second-derivative collocation relation,
the `(M + 1) × (M + 1)` spectral first-derivative collocation matrix with closed-form cotangent
and tangent entries, and concrete harmonic-exactness, kernel-asymmetry, and parity-sharpness
benchmarks.

## Main declarations

* **Discrete sine/cosine matrices and spectral inverse Dirichlet Laplacian**:
  `SineCollocation.rawSineMatrix`, `SineCollocation.isSymm_rawSineMatrix`,
  `SineCollocation.dstOneMatrix_eq_sqrt_smul_rawSineMatrix`,
  `SineCollocation.rawSineMatrix_mul_self`, `SineCollocation.rawCosineMatrix`,
  `SineCollocation.isSymm_rawCosineMatrix`, `SineCollocation.sineInvLaplacianMatrix`,
  `SineCollocation.sineLaplacianMatrix`, `SineCollocation.isSymm_sineInvLaplacianMatrix`,
  `SineCollocation.isSymm_sineLaplacianMatrix`,
  `SineCollocation.sineInvLaplacianMatrix_mul_sineLaplacianMatrix`,
  `SineCollocation.sineLaplacianMatrix_mul_sineInvLaplacianMatrix`,
  `SineCollocation.isUnit_sineInvLaplacianMatrix`, `SineCollocation.sineInvLaplacianMatrix_inv`,
  `SineCollocation.posDef_sineInvLaplacianMatrix`.
* **Trigonometric antiderivative space and spectral first-derivative matrix**:
  `SineCollocation.trigAntiderivDeriv2`, `SineCollocation.trigAntiderivDeriv`,
  `SineCollocation.trigAntiderivVal`, `SineCollocation.contDiff_trigAntiderivDeriv2`,
  `SineCollocation.contDiff_trigAntiderivDeriv`, `SineCollocation.contDiff_trigAntiderivVal`,
  `SineCollocation.hasDerivAt_trigAntiderivVal`, `SineCollocation.hasDerivAt_trigAntiderivDeriv`,
  `SineCollocation.halfGridNode`, `SineCollocation.recoverSlope`,
  `SineCollocation.recoverSineCoeff`, `SineCollocation.trigAntiderivVal_recover_eq`,
  `SineCollocation.existsUnique_trigAntiderivVal_halfGridNode`,
  `SineCollocation.sineInvLaplacianMatrix_mulVec_trigAntiderivDeriv2`,
  `SineCollocation.cosSinModeSum`, `SineCollocation.spectralFirstDerivMatrix`,
  `SineCollocation.trigAntiderivDeriv_halfGridNode_eq_mulVec`,
  `SineCollocation.spectralFirstDerivMatrix_mulVec_ones`,
  `SineCollocation.det_spectralFirstDerivMatrix`,
  `SineCollocation.spectralFirstDerivMatrix_mulVec_halfGridNode`.
* **Closed-form entries and benchmarks**:
  `SineCollocation.spectralFirstDerivMatrix_zero_zero`,
  `SineCollocation.spectralFirstDerivMatrix_zero_of_pos_of_lt`,
  `SineCollocation.spectralFirstDerivMatrix_zero_last`,
  `SineCollocation.spectralFirstDerivMatrix_of_pos_of_lt_zero`,
  `SineCollocation.spectralFirstDerivMatrix_of_pos_of_lt_of_pos_of_lt`,
  `SineCollocation.spectralFirstDerivMatrix_of_pos_of_lt_last`,
  `SineCollocation.spectralFirstDerivMatrix_last_zero`,
  `SineCollocation.spectralFirstDerivMatrix_last_of_pos_of_lt`,
  `SineCollocation.spectralFirstDerivMatrix_last_last`,
  `SineCollocation.spectralFirstDerivMatrix_mulVec_sin_mode`,
  `SineCollocation.spectralFirstDerivMatrix_two_mulVec_sin`,
  `SineCollocation.spectralFirstDerivMatrix_four_mulVec_sin`,
  `SineCollocation.cotPairKernel_eight_two_one_ne_one_two`,
  `SineCollocation.sum_alt_mul_tan_ne_sum_mul_cot_three`.

## References

* Xiaorong Zou, *Trigonometric Interpolation Based Approach for Second Order ODE with Mixed
  Boundary Conditions*, arXiv:2505.07183 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix

namespace SineCollocation

/-! ### 3. Spectral Sine Antiderivative Space and Differentiation Matrix -/

section SpectralAntideriv

/-- Unnormalized `m × m` discrete sine matrix with `(i, j)`-entry `discreteSineMode m j i`. -/
noncomputable def rawSineMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Matrix.discreteSineMode m j i

theorem rawSineMatrix_def (m : ℕ) :
    rawSineMatrix m = Matrix.of fun i j ↦ Matrix.discreteSineMode m j i := rfl

@[simp, grind =]
theorem rawSineMatrix_apply (m : ℕ) (i j : Fin m) :
    rawSineMatrix m i j = Matrix.discreteSineMode m j i := rfl

/-- `rawSineMatrix m` is symmetric. -/
theorem isSymm_rawSineMatrix (m : ℕ) : (rawSineMatrix m).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [rawSineMatrix_apply, Matrix.discreteSineMode_apply, mul_comm (j.val + 1)]

/-- `Matrix.dstOneMatrix m` is `√(2 / (m + 1)) • rawSineMatrix m`. -/
theorem dstOneMatrix_eq_sqrt_smul_rawSineMatrix (m : ℕ) :
    Matrix.dstOneMatrix m = Real.sqrt (2 / ((m : ℝ) + 1)) • rawSineMatrix m := by
  ext i j; simp [Matrix.dstOneMatrix_apply]

/-- Orthogonality relation `S_m * S_m = ((m + 1) / 2) • 1` for `rawSineMatrix m`. -/
theorem rawSineMatrix_mul_self (m : ℕ) :
    rawSineMatrix m * rawSineMatrix m = (((m : ℝ) + 1) / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hQ := Matrix.dstOneMatrix_mul_self m
  rw [dstOneMatrix_eq_sqrt_smul_rawSineMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (by positivity)] at hQ
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  calc rawSineMatrix m * rawSineMatrix m
      = (((m : ℝ) + 1) / 2) • ((2 / ((m : ℝ) + 1)) • (rawSineMatrix m * rawSineMatrix m)) := by
          rw [smul_smul, show (((m : ℝ) + 1) / 2) * (2 / ((m : ℝ) + 1)) = 1 by field_simp, one_smul]
    _ = (((m : ℝ) + 1) / 2) • 1 := by rw [hQ]

/-- Unnormalized `m × m` discrete cosine matrix `cos(((i + 1)(j + 1) π) / (m + 1))`. -/
noncomputable def rawCosineMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Real.cos ((((i.val + 1) * (j.val + 1) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1))

theorem rawCosineMatrix_def (m : ℕ) :
    rawCosineMatrix m = Matrix.of fun i j ↦
      Real.cos ((((i.val + 1) * (j.val + 1) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) := rfl

@[simp, grind =]
theorem rawCosineMatrix_apply (m : ℕ) (i j : Fin m) :
    rawCosineMatrix m i j =
      Real.cos ((((i.val + 1) * (j.val + 1) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) := rfl

/-- `rawCosineMatrix m` is symmetric. -/
theorem isSymm_rawCosineMatrix (m : ℕ) : (rawCosineMatrix m).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [rawCosineMatrix_apply, mul_comm (i.val + 1)]

/-- Spectral inverse Dirichlet Laplacian `Θ_m = Q_m * diag(1 / (j + 1)²) * Q_m`. -/
noncomputable def sineInvLaplacianMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.dstOneMatrix m *
    Matrix.diagonal (fun j : Fin m ↦ 1 / (((j.val + 1 : ℕ) : ℝ) ^ 2)) *
    Matrix.dstOneMatrix m

theorem sineInvLaplacianMatrix_def (m : ℕ) :
    sineInvLaplacianMatrix m = Matrix.dstOneMatrix m *
      Matrix.diagonal (fun j : Fin m ↦ 1 / (((j.val + 1 : ℕ) : ℝ) ^ 2)) *
      Matrix.dstOneMatrix m := rfl

@[simp, grind =]
theorem sineInvLaplacianMatrix_apply (m : ℕ) (i k : Fin m) :
    sineInvLaplacianMatrix m i k = ∑ j : Fin m,
      Matrix.dstOneMatrix m i j * (1 / (((j.val +
          1 : ℕ) : ℝ) ^ 2)) * Matrix.dstOneMatrix m j k := by
  rw [sineInvLaplacianMatrix_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal]

/-- Spectral Dirichlet Laplacian `Λ_m = Q_m * diag((j + 1)²) * Q_m`. -/
noncomputable def sineLaplacianMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.dstOneMatrix m *
    Matrix.diagonal (fun j : Fin m ↦ (((j.val + 1 : ℕ) : ℝ) ^ 2)) *
    Matrix.dstOneMatrix m

theorem sineLaplacianMatrix_def (m : ℕ) :
    sineLaplacianMatrix m = Matrix.dstOneMatrix m *
      Matrix.diagonal (fun j : Fin m ↦ (((j.val + 1 : ℕ) : ℝ) ^ 2)) *
      Matrix.dstOneMatrix m := rfl

@[simp, grind =]
theorem sineLaplacianMatrix_apply (m : ℕ) (i k : Fin m) :
    sineLaplacianMatrix m i k = ∑ j : Fin m,
      Matrix.dstOneMatrix m i j * (((j.val + 1 : ℕ) : ℝ) ^ 2) * Matrix.dstOneMatrix m j k := by
  rw [sineLaplacianMatrix_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal]

/-- `sineInvLaplacianMatrix m` is symmetric. -/
theorem isSymm_sineInvLaplacianMatrix (m : ℕ) : (sineInvLaplacianMatrix m).IsSymm := by
  rw [sineInvLaplacianMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (Matrix.isSymm_dstOneMatrix m).eq, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- `sineLaplacianMatrix m` is symmetric. -/
theorem isSymm_sineLaplacianMatrix (m : ℕ) : (sineLaplacianMatrix m).IsSymm := by
  rw [sineLaplacianMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (Matrix.isSymm_dstOneMatrix m).eq, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma dstOne_diag_mul_dstOne_diag (m : ℕ) (d₁ d₂ : Fin m → ℝ)
    (h12 : ∀ j : Fin m, d₁ j * d₂ j = 1) :
    (Matrix.dstOneMatrix m * Matrix.diagonal d₁ * Matrix.dstOneMatrix m) *
      (Matrix.dstOneMatrix m * Matrix.diagonal d₂ * Matrix.dstOneMatrix m) = 1 := by
  calc Matrix.dstOneMatrix m * Matrix.diagonal d₁ * Matrix.dstOneMatrix m *
          (Matrix.dstOneMatrix m * Matrix.diagonal d₂ * Matrix.dstOneMatrix m)
      = Matrix.dstOneMatrix m *
          (Matrix.diagonal d₁ * (Matrix.dstOneMatrix m * Matrix.dstOneMatrix m) *
            Matrix.diagonal d₂) * Matrix.dstOneMatrix m := by simp only [Matrix.mul_assoc]
    _ = Matrix.dstOneMatrix m * (1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.dstOneMatrix m := by
          rw [Matrix.dstOneMatrix_mul_self, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            show (fun j : Fin m ↦ d₁ j * d₂ j) = fun _ ↦ 1 from funext h12, Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self]

@[simp]
theorem sineInvLaplacianMatrix_mul_sineLaplacianMatrix (m : ℕ) :
    sineInvLaplacianMatrix m * sineLaplacianMatrix m = 1 :=
  dstOne_diag_mul_dstOne_diag m _ _ fun j ↦ one_div_mul_cancel (by positivity)

@[simp]
theorem sineLaplacianMatrix_mul_sineInvLaplacianMatrix (m : ℕ) :
    sineLaplacianMatrix m * sineInvLaplacianMatrix m = 1 :=
  dstOne_diag_mul_dstOne_diag m _ _ fun j ↦ mul_one_div_cancel (by positivity)

/-- `sineInvLaplacianMatrix m` is invertible (`IsUnit`). -/
theorem isUnit_sineInvLaplacianMatrix (m : ℕ) : IsUnit (sineInvLaplacianMatrix m) :=
  ⟨⟨sineInvLaplacianMatrix m, sineLaplacianMatrix m,
    sineInvLaplacianMatrix_mul_sineLaplacianMatrix m,
    sineLaplacianMatrix_mul_sineInvLaplacianMatrix m⟩, rfl⟩

@[simp]
theorem sineInvLaplacianMatrix_inv (m : ℕ) :
    (sineInvLaplacianMatrix m)⁻¹ = sineLaplacianMatrix m :=
  Matrix.inv_eq_right_inv (sineInvLaplacianMatrix_mul_sineLaplacianMatrix m)

/-- `sineInvLaplacianMatrix m` is symmetric positive definite for every `m : ℕ`. -/
theorem posDef_sineInvLaplacianMatrix (m : ℕ) : (sineInvLaplacianMatrix m).PosDef := by
  have hinj : Function.Injective (Matrix.dstOneMatrix m).mulVec := fun x y hxy ↦ by
    calc x = (Matrix.dstOneMatrix m * Matrix.dstOneMatrix m) *ᵥ x := by
            rw [Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec]
      _ = Matrix.dstOneMatrix m *ᵥ (Matrix.dstOneMatrix m *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = Matrix.dstOneMatrix m *ᵥ (Matrix.dstOneMatrix m *ᵥ y) := by rw [hxy]
      _ = y := by rw [Matrix.mulVec_mulVec, Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec]
  have h := (Matrix.PosDef.diagonal (fun j : Fin m ↦
    show 0 < 1 / (((j.val + 1 : ℕ) : ℝ) ^ 2) by positivity)).conjTranspose_mul_mul_same hinj
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isSymm_dstOneMatrix m).eq,
    ← sineInvLaplacianMatrix_def] using h

/-- Second-derivative component `z̃_M(x) = sinePoly b M B x` of the antiderivative triple. -/
noncomputable def trigAntiderivDeriv2 (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) (x : ℝ) : ℝ :=
  sinePoly b M B x

theorem trigAntiderivDeriv2_def (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) :
    trigAntiderivDeriv2 b M B = sinePoly b M B := rfl

@[simp, grind =]
theorem trigAntiderivDeriv2_apply (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) (x : ℝ) :
    trigAntiderivDeriv2 b M B x = sinePoly b M B x := rfl

/-- First-derivative component `ũ_M(x) = a₀ - (b / π) ∑ (B_j / j) cos(j π x / b)`. -/
noncomputable def trigAntiderivDeriv (b : ℝ) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) (x : ℝ) : ℝ :=
  a₀ - (b / Real.pi) * ∑ j : Fin (M - 1),
    (B j / ((j.val + 1 : ℕ) : ℝ)) * Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b)

theorem trigAntiderivDeriv_def (b : ℝ) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    trigAntiderivDeriv b M a₀ B = fun x ↦ a₀ - (b / Real.pi) * ∑ j : Fin (M - 1),
      (B j / ((j.val + 1 : ℕ) : ℝ)) * Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b) := rfl

@[simp, grind =]
theorem trigAntiderivDeriv_apply (b : ℝ) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) (x : ℝ) :
    trigAntiderivDeriv b M a₀ B x = a₀ - (b / Real.pi) * ∑ j : Fin (M - 1),
      (B j / ((j.val + 1 : ℕ) : ℝ)) * Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b) := rfl

/-- Value component `ṽ_M(x) = a₁ + a₀ x - (b / π)² ∑ (B_j / j²) sin(j π x / b)`. -/
noncomputable def trigAntiderivVal (b : ℝ) (M : ℕ) (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ) (x : ℝ) :
    ℝ :=
  a₁ + a₀ * x - (b / Real.pi) ^ 2 * ∑ j : Fin (M - 1),
    (B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) * Real.sin (((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b)

theorem trigAntiderivVal_def (b : ℝ) (M : ℕ) (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ) :
    trigAntiderivVal b M a₀ a₁ B = fun x ↦ a₁ + a₀ * x - (b / Real.pi) ^ 2 * ∑ j : Fin (M - 1),
      (B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) * Real.sin (((j.val +
          1 : ℕ) : ℝ) * Real.pi * x / b) := rfl

@[simp, grind =]
theorem trigAntiderivVal_apply (b : ℝ) (M : ℕ) (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ) (x : ℝ) :
    trigAntiderivVal b M a₀ a₁ B x = a₁ + a₀ * x - (b / Real.pi) ^ 2 * ∑ j : Fin (M - 1),
      (B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) * Real.sin (((j.val +
          1 : ℕ) : ℝ) * Real.pi * x / b) := rfl

/-- `trigAntiderivDeriv2 b M B` is `C^n` on `ℝ`. -/
theorem contDiff_trigAntiderivDeriv2 {n : WithTop ℕ∞} (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) :
    ContDiff ℝ n (trigAntiderivDeriv2 b M B) := contDiff_sinePoly b M B

/-- `trigAntiderivDeriv b M a₀ B` is `C^n` on `ℝ`. -/
theorem contDiff_trigAntiderivDeriv {n : WithTop ℕ∞} (b : ℝ) (M : ℕ) (a₀ : ℝ)
    (B : Fin (M - 1) → ℝ) : ContDiff ℝ n (trigAntiderivDeriv b M a₀ B) := by
  rw [trigAntiderivDeriv_def]
  exact contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const b))))

/-- `trigAntiderivVal b M a₀ a₁ B` is `C^n` on `ℝ`. -/
theorem contDiff_trigAntiderivVal {n : WithTop ℕ∞} (b : ℝ) (M : ℕ) (a₀ a₁ : ℝ)
    (B : Fin (M - 1) → ℝ) : ContDiff ℝ n (trigAntiderivVal b M a₀ a₁ B) := by
  rw [trigAntiderivVal_def]
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).sub (contDiff_const.mul
    (ContDiff.sum fun j _ ↦ contDiff_const.mul
      (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const b))))

/-- Exact first derivative `HasDerivAt` of `trigAntiderivVal` when `b ≠ 0`. -/
theorem hasDerivAt_trigAntiderivVal {b : ℝ} (hb : b ≠ 0) (M : ℕ) (a₀ a₁ : ℝ)
    (B : Fin (M - 1) → ℝ) (x : ℝ) :
    HasDerivAt (trigAntiderivVal b M a₀ a₁ B) (trigAntiderivDeriv b M a₀ B x) x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have haff : HasDerivAt (fun t : ℝ ↦ a₁ + a₀ * t) a₀ x := by
    have h1 := ((hasDerivAt_id x).const_mul a₀).const_add a₁
    simpa only [mul_one, id_eq] using h1
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin (M - 1),
        (B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) * Real.sin (((j.val + 1 : ℕ) : ℝ) * Real.pi * t / b))
      (∑ j : Fin (M - 1),
        (B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) *
          (Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b) *
            (((j.val + 1 : ℕ) : ℝ) * Real.pi / b))) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ ((j.val + 1 : ℕ) : ℝ) * Real.pi * t / b)
        (((j.val + 1 : ℕ) : ℝ) * Real.pi / b) x := by
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul (((j.val + 1 : ℕ) : ℝ) * Real.pi)).div_const b)
    exact (hlin.sin).const_mul (B j / (((j.val + 1 : ℕ) : ℝ) ^ 2))
  refine (haff.sub (hsum.const_mul ((b / Real.pi) ^ 2))).congr_deriv ?_
  rw [trigAntiderivDeriv_apply, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ((j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hb, hpi, hj]

/-- Exact second derivative `HasDerivAt` of `trigAntiderivDeriv` when `b ≠ 0`. -/
theorem hasDerivAt_trigAntiderivDeriv {b : ℝ} (hb : b ≠ 0) (M : ℕ) (a₀ : ℝ)
    (B : Fin (M - 1) → ℝ) (x : ℝ) :
    HasDerivAt (trigAntiderivDeriv b M a₀ B) (trigAntiderivDeriv2 b M B x) x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin (M - 1),
        (B j / ((j.val + 1 : ℕ) : ℝ)) * Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi * t / b))
      (∑ j : Fin (M - 1),
        (B j / ((j.val + 1 : ℕ) : ℝ)) *
          (-Real.sin (((j.val + 1 : ℕ) : ℝ) * Real.pi * x / b) *
            (((j.val + 1 : ℕ) : ℝ) * Real.pi / b))) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ ((j.val + 1 : ℕ) : ℝ) * Real.pi * t / b)
        (((j.val + 1 : ℕ) : ℝ) * Real.pi / b) x := by
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul (((j.val + 1 : ℕ) : ℝ) * Real.pi)).div_const b)
    exact (hlin.cos).const_mul (B j / ((j.val + 1 : ℕ) : ℝ))
  refine ((hasDerivAt_const x a₀).sub (hsum.const_mul (b / Real.pi))).congr_deriv ?_
  rw [trigAntiderivDeriv2_apply, sinePoly_apply, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ((j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hb, hpi, hj]

/-- The `k`-th half-period collocation node `k * (b / M)` on `[0, b]`. -/
noncomputable def halfGridNode (b : ℝ) (M : ℕ) (k : ℕ) : ℝ := (k : ℝ) * (b / (M : ℝ))

theorem halfGridNode_def (b : ℝ) (M : ℕ) (k : ℕ) :
    halfGridNode b M k = (k : ℝ) * (b / (M : ℝ)) := rfl

@[simp, grind =]
theorem halfGridNode_apply (b : ℝ) (M : ℕ) (k : ℕ) :
    halfGridNode b M k = (k : ℝ) * (b / (M : ℝ)) := rfl

/-- At `k = 0`, `halfGridNode b M 0 = 0`. -/
theorem halfGridNode_zero (b : ℝ) (M : ℕ) : halfGridNode b M 0 = 0 := by simp [halfGridNode_apply]

/-- At `k = M` (`M ≠ 0`), `halfGridNode b M M = b`. -/
theorem halfGridNode_self {M : ℕ} (hM : M ≠ 0) (b : ℝ) : halfGridNode b M M = b := by
  rw [halfGridNode_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM)]

/-- At `x = 0`, `trigAntiderivVal b M a₀ a₁ B 0 = a₁`. -/
theorem trigAntiderivVal_zero (b : ℝ) (M : ℕ) (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ) :
    trigAntiderivVal b M a₀ a₁ B 0 = a₁ := by simp [trigAntiderivVal_apply]

/-- At `x = b` (`b ≠ 0`), `trigAntiderivVal b M a₀ a₁ B b = a₁ + a₀ * b`. -/
theorem trigAntiderivVal_end {b : ℝ} (hb : b ≠ 0) (M : ℕ) (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ) :
    trigAntiderivVal b M a₀ a₁ B b = a₁ + a₀ * b := by
  rw [trigAntiderivVal_apply]
  have h0 : (∑ j : Fin (M - 1),
      (B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) * Real.sin (((j.val +
          1 : ℕ) : ℝ) * Real.pi * b / b)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [mul_div_cancel_right₀ _ hb, Real.sin_nat_mul_pi, mul_zero]
  rw [h0, mul_zero, sub_zero]

/-- Affine slope `(V_M - V_0) / b` recovered from grid values `V : Fin (M + 1) → ℝ`. -/
noncomputable def recoverSlope (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) : ℝ :=
  (V (Fin.last M) - V 0) / b

theorem recoverSlope_def (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) :
    recoverSlope b M V = (V (Fin.last M) - V 0) / b := rfl

@[simp, grind =]
theorem recoverSlope_apply (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) :
    recoverSlope b M V = (V (Fin.last M) - V 0) / b := rfl

/-- Sine harmonic coefficients `B : Fin (M - 1) → ℝ` recovered from grid values `V`. -/
noncomputable def recoverSineCoeff (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) (j : Fin (M - 1)) : ℝ :=
  (((j.val + 1 : ℕ) : ℝ) ^ 2) * (2 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) *
    ∑ r : Fin (M - 1),
      rawSineMatrix (M - 1) j r *
        (V 0 * (((M : ℝ) - ((r.val + 1 : ℕ) : ℝ)) / (M : ℝ)) +
          V (Fin.last M) * (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) - V ⟨r.val + 1, by omega⟩)

theorem recoverSineCoeff_def (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) (j : Fin (M - 1)) :
    recoverSineCoeff b M V j =
      (((j.val + 1 : ℕ) : ℝ) ^ 2) * (2 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) *
        ∑ r : Fin (M - 1),
          rawSineMatrix (M - 1) j r *
            (V 0 * (((M : ℝ) - ((r.val + 1 : ℕ) : ℝ)) / (M : ℝ)) +
              V (Fin.last M) * (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) - V ⟨r.val + 1, by omega⟩) := rfl

private lemma trigAntiderivVal_interior_eq {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ) (i : Fin (M - 1)) :
    trigAntiderivVal b M a₀ a₁ B (halfGridNode b M (i.val + 1)) =
      a₁ + a₀ * halfGridNode b M (i.val + 1) -
        (b / Real.pi) ^ 2 *
          (rawSineMatrix (M - 1) *ᵥ fun j ↦ B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) i := by
  have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM).ne'
  rw [trigAntiderivVal_apply]
  congr 2
  simp only [Matrix.mulVec, dotProduct, rawSineMatrix_apply, Matrix.discreteSineMode_apply, hm1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (B j / _), halfGridNode_apply]; congr 2; push_cast; field_simp [hb, hM_ne]

/-- Grid-value recovery: `(recoverSlope b M V, V 0, recoverSineCoeff b M V)` matches `V` at all
`M + 1` nodes `halfGridNode b M` whenever `b ≠ 0` and `1 ≤ M`. -/
theorem trigAntiderivVal_recover_eq {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (V : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    trigAntiderivVal b M (recoverSlope b M V) (V 0) (recoverSineCoeff b M V)
      (halfGridNode b M k.val) = V k := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM).ne'
  have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let w : Fin (M - 1) → ℝ := fun r ↦
    V 0 * (((M : ℝ) - ((r.val + 1 : ℕ) : ℝ)) / (M : ℝ)) +
      V (Fin.last M) * (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) - V ⟨r.val + 1, by omega⟩
  have hrec_div : (fun j : Fin (M - 1) ↦
      recoverSineCoeff b M V j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) =
      (2 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) • (rawSineMatrix (M - 1) *ᵥ w) := by
    ext j
    have hj : (((j.val + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
    rw [recoverSineCoeff_def, Pi.smul_apply, smul_eq_mul]
    change ((((j.val + 1 : ℕ) : ℝ) ^ 2) * (2 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) *
        (rawSineMatrix (M - 1) *ᵥ w) j) / (((j.val + 1 : ℕ) : ℝ) ^ 2) = _
    rw [mul_assoc, mul_div_cancel_left₀ _ hj]
  rcases eq_or_ne k.val 0 with hk0 | hk0
  · have hk : k = 0 := Fin.ext hk0
    subst hk; simp
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ k.isLt) with hkM | hklt
    · have hk : k = Fin.last M := Fin.ext hkM
      subst hk
      rw [Fin.val_last, halfGridNode_self (by omega), trigAntiderivVal_end hb,
        recoverSlope_apply, div_mul_cancel₀ _ hb]; ring
    · let i : Fin (M - 1) := ⟨k.val - 1, by omega⟩
      have hk_eq : k = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hk_eq, trigAntiderivVal_interior_eq hb hM, hrec_div, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, rawSineMatrix_mul_self, hm1, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, recoverSlope_apply,
        halfGridNode_apply]
      dsimp [w]; field_simp [hb, hM_ne, hpi]; ring

/-- **Bijective parameter-to-grid recovery** for the trigonometric antiderivative space on
`halfGridNode b M`. -/
theorem existsUnique_trigAntiderivVal_halfGridNode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (V : Fin (M + 1) → ℝ) :
    ∃! p : ℝ × ℝ × (Fin (M - 1) → ℝ),
      ∀ k : Fin (M + 1),
        trigAntiderivVal b M p.1 p.2.1 p.2.2 (halfGridNode b M k.val) = V k := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM).ne'
  have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let w : Fin (M - 1) → ℝ := fun r ↦
    V 0 * (((M : ℝ) - ((r.val + 1 : ℕ) : ℝ)) / (M : ℝ)) +
      V (Fin.last M) * (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) - V ⟨r.val + 1, by omega⟩
  refine ⟨⟨recoverSlope b M V, V 0, recoverSineCoeff b M V⟩,
    trigAntiderivVal_recover_eq hb hM V, ?_⟩
  rintro ⟨a₀, a₁, B⟩ hB
  have ha₁ : a₁ = V 0 := by
    have h0 := hB 0; rwa [Fin.val_zero, halfGridNode_zero, trigAntiderivVal_zero] at h0
  have ha₀ : a₀ = recoverSlope b M V := by
    have hlast := hB (Fin.last M)
    rw [Fin.val_last, halfGridNode_self (by omega), trigAntiderivVal_end hb, ha₁] at hlast
    rw [recoverSlope_apply]; field_simp [hb]; linarith
  have hS : rawSineMatrix (M - 1) *ᵥ (fun j ↦ B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) =
      (Real.pi / b) ^ 2 • w := by
    ext i
    have hi := hB ⟨i.val + 1, by omega⟩
    rw [trigAntiderivVal_interior_eq hb hM, ha₁, ha₀, recoverSlope_apply, halfGridNode_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul]; dsimp [w]
    have hlin : (b / Real.pi) ^ 2 *
        (rawSineMatrix (M - 1) *ᵥ fun j ↦ B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) i =
        V 0 * (((M : ℝ) - ((i.val + 1 : ℕ) : ℝ)) / (M : ℝ)) +
          V (Fin.last M) * (((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) - V ⟨i.val + 1, by omega⟩ := by
      field_simp [hb, hM_ne] at hi ⊢; linarith
    calc (rawSineMatrix (M - 1) *ᵥ fun j ↦ B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) i
        = (Real.pi / b) ^ 2 * ((b / Real.pi) ^ 2 *
            (rawSineMatrix (M - 1) *ᵥ fun j ↦ B j / (((j.val + 1 : ℕ) : ℝ) ^ 2)) i) := by
              field_simp [hb, hpi]
      _ = (Real.pi / b) ^ 2 * (V 0 * (((M : ℝ) - ((i.val + 1 : ℕ) : ℝ)) / (M : ℝ)) +
            V (Fin.last M) * (((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) - V ⟨i.val + 1, by omega⟩) := by
              rw [hlin]
  have hB_eq : B = recoverSineCoeff b M V := by
    have hdiv := congrArg (rawSineMatrix (M - 1)).mulVec hS
    rw [Matrix.mulVec_mulVec, rawSineMatrix_mul_self, hm1, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul] at hdiv
    ext j
    have hj := congrFun hdiv j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    have hj_pos : (((j.val + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
    rw [recoverSineCoeff_def]
    change B j = (((j.val + 1 : ℕ) : ℝ) ^ 2) * (2 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) *
      (rawSineMatrix (M - 1) *ᵥ w) j
    field_simp [hb, hM_ne, hj_pos] at hj ⊢; linarith
  exact Prod.ext ha₀ (Prod.ext ha₁ hB_eq)

/-- **Interior second-derivative collocation relation** via `sineInvLaplacianMatrix (M - 1)`. -/
theorem sineInvLaplacianMatrix_mulVec_trigAntiderivDeriv2 {b : ℝ} (hb : b ≠ 0) {M : ℕ}
    (hM : 1 ≤ M) (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ) (i : Fin (M - 1)) :
    (sineInvLaplacianMatrix (M - 1) *ᵥ
      fun r : Fin (M - 1) ↦ trigAntiderivDeriv2 b M B (halfGridNode b M (r.val + 1))) i =
    (trigAntiderivVal b M a₀ a₁ B (halfGridNode b M 0) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) *
        ((M : ℝ) - ((i.val + 1 : ℕ) : ℝ)) +
      (trigAntiderivVal b M a₀ a₁ B (halfGridNode b M M) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) *
        ((i.val + 1 : ℕ) : ℝ) -
      (Real.pi ^ 2 / b ^ 2) * trigAntiderivVal b M a₀ a₁ B (halfGridNode b M (i.val + 1)) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM).ne'
  have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hz : (fun r : Fin (M - 1) ↦ trigAntiderivDeriv2 b M B (halfGridNode b M (r.val + 1))) =
      rawSineMatrix (M - 1) *ᵥ B := by
    ext r
    simp only [trigAntiderivDeriv2_apply, sinePoly_apply, halfGridNode_apply, Matrix.mulVec,
      dotProduct, rawSineMatrix_apply, Matrix.discreteSineMode_apply, hm1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (B j)]; congr 2; push_cast; field_simp [hb, hM_ne]
  have hTheta : sineInvLaplacianMatrix (M - 1) *ᵥ (rawSineMatrix (M - 1) *ᵥ B) =
      rawSineMatrix (M - 1) *ᵥ fun j ↦ B j / (((j.val + 1 : ℕ) : ℝ) ^ 2) := by
    let D := Matrix.diagonal (fun j : Fin (M - 1) ↦ 1 / (((j.val + 1 : ℕ) : ℝ) ^ 2))
    have hmat : sineInvLaplacianMatrix (M - 1) * rawSineMatrix (M - 1) =
        rawSineMatrix (M - 1) * D := by
      rw [sineInvLaplacianMatrix_def, dstOneMatrix_eq_sqrt_smul_rawSineMatrix (M - 1), hm1]
      change (Real.sqrt (2 / (M : ℝ)) • rawSineMatrix (M - 1) * D *
          (Real.sqrt (2 / (M : ℝ)) • rawSineMatrix (M - 1))) * rawSineMatrix (M - 1) = _
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        smul_smul, Real.mul_self_sqrt (by positivity), Matrix.mul_assoc, Matrix.mul_assoc,
        rawSineMatrix_mul_self, hm1, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        show (2 / (M : ℝ)) * ((M : ℝ) / 2) = 1 by field_simp [hM_ne], one_smul]
    rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]
    congr 1; ext j; simp [D, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
  rw [hz, hTheta, halfGridNode_zero, trigAntiderivVal_zero, halfGridNode_self (by omega),
    trigAntiderivVal_end hb, trigAntiderivVal_interior_eq hb hM, halfGridNode_apply]
  field_simp [hb, hM_ne, hpi]; ring

/-- Mode-sum kernel `∑_{j = 1}^{M - 1} j cos(2π i j / (2 M)) sin(2π k j / (2 M))`. -/
noncomputable def cosSinModeSum (M i k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 M,
    (j : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * (j : ℝ) / (2 * (M : ℝ))) *
      Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (M : ℝ)))

theorem cosSinModeSum_def (M i k : ℕ) :
    cosSinModeSum M i k = ∑ j ∈ Finset.Ico 1 M,
      (j : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * (j : ℝ) / (2 * (M : ℝ))) *
        Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (M : ℝ))) := rfl

@[simp, grind =]
theorem cosSinModeSum_apply (M i k : ℕ) :
    cosSinModeSum M i k = ∑ j ∈ Finset.Ico 1 M,
      (j : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * (j : ℝ) / (2 * (M : ℝ))) *
        Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (2 * (M : ℝ))) := rfl

private lemma sum_Ico_eq_sum_fin_sub_one (M : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.Ico 1 M, f r) = ∑ r : Fin (M - 1), f (r.val + 1) := by
  rw [Finset.sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range (fun r ↦ f (r + 1))]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [add_comm 1 r]

private lemma sum_fin_succ_three_parts {M : ℕ} (hM : 1 ≤ M) (g0 gM : ℝ) (gMid : ℕ → ℝ)
    (V : Fin (M + 1) → ℝ) :
    (∑ k : Fin (M + 1),
      ((if k.val = 0 then g0 else 0) +
        (if 0 < k.val ∧ k.val < M then gMid k.val else 0) +
        (if k.val = M then gM else 0)) * V k) =
    g0 * V 0 + (∑ r : Fin (M - 1), gMid (r.val + 1) * V ⟨r.val + 1, by omega⟩) +
      gM * V (Fin.last M) := by
  have hpt : ∀ k : Fin (M + 1),
      ((if k.val = 0 then g0 else 0) +
        (if 0 < k.val ∧ k.val < M then gMid k.val else 0) +
        (if k.val = M then gM else 0)) * V k =
      (if k = 0 then g0 * V 0 else 0) +
        (if 0 < k.val ∧ k.val < M then gMid k.val * V k else 0) +
        (if k = Fin.last M then gM * V (Fin.last M) else 0) := fun k ↦ by
    have hk0_iff : k.val = 0 ↔ k = 0 := ⟨fun h ↦ Fin.ext h, fun h ↦ h ▸ rfl⟩
    have hkM_iff : k.val = M ↔ k = Fin.last M := ⟨fun h ↦ Fin.ext h, fun h ↦ h ▸ rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      have h0M : (0 : ℕ) ≠ M := by omega
      have h0last : (0 : Fin (M + 1)) ≠ Fin.last M := fun h ↦ h0M (congrArg Fin.val h)
      simp [h0M, h0last]
    · by_cases hkM : k = Fin.last M
      · subst hkM
        have hM0 : M ≠ 0 := by omega
        simp [hk0, hM0]
      · have h1 : k.val ≠ 0 := mt hk0_iff.mp hk0
        have h2 : k.val ≠ M := mt hkM_iff.mp hkM
        have hmid : 0 < k.val ∧ k.val < M := by omega
        simp [hk0, hkM, h1, h2, hmid]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 2
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (r : Fin (M - 1)) _ ↦ (⟨r.val + 1, by omega⟩ : Fin (M + 1)))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun k hk ↦ by
      have hk' : 0 < k.val ∧ k.val < M := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun r _ ↦ rfl)).symm

/-- The `(M + 1) × (M + 1)` spectral first-derivative collocation matrix on `[0, b]`. -/
noncomputable def spectralFirstDerivMatrix (b : ℝ) (M : ℕ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i k ↦
    (if k.val = 0 then
      -(1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
        ∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r
    else 0) +
    (if 0 < k.val ∧
        k.val < M then (2 * Real.pi / (b * (M : ℝ))) * cosSinModeSum M i.val k.val else 0) +
    (if k.val = M then
      (1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
        ∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r
    else 0)

theorem spectralFirstDerivMatrix_def (b : ℝ) (M : ℕ) :
    spectralFirstDerivMatrix b M = Matrix.of fun i k ↦
      (if k.val = 0 then
        -(1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
          ∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r
      else 0) +
      (if 0 < k.val ∧
          k.val < M then (2 * Real.pi / (b * (M : ℝ))) * cosSinModeSum M i.val k.val else 0) +
      (if k.val = M then
        (1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
          ∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r
      else 0) := rfl

@[simp, grind =]
theorem spectralFirstDerivMatrix_apply (b : ℝ) (M : ℕ) (i k : Fin (M + 1)) :
    spectralFirstDerivMatrix b M i k =
      (if k.val = 0 then
        -(1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
          ∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r
      else 0) +
      (if 0 < k.val ∧
          k.val < M then (2 * Real.pi / (b * (M : ℝ))) * cosSinModeSum M i.val k.val else 0) +
      (if k.val = M then
        (1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
          ∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r
      else 0) := rfl

/-- **Exact spectral first-derivative matrix action**: `U = spectralFirstDerivMatrix b M *ᵥ V`
whenever `b ≠ 0` and `1 ≤ M`. -/
theorem trigAntiderivDeriv_halfGridNode_eq_mulVec {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ) :
    (fun i : Fin (M + 1) ↦ trigAntiderivDeriv b M a₀ B (halfGridNode b M i.val)) =
      spectralFirstDerivMatrix b M *ᵥ
        (fun k : Fin (M + 1) ↦ trigAntiderivVal b M a₀ a₁ B (halfGridNode b M k.val)) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM).ne'
  have hm1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let V : Fin (M + 1) → ℝ := fun k ↦ trigAntiderivVal b M a₀ a₁ B (halfGridNode b M k.val)
  have hp_eq : (⟨a₀, a₁, B⟩ : ℝ × ℝ × (Fin (M - 1) → ℝ)) =
      ⟨recoverSlope b M V, V 0, recoverSineCoeff b M V⟩ :=
    (existsUnique_trigAntiderivVal_halfGridNode hb hM V).unique (fun _ ↦ rfl)
      (trigAntiderivVal_recover_eq hb hM V)
  have ha₀ : a₀ = recoverSlope b M V := congrArg Prod.fst hp_eq
  have hB : B = recoverSineCoeff b M V := congrArg (fun p ↦ p.2.2) hp_eq
  ext i
  change trigAntiderivDeriv b M a₀ B (halfGridNode b M i.val) =
      (spectralFirstDerivMatrix b M *ᵥ V) i
  rw [ha₀, hB, trigAntiderivDeriv_apply, recoverSlope_apply]
  let w : Fin (M - 1) → ℝ := fun r ↦
    V 0 * (((M : ℝ) - ((r.val + 1 : ℕ) : ℝ)) / (M : ℝ)) +
      V (Fin.last M) * (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) - V ⟨r.val + 1, by omega⟩
  have hsum_eq : (b / Real.pi) * (∑ j : Fin (M - 1),
      (recoverSineCoeff b M V j / ((j.val + 1 : ℕ) : ℝ)) *
        Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi * halfGridNode b M i.val / b)) =
      (2 * Real.pi / (b * (M : ℝ))) *
        ∑ r : Fin (M - 1), cosSinModeSum M i.val (r.val + 1) * w r := by
    have hterm : ∀ j : Fin (M - 1),
        (b / Real.pi) * ((recoverSineCoeff b M V j / ((j.val + 1 : ℕ) : ℝ)) *
          Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi * halfGridNode b M i.val / b)) =
        ∑ r : Fin (M - 1),
          (2 * Real.pi / (b * (M : ℝ))) *
            (((j.val + 1 : ℕ) : ℝ) *
              Real.cos (2 * Real.pi * (i.val : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) *
              Real.sin (2 * Real.pi * ((r.val + 1 : ℕ) : ℝ) * ((j.val +
                  1 : ℕ) : ℝ) / (2 * (M : ℝ)))) *
            w r := fun j ↦ by
      have hj : ((j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcos : Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi * halfGridNode b M i.val / b) =
          Real.cos (2 * Real.pi * (i.val : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) := by
        rw [halfGridNode_apply]; congr 1; field_simp [hb, hM_ne]
      rw [recoverSineCoeff_def, hcos]
      change (b / Real.pi) * (((((j.val + 1 : ℕ) : ℝ) ^ 2) * (2 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) *
          ∑ r : Fin (M - 1), rawSineMatrix (M - 1) j r * w r) / ((j.val + 1 : ℕ) : ℝ) *
          Real.cos (2 * Real.pi * (i.val : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (2 * (M : ℝ)))) = _
      rw [mul_div_right_comm, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsin : rawSineMatrix (M - 1) j r =
          Real.sin (2 * Real.pi * ((r.val + 1 : ℕ) : ℝ) * ((j.val +
              1 : ℕ) : ℝ) / (2 * (M : ℝ))) := by
        rw [rawSineMatrix_apply, Matrix.discreteSineMode_apply, hm1]
        congr 1; push_cast; field_simp [hM_ne]
      rw [hsin]; field_simp [hb, hM_ne, hpi, hj]
    rw [Finset.mul_sum]; simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [cosSinModeSum_apply, sum_Ico_eq_sum_fin_sub_one]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [hsum_eq]
  have hmulvec : (spectralFirstDerivMatrix b M *ᵥ V) i =
      (-(1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
          ∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r) * V 0 +
        (∑ r : Fin (M - 1),
          ((2 * Real.pi / (b * (M : ℝ))) * cosSinModeSum M i.val (r.val + 1)) *
            V ⟨r.val + 1, by omega⟩) +
        ((1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
          ∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r) * V
              (Fin.last M) := by
    simpa only [Matrix.mulVec, dotProduct, spectralFirstDerivMatrix_apply] using
      sum_fin_succ_three_parts hM
        (-(1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
          ∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r)
        ((1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
          ∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r)
        (fun k ↦ (2 * Real.pi / (b * (M : ℝ))) * cosSinModeSum M i.val k) V
  rw [hmulvec, sum_Ico_eq_sum_fin_sub_one, sum_Ico_eq_sum_fin_sub_one]
  have hsub_r : (∑ r : Fin (M - 1),
      (((M - (r.val + 1) : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val (r.val + 1)) =
      ∑ r : Fin (M - 1),
        (((M : ℝ) - ((r.val + 1 : ℕ) : ℝ)) / (M : ℝ)) * cosSinModeSum M i.val (r.val + 1) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Nat.cast_sub (by omega)]
  rw [hsub_r]
  have hsplit : (2 * Real.pi / (b * (M : ℝ))) *
      (∑ r : Fin (M - 1), cosSinModeSum M i.val (r.val + 1) * w r) =
      ((2 * Real.pi / (b * (M : ℝ))) * ∑ r : Fin (M - 1),
          (((M : ℝ) - ((r.val + 1 : ℕ) : ℝ)) / (M : ℝ)) * cosSinModeSum M i.val (r.val + 1)) * V 0 +
      ((2 * Real.pi / (b * (M : ℝ))) * ∑ r : Fin (M - 1),
          (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val (r.val + 1)) * V (Fin.last M) -
      ∑ r : Fin (M - 1),
        ((2 * Real.pi / (b * (M : ℝ))) * cosSinModeSum M i.val (r.val + 1)) *
          V ⟨r.val + 1, by omega⟩ := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp [w]; ring
  rw [hsplit]; ring

/-- Constant vectors lie in the kernel of `spectralFirstDerivMatrix b M`. -/
@[simp]
theorem spectralFirstDerivMatrix_mulVec_ones (b : ℝ) (M : ℕ) :
    spectralFirstDerivMatrix b M *ᵥ (fun _ ↦ 1) = 0 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · ext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; simp [Matrix.mulVec, dotProduct, spectralFirstDerivMatrix_apply]
  · have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    ext i
    have hmv : (spectralFirstDerivMatrix b M *ᵥ (fun _ ↦ 1)) i =
        (-(1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
            ∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r) * 1 +
          (∑ r : Fin (M - 1),
            ((2 * Real.pi / (b * (M : ℝ))) * cosSinModeSum M i.val (r.val + 1)) * 1) +
          ((1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
            ∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r) * 1 := by
      simpa only [Matrix.mulVec, dotProduct, spectralFirstDerivMatrix_apply] using
        sum_fin_succ_three_parts hM
          (-(1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
            ∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r)
          ((1 / b) - (2 * Real.pi / (b * (M : ℝ))) *
            ∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r)
          (fun k ↦ (2 * Real.pi / (b * (M : ℝ))) * cosSinModeSum M i.val k) (fun _ ↦ 1)
    rw [hmv, sum_Ico_eq_sum_fin_sub_one, sum_Ico_eq_sum_fin_sub_one, Pi.zero_apply]
    simp only [mul_one]
    have hcomb :
        (∑ r : Fin (M - 1),
          (((M - (r.val + 1) : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val (r.val + 1)) +
        (∑ r : Fin (M - 1),
          (((r.val + 1 : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val (r.val + 1)) =
        ∑ r : Fin (M - 1), cosSinModeSum M i.val (r.val + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_sub (by omega)]; field_simp [hM_ne]; ring
    rw [← Finset.mul_sum]
    linear_combination -(2 * Real.pi / (b * (M : ℝ))) * hcomb

/-- `spectralFirstDerivMatrix b M` is singular: its determinant vanishes identically. -/
@[simp]
theorem det_spectralFirstDerivMatrix (b : ℝ) (M : ℕ) : (spectralFirstDerivMatrix b M).det = 0 := by
  by_contra hdet
  exact one_ne_zero (congrFun
    (Matrix.eq_zero_of_mulVec_eq_zero hdet (spectralFirstDerivMatrix_mulVec_ones b M)) 0)

/-- Affine exactness: `spectralFirstDerivMatrix b M` differentiates `halfGridNode b M` to `1`. -/
theorem spectralFirstDerivMatrix_mulVec_halfGridNode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) :
    spectralFirstDerivMatrix b M *ᵥ (fun k ↦ halfGridNode b M k.val) = fun _ ↦ 1 := by
  simpa [trigAntiderivVal_apply, trigAntiderivDeriv_apply] using
    (trigAntiderivDeriv_halfGridNode_eq_mulVec hb hM 1 0 0).symm

private lemma cosSinModeSum_zero {M r : ℕ} (hM : 2 ≤ M) (hr0 : 0 < r) (hrM : r < M) :
    cosSinModeSum M 0 r =
      (-1 : ℝ) ^ (r + 1) * ((M : ℝ) / 2) * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ))) := by
  rw [cosSinModeSum_apply, ← sum_Ico_mul_sin_eq_cot (by omega) hr0 (by omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]; congr 2; ring

private lemma cosSinModeSum_self_even {M r : ℕ} (hM : 2 ≤ M) (hEven : Even M)
    (hr0 : 0 < r) (hrM : r < M) :
    cosSinModeSum M M r =
      (-1 : ℝ) ^ r * ((M : ℝ) / 2) * Real.tan (Real.pi * (r : ℝ) / (2 * (M : ℝ))) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [cosSinModeSum_apply, ← sum_alt_mul_sin_eq_tan_of_even hM hEven hr0 hrM]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * Real.pi * (M : ℝ) * (j : ℝ) / (2 * (M : ℝ)) = (j : ℝ) * Real.pi by
    field_simp [hM_ne], Real.cos_nat_mul_pi]
  congr 1; · ring
  · congr 1; ring

private lemma scale_half_cancel (b : ℝ) {M : ℝ} (hM : M ≠ 0) :
    (2 * Real.pi / (b * M)) * (M / 2) = Real.pi / b := by
  calc (2 * Real.pi / (b * M)) * (M / 2) = (Real.pi / b) * ((2 * M) / (2 * M)) := by ring
    _ = Real.pi / b := by rw [div_self (mul_ne_zero two_ne_zero hM), mul_one]

private lemma scale_sub_half_cancel (b r : ℝ) {M : ℝ} (hM : M ≠ 0) :
    (2 * Real.pi / (b * M)) * ((M - r) / M) * (M / 2) = Real.pi / b - (Real.pi / (b * M)) * r := by
  calc (2 * Real.pi / (b * M)) * ((M - r) / M) * (M / 2)
      = ((2 * Real.pi / (b * M)) * (M / 2)) * ((M - r) / M) := by ring
    _ = (Real.pi / b) * (1 - r / M) := by rw [scale_half_cancel b hM, sub_div, div_self hM]
    _ = Real.pi / b - (Real.pi / (b * M)) * r := by ring

/-- Closed-form `(0, 0)`-entry of `spectralFirstDerivMatrix b M` for `2 ≤ M`. -/
theorem spectralFirstDerivMatrix_zero_zero {M : ℕ} (hM : 2 ≤ M) (b : ℝ) :
    spectralFirstDerivMatrix b M 0 0 =
      (Real.pi / b) *
          (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ r * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) -
        (Real.pi / (b * (M : ℝ))) *
          (∑ r ∈ Finset.Ico 1 M,
            (-1 : ℝ) ^ r * (r : ℝ) * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) -
        1 / b := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [spectralFirstDerivMatrix_apply]
  simp only [Fin.val_zero, ite_true, lt_self_iff_false, false_and, ite_false, add_zero,
    show ¬ (0 = M) by omega]
  have hsum : (2 * Real.pi / (b * (M : ℝ))) *
      (∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M 0 r) =
      -(Real.pi / b) *
          (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ r * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) +
        (Real.pi / (b * (M : ℝ))) *
          (∑ r ∈ Finset.Ico 1 M,
            (-1 : ℝ) ^ r * (r : ℝ) * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_Ico.mp hr with ⟨hr0, hrM⟩
    rw [cosSinModeSum_zero hM hr0 hrM, Nat.cast_sub hrM.le, pow_succ]
    linear_combination ((-1 : ℝ) ^ r * (-1) * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) *
      scale_sub_half_cancel b (r : ℝ) hM_ne
  linarith

/-- Closed-form interior row-`0` entry `(0, k)` (`0 < k < M`) of `spectralFirstDerivMatrix b M`. -/
theorem spectralFirstDerivMatrix_zero_of_pos_of_lt {M : ℕ} (hM : 2 ≤ M) (b : ℝ)
    {k : Fin (M + 1)} (hk0 : 0 < k.val) (hkM : k.val < M) :
    spectralFirstDerivMatrix b M 0 k =
      -(Real.pi / b) * (-1 : ℝ) ^ k.val * Real.cot (Real.pi * (k.val : ℝ) / (2 * (M : ℝ))) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [spectralFirstDerivMatrix_apply]
  simp only [Fin.val_zero, show k.val ≠ 0 by omega, show k.val ≠ M by omega, hk0, hkM, and_self,
    ite_true, ite_false, zero_add, add_zero]
  rw [cosSinModeSum_zero hM hk0 hkM, pow_succ]
  linear_combination ((-1 : ℝ) ^ k.val * (-1) * Real.cot (Real.pi * (k.val : ℝ) / (2 * (M : ℝ)))) *
    scale_half_cancel b hM_ne

/-- Closed-form `(0, M)`-entry of `spectralFirstDerivMatrix b M` for `2 ≤ M`. -/
theorem spectralFirstDerivMatrix_zero_last {M : ℕ} (hM : 2 ≤ M) (b : ℝ) :
    spectralFirstDerivMatrix b M 0 (Fin.last M) =
      (Real.pi / (b * (M : ℝ))) *
          (∑ r ∈ Finset.Ico 1 M,
            (-1 : ℝ) ^ r * (r : ℝ) * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) +
        1 / b := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [spectralFirstDerivMatrix_apply]
  simp only [Fin.val_zero, Fin.val_last, show M ≠ 0 by omega, lt_self_iff_false, and_false,
    ite_false, ite_true, zero_add]
  have hsum : (2 * Real.pi / (b * (M : ℝ))) *
      (∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M 0 r) =
      -(Real.pi / (b * (M : ℝ))) *
        (∑ r ∈ Finset.Ico 1 M,
          (-1 : ℝ) ^ r * (r : ℝ) * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_Ico.mp hr with ⟨hr0, hrM⟩
    rw [cosSinModeSum_zero hM hr0 hrM, pow_succ]
    linear_combination ((-1 : ℝ) ^ r * (-1) * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ))) *
      ((r : ℝ) / (M : ℝ))) * scale_half_cancel b hM_ne
  linarith

/-- Closed-form `(i, 0)`-entry (`0 < i < M`) of `spectralFirstDerivMatrix b M`. -/
theorem spectralFirstDerivMatrix_of_pos_of_lt_zero {M : ℕ} (hM : 2 ≤ M) (b : ℝ)
    {i : Fin (M + 1)} (hi0 : 0 < i.val) (hiM : i.val < M) :
    spectralFirstDerivMatrix b M i 0 =
      (Real.pi / (2 * b)) *
          (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (i.val + r) * cotPairKernel (2 * M) r i.val) -
        (Real.pi / (2 * b * (M : ℝ))) *
          (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (i.val + r) * (r : ℝ) * cotPairKernel (2 * M) r i.val) -
        1 / b := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [spectralFirstDerivMatrix_apply]
  simp only [Fin.val_zero, ite_true, lt_self_iff_false, false_and, ite_false, add_zero,
    show ¬ (0 = M) by omega]
  have hsum : (2 * Real.pi / (b * (M : ℝ))) *
      (∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r) =
      -(Real.pi / (2 * b)) *
          (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (i.val + r) * cotPairKernel (2 * M) r i.val) +
        (Real.pi / (2 * b * (M : ℝ))) *
          (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (i.val +
              r) * (r : ℝ) * cotPairKernel (2 * M) r i.val) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_Ico.mp hr with ⟨hr0, hrM⟩
    rw [cosSinModeSum_apply, sum_mul_cos_mul_sin_eq_cotPairKernel hM hi0 hiM hr0 hrM,
      Nat.cast_sub hrM.le, pow_succ]
    linear_combination ((-1 : ℝ) ^ (i.val + r) * (-1) * cotPairKernel (2 * M) r i.val / 2) *
      scale_sub_half_cancel b (r : ℝ) hM_ne
  linarith

/-- Closed-form interior `(i, k)`-entry (`0 < i < M`, `0 < k < M`) of
`spectralFirstDerivMatrix b M`. -/
theorem spectralFirstDerivMatrix_of_pos_of_lt_of_pos_of_lt {M : ℕ} (hM : 2 ≤ M) (b : ℝ)
    {i k : Fin (M + 1)} (hi0 : 0 < i.val) (hiM : i.val < M) (hk0 : 0 < k.val) (hkM : k.val < M) :
    spectralFirstDerivMatrix b M i k =
      -(Real.pi / (2 * b)) * (-1 : ℝ) ^ (i.val + k.val) * cotPairKernel (2 * M) k.val i.val := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [spectralFirstDerivMatrix_apply]
  simp only [show k.val ≠ 0 by omega, show k.val ≠ M by omega, hk0, hkM, and_self, ite_true,
    ite_false, zero_add, add_zero]
  rw [cosSinModeSum_apply, sum_mul_cos_mul_sin_eq_cotPairKernel hM hi0 hiM hk0 hkM, pow_succ]
  linear_combination ((-1 : ℝ) ^ (i.val + k.val) * (-1) * cotPairKernel (2 * M) k.val i.val / 2) *
    scale_half_cancel b hM_ne

/-- Closed-form `(i, M)`-entry (`0 < i < M`) of `spectralFirstDerivMatrix b M`. -/
theorem spectralFirstDerivMatrix_of_pos_of_lt_last {M : ℕ} (hM : 2 ≤ M) (b : ℝ)
    {i : Fin (M + 1)} (hi0 : 0 < i.val) (hiM : i.val < M) :
    spectralFirstDerivMatrix b M i (Fin.last M) =
      (Real.pi / (2 * b * (M : ℝ))) *
          (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (i.val + r) * (r : ℝ) * cotPairKernel (2 * M) r i.val) +
        1 / b := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [spectralFirstDerivMatrix_apply]
  simp only [Fin.val_last, show M ≠ 0 by omega, lt_self_iff_false, and_false, ite_false, ite_true,
    zero_add]
  have hsum : (2 * Real.pi / (b * (M : ℝ))) *
      (∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M i.val r) =
      -(Real.pi / (2 * b * (M : ℝ))) *
        (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (i.val +
            r) * (r : ℝ) * cotPairKernel (2 * M) r i.val) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_Ico.mp hr with ⟨hr0, hrM⟩
    rw [cosSinModeSum_apply, sum_mul_cos_mul_sin_eq_cotPairKernel hM hi0 hiM hr0 hrM, pow_succ]
    linear_combination ((-1 : ℝ) ^ (i.val + r) * (-1) * cotPairKernel (2 * M) r i.val *
      ((r : ℝ) / (2 * (M : ℝ)))) * scale_half_cancel b hM_ne
  linarith

/-- Closed-form `(M, 0)`-entry of `spectralFirstDerivMatrix b M` for even `M ≥ 2`. -/
theorem spectralFirstDerivMatrix_last_zero {M : ℕ} (hM : 2 ≤ M) (hEven : Even M) (b : ℝ) :
    spectralFirstDerivMatrix b M (Fin.last M) 0 =
      -(Real.pi / b) *
          (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ r * Real.tan (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) -
        (Real.pi / (b * (M : ℝ))) *
          (∑ r ∈ Finset.Ico 1 M, (r : ℝ) * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) -
        1 / b := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [spectralFirstDerivMatrix_apply]
  simp only [Fin.val_last, Fin.val_zero, ite_true, lt_self_iff_false, false_and, ite_false,
    add_zero, show ¬ (0 = M) by omega]
  have hsum : (2 * Real.pi / (b * (M : ℝ))) *
      (∑ r ∈ Finset.Ico 1 M, (((M - r : ℕ) : ℝ) / (M : ℝ)) * cosSinModeSum M M r) =
      (Real.pi / b) *
          (∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ r * Real.tan (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) +
        (Real.pi / (b * (M : ℝ))) *
          (∑ r ∈ Finset.Ico 1 M,
            (-1 : ℝ) ^ (r + 1) * (r : ℝ) * Real.tan (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_Ico.mp hr with ⟨hr0, hrM⟩
    rw [cosSinModeSum_self_even hM hEven hr0 hrM, Nat.cast_sub hrM.le, pow_succ]
    linear_combination ((-1 : ℝ) ^ r * Real.tan (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) *
      scale_sub_half_cancel b (r : ℝ) hM_ne
  rw [sum_alt_mul_tan_eq_sum_mul_cot hM hEven] at hsum; linarith

/-- Closed-form `(M, k)`-entry (`0 < k < M`) of `spectralFirstDerivMatrix b M` for even `M ≥ 2`. -/
theorem spectralFirstDerivMatrix_last_of_pos_of_lt {M : ℕ} (hM : 2 ≤ M) (hEven : Even M) (b : ℝ)
    {k : Fin (M + 1)} (hk0 : 0 < k.val) (hkM : k.val < M) :
    spectralFirstDerivMatrix b M (Fin.last M) k =
      (Real.pi / b) * (-1 : ℝ) ^ k.val * Real.tan (Real.pi * (k.val : ℝ) / (2 * (M : ℝ))) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [spectralFirstDerivMatrix_apply]
  simp only [Fin.val_last, show k.val ≠ 0 by omega, show k.val ≠ M by omega, hk0, hkM, and_self,
    ite_true, ite_false, zero_add, add_zero]
  rw [cosSinModeSum_self_even hM hEven hk0 hkM]
  linear_combination ((-1 : ℝ) ^ k.val * Real.tan (Real.pi * (k.val : ℝ) / (2 * (M : ℝ)))) *
    scale_half_cancel b hM_ne

/-- Closed-form `(M, M)`-entry of `spectralFirstDerivMatrix b M` for even `M ≥ 2`. -/
theorem spectralFirstDerivMatrix_last_last {M : ℕ} (hM : 2 ≤ M) (hEven : Even M) (b : ℝ) :
    spectralFirstDerivMatrix b M (Fin.last M) (Fin.last M) =
      (Real.pi / (b * (M : ℝ))) *
          (∑ r ∈ Finset.Ico 1 M, (r : ℝ) * Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) +
        1 / b := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hM).ne'
  rw [spectralFirstDerivMatrix_apply]
  simp only [Fin.val_last, show M ≠ 0 by omega, lt_self_iff_false, and_false, ite_false, ite_true,
    zero_add]
  have hsum : (2 * Real.pi / (b * (M : ℝ))) *
      (∑ r ∈ Finset.Ico 1 M, ((r : ℝ) / (M : ℝ)) * cosSinModeSum M M r) =
      -(Real.pi / (b * (M : ℝ))) *
        (∑ r ∈ Finset.Ico 1 M,
          (-1 : ℝ) ^ (r + 1) * (r : ℝ) * Real.tan (Real.pi * (r : ℝ) / (2 * (M : ℝ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_Ico.mp hr with ⟨hr0, hrM⟩
    rw [cosSinModeSum_self_even hM hEven hr0 hrM, pow_succ]
    linear_combination ((-1 : ℝ) ^ r * Real.tan (Real.pi * (r : ℝ) / (2 * (M : ℝ))) *
      ((r : ℝ) / (M : ℝ))) * scale_half_cancel b hM_ne
  rw [sum_alt_mul_tan_eq_sum_mul_cot hM hEven] at hsum; linarith

end SpectralAntideriv

/-! ### 4. Harmonic Exactness and Asymmetry Benchmarks -/

section Benchmarks

/-- Exact differentiation of `sin(π x / b)` by `spectralFirstDerivMatrix b M` (`b ≠ 0`, `2 ≤ M`). -/
theorem spectralFirstDerivMatrix_mulVec_sin_mode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M) :
    spectralFirstDerivMatrix b M *ᵥ
      (fun k : Fin (M + 1) ↦ Real.sin (Real.pi * halfGridNode b M k.val / b)) =
    fun k : Fin (M + 1) ↦ (Real.pi / b) * Real.cos (Real.pi * halfGridNode b M k.val / b) := by
  let j0 : Fin (M - 1) := ⟨0, by omega⟩
  let B : Fin (M - 1) → ℝ := Pi.single j0 (-(Real.pi / b) ^ 2)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hv : (fun k : Fin (M + 1) ↦ trigAntiderivVal b M 0 0 B (halfGridNode b M k.val)) =
      fun k : Fin (M + 1) ↦ Real.sin (Real.pi * halfGridNode b M k.val / b) := by
    ext k; rw [trigAntiderivVal_apply, Finset.sum_eq_single j0]
    · simp only [j0, B, Pi.single_eq_same, zero_add, zero_mul, Nat.cast_one, one_pow, div_one,
        one_mul]; field_simp [hb, hpi]; ring
    · intro j _ hj; simp [B, Pi.single_eq_of_ne hj]
    · intro hj0; exact (hj0 (Finset.mem_univ j0)).elim
  have hu : (fun k : Fin (M + 1) ↦ trigAntiderivDeriv b M 0 B (halfGridNode b M k.val)) =
      fun k : Fin (M + 1) ↦ (Real.pi / b) * Real.cos (Real.pi * halfGridNode b M k.val / b) := by
    ext k; rw [trigAntiderivDeriv_apply, Finset.sum_eq_single j0]
    · simp only [j0, B, Pi.single_eq_same, zero_add, Nat.cast_one, div_one, one_mul]
      field_simp [hb, hpi]; ring
    · intro j _ hj; simp [B, Pi.single_eq_of_ne hj]
    · intro hj0; exact (hj0 (Finset.mem_univ j0)).elim
  have hact := (trigAntiderivDeriv_halfGridNode_eq_mulVec hb (by omega) 0 0 B).symm
  rwa [hv, hu] at hact

/-- Concrete `M = 2` harmonic exactness benchmark on `sin(π x / b)`. -/
theorem spectralFirstDerivMatrix_two_mulVec_sin {b : ℝ} (hb : b ≠ 0) :
    spectralFirstDerivMatrix b 2 *ᵥ
      (fun k : Fin 3 ↦ Real.sin (Real.pi * halfGridNode b 2 k.val / b)) =
    fun k : Fin 3 ↦ (Real.pi / b) * Real.cos (Real.pi * halfGridNode b 2 k.val / b) :=
  spectralFirstDerivMatrix_mulVec_sin_mode hb le_rfl

/-- Concrete `M = 4` harmonic exactness benchmark on `sin(π x / b)`. -/
theorem spectralFirstDerivMatrix_four_mulVec_sin {b : ℝ} (hb : b ≠ 0) :
    spectralFirstDerivMatrix b 4 *ᵥ
      (fun k : Fin 5 ↦ Real.sin (Real.pi * halfGridNode b 4 k.val / b)) =
    fun k : Fin 5 ↦ (Real.pi / b) * Real.cos (Real.pi * halfGridNode b 4 k.val / b) :=
  spectralFirstDerivMatrix_mulVec_sin_mode hb (by omega)

private lemma cot_strictAnti_on_acute {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y < Real.pi / 2) : 0 < Real.cot y ∧ Real.cot y < Real.cot x := by
  have hx_sin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hy_sin : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi (hx.trans hxy) (by linarith [Real.pi_pos])
  have hy_cos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy⟩
  have hsin_lt : Real.sin x < Real.sin y :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hy.le hxy
  have hcos_lt : Real.cos y < Real.cos x :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hx.le (by linarith [Real.pi_pos]) hxy
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  exact ⟨div_pos hy_cos hy_sin, (div_lt_div_iff₀ hy_sin hx_sin).mpr (by nlinarith)⟩

/-- Asymmetry benchmark: `cotPairKernel 8 2 1 ≠ cotPairKernel 8 1 2`. -/
theorem cotPairKernel_eight_two_one_ne_one_two :
    cotPairKernel 8 2 1 ≠ cotPairKernel 8 1 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨hcot3_pos, hcot_lt⟩ := cot_strictAnti_on_acute
    (x := Real.pi / 8) (y := 3 * Real.pi / 8) (by linarith) (by linarith) (by linarith)
  have hsin3 : Real.sin (3 * Real.pi / 8) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsin1 : Real.sin (Real.pi / 8) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hp21 : cotPairKernel 8 2 1 = Real.cot (3 * Real.pi / 8) + Real.cot (Real.pi / 8) := by
    rw [cotPairKernel_def]; norm_num
    rw [cotZero_eq_cot_of_sin_ne_zero hsin3, cotZero_eq_cot_of_sin_ne_zero hsin1]
  have hp12 : cotPairKernel 8 1 2 = Real.cot (3 * Real.pi / 8) - Real.cot (Real.pi / 8) := by
    rw [cotPairKernel_def]; norm_num
    rw [show -Real.pi / 8 = -(Real.pi / 8) by ring, cotZero_neg,
      cotZero_eq_cot_of_sin_ne_zero hsin3, cotZero_eq_cot_of_sin_ne_zero hsin1]; ring
  linarith

/-- Parity-sharpness benchmark: at odd `M = 3`, `sum_alt_mul_tan_eq_sum_mul_cot` fails. -/
theorem sum_alt_mul_tan_ne_sum_mul_cot_three :
    (∑ k ∈ Finset.Ico (1 : ℕ) 3,
      (-1 : ℝ) ^ (k + 1) * (k : ℝ) * Real.tan (Real.pi * (k : ℝ) / (2 * (3 : ℝ)))) ≠
      ∑ i ∈ Finset.Ico (1 : ℕ) 3, (i : ℝ) * Real.cot (Real.pi * (i : ℝ) / (2 * (3 : ℝ))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨hcot3_pos, hcot_lt⟩ := cot_strictAnti_on_acute
    (x := Real.pi / 6) (y := Real.pi / 3) (by linarith) (by linarith) (by linarith)
  have hIco : Finset.Ico (1 : ℕ) 3 = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have h1 : Real.pi * ((1 : ℕ) : ℝ) / (2 * (3 : ℝ)) = Real.pi / 6 := by push_cast; ring
  have h2 : Real.pi * ((2 : ℕ) : ℝ) / (2 * (3 : ℝ)) = Real.pi / 3 := by push_cast; ring
  have htan6 : Real.tan (Real.pi / 6) = Real.cot (Real.pi / 3) := by
    rw [show Real.pi / 6 = Real.pi / 2 - Real.pi / 3 by ring, Real.tan_eq_sin_div_cos,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.cot_eq_cos_div_sin]
  have htan3 : Real.tan (Real.pi / 3) = Real.cot (Real.pi / 6) := by
    rw [show Real.pi / 3 = Real.pi / 2 - Real.pi / 6 by ring, Real.tan_eq_sin_div_cos,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.cot_eq_cos_div_sin]
  rw [h1, h2, htan6, htan3]
  norm_num
  linarith

end Benchmarks

end SineCollocation

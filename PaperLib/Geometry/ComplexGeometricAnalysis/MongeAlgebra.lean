/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Esymm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Trace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Complex Monge–Ampère Matrix Inequalities, Determinant Calculus, and Linear Two-Form Bridge

standard Lean axioms Hermitian positive definite matrix spectral inequalities, first and second
derivative
calculus for `det` and `log det`, and the complex linear bridge identifying `i`-invariant real
two-forms on a complex vector space with Hermitian matrices and computing top wedge-power ratios
via determinants.

## Main declarations

* Hermitian matrix spectral tools: `TauCeti.MongeAmpere.posDefInvSqrt`,
  `TauCeti.MongeAmpere.exists_unit_conjTranspose_mul_eq_one_diagonal`,
  `TauCeti.MongeAmpere.det_im_eq_zero_of_isHermitian`,
  `TauCeti.MongeAmpere.det_eq_ofReal_re_of_posDef`,
  `TauCeti.MongeAmpere.det_re_pos_of_posDef`,
  `TauCeti.MongeAmpere.det_le_of_sub_posSemidef`,
  `TauCeti.MongeAmpere.log_det_sub_le_trace_inv_mul_sub`,
  `TauCeti.MongeAmpere.am_gm_trace_inv_mul`,
  `TauCeti.MongeAmpere.trace_inv_mul_le_det_mul_trace_pow`,
  `TauCeti.MongeAmpere.quadForm_bounds_of_trace`.
* Determinant calculus: `TauCeti.MongeAmpere.hasFDerivAt_det`,
  `TauCeti.MongeAmpere.contDiff_det`,
  `TauCeti.MongeAmpere.hasDerivAt_log_det_re`,
  `TauCeti.MongeAmpere.hasDerivAt_matrix_inv`,
  `TauCeti.MongeAmpere.second_deriv_log_det_re`,
  `TauCeti.MongeAmpere.second_deriv_log_det_re_le`.
* Complex linear two-form bridge: `TauCeti.MongeAmpere.hermitianFormOfTwoForm`,
  `TauCeti.MongeAmpere.twoFormMatrix`, `TauCeti.MongeAmpere.posDef_twoFormMatrix_iff`,
  `TauCeti.MongeAmpere.wedgePow_apply_finProdFinEquiv_diag`,
  `TauCeti.MongeAmpere.wedgePow_eq_det_div_det_smul_linear`.
-/

public section
noncomputable section

open Complex ContinuousAlternatingMap Filter Matrix Set TauCeti
open scoped ComplexConjugate ComplexOrder ContDiff MatrixOrder Topology

namespace TauCeti.MongeAmpere

/-! ### Part 1: Hermitian positive definite matrix spectral inequalities -/

section HermitianMatrices

variable {n : ℕ}

/-- The inverse Hermitian square root `A^{-1/2}` of a positive definite complex matrix `A`. -/
def posDefInvSqrt {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) : Matrix (Fin n) (Fin n) ℂ :=
  (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (fun i ↦ (((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
    star (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

/-- The inverse square root of a positive definite matrix is Hermitian. -/
theorem isHermitian_posDefInvSqrt {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    (posDefInvSqrt hA).IsHermitian := by
  unfold posDefInvSqrt Matrix.IsHermitian
  simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  congr 1; congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `posDefInvSqrt hA` is a unit in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isUnit_posDefInvSqrt {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    IsUnit (posDefInvSqrt hA) := by
  unfold posDefInvSqrt
  have hU : IsUnit (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) :=
    Unitary.isUnit_coe
  have hD : IsUnit (diagonal (fun i : Fin n ↦ (((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℝ) : ℂ))) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hA.eigenvalues_pos i)))
  exact (hU.mul hD).mul (Unitary.isUnit_coe.star)

/-- `posDefInvSqrt hA` satisfies `S * A * S = 1`. -/
theorem posDefInvSqrt_mul_self_mul {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    posDefInvSqrt hA * A * posDefInvSqrt hA = 1 := by
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let Dinv : Matrix (Fin n) (Fin n) ℂ :=
    diagonal (fun i ↦ (((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℝ) : ℂ))
  have hUU : U * star U = 1 := by simp [U]
  have hUstarU : star U * U = 1 := by simp [U]
  have hspec : A = U * diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ)) * star U := by
    have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hS : posDefInvSqrt hA = U * Dinv * star U := rfl
  rw [hS]
  have hmid : (U * Dinv * star U) * A * (U * Dinv * star U) =
      (U * Dinv * star U) * (U * diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ)) * star U) *
        (U * Dinv * star U) :=
    congrArg (fun X ↦ (U * Dinv * star U) * X * (U * Dinv * star U)) hspec
  rw [hmid]
  have h1 :
      (U * Dinv * star U) * (U * diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ)) * star U) *
          (U * Dinv * star U) =
        U * (Dinv * (star U * U) * diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ)) *
          (star U * U) * Dinv) * star U := by
    simp only [Matrix.mul_assoc]
  rw [h1, hUstarU, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]
  have hdiag :
      diagonal (fun i : Fin n ↦
        (((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℝ) : ℂ) * (hA.1.eigenvalues i : ℂ) *
          (((Real.sqrt (hA.1.eigenvalues i))⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← diagonal_one]
    congr 1; ext i
    have hpos : 0 < hA.1.eigenvalues i := hA.eigenvalues_pos i
    have hsq : Real.sqrt (hA.1.eigenvalues i) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    norm_cast
    field_simp [hsq]
    exact (Real.sq_sqrt hpos.le).symm
  rw [hdiag, Matrix.mul_one, hUU]

/-- `posDefInvSqrt hA * posDefInvSqrt hA = A⁻¹`. -/
theorem posDefInvSqrt_sq {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    posDefInvSqrt hA * posDefInvSqrt hA = A⁻¹ := by
  let S := posDefInvSqrt hA
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_posDefInvSqrt hA)
  have hAS : A * S = S⁻¹ := by
    have h1 : S * (A * S) = 1 := by
      rw [← Matrix.mul_assoc]; exact posDefInvSqrt_mul_self_mul hA
    exact (Matrix.inv_eq_right_inv h1).symm
  have hmul : A * (S * S) = 1 := by
    rw [← Matrix.mul_assoc, hAS, Matrix.nonsing_inv_mul S hSdet]
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- Simultaneous diagonalization of two positive definite Hermitian matrices: there exists an
invertible matrix `P` such that `Pᴴ * A * P = 1` and `Pᴴ * B * P = diagonal μ` with `μ i > 0`. -/
theorem exists_unit_conjTranspose_mul_eq_one_diagonal {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ),
      IsUnit P ∧ (∀ i, 0 < μ i) ∧
        Pᴴ * A * P = 1 ∧ Pᴴ * B * P = diagonal (fun i ↦ (μ i : ℂ)) := by
  let S := posDefInvSqrt hA
  have hSherm : S.IsHermitian := isHermitian_posDefInvSqrt hA
  have hSunit : IsUnit S := isUnit_posDefInvSqrt hA
  let C : Matrix (Fin n) (Fin n) ℂ := S * B * S
  have hC : C.PosDef := by
    have hconj : C = Sᴴ * B * S := by rw [hSherm.eq]
    rw [hconj]
    exact hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hSunit)
  let U : Matrix (Fin n) (Fin n) ℂ := (hC.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let P : Matrix (Fin n) (Fin n) ℂ := S * U
  refine ⟨P, hC.1.eigenvalues, hSunit.mul Unitary.isUnit_coe, hC.eigenvalues_pos, ?_, ?_⟩
  · have hP : Pᴴ * A * P = star U * (S * A * S) * U := by
      simp only [P, conjTranspose_mul, hSherm.eq, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [hP, posDefInvSqrt_mul_self_mul hA, Matrix.mul_one]
    simp [U]
  · have hP : Pᴴ * B * P = star U * C * U := by
      simp only [P, C, conjTranspose_mul, hSherm.eq, star_eq_conjTranspose, Matrix.mul_assoc]
    have hspec : C = U * diagonal (fun i ↦ (hC.1.eigenvalues i : ℂ)) * star U := by
      have h := hC.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
    rw [hP]
    have hUstarU : star U * U = 1 := by simp [U]
    have hmid : star U * C * U =
        star U * (U * diagonal (fun i ↦ (hC.1.eigenvalues i : ℂ)) * star U) * U :=
      congrArg (fun X ↦ star U * X * U) hspec
    rw [hmid]
    calc star U * (U * diagonal (fun i ↦ (hC.1.eigenvalues i : ℂ)) * star U) * U
        = (star U * U) * diagonal (fun i ↦ (hC.1.eigenvalues i : ℂ)) * (star U * U) := by
            simp only [Matrix.mul_assoc]
      _ = diagonal (fun i ↦ (hC.1.eigenvalues i : ℂ)) := by
            rw [hUstarU, Matrix.one_mul, Matrix.mul_one]

/-- The determinant of a Hermitian matrix is real (`im = 0`). -/
theorem det_im_eq_zero_of_isHermitian {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A.det.im = 0 := by
  rw [hA.det_eq_prod_eigenvalues]
  have hreal : (∏ i : Fin n, (hA.eigenvalues i : ℂ)) =
      ((∏ i : Fin n, hA.eigenvalues i : ℝ) : ℂ) := by
    push_cast; rfl
  change (∏ i : Fin n, (hA.eigenvalues i : ℂ)).im = 0
  rw [hreal, Complex.ofReal_im]

/-- The determinant of a Hermitian matrix equals the complex cast of its real part. -/
theorem det_eq_ofReal_re_of_isHermitian {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A.det = (A.det.re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (by
    rw [Complex.conj_eq_iff_im]; exact det_im_eq_zero_of_isHermitian hA)).symm

/-- The determinant of a positive definite complex matrix equals the cast of its real part. -/
theorem det_eq_ofReal_re_of_posDef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    A.det = (A.det.re : ℂ) :=
  det_eq_ofReal_re_of_isHermitian hA.isHermitian

/-- The real part of the determinant of a positive definite complex matrix is strictly positive. -/
theorem det_re_pos_of_posDef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    0 < A.det.re := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  have hreal : (∏ i : Fin n, (hA.isHermitian.eigenvalues i : ℂ)) =
      ((∏ i : Fin n, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    push_cast; rfl
  change 0 < (∏ i : Fin n, (hA.isHermitian.eigenvalues i : ℂ)).re
  rw [hreal, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

/-- If `Pᴴ * A * P = 1` and `Pᴴ * B * P = diagonal μ`, then `B.det.re / A.det.re = ∏ i, μ i`,
`((A⁻¹ * B).trace).re = ∑ i, μ i`, and `((B⁻¹ * A).trace).re = ∑ i, (μ i)⁻¹`. -/
theorem det_trace_eq_of_simultaneous_diag {A B P : Matrix (Fin n) (Fin n) ℂ}
    {μ : Fin n → ℝ} (hA : A.PosDef) (hB : B.PosDef) (hP : IsUnit P) (hμ : ∀ i, 0 < μ i)
    (hPA : Pᴴ * A * P = 1) (hPB : Pᴴ * B * P = diagonal (fun i ↦ (μ i : ℂ))) :
    B.det.re / A.det.re = ∏ i, μ i ∧
      ((A⁻¹ * B).trace).re = ∑ i, μ i ∧
      ((B⁻¹ * A).trace).re = ∑ i, (μ i)⁻¹ := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPHdet : IsUnit (Pᴴ).det := by
    rw [det_conjTranspose]; exact IsUnit.mk0 _ (star_ne_zero.mpr hPdet.ne_zero)
  have hAdet : (Pᴴ).det * A.det * P.det = 1 := by
    simpa [det_mul, det_one] using congrArg Matrix.det hPA
  have hBdet : (Pᴴ).det * B.det * P.det = ∏ i, (μ i : ℂ) := by
    simpa [det_mul, det_diagonal] using congrArg Matrix.det hPB
  have hdet_div : B.det / A.det = ∏ i, (μ i : ℂ) := by
    have hAdet_ne : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero
    have hA' : A.det * ((Pᴴ).det * P.det) = 1 := by linear_combination hAdet
    have hB' : B.det * ((Pᴴ).det * P.det) = ∏ i, (μ i : ℂ) := by linear_combination hBdet
    rw [div_eq_iff hAdet_ne]
    calc B.det = B.det * ((Pᴴ).det * P.det) * A.det := by
            rw [mul_assoc, mul_comm ((Pᴴ).det * P.det) A.det, hA', mul_one]
      _ = (∏ i, (μ i : ℂ)) * A.det := by rw [hB']
  have hdet_re : B.det.re / A.det.re = ∏ i, μ i := by
    have h1 : (B.det / A.det).re = ((∏ i, μ i : ℝ) : ℂ).re := by
      rw [hdet_div]; push_cast; rfl
    rw [Complex.ofReal_re] at h1
    rw [← h1, det_eq_ofReal_re_of_posDef hA, det_eq_ofReal_re_of_posDef hB]
    norm_cast
  have hAinv : A⁻¹ = P * Pᴴ := by
    have hAP : A * P = (Pᴴ)⁻¹ := by
      have h2 : Pᴴ * (A * P) = 1 := by rwa [← Matrix.mul_assoc]
      exact (Matrix.inv_eq_right_inv h2).symm
    have h1 : A * (P * Pᴴ) = 1 := by
      rw [← Matrix.mul_assoc, hAP, Matrix.nonsing_inv_mul Pᴴ hPHdet]
    exact Matrix.inv_eq_right_inv h1
  have htrAB : (A⁻¹ * B).trace = ∑ i, (μ i : ℂ) := by
    rw [hAinv, Matrix.mul_assoc, trace_mul_comm P (Pᴴ * B), hPB, trace_diagonal]
  have hBinv : B⁻¹ = P * diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)) * Pᴴ := by
    let Dinv : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ ((μ i)⁻¹ : ℂ))
    have hD : Dinv * (Pᴴ * B * P) = 1 := by
      rw [hPB, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext i
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hμ i).ne')
    have hDinv_B : Dinv * Pᴴ * B = P⁻¹ := by
      have h2 : (Dinv * Pᴴ * B) * P = 1 := by simpa [Matrix.mul_assoc] using hD
      exact (Matrix.inv_eq_left_inv h2).symm
    have h1 : (P * Dinv * Pᴴ) * B = 1 := by
      calc (P * Dinv * Pᴴ) * B = P * (Dinv * Pᴴ * B) := by simp only [Matrix.mul_assoc]
        _ = P * P⁻¹ := by rw [hDinv_B]
        _ = 1 := Matrix.mul_nonsing_inv P hPdet
    exact Matrix.inv_eq_left_inv h1
  have htrBA : (B⁻¹ * A).trace = ∑ i, ((μ i)⁻¹ : ℂ) := by
    rw [hBinv]
    calc (P * diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)) * Pᴴ * A).trace
        = (diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)) * (Pᴴ * A * P)).trace := by
          rw [Matrix.mul_assoc P, Matrix.mul_assoc P, trace_mul_comm P]
          simp only [Matrix.mul_assoc]
      _ = (diagonal (fun i ↦ ((μ i)⁻¹ : ℂ))).trace := by rw [hPA, Matrix.mul_one]
      _ = ∑ i, ((μ i)⁻¹ : ℂ) := trace_diagonal _
  refine ⟨hdet_re, ?_, ?_⟩
  · rw [htrAB, Complex.re_sum]; simp
  · rw [htrBA, Complex.re_sum]; simp

/-- Helper: product of real numbers `≥ 1` is `≥ 1`. -/
private theorem one_le_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper: `∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r` for nonnegative real `f i`. -/
private theorem finset_prod_rpow_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (r : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (f i) ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Helper: monotonicity of finite products of nonnegative reals. -/
private theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Loewner monotonicity of determinant for positive definite Hermitian matrices: if `A ≤ B`
(i.e. `(B - A).PosSemidef`), then `A.det.re ≤ B.det.re`. -/
theorem det_le_of_sub_posSemidef {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : (B - A).PosSemidef) :
    A.det.re ≤ B.det.re := by
  obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ := exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
  obtain ⟨hdet, -, -⟩ := det_trace_eq_of_simultaneous_diag hA hB hP hμ hPA hPB
  have hge1 : ∀ i, 1 ≤ μ i := by
    intro i
    have hdiag : (Pᴴ * (B - A) * P).PosSemidef := hle.conjTranspose_mul_mul_same P
    have heq : Pᴴ * (B - A) * P = diagonal (fun j ↦ ((μ j - 1 : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hPB, hPA]
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [heq] at hdiag
    have hnn := hdiag.re_dotProduct_nonneg (Pi.single i 1)
    simpa [diagonal_mulVec_single, dotProduct_single] using hnn
  have hprod : 1 ≤ ∏ i : Fin n, μ i := one_le_finset_prod_real Finset.univ μ fun i _ ↦ hge1 i
  rw [← hdet, one_le_div (det_re_pos_of_posDef hA)] at hprod
  exact hprod

/-- Finite-difference concavity of `log det` on positive definite Hermitian matrices:
`log (det B) - log (det A) ≤ Re tr(A⁻¹ (B - A))`. -/
theorem log_det_sub_le_trace_inv_mul_sub {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det.re - Real.log A.det.re ≤ ((A⁻¹ * (B - A)).trace).re := by
  obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ := exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
  obtain ⟨hdet, htrAB, -⟩ := det_trace_eq_of_simultaneous_diag hA hB hP hμ hPA hPB
  rw [← Real.log_div (det_re_pos_of_posDef hB).ne' (det_re_pos_of_posDef hA).ne', hdet,
    Real.log_prod fun i _ ↦ (hμ i).ne']
  have htr_sub : ((A⁻¹ * (B - A)).trace).re = (∑ i, μ i) - (n : ℝ) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      trace_sub, trace_one, Fintype.card_fin, Complex.sub_re, htrAB, Complex.natCast_re]
  rw [htr_sub]
  have hsum : ∑ i : Fin n, Real.log (μ i) ≤ ∑ i : Fin n, (μ i - 1) :=
    Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hμ i)
  simpa [Finset.sum_sub_distrib] using hsum

/-- AM–GM inequality for positive definite Hermitian matrices (`n ≥ 1`):
`n * (det B / det A)^{1/n} ≤ Re tr(A⁻¹ B)`. -/
theorem am_gm_trace_inv_mul {A B : Matrix (Fin n) (Fin n) ℂ} (hn : 1 ≤ n)
    (hA : A.PosDef) (hB : B.PosDef) :
    (n : ℝ) * (B.det.re / A.det.re) ^ ((n : ℝ)⁻¹) ≤ ((A⁻¹ * B).trace).re := by
  obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ := exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
  obtain ⟨hdet, htrAB, -⟩ := det_trace_eq_of_simultaneous_diag hA hB hP hμ hPA hPB
  rw [hdet, htrAB]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    simp [hn_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (n : ℝ)⁻¹) μ
    hw_nonneg hw_sum (fun i _ ↦ (hμ i).le)
  have hprod : ∏ i : Fin n, μ i ^ ((n : ℝ)⁻¹) = (∏ i : Fin n, μ i) ^ ((n : ℝ)⁻¹) :=
    finset_prod_rpow_real Finset.univ μ ((n : ℝ)⁻¹) fun i _ ↦ (hμ i).le
  rw [hprod, ← Finset.mul_sum] at hamgm
  calc (n : ℝ) * (∏ i, μ i) ^ ((n : ℝ)⁻¹)
      ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, μ i) := mul_le_mul_of_nonneg_left hamgm hn_pos.le
    _ = ∑ i, μ i := by field_simp [hn_pos.ne']

/-- Elementary upper bound relating `tr(A⁻¹ B)` and `tr(B⁻¹ A)` through `det(B) / det(A)`:
`Re tr(A⁻¹ B) ≤ n * (det B / det A) * (Re tr(B⁻¹ A))^{n - 1}`. -/
theorem trace_inv_mul_le_det_mul_trace_pow {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ((A⁻¹ * B).trace).re ≤
      (n : ℝ) * (B.det.re / A.det.re) * (((B⁻¹ * A).trace).re) ^ (n - 1) := by
  obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ := exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
  obtain ⟨hdet, htrAB, htrBA⟩ := det_trace_eq_of_simultaneous_diag hA hB hP hμ hPA hPB
  rw [hdet, htrAB, htrBA]
  have hterm : ∀ j : Fin n, μ j ≤ (∏ i, μ i) * (∑ i, (μ i)⁻¹) ^ (n - 1) := by
    intro j
    have hprod_eq : μ j = (∏ i, μ i) * ∏ i ∈ Finset.univ.erase j, (μ i)⁻¹ := by
      have h1 : ∏ i : Fin n, μ i = μ j * ∏ i ∈ Finset.univ.erase j, μ i :=
        (Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ j)).symm
      rw [h1, Finset.prod_inv_distrib, mul_assoc,
        mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hμ i).ne'), mul_one]
    rw [hprod_eq]
    have hprod_le : ∏ i ∈ Finset.univ.erase j, (μ i)⁻¹ ≤ (∑ i, (μ i)⁻¹) ^ (n - 1) := by
      have hle : ∀ i ∈ Finset.univ.erase j, (μ i)⁻¹ ≤ ∑ k : Fin n, (μ k)⁻¹ := fun i _ ↦
        Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (hμ k).le) (Finset.mem_univ i)
      calc ∏ i ∈ Finset.univ.erase j, (μ i)⁻¹
          ≤ ∏ _i ∈ Finset.univ.erase j, (∑ k : Fin n, (μ k)⁻¹) :=
            finset_prod_le_prod_real _ _ _ (fun i _ ↦ inv_nonneg.mpr (hμ i).le) hle
        _ = (∑ k : Fin n, (μ k)⁻¹) ^ (Finset.univ.erase j).card := Finset.prod_const _
        _ = (∑ k : Fin n, (μ k)⁻¹) ^ (n - 1) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    exact mul_le_mul_of_nonneg_left hprod_le (Finset.prod_nonneg fun i _ ↦ (hμ i).le)
  calc ∑ j : Fin n, μ j
      ≤ ∑ _j : Fin n, ((∏ i, μ i) * (∑ i, (μ i)⁻¹) ^ (n - 1)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (n : ℝ) * ((∏ i, μ i) * (∑ i, (μ i)⁻¹) ^ (n - 1)) := by simp
    _ = (n : ℝ) * (∏ i, μ i) * (∑ i, (μ i)⁻¹) ^ (n - 1) := by ring

/-- Pointwise quadratic-form comparison from trace bounds: if `A, B` are positive definite, then
for every vector `v : Fin n → ℂ`,
`Re(vᴴ B v) ≤ Re tr(A⁻¹ B) * Re(vᴴ A v)` and `Re(vᴴ A v) ≤ Re tr(B⁻¹ A) * Re(vᴴ B v)`. -/
theorem quadForm_bounds_of_trace {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (v : Fin n → ℂ) :
    (star v ⬝ᵥ (B *ᵥ v)).re ≤ ((A⁻¹ * B).trace).re * (star v ⬝ᵥ (A *ᵥ v)).re ∧
      (star v ⬝ᵥ (A *ᵥ v)).re ≤ ((B⁻¹ * A).trace).re * (star v ⬝ᵥ (B *ᵥ v)).re := by
  obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ := exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
  obtain ⟨-, htrAB, htrBA⟩ := det_trace_eq_of_simultaneous_diag hA hB hP hμ hPA hPB
  let w : Fin n → ℂ := P⁻¹ *ᵥ v
  have hv : v = P *ᵥ w := by
    simp [w, mulVec_mulVec, Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)]
  have hquad (M : Matrix (Fin n) (Fin n) ℂ) :
      star v ⬝ᵥ (M *ᵥ v) = star w ⬝ᵥ ((Pᴴ * M * P) *ᵥ w) := by
    calc star v ⬝ᵥ (M *ᵥ v) = star (P *ᵥ w) ⬝ᵥ (M *ᵥ (P *ᵥ w)) := by rw [← hv]
      _ = (star w ᵥ* Pᴴ) ⬝ᵥ ((M * P) *ᵥ w) := by rw [star_mulVec, mulVec_mulVec]
      _ = star w ⬝ᵥ (Pᴴ *ᵥ ((M * P) *ᵥ w)) := (dotProduct_mulVec (star w) Pᴴ ((M * P) *ᵥ w)).symm
      _ = star w ⬝ᵥ ((Pᴴ * M * P) *ᵥ w) := by rw [mulVec_mulVec, Matrix.mul_assoc]
  have hAq : (star v ⬝ᵥ (A *ᵥ v)).re = ∑ i, ‖w i‖ ^ 2 := by
    rw [hquad A, hPA, one_mulVec]
    have hsum : star w ⬝ᵥ w = ∑ i, ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hBq : (star v ⬝ᵥ (B *ᵥ v)).re = ∑ i, μ i * ‖w i‖ ^ 2 := by
    rw [hquad B, hPB]
    have hsum : star w ⬝ᵥ (diagonal (fun i ↦ (μ i : ℂ)) *ᵥ w) =
        ∑ i, ((μ i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : starRingEnd ℂ (w i) * ((μ i : ℂ) * w i) =
          (μ i : ℂ) * (w i * starRingEnd ℂ (w i)) := by ring
      rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hsum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  rw [hAq, hBq, htrAB, htrBA]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact Finset.single_le_sum (fun j _ ↦ (hμ j).le) (Finset.mem_univ i)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinv : (μ i)⁻¹ ≤ ∑ j, (μ j)⁻¹ :=
      Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hμ j).le) (Finset.mem_univ i)
    have h1 : 1 ≤ (∑ j, (μ j)⁻¹) * μ i := by
      calc (1 : ℝ) = (μ i)⁻¹ * μ i := (inv_mul_cancel₀ (hμ i).ne').symm
        _ ≤ (∑ j, (μ j)⁻¹) * μ i := mul_le_mul_of_nonneg_right hinv (hμ i).le
    calc ‖w i‖ ^ 2 = 1 * ‖w i‖ ^ 2 := (one_mul _).symm
      _ ≤ ((∑ j, (μ j)⁻¹) * μ i) * ‖w i‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (∑ j, (μ j)⁻¹) * (μ i * ‖w i‖ ^ 2) := by ring

end HermitianMatrices

/-! ### Part 2: First and second derivatives of `det` and `log det` -/

section DetCalculus

variable {n : ℕ}

/-- Linear map `H ↦ A.det * (A⁻¹ * Matrix.of H).trace` for Fréchet differentiation of `det`. -/
def detFDerivCLM (A : Matrix (Fin n) (Fin n) ℂ) : (Fin n → Fin n → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ A.det * (A⁻¹ * Matrix.of H).trace
      map_add' := fun H₁ H₂ ↦ by
        have hadd : Matrix.of (H₁ + H₂) = Matrix.of H₁ + Matrix.of H₂ := rfl
        rw [hadd, Matrix.mul_add, trace_add, mul_add]
      map_smul' := fun r H ↦ by
        simp only [RingHom.id_apply]
        have hsmul : A⁻¹ * Matrix.of (r • H) = (r : ℂ) • (A⁻¹ * Matrix.of H) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply,
            Complex.real_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsmul, trace_smul, smul_eq_mul, Complex.real_smul]; ring }

/-- Trace as a real-continuous linear map `(Fin n → Fin n → ℂ) →L[ℝ] ℂ`. -/
def traceCLM : (Fin n → Fin n → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H : Fin n → Fin n → ℂ ↦ (Matrix.of H).trace
      map_add' := fun H₁ H₂ ↦ trace_add (Matrix.of H₁) (Matrix.of H₂)
      map_smul' := fun (r : ℝ) H ↦ by
        simp only [RingHom.id_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Pi.smul_apply,
          Complex.real_smul, Finset.mul_sum] }

/-- Entry projection as a real-continuous linear map `(Fin n → Fin n → ℂ) →L[ℝ] ℂ`. -/
private def entryCLM (i j : Fin n) : (Fin n → Fin n → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X : Fin n → Fin n → ℂ ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Product rule for finite products of Fréchet-differentiable `ℂ`-valued functions. -/
private theorem hasFDerivAt_finset_prod {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {g : ι → E → ℂ} {g' : ι → E →L[ℝ] ℂ} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, g i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j x) • g' i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℂ) x
  | insert a s ha ih =>
    have ha' : HasFDerivAt (g a) (g' a) x := hg a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hmul := ha'.mul hs'
    have hfn : (g a * fun y ↦ ∏ i ∈ s, g i y) = fun y ↦ ∏ i ∈ insert a s, g i y := by
      ext y; exact (Finset.prod_insert (f := fun i ↦ g i y) ha).symm
    have hder :
        g a x • (∑ i ∈ s, (∏ j ∈ s.erase i, g j x) • g' i) + (∏ i ∈ s, g i x) • g' a =
          ∑ i ∈ insert a s, (∏ j ∈ (insert a s).erase i, g j x) • g' i := by
      rw [Finset.sum_insert ha, add_comm, Finset.erase_insert ha]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), smul_smul]
    rwa [hfn, hder] at hmul

/-- Coordinatewise characterization of `HasDerivAt` into a `Fin m`-indexed Pi normed space. -/
private theorem hasDerivAt_fin_pi {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Fin m → F} {f' : Fin m → F} {t₀ : ℝ}
    (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (f' i) t₀) :
    HasDerivAt f f' t₀ := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h := hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt
  convert h using 1
  ext x
  simp

private theorem of_apply_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.of (fun i j ↦ A i j) = A := by
  ext i j; simp

private theorem continuous_fin_sum {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → X → ℂ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : Fin m, f i x := by
  have h : ∀ s : Finset (Fin m), Continuous fun x ↦ ∑ i ∈ s, f i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hadd : Continuous fun x ↦ f a x + ∑ i ∈ s, f i x := (hf a).add ih
      simpa only [Finset.sum_insert ha] using hadd
  exact h Finset.univ

/-- At the identity matrix `1`, the determinant has Fréchet derivative `traceCLM`. -/
theorem hasFDerivAt_det_one :
    HasFDerivAt (fun X : Fin n → Fin n → ℂ ↦ (Matrix.of X).det)
      (traceCLM (n := n)) (fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j) := by
  let I : Fin n → Fin n → ℂ := fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasFDerivAt
        (fun X : Fin n → Fin n → ℂ ↦
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, X (σ i) i)
        (if σ = 1 then traceCLM (n := n) else 0) I := by
    intro σ
    have hprod := hasFDerivAt_finset_prod (s := Finset.univ) (x := I)
      (g := fun (i : Fin n) (X : Fin n → Fin n → ℂ) ↦ X (σ i) i)
      (fun i _ ↦ (entryCLM (σ i) i).hasFDerivAt)
    have hmul := hprod.const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
    have hder_eq :
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, I (σ j) j) • entryCLM (σ i) i =
          if σ = 1 then traceCLM (n := n) else 0 := by
      ext H
      simp only [_root_.smul_apply, _root_.sum_apply, entryCLM,
        traceCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hσ : σ = 1
      · subst hσ
        simp [I, Matrix.trace, Matrix.diag, Matrix.one_apply]
      · simp only [hσ, ↓reduceIte, zero_apply]
        have htwo : ∀ i : Fin n, ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
          intro i
          by_contra hall
          push Not at hall
          have hfix : ∀ j : Fin n, σ j = j := by
            intro j
            by_cases hji : j = i
            · subst hji
              by_contra hne
              have h1 := hall (σ j) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
              exact hne (σ.injective h1)
            · exact hall j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
          exact hσ (Equiv.ext hfix)
        have hzero : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, I (σ j) j = 0 := by
          intro i
          obtain ⟨j, hj, hne⟩ := htwo i
          exact Finset.prod_eq_zero hj (by simp [I, Matrix.one_apply, hne])
        simp [hzero]
    rwa [hder_eq] at hmul
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun (σ : Equiv.Perm (Fin n)) (X : Fin n → Fin n → ℂ) ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, X (σ i) i)
    (fun σ _ ↦ hterm σ)
  have hfn_eq : (fun X : Fin n → Fin n → ℂ ↦
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, X (σ i) i) =
      fun X ↦ (Matrix.of X).det := by
    ext X
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  have hder_sum : (∑ σ : Equiv.Perm (Fin n), if σ = 1 then traceCLM (n := n) else 0) =
      traceCLM (n := n) := by simp
  rwa [hfn_eq, hder_sum] at hsum

/-- **Jacobi's Fréchet derivative formula**: at any invertible matrix `A`, `Matrix.det` has
Fréchet derivative `H ↦ A.det * (A⁻¹ * Matrix.of H).trace`. -/
theorem hasFDerivAt_det {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    HasFDerivAt (fun X : Fin n → Fin n → ℂ ↦ (Matrix.of X).det)
      (detFDerivCLM A) (fun i j ↦ A i j) := by
  let L : (Fin n → Fin n → ℂ) →L[ℝ] (Fin n → Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X i j ↦ (A⁻¹ * Matrix.of X) i j
        map_add' := fun X Y ↦ by
          ext i j
          have hadd : Matrix.of (X + Y) = Matrix.of X + Matrix.of Y := by ext a b; simp
          rw [hadd, Matrix.mul_add]; rfl
        map_smul' := fun (r : ℝ) X ↦ by
          ext i j
          simp only [RingHom.id_apply, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply,
            Complex.real_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring }
  have hLA : L (fun i j ↦ A i j) = fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    ext i j
    have h1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    have h2 : Matrix.of (fun i j ↦ A i j) = A := of_apply_eq A
    simpa [L, h2] using congrFun (congrFun h1 i) j
  have h1 : HasFDerivAt (fun X : Fin n → Fin n → ℂ ↦ (Matrix.of X).det)
      (traceCLM (n := n)) (L (fun i j ↦ A i j)) := by
    rw [hLA]; exact hasFDerivAt_det_one (n := n)
  have hcomp := h1.comp (fun i j ↦ A i j) L.hasFDerivAt
  have hmul := hcomp.const_mul A.det
  have hfn_eq : (fun y : Fin n → Fin n → ℂ ↦ A.det * ((fun X ↦ (Matrix.of X).det) ∘ ⇑L) y) =
      fun X ↦ (Matrix.of X).det := by
    ext X
    have hLX : Matrix.of (L X) = A⁻¹ * Matrix.of X := by ext i j; simp [L]
    change A.det * (Matrix.of (L X)).det = (Matrix.of X).det
    rw [hLX, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', ← mul_assoc,
      mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero, one_mul]
  have hder_eq : A.det • (traceCLM (n := n)).comp L = detFDerivCLM A := by
    ext H
    have hLH : Matrix.of (L H) = A⁻¹ * Matrix.of H := by ext i j; simp [L]
    change A.det * (Matrix.of (L H)).trace = A.det * (A⁻¹ * Matrix.of H).trace
    rw [hLH]
  rwa [hfn_eq, hder_eq] at hmul

/-- The determinant map `(Fin n → Fin n → ℂ) → ℂ` is `C^∞` over `ℝ`. -/
theorem contDiff_det : ContDiff ℝ ∞ (fun X : Fin n → Fin n → ℂ ↦ (Matrix.of X).det) :=
  ContDiff.matrix_det (M := fun X : Fin n → Fin n → ℂ ↦ Matrix.of X) fun i j ↦
    (entryCLM i j).contDiff

/-- First derivative of `t ↦ Real.log (M t).det.re` along a curve of positive definite Hermitian
matrices with differentiable entries. -/
theorem hasDerivAt_log_det_re {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {M' : Matrix (Fin n) (Fin n) ℂ} {t₀ : ℝ}
    (hM : (M t₀).PosDef) (hd : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀) :
    HasDerivAt (fun t ↦ Real.log (M t).det.re) (((M t₀)⁻¹ * M').trace).re t₀ := by
  have hMf : HasDerivAt (fun t i j ↦ M t i j) (fun i j ↦ M' i j) t₀ :=
    hasDerivAt_fin_pi fun i ↦ hasDerivAt_fin_pi fun j ↦ hd i j
  have hdet_raw := (hasFDerivAt_det hM.isUnit).comp_hasDerivAt t₀ hMf
  have hdet : HasDerivAt (fun t ↦ (M t).det) ((M t₀).det * ((M t₀)⁻¹ * M').trace) t₀ := by
    have hfn : ((fun X ↦ (Matrix.of X).det) ∘ fun t i j ↦ M t i j) = fun t ↦ (M t).det := by
      ext t; simp [of_apply_eq]
    have hval : detFDerivCLM (M t₀) (fun i j ↦ M' i j) =
        (M t₀).det * ((M t₀)⁻¹ * M').trace := by
      simp [detFDerivCLM, of_apply_eq]
    rwa [hfn, hval] at hdet_raw
  have hre : HasDerivAt (fun t ↦ (M t).det.re)
      (((M t₀).det * ((M t₀)⁻¹ * M').trace)).re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hdet
  have hlog := hre.log (det_re_pos_of_posDef hM).ne'
  have hval : (((M t₀).det * ((M t₀)⁻¹ * M').trace)).re / (M t₀).det.re =
      (((M t₀)⁻¹ * M').trace).re := by
    have hdet_real := det_eq_ofReal_re_of_posDef hM
    have hmul : (((M t₀).det * ((M t₀)⁻¹ * M').trace)).re =
        (M t₀).det.re * (((M t₀)⁻¹ * M').trace).re := by
      conv_lhs => rw [hdet_real]
      simp
    rw [hmul, mul_div_cancel_left₀ _ (det_re_pos_of_posDef hM).ne']
  rwa [hval] at hlog

/-- For a matrix curve `M : ℝ → Matrix (Fin n) (Fin n) ℂ` that is invertible and entrywise
differentiable at `t₀`, `t ↦ (M t)⁻¹` has entrywise derivative `-(M t₀)⁻¹ * M' * (M t₀)⁻¹`. -/
theorem hasDerivAt_matrix_inv {M : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {M' : Matrix (Fin n) (Fin n) ℂ} {t₀ : ℝ}
    (hM : IsUnit (M t₀)) (hd : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀) :
    ∀ i j, HasDerivAt (fun t ↦ (M t)⁻¹ i j) ((-(M t₀)⁻¹ * M' * (M t₀)⁻¹) i j) t₀ := by
  have hMf : HasDerivAt (fun t i j ↦ M t i j) (fun i j ↦ M' i j) t₀ :=
    hasDerivAt_fin_pi fun i ↦ hasDerivAt_fin_pi fun j ↦ hd i j
  have hcontM : ContinuousAt (fun t i j ↦ M t i j) t₀ := hMf.continuousAt
  have hdet_ne : (M t₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (M t₀)).mp hM).ne_zero
  have hcont_det : ContinuousAt (fun t ↦ (M t).det) t₀ := by
    have h := (contDiff_det (n := n)).continuous.continuousAt.comp hcontM
    have hfn : ((fun X ↦ (Matrix.of X).det) ∘ fun t i j ↦ M t i j) = fun t ↦ (M t).det := by
      ext t; simp [of_apply_eq]
    rwa [hfn] at h
  have hcont_inv : ContinuousAt (fun t i j ↦ (M t)⁻¹ i j) t₀ := by
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    have heq : (fun t ↦ (M t)⁻¹ i j) = fun t ↦ (M t).det⁻¹ * (M t).adjugate i j := by
      ext t; simp [Matrix.inv_def]
    rw [heq]
    have hadj : ContinuousAt (fun t ↦ (M t).adjugate i j) t₀ := by
      have hupd : ContinuousAt
          (fun t a b ↦ ((M t).updateRow j (Pi.single i 1)) a b) t₀ := by
        rw [continuousAt_pi]; intro a
        rw [continuousAt_pi]; intro b
        by_cases h : a = j
        · subst h; simp only [Matrix.updateRow_self]; exact continuousAt_const
        · simp only [Matrix.updateRow_ne h]; exact (hd a b).continuousAt
      have hdet_upd := (contDiff_det (n := n)).continuous.continuousAt.comp hupd
      have hfn : ((fun X ↦ (Matrix.of X).det) ∘
            fun t a b ↦ ((M t).updateRow j (Pi.single i 1)) a b) =
          fun t ↦ (M t).adjugate i j := by
        ext t; simp [Matrix.adjugate_apply, of_apply_eq]
      rwa [hfn] at hdet_upd
    exact (hcont_det.inv₀ hdet_ne).mul hadj
  have hev_unit : ∀ᶠ t in 𝓝[≠] t₀, IsUnit (M t).det := by
    have h1 : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 := hcont_det.eventually_ne hdet_ne
    exact (h1.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ IsUnit.mk0 _ ht
  let Fmul : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) → Fin n → Fin n → ℂ :=
    fun p i j ↦ ∑ k : Fin n, (∑ l : Fin n, (-(p.1 i l)) * p.2 l k) * (M t₀)⁻¹ k j
  have hslope_eq : slope (fun t i j ↦ (M t)⁻¹ i j) t₀ =ᶠ[𝓝[≠] t₀]
      fun t ↦ Fmul (fun i j ↦ (M t)⁻¹ i j, slope (fun s a b ↦ M s a b) t₀ t) := by
    filter_upwards [hev_unit, self_mem_nhdsWithin] with t ht _
    have hdiff : (M t)⁻¹ - (M t₀)⁻¹ = -(M t)⁻¹ * (M t - M t₀) * (M t₀)⁻¹ := by
      have h1 : (M t)⁻¹ * M t₀ * (M t₀)⁻¹ = (M t)⁻¹ := by
        rw [Matrix.mul_assoc,
          Matrix.mul_nonsing_inv (M t₀) ((Matrix.isUnit_iff_isUnit_det (M t₀)).mp hM),
          Matrix.mul_one]
      have h2 : (M t)⁻¹ * M t * (M t₀)⁻¹ = (M t₀)⁻¹ := by
        rw [Matrix.nonsing_inv_mul (M t) ht, Matrix.one_mul]
      calc (M t)⁻¹ - (M t₀)⁻¹
          = (M t)⁻¹ * M t₀ * (M t₀)⁻¹ - (M t)⁻¹ * M t * (M t₀)⁻¹ := by rw [h1, h2]
        _ = ((M t)⁻¹ * M t₀ - (M t)⁻¹ * M t) * (M t₀)⁻¹ := (Matrix.sub_mul _ _ _).symm
        _ = ((M t)⁻¹ * (M t₀ - M t)) * (M t₀)⁻¹ := by rw [← Matrix.mul_sub]
        _ = (-(M t)⁻¹ * (M t - M t₀)) * (M t₀)⁻¹ := by
            rw [← neg_sub (M t) (M t₀), Matrix.mul_neg, ← Matrix.neg_mul]
    ext i j
    have hij := congrFun (congrFun hdiff i) j
    simp only [Matrix.sub_apply] at hij
    simp only [Fmul, slope_def_module, Pi.smul_apply, Pi.sub_apply]
    rw [hij]
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.sub_apply,
      Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hinv_pi : HasDerivAt (fun t i j ↦ (M t)⁻¹ i j)
      (fun i j ↦ (-(M t₀)⁻¹ * M' * (M t₀)⁻¹) i j) t₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hmul_cont : Continuous Fmul := by
      rw [continuous_pi_iff]; intro i
      rw [continuous_pi_iff]; intro j
      refine continuous_fin_sum _ fun k ↦ Continuous.mul ?_ continuous_const
      refine continuous_fin_sum _ fun l ↦ ?_
      exact (((entryCLM i l).continuous.comp continuous_fst).neg).mul
        ((entryCLM l k).continuous.comp continuous_snd)
    have hlim : Fmul (fun i j ↦ (M t₀)⁻¹ i j, fun i j ↦ M' i j) =
        fun i j ↦ (-(M t₀)⁻¹ * M' * (M t₀)⁻¹) i j := by
      ext i j; simp [Fmul, Matrix.mul_apply]
    have htend : Tendsto
        (fun t ↦ Fmul (fun i j ↦ (M t)⁻¹ i j, slope (fun s a b ↦ M s a b) t₀ t))
        (𝓝[≠] t₀) (𝓝 (fun i j ↦ (-(M t₀)⁻¹ * M' * (M t₀)⁻¹) i j)) := by
      rw [← hlim]
      exact hmul_cont.continuousAt.tendsto.comp
        ((hcont_inv.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hMf.tendsto_slope)
    exact htend.congr' hslope_eq.symm
  intro i j
  exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t₀ hinv_pi

/-- Second derivative of `t ↦ Real.log (M t).det.re` along a `C²` curve of positive definite
Hermitian matrices:
`(log det M)''(t₀) = Re tr(M⁻¹ M'') - Re tr(M⁻¹ M' M⁻¹ M')`. -/
theorem second_deriv_log_det_re {M : ℝ → Matrix (Fin n) (Fin n) ℂ} {t₀ : ℝ}
    (hpos : ∀ᶠ t in 𝓝 t₀, (M t).PosDef)
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun t ↦ M t i j) t₀) :
    deriv (deriv (fun t ↦ Real.log (M t).det.re)) t₀ =
      (((M t₀)⁻¹ * Matrix.of (fun i j ↦ deriv (deriv (fun t ↦ M t i j)) t₀)).trace).re -
        (((M t₀)⁻¹ * Matrix.of (fun i j ↦ deriv (fun t ↦ M t i j) t₀) *
          (M t₀)⁻¹ * Matrix.of (fun i j ↦ deriv (fun t ↦ M t i j) t₀)).trace).re := by
  have hM1 : ∀ᶠ t in 𝓝 t₀, ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      ((hM i j).eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hderiv_ev : (deriv (fun t ↦ Real.log (M t).det.re)) =ᶠ[𝓝 t₀]
      fun t ↦ ∑ i : Fin n, (∑ k : Fin n, (M t)⁻¹ i k * deriv (fun s ↦ M s k i) t).re := by
    filter_upwards [hpos, hM1] with t ht hd
    let M't : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ deriv (fun s ↦ M s i j) t
    have hd' : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M't i j) t :=
      fun i j ↦ by simpa [M't] using (hd i j).hasDerivAt
    rw [(hasDerivAt_log_det_re ht hd').deriv, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag, Matrix.mul_apply]
    simp [M't]
  rw [Filter.EventuallyEq.deriv_eq hderiv_ev]
  let M' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ deriv (fun t ↦ M t i j) t₀
  let M'' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ deriv (deriv (fun t ↦ M t i j)) t₀
  have hd0 (i j : Fin n) : HasDerivAt (fun t ↦ M t i j) (M' i j) t₀ :=
    ((hM i j).differentiableAt (by norm_num)).hasDerivAt
  have hd1 (i j : Fin n) : HasDerivAt (deriv (fun t ↦ M t i j)) (M'' i j) t₀ :=
    (((hM i j).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hinv := hasDerivAt_matrix_inv hpos.self_of_nhds.isUnit hd0
  have hsum : HasDerivAt
      (fun t ↦ ∑ i : Fin n, (∑ k : Fin n, (M t)⁻¹ i k * deriv (fun s ↦ M s k i) t).re)
      (∑ i : Fin n, (∑ k : Fin n,
        ((-(M t₀)⁻¹ * M' * (M t₀)⁻¹) i k * M' k i + (M t₀)⁻¹ i k * M'' k i)).re) t₀ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    refine Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ ?_
    refine HasDerivAt.fun_sum fun k _ ↦ (hinv i k).mul (hd1 k i)
  rw [hsum.deriv]
  have hsplit :
      ∑ i : Fin n, (∑ k : Fin n,
          ((-(M t₀)⁻¹ * M' * (M t₀)⁻¹) i k * M' k i + (M t₀)⁻¹ i k * M'' k i)).re =
        (((M t₀)⁻¹ * M'').trace).re - (((M t₀)⁻¹ * M' * (M t₀)⁻¹ * M').trace).re := by
    have htr_eq :
        (∑ i : Fin n, ∑ k : Fin n,
            ((-(M t₀)⁻¹ * M' * (M t₀)⁻¹) i k * M' k i + (M t₀)⁻¹ i k * M'' k i)) =
          ((M t₀)⁻¹ * M'').trace - ((M t₀)⁻¹ * M' * (M t₀)⁻¹ * M').trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.neg_apply, neg_mul,
        Finset.sum_neg_distrib, neg_add_eq_sub, Finset.sum_sub_distrib]
    have hre := congrArg Complex.re htr_eq
    simpa only [Complex.re_sum, Complex.sub_re] using hre
  exact hsplit

/-- Nonnegativity of `Re tr(A⁻¹ H A⁻¹ H)` for positive definite `A` and Hermitian `H`. -/
theorem trace_inv_mul_hermitian_sq_nonneg {A H : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hH : H.IsHermitian) :
    0 ≤ ((A⁻¹ * H * A⁻¹ * H).trace).re := by
  let S := posDefInvSqrt hA
  have hSherm : S.IsHermitian := isHermitian_posDefInvSqrt hA
  have hSsq : S * S = A⁻¹ := posDefInvSqrt_sq hA
  let B : Matrix (Fin n) (Fin n) ℂ := S * H * S
  have hBherm : B.IsHermitian := by
    unfold B Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, hSherm.eq, hH.eq, Matrix.mul_assoc]
  have htr : (A⁻¹ * H * A⁻¹ * H).trace = (B * Bᴴ).trace := by
    rw [hBherm.eq, ← hSsq]
    calc (S * S * H * (S * S) * H).trace
        = (S * (S * H * S) * (S * H)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * H * S) * (S * H) * S).trace := by
          rw [Matrix.mul_assoc S (S * H * S), trace_mul_comm S, Matrix.mul_assoc]
      _ = (B * B).trace := by simp only [B, Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  have hsum : ∑ i : Fin n, (B * Bᴴ) i i = ∑ i : Fin n, ∑ j : Fin n, ((‖B i j‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (Matrix.diag (B * Bᴴ)) = fun i ↦ (B * Bᴴ) i i from rfl, hsum, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun j _ ↦ by rw [Complex.ofReal_re]; exact sq_nonneg _

/-- Concavity of `log det` in second-derivative form: for a `C²` curve `M` of positive definite
Hermitian matrices, `(log det M)''(t₀) ≤ Re tr(M(t₀)⁻¹ M''(t₀))`. -/
theorem second_deriv_log_det_re_le {M : ℝ → Matrix (Fin n) (Fin n) ℂ} {t₀ : ℝ}
    (hpos : ∀ᶠ t in 𝓝 t₀, (M t).PosDef)
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun t ↦ M t i j) t₀) :
    deriv (deriv (fun t ↦ Real.log (M t).det.re)) t₀ ≤
      (((M t₀)⁻¹ * Matrix.of (fun i j ↦ deriv (deriv (fun t ↦ M t i j)) t₀)).trace).re := by
  rw [second_deriv_log_det_re hpos hM]
  have hH : (Matrix.of fun i j ↦ deriv (fun t ↦ M t i j) t₀).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
    have hdji := ((hM j i).differentiableAt (by norm_num)).hasDerivAt
    have hdij := ((hM i j).differentiableAt (by norm_num)).hasDerivAt
    have hd_conj : HasDerivAt (fun t ↦ starRingEnd ℂ (M t j i))
        (starRingEnd ℂ (deriv (fun t ↦ M t j i) t₀)) t₀ :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hdji
    have hev : (fun t ↦ starRingEnd ℂ (M t j i)) =ᶠ[𝓝 t₀] fun t ↦ M t i j :=
      hpos.mono fun t ht ↦ by
        have h := congrFun (congrFun ht.isHermitian.eq i) j
        simpa [conjTranspose_apply, RCLike.star_def] using h
    exact hd_conj.unique (hdij.congr_of_eventuallyEq hev)
  linarith [trace_inv_mul_hermitian_sq_nonneg hpos.self_of_nhds hH]

end DetCalculus

/-! ### Part 3: Hermitian forms of `i`-invariant two-forms and top wedge-power ratio -/

private theorem update_pair_zero {α : Type*} (u v z : α) :
    Function.update ![u, v] 0 z = ![z, v] := by
  ext i; fin_cases i <;> rfl

private theorem update_pair_one {α : Type*} (u v z : α) :
    Function.update ![u, v] 1 z = ![u, z] := by
  ext i; fin_cases i <;> rfl

section ComplexLinearBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Associate to a real alternating 2-form `η` on a complex vector space `E` the complex-valued
pairing `H_η(u, w) = η(u, i w) + i η(u, w)`. When `η` is `i`-invariant, `H_η` is Hermitian
(antilinear in `u`, linear in `w`). -/
def hermitianFormOfTwoForm (η : E [⋀^Fin 2]→L[ℝ] ℝ) (u w : E) : ℂ :=
  ⟨η ![u, Complex.I • w], η ![u, w]⟩

@[simp]
theorem hermitianFormOfTwoForm_re (η : E [⋀^Fin 2]→L[ℝ] ℝ) (u w : E) :
    (hermitianFormOfTwoForm η u w).re = η ![u, Complex.I • w] := by
  simp [hermitianFormOfTwoForm]

@[simp]
theorem hermitianFormOfTwoForm_im (η : E [⋀^Fin 2]→L[ℝ] ℝ) (u w : E) :
    (hermitianFormOfTwoForm η u w).im = η ![u, w] := by
  simp [hermitianFormOfTwoForm]

theorem hermitianFormOfTwoForm_add (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ) (u w : E) :
    hermitianFormOfTwoForm (η₁ + η₂) u w =
      hermitianFormOfTwoForm η₁ u w + hermitianFormOfTwoForm η₂ u w := by
  apply Complex.ext <;> simp

theorem hermitianFormOfTwoForm_smul (c : ℝ) (η : E [⋀^Fin 2]→L[ℝ] ℝ) (u w : E) :
    hermitianFormOfTwoForm (c • η) u w = (c : ℂ) * hermitianFormOfTwoForm η u w := by
  apply Complex.ext <;> simp

/-- For an `i`-invariant 2-form `η`, `H_η` is conjugate-symmetric. -/
theorem hermitianFormOfTwoForm_conj_symm {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v : E, η ![Complex.I • u, Complex.I • v] = η ![u, v]) (u w : E) :
    starRingEnd ℂ (hermitianFormOfTwoForm η u w) = hermitianFormOfTwoForm η w u := by
  apply Complex.ext
  · simp only [Complex.conj_re, hermitianFormOfTwoForm_re]
    have h1 : η ![w, Complex.I • u] = -η ![Complex.I • u, w] := by
      simpa using η.map_swap ![Complex.I • u, w] (i := 0) (j := 1) Fin.zero_ne_one
    have h2 := hinv (Complex.I • u) w
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h2
    have h3 : η ![-u, Complex.I • w] = -η ![u, Complex.I • w] := by
      have hu := η.map_update_smul ![u, Complex.I • w] 0 (-1 : ℝ) u
      rw [update_pair_zero, update_pair_zero] at hu
      simpa using hu
    linarith
  · simp only [Complex.conj_im, hermitianFormOfTwoForm_im]
    simpa using (η.map_swap ![u, w] (i := 0) (j := 1) Fin.zero_ne_one).symm

/-- `H_η` is `ℂ`-linear in the second argument. -/
theorem hermitianFormOfTwoForm_smul_right {η : E [⋀^Fin 2]→L[ℝ] ℝ} (c : ℂ) (u w : E) :
    hermitianFormOfTwoForm η u (c • w) = c * hermitianFormOfTwoForm η u w := by
  have hreal_smul (r : ℝ) (z : E) : (r : ℂ) • z = r • z := (algebraMap_smul ℂ r z).symm
  have hc : c • w = c.re • w + c.im • (Complex.I • w) := by
    calc c • w = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • w := by rw [Complex.re_add_im]
      _ = (c.re : ℂ) • w + (c.im : ℂ) • (Complex.I • w) := by rw [add_smul, mul_smul]
      _ = c.re • w + c.im • (Complex.I • w) := by rw [hreal_smul, hreal_smul]
  have h1 : η ![u, c • w] = c.re * η ![u, w] + c.im * η ![u, Complex.I • w] := by
    rw [hc]
    have hadd := η.map_update_add ![u, w] 1 (c.re • w) (c.im • (Complex.I • w))
    have hs1 := η.map_update_smul ![u, w] 1 c.re w
    have hs2 := η.map_update_smul ![u, w] 1 c.im (Complex.I • w)
    rw [update_pair_one, update_pair_one, update_pair_one] at hadd
    rw [update_pair_one, update_pair_one] at hs1 hs2
    rw [hadd, hs1, hs2]; rfl
  have h2 : η ![u, Complex.I • (c • w)] =
      c.re * η ![u, Complex.I • w] - c.im * η ![u, w] := by
    have hIc : Complex.I • (c • w) = c.re • (Complex.I • w) + (-c.im) • w := by
      calc Complex.I • (c • w) = (Complex.I * c) • w := by rw [smul_smul]
        _ = ((c.re : ℂ) * Complex.I + ((-c.im : ℝ) : ℂ)) • w := by
            congr 1; apply Complex.ext <;> simp
        _ = (c.re : ℂ) • (Complex.I • w) + ((-c.im : ℝ) : ℂ) • w := by rw [add_smul, mul_smul]
        _ = c.re • (Complex.I • w) + (-c.im) • w := by rw [hreal_smul, hreal_smul]
    rw [hIc]
    have hadd := η.map_update_add ![u, w] 1 (c.re • (Complex.I • w)) ((-c.im) • w)
    have hs1 := η.map_update_smul ![u, w] 1 c.re (Complex.I • w)
    have hs2 := η.map_update_smul ![u, w] 1 (-c.im) w
    rw [update_pair_one, update_pair_one, update_pair_one] at hadd
    rw [update_pair_one, update_pair_one] at hs1 hs2
    rw [hadd, hs1, hs2]; simp [sub_eq_add_neg]
  apply Complex.ext
  · simp only [hermitianFormOfTwoForm_re, Complex.mul_re, hermitianFormOfTwoForm_im, h2]
  · simp only [hermitianFormOfTwoForm_im, Complex.mul_im, hermitianFormOfTwoForm_re, h1]

/-- `H_η` is additive in the second argument. -/
theorem hermitianFormOfTwoForm_add_right (η : E [⋀^Fin 2]→L[ℝ] ℝ) (u w₁ w₂ : E) :
    hermitianFormOfTwoForm η u (w₁ + w₂) =
      hermitianFormOfTwoForm η u w₁ + hermitianFormOfTwoForm η u w₂ := by
  apply Complex.ext
  · simp only [hermitianFormOfTwoForm_re, Complex.add_re, smul_add]
    have h := η.map_update_add ![u, w₁] 1 (Complex.I • w₁) (Complex.I • w₂)
    rwa [update_pair_one, update_pair_one, update_pair_one] at h
  · simp only [hermitianFormOfTwoForm_im, Complex.add_im]
    have h := η.map_update_add ![u, w₁] 1 w₁ w₂
    rwa [update_pair_one, update_pair_one, update_pair_one] at h

/-- For an `i`-invariant 2-form `η`, `H_η` is `ℂ`-antilinear in the first argument. -/
theorem hermitianFormOfTwoForm_smul_left {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v : E, η ![Complex.I • u, Complex.I • v] = η ![u, v]) (c : ℂ) (u w : E) :
    hermitianFormOfTwoForm η (c • u) w = starRingEnd ℂ c * hermitianFormOfTwoForm η u w := by
  have h := congrArg (starRingEnd ℂ) (hermitianFormOfTwoForm_smul_right (η := η) c w u)
  rw [map_mul, hermitianFormOfTwoForm_conj_symm hinv, hermitianFormOfTwoForm_conj_symm hinv] at h
  exact h

/-- `H_η` is additive in the first argument. -/
theorem hermitianFormOfTwoForm_add_left (η : E [⋀^Fin 2]→L[ℝ] ℝ) (u₁ u₂ w : E) :
    hermitianFormOfTwoForm η (u₁ + u₂) w =
      hermitianFormOfTwoForm η u₁ w + hermitianFormOfTwoForm η u₂ w := by
  apply Complex.ext
  · simp only [hermitianFormOfTwoForm_re, Complex.add_re]
    have h := η.map_update_add ![u₁, Complex.I • w] 0 u₁ u₂
    rwa [update_pair_zero, update_pair_zero, update_pair_zero] at h
  · simp only [hermitianFormOfTwoForm_im, Complex.add_im]
    have h := η.map_update_add ![u₁, w] 0 u₁ u₂
    rwa [update_pair_zero, update_pair_zero, update_pair_zero] at h

/-- The Hermitian matrix of a 2-form `η` in a `ℂ`-basis `b : Module.Basis (Fin n) ℂ E`. -/
def twoFormMatrix {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ hermitianFormOfTwoForm η (b i) (b j)

@[simp]
theorem twoFormMatrix_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (η : E [⋀^Fin 2]→L[ℝ] ℝ)
    (i j : Fin n) :
    twoFormMatrix b η i j = hermitianFormOfTwoForm η (b i) (b j) := by
  simp [twoFormMatrix]

/-- Quadratic form expansion of `twoFormMatrix b η`:
`vᴴ * (twoFormMatrix b η) * w = H_η(∑ v_i b_i, ∑ w_j b_j)`. -/
theorem dotProduct_twoFormMatrix_mulVec {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v : E, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (v w : Fin n → ℂ) :
    star v ⬝ᵥ (twoFormMatrix b η *ᵥ w) =
      hermitianFormOfTwoForm η (∑ i, v i • b i) (∑ j, w j • b j) := by
  have hsum_left : ∀ (s : Finset (Fin n)) (u : Fin n → E) (z : E),
      hermitianFormOfTwoForm η (∑ i ∈ s, u i) z =
        ∑ i ∈ s, hermitianFormOfTwoForm η (u i) z := by
    intro s u z
    induction s using Finset.induction_on with
    | empty =>
      apply Complex.ext
      · simp only [Finset.sum_empty, hermitianFormOfTwoForm_re, Complex.zero_re]
        have h := η.map_update_zero ![0, Complex.I • z] 0
        rwa [update_pair_zero] at h
      · simp only [Finset.sum_empty, hermitianFormOfTwoForm_im, Complex.zero_im]
        have h := η.map_update_zero ![0, z] 0
        rwa [update_pair_zero] at h
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitianFormOfTwoForm_add_left, ih]
  have hsum_right : ∀ (s : Finset (Fin n)) (z : E) (u : Fin n → E),
      hermitianFormOfTwoForm η z (∑ j ∈ s, u j) =
        ∑ j ∈ s, hermitianFormOfTwoForm η z (u j) := by
    intro s z u
    induction s using Finset.induction_on with
    | empty =>
      apply Complex.ext
      · simp only [Finset.sum_empty, smul_zero, hermitianFormOfTwoForm_re, Complex.zero_re]
        have h := η.map_update_zero ![z, 0] 1
        rwa [update_pair_one] at h
      · simp only [Finset.sum_empty, hermitianFormOfTwoForm_im, Complex.zero_im]
        have h := η.map_update_zero ![z, 0] 1
        rwa [update_pair_one] at h
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitianFormOfTwoForm_add_right, ih]
  rw [hsum_left]
  simp only [dotProduct, mulVec, twoFormMatrix, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hermitianFormOfTwoForm_smul_left hinv, hermitianFormOfTwoForm_smul_right]
  ring

/-- `twoFormMatrix b η` is Hermitian whenever `η` is `i`-invariant. -/
theorem isHermitian_twoFormMatrix {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v : E, η ![Complex.I • u, Complex.I • v] = η ![u, v]) :
    (twoFormMatrix b η).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, twoFormMatrix, RCLike.star_def]
  exact hermitianFormOfTwoForm_conj_symm hinv (b j) (b i)

/-- `twoFormMatrix b η` is positive definite if and only if `η` tames `i • ·`
(i.e. `∀ u ≠ 0, 0 < η ![u, I • u]`), assuming `η` is `i`-invariant. -/
theorem posDef_twoFormMatrix_iff {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v : E, η ![Complex.I • u, Complex.I • v] = η ![u, v]) :
    (twoFormMatrix b η).PosDef ↔ ∀ u : E, u ≠ 0 → 0 < η ![u, Complex.I • u] := by
  constructor
  · intro hpos u hu
    let v : Fin n → ℂ := b.repr u
    have hv : v ≠ 0 := by
      intro h0
      exact hu (b.repr.injective (by ext i; simpa [v] using congrFun h0 i))
    have hsum : ∑ i, v i • b i = u := b.sum_repr u
    have hq := hpos.re_dotProduct_pos hv
    rw [dotProduct_twoFormMatrix_mulVec b hinv, hsum, RCLike.re_to_complex,
      hermitianFormOfTwoForm_re] at hq
    exact hq
  · intro htame
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_twoFormMatrix b hinv, fun v hv ↦ ?_⟩
    rw [dotProduct_twoFormMatrix_mulVec b hinv]
    have hu : ∑ i, v i • b i ≠ 0 := by
      intro h0
      have h1 := congrArg b.repr h0
      rw [_root_.map_sum, _root_.map_zero] at h1
      apply hv; ext i
      have hi := congrFun (congrArg DFunLike.coe h1) i
      simpa [Finsupp.single_apply, Module.Basis.repr_self] using hi
    have him : η ![∑ i, v i • b i, ∑ i, v i • b i] = 0 :=
      η.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl Fin.zero_ne_one
    rw [Complex.pos_iff]
    exact ⟨htame _ hu, him.symm⟩

/-- Change of `ℂ`-basis of `E` by an invertible matrix `P : Matrix (Fin n) (Fin n) ℂ`. -/
def basisOfUnitMatrix {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P) : Module.Basis (Fin n) ℂ E :=
  b.map (LinearEquiv.ofLinearMap (Matrix.toLin b b P) (Matrix.toLin b b P⁻¹)
    (by
      rw [← Matrix.toLin_mul b b b,
        Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.toLin_one])
    (by
      rw [← Matrix.toLin_mul b b b,
        Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.toLin_one]))

/-- Column expansion of `basisOfUnitMatrix b hP`. -/
theorem basisOfUnitMatrix_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (i : Fin n) :
    basisOfUnitMatrix b hP i = ∑ k, P k i • b k := by
  simp [basisOfUnitMatrix, Matrix.toLin_self]

/-- Value of `H_η` on the transformed basis `basisOfUnitMatrix b hP`:
`H_η(e_i, e_j) = (Pᴴ * twoFormMatrix b η * P) i j`. -/
theorem hermitianFormOfTwoForm_basisOfUnitMatrix {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v : E, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (i j : Fin n) :
    hermitianFormOfTwoForm η (basisOfUnitMatrix b hP i) (basisOfUnitMatrix b hP j) =
      (Pᴴ * twoFormMatrix b η * P) i j := by
  rw [basisOfUnitMatrix_apply, basisOfUnitMatrix_apply, ← dotProduct_twoFormMatrix_mulVec b hinv]
  simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
    RCLike.star_def, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Value of the `n`-th wedge power of a 2-form on a diagonalizing `ℂ`-basis `(q_0, p_0, …)`:
if `η(q_i, q_j) = 0` and `η(q_i, p_j) = μ_i δ_{ij}`, then
`wedgePow η n (q_0, p_0, …, q_{n-1}, p_{n-1}) = n! * ∏ i, μ_i`. -/
theorem wedgePow_apply_finProdFinEquiv_diag (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ {m : ℕ} (b : Fin m × Fin 2 → E) (μ : Fin m → ℝ),
      (∀ i j, η ![b (i, 0), b (j, 0)] = 0) →
      (∀ i j, η ![b (i, 0), b (j, 1)] = if i = j then μ i else 0) →
      wedgePow η m (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r))) =
        (m.factorial : ℝ) * ∏ i, μ i
  | 0, _, _, _, _ => by simp [wedgePow_zero_apply]
  | m + 1, b, μ, h₀₀, h₀₁ => by
    rw [comp_finProdFinEquiv_symm_succ, wedgePow_succ_apply_vecCons,
      pairedWedge_apply_vecCons_of_forall, curryLeftTopological_apply_apply,
      wedgePow_apply_finProdFinEquiv_diag η (b ∘ Prod.map Fin.succ id) (fun i ↦ μ i.succ)
        (fun i j ↦ h₀₀ _ _) (fun i j ↦ by simpa using h₀₁ i.succ j.succ)]
    · simp only [h₀₁ 0 0, ↓reduceIte, ContinuousLinearMap.mul_apply', Nat.factorial_succ,
        Fin.prod_univ_succ]
      push_cast; ring
    · intro r
      rw [curryLeftTopological_apply_apply]
      obtain ⟨i, j⟩ := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r)
      fin_cases j
      · exact h₀₀ _ _
      · simp [h₀₁, (Fin.succ_ne_zero i).symm]

/-- **Pointwise top wedge-power determinant formula on a complex vector space**:
if `σ₀, τ₀` are `i`-invariant real 2-forms on `E` (`dim_ℂ E = n`), `σ₀` tames `i • ·`, and `b` is
any `ℂ`-basis of `E`, then
`wedgePow τ₀ n = ((twoFormMatrix b τ₀).det.re / (twoFormMatrix b σ₀).det.re) • wedgePow σ₀ n`. -/
theorem wedgePow_eq_det_div_det_smul_linear {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {σ₀ τ₀ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ_inv : ∀ u v : E, σ₀ ![Complex.I • u, Complex.I • v] = σ₀ ![u, v])
    (hσ_tame : ∀ u : E, u ≠ 0 → 0 < σ₀ ![u, Complex.I • u])
    (hτ_inv : ∀ u v : E, τ₀ ![Complex.I • u, Complex.I • v] = τ₀ ![u, v]) :
    wedgePow τ₀ n =
      ((twoFormMatrix b τ₀).det.re / (twoFormMatrix b σ₀).det.re) • wedgePow σ₀ n := by
  let A := twoFormMatrix b σ₀
  let B := twoFormMatrix b τ₀
  have hA : A.PosDef := (posDef_twoFormMatrix_iff b hσ_inv).mpr hσ_tame
  have hBherm : B.IsHermitian := isHermitian_twoFormMatrix b hτ_inv
  let S := posDefInvSqrt hA
  have hSherm : S.IsHermitian := isHermitian_posDefInvSqrt hA
  have hSunit : IsUnit S := isUnit_posDefInvSqrt hA
  let C : Matrix (Fin n) (Fin n) ℂ := S * B * S
  have hCherm : C.IsHermitian := by
    unfold C Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, hSherm.eq, hBherm.eq, Matrix.mul_assoc]
  let U : Matrix (Fin n) (Fin n) ℂ := (hCherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let P : Matrix (Fin n) (Fin n) ℂ := S * U
  have hPunit : IsUnit P := hSunit.mul Unitary.isUnit_coe
  let μ : Fin n → ℝ := hCherm.eigenvalues
  have hPA : Pᴴ * A * P = 1 := by
    have h1 : Pᴴ * A * P = star U * (S * A * S) * U := by
      simp only [P, conjTranspose_mul, hSherm.eq, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [h1, posDefInvSqrt_mul_self_mul hA, Matrix.mul_one]
    simp [U]
  have hPB : Pᴴ * B * P = diagonal (fun i ↦ (μ i : ℂ)) := by
    have h1 : Pᴴ * B * P = star U * C * U := by
      simp only [P, C, conjTranspose_mul, hSherm.eq, star_eq_conjTranspose, Matrix.mul_assoc]
    have hspec : C = U * diagonal (fun i ↦ (μ i : ℂ)) * star U := by
      have h := hCherm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
    rw [h1]
    have hUstarU : star U * U = 1 := by simp [U]
    have hmid : star U * C * U =
        star U * (U * diagonal (fun i ↦ (μ i : ℂ)) * star U) * U :=
      congrArg (fun X ↦ star U * X * U) hspec
    rw [hmid]
    calc star U * (U * diagonal (fun i ↦ (μ i : ℂ)) * star U) * U
        = (star U * U) * diagonal (fun i ↦ (μ i : ℂ)) * (star U * U) := by
            simp only [Matrix.mul_assoc]
      _ = diagonal (fun i ↦ (μ i : ℂ)) := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
  have hdet_ratio : B.det.re / A.det.re = ∏ i, μ i := by
    have hAdet : (Pᴴ).det * A.det * P.det = 1 := by
      simpa [det_mul, det_one] using congrArg Matrix.det hPA
    have hBdet : (Pᴴ).det * B.det * P.det = ∏ i, (μ i : ℂ) := by
      simpa [det_mul, det_diagonal] using congrArg Matrix.det hPB
    have hAdet_ne : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero
    have hA' : A.det * ((Pᴴ).det * P.det) = 1 := by linear_combination hAdet
    have hB' : B.det * ((Pᴴ).det * P.det) = ∏ i, (μ i : ℂ) := by linear_combination hBdet
    have hdivC : B.det / A.det = ∏ i, (μ i : ℂ) := by
      rw [div_eq_iff hAdet_ne]
      calc B.det = B.det * ((Pᴴ).det * P.det) * A.det := by
              rw [mul_assoc, mul_comm ((Pᴴ).det * P.det) A.det, hA', mul_one]
        _ = (∏ i, (μ i : ℂ)) * A.det := by rw [hB']
    have h1 : (B.det / A.det).re = ((∏ i, μ i : ℝ) : ℂ).re := by
      rw [hdivC]; push_cast; rfl
    rw [Complex.ofReal_re] at h1
    rw [← h1, det_eq_ofReal_re_of_posDef hA, det_eq_ofReal_re_of_isHermitian hBherm]
    norm_cast
  let e : Module.Basis (Fin n) ℂ E := basisOfUnitMatrix b hPunit
  have hH_sigma (i j : Fin n) : hermitianFormOfTwoForm σ₀ (e i) (e j) = if i = j then 1 else 0 := by
    rw [hermitianFormOfTwoForm_basisOfUnitMatrix b hσ_inv hPunit, hPA, Matrix.one_apply]
  have hH_tau (i j : Fin n) :
      hermitianFormOfTwoForm τ₀ (e i) (e j) = if i = j then (μ i : ℂ) else 0 := by
    rw [hermitianFormOfTwoForm_basisOfUnitMatrix b hτ_inv hPunit, hPB, Matrix.diagonal_apply]
  let bR : Module.Basis (Fin (2 * n)) ℝ E :=
    e.complexToReal.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))
  have hbR_eq (r : Fin (2 * n)) :
      bR r = e.complexToReal (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)) := by
    simp [bR]
  have hval_sigma : wedgePow σ₀ n bR = (n.factorial : ℝ) := by
    have h := wedgePow_apply_finProdFinEquiv σ₀ e.complexToReal
      (fun i j ↦ by
        have h1 := congrArg Complex.im (hH_sigma i j)
        by_cases hij : i = j <;> simpa [hij] using h1)
      (fun i j ↦ by
        have h1 := congrArg Complex.re (hH_sigma i j)
        by_cases hij : i = j <;> simpa [hij] using h1)
    convert h using 1; congr 1; ext r; exact hbR_eq r
  have hval_tau : wedgePow τ₀ n bR = (n.factorial : ℝ) * ∏ i, μ i := by
    have h := wedgePow_apply_finProdFinEquiv_diag τ₀ e.complexToReal μ
      (fun i j ↦ by
        have h1 := congrArg Complex.im (hH_tau i j)
        by_cases hij : i = j <;> simpa [hij] using h1)
      (fun i j ↦ by
        have h1 := congrArg Complex.re (hH_tau i j)
        by_cases hij : i = j <;> simpa [hij] using h1)
    convert h using 1; congr 1; ext r; exact hbR_eq r
  have htop : (wedgePow τ₀ n).toAlternatingMap =
      ((B.det.re / A.det.re) • wedgePow σ₀ n).toAlternatingMap := by
    rw [ContinuousAlternatingMap.toAlternatingMap_smul]
    have h1 := AlternatingMap.eq_smul_basis_det (e := bR) (wedgePow τ₀ n).toAlternatingMap
    have h2 := AlternatingMap.eq_smul_basis_det (e := bR) (wedgePow σ₀ n).toAlternatingMap
    rw [h1, h2, smul_smul]
    congr 1
    change wedgePow τ₀ n bR = (B.det.re / A.det.re) * wedgePow σ₀ n bR
    rw [hval_tau, hval_sigma, hdet_ratio]; ring
  exact ContinuousAlternatingMap.ext fun v ↦
    congrArg (fun f : E [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ f v) htop

end ComplexLinearBridge

end TauCeti.MongeAmpere

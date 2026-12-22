/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.SpecialFunctions.Exp.PiLp

/-!
# Matrix Curve Derivatives, Quadratic Spatial Gradients, and Positive-Definite Matrix Paths

This module develops real matrix curve calculus without exposing scoped matrix norms in
entrywise or scalar-valued caller signatures, alongside operator-norm Fréchet/curve inverse
bridges, spatial gradients of matrix quadratic and log-quadratic forms on `EuclideanSpace ℝ ι`,
and concrete positive-definite matrix path families.

## Main declarations

- **Matrix curve calculus and inverse differentiation (`MatrixCurveDeriv`)**:
  `Matrix.hasDerivAt_iff_forall_entry`, `Matrix.hasFDerivAt_inv_of_det_ne_zero`,
  `Matrix.hasFDerivAt_inv_of_det_ne_zero_l2Op`, `Matrix.hasDerivAt_inv_of_det_ne_zero`,
  `Matrix.hasDerivAt_inv_of_posDef`, `Matrix.hasDerivAt_inv_entry`,
  `Matrix.hasDerivAt_inv_entry_of_posDef`, `Matrix.hasDerivAt_dotProduct_inv_mulVec`,
  `Matrix.hasDerivAt_dotProduct_inv_mulVec_of_posDef`,
  `Matrix.hasDerivAt_dotProduct_inv_mulVec_self_of_isHermitian`,
  `Matrix.hasDerivAt_dotProduct_inv_mulVec_self_of_posDef`,
  `Matrix.hasDerivAt_inner_inv_toEuclideanLin_bilinear`,
  `Matrix.hasDerivAt_inner_inv_toEuclideanLin`,
  `Matrix.hasDerivAt_inner_inv_toEuclideanLin_of_isHermitian`,
  `Matrix.hasDerivAt_inner_inv_toEuclideanLin_of_posDef`.
- **Log-determinant curve derivative (`LogDetCurveDeriv`)**:
  `Matrix.hasDerivAt_log_det_of_det_ne_zero`, `Matrix.hasDerivAt_log_det_of_posDef`,
  `Matrix.hasDerivAt_log_det_comp`, `Matrix.hasDerivAt_log_det_comp_of_posDef`.
- **Spatial gradients of quadratic and log-quadratic forms (`SpatialGradients`)**:
  `Matrix.hasGradientAt_inner_toEuclideanLin`,
  `Matrix.hasGradientAt_inner_toEuclideanLin_of_isHermitian`,
  `Matrix.hasGradientAt_inner_log_toEuclideanLin_general`,
  `Matrix.hasGradientAt_inner_log_toEuclideanLin`.
- **Positive-definite matrix path families (`PosDefPaths`)**:
  `Matrix.posDef_exp_neg_smul_add_one_sub`,
  `Matrix.hasDerivAt_exp_neg_smul_add_one_sub_entry`,
  `Matrix.hasDerivAt_exp_neg_smul_add_one_sub`,
  `Matrix.posDef_add_one_sub_exp_neg_smul`,
  `Matrix.hasDerivAt_add_one_sub_exp_neg_smul_entry`,
  `Matrix.hasDerivAt_add_one_sub_exp_neg_smul`,
  `Matrix.varyingEigenspaceCov`, `Matrix.varyingEigenspaceCov_def`,
  `Matrix.varyingEigenspaceCov_zero`, `Matrix.varyingEigenspaceCov_transpose`,
  `Matrix.varyingEigenspaceCov_isHermitian`, `Matrix.posDef_varyingEigenspaceCov`,
  `Matrix.posDef_varyingEigenspaceCov_sub_one`, `Matrix.hasDerivAt_varyingEigenspaceCov_entry`,
  `Matrix.hasDerivAt_varyingEigenspaceCov`,
  `Matrix.intervalIntegral_add_smul_one_mul_transpose_eq_varyingEigenspaceCov_sub_one`.
- **Witnesses (`CurveDerivWitnesses`)**:
  `Matrix.curveDeriv_pos_finTwo_witness`,
  `Matrix.varyingEigenspaceCov_noncommuting_finTwo_witness`,
  `Matrix.spatialGradient_inner_log_finTwo_witness`,
  `Matrix.not_differentiableAt_inv_singular_finTwo_witness`.

## References

* Zheyuan Hu, Zhongqiang Zhang, George Em Karniadakis, Kenji Kawaguchi, *Score-Based
  Physics-Informed Neural Networks for High-Dimensional Fokker-Planck Equations*,
  arXiv:2402.07465 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Matrix

/-! ### Matrix Curve Differentiation and Inverse Curves -/

section MatrixCurveDeriv

/-- A real matrix curve `M : ℝ → Matrix m n ℝ` has derivative `M'` at `t` (in the native product
topology on `Matrix m n ℝ`) if and only if each entry curve `s ↦ M s i j` has derivative `M' i j`
at `t`. Works seamlessly under both `Matrix.Norms.Operator` and `Matrix.Norms.L2Operator`. -/
theorem hasDerivAt_iff_forall_entry {m n : Type*} [Finite n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt M M' t ↔ ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := by
  let _ := Fintype.ofFinite n
  have h1 : HasDerivAt (fun s i j ↦ M s i j) (fun i j ↦ M' i j) t ↔
      ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := by
    rw [hasDerivAt_pi]
    refine forall_congr' fun i ↦ ?_
    rw [hasDerivAt_pi]
  constructor
  · intro hM
    exact h1.mp (by simpa only using! hM)
  · intro hM
    have hM' := h1.mpr hM
    simpa only using! hM'

section ScopedOperatorNorm

open scoped Matrix.Norms.Operator

/-- Under `Matrix.Norms.Operator`, Fréchet differentiability of matrix inversion at any
invertible real matrix `A` (`A.det ≠ 0`) with derivative `H ↦ -(A⁻¹ * H * A⁻¹)`. -/
theorem hasFDerivAt_inv_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdet : A.det ≠ 0) :
    HasFDerivAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) A⁻¹ A⁻¹) A := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have heq : (Ring.inverse : Matrix ι ι ℝ → Matrix ι ι ℝ) = Inv.inv :=
    funext fun B ↦ (Matrix.nonsing_inv_eq_ringInverse B).symm
  have hval : (u⁻¹ : (Matrix ι ι ℝ)ˣ) = A⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simpa only [heq, hval, hu] using hinv

end ScopedOperatorNorm

section ScopedL2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, Fréchet differentiability of matrix inversion at any
invertible real matrix `A` (`A.det ≠ 0`) with derivative `H ↦ -(A⁻¹ * H * A⁻¹)`. -/
theorem hasFDerivAt_inv_of_det_ne_zero_l2Op {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdet : A.det ≠ 0) :
    HasFDerivAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) A⁻¹ A⁻¹) A := by
  let _ : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.completeSpace ℝ (Matrix ι ι ℝ)
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have heq : (Ring.inverse : Matrix ι ι ℝ → Matrix ι ι ℝ) = Inv.inv :=
    funext fun B ↦ (Matrix.nonsing_inv_eq_ringInverse B).symm
  have hval : (u⁻¹ : (Matrix ι ι ℝ)ˣ) = A⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simpa only [heq, hval, hu] using hinv

end ScopedL2OperatorNorm

/-- Matrix-curve derivative of inversion along an invertible real matrix curve `M` differentiable
at `t` (works without scoped norms and under both `Matrix.Norms.Operator` and
`Matrix.Norms.L2Operator`). -/
theorem hasDerivAt_inv_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hdet : (M t).det ≠ 0) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M t)⁻¹ * M' * (M t)⁻¹)) t := by
  open scoped Matrix.Norms.Operator in
  have hinv := (hasFDerivAt_inv_of_det_ne_zero hdet).comp_hasDerivAt t (by simpa only using! hM)
  simpa only [Function.comp_def, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply] using! hinv

/-- Matrix-curve derivative of inversion when `(M t).PosDef`. -/
theorem hasDerivAt_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hpd : (M t).PosDef) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M t)⁻¹ * M' * (M t)⁻¹)) t :=
  hasDerivAt_inv_of_det_ne_zero hM hpd.det_pos.ne'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasDerivAt_inv_entry_aux {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hdet : (M t).det ≠ 0) (i j : ι) :
    HasDerivAt (fun s ↦ (M s)⁻¹ i j) (-((M t)⁻¹ * M' * (M t)⁻¹) i j) t := by
  have hinv := hasDerivAt_inv_of_det_ne_zero (hasDerivAt_iff_forall_entry.mpr hM) hdet
  exact (hasDerivAt_iff_forall_entry.mp hinv i j)

/-- Norm-independent entrywise derivative of matrix inversion along an invertible real matrix curve:
if `s ↦ M s i j` has derivative `M' i j` at `t` for every `(i, j)` and `(M t).det ≠ 0`, then
`s ↦ (M s)⁻¹ i j` has derivative `-((M t)⁻¹ * M' * (M t)⁻¹) i j` at `t`. -/
theorem hasDerivAt_inv_entry {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hdet : (M t).det ≠ 0) (i j : ι) :
    HasDerivAt (fun s ↦ (M s)⁻¹ i j) (-((M t)⁻¹ * M' * (M t)⁻¹) i j) t :=
  hasDerivAt_inv_entry_aux hM hdet i j

/-- Norm-independent entrywise derivative of matrix inversion along a curve that is positive
definite at `t`. -/
theorem hasDerivAt_inv_entry_of_posDef {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hpd : (M t).PosDef) (i j : ι) :
    HasDerivAt (fun s ↦ (M s)⁻¹ i j) (-((M t)⁻¹ * M' * (M t)⁻¹) i j) t :=
  hasDerivAt_inv_entry hM hpd.det_pos.ne' i j

/-- Derivative of the inverse bilinear quadratic pairing `s ↦ v ⬝ᵥ (M s)⁻¹ *ᵥ w` along a
differentiable invertible matrix curve. -/
theorem hasDerivAt_dotProduct_inv_mulVec {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hdet : (M t).det ≠ 0)
    (v w : ι → ℝ) :
    HasDerivAt (fun s ↦ v ⬝ᵥ (M s)⁻¹ *ᵥ w) (-(v ⬝ᵥ ((M t)⁻¹ * M' * (M t)⁻¹) *ᵥ w)) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i, v i * ∑ j, (M s)⁻¹ i j * w j)
      (∑ i, v i * ∑ j, (-((M t)⁻¹ * M' * (M t)⁻¹) i j) * w j) t :=
    HasDerivAt.fun_sum fun i _ ↦ (HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_inv_entry hM hdet i j).mul_const (w j)).const_mul (v i)
  refine hsum.congr_deriv ?_
  simp only [dotProduct, mulVec, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- Derivative of the inverse bilinear quadratic pairing `s ↦ v ⬝ᵥ (M s)⁻¹ *ᵥ w` when
`(M t).PosDef`. -/
theorem hasDerivAt_dotProduct_inv_mulVec_of_posDef {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ}
    {t : ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hpd : (M t).PosDef)
    (v w : ι → ℝ) :
    HasDerivAt (fun s ↦ v ⬝ᵥ (M s)⁻¹ *ᵥ w) (-(v ⬝ᵥ ((M t)⁻¹ * M' * (M t)⁻¹) *ᵥ w)) t :=
  hasDerivAt_dotProduct_inv_mulVec hM hpd.det_pos.ne' v w

private lemma dotProduct_inv_mul_inv_self_eq_of_isHermitian {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (v : ι → ℝ) :
    v ⬝ᵥ (A⁻¹ * B * A⁻¹) *ᵥ v = (A⁻¹ *ᵥ v) ⬝ᵥ B *ᵥ (A⁻¹ *ᵥ v) := by
  have hsym : A⁻¹ᵀ = A⁻¹ := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.inv
  calc v ⬝ᵥ (A⁻¹ * B * A⁻¹) *ᵥ v
      = v ⬝ᵥ A⁻¹ *ᵥ (B *ᵥ (A⁻¹ *ᵥ v)) := by simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = (v ᵥ* A⁻¹) ⬝ᵥ B *ᵥ (A⁻¹ *ᵥ v) := by rw [dotProduct_mulVec]
    _ = (A⁻¹ᵀ *ᵥ v) ⬝ᵥ B *ᵥ (A⁻¹ *ᵥ v) := by rw [mulVec_transpose]
    _ = (A⁻¹ *ᵥ v) ⬝ᵥ B *ᵥ (A⁻¹ *ᵥ v) := by rw [hsym]

/-- Symmetric simplified derivative of `s ↦ v ⬝ᵥ (M s)⁻¹ *ᵥ v` when `(M t).IsHermitian` and
`(M t).det ≠ 0`. -/
theorem hasDerivAt_dotProduct_inv_mulVec_self_of_isHermitian {M : ℝ → Matrix ι ι ℝ}
    {M' : Matrix ι ι ℝ} {t : ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hH : (M t).IsHermitian) (hdet : (M t).det ≠ 0) (v : ι → ℝ) :
    HasDerivAt (fun s ↦ v ⬝ᵥ (M s)⁻¹ *ᵥ v) (-(((M t)⁻¹ *ᵥ v) ⬝ᵥ M' *ᵥ ((M t)⁻¹ *ᵥ v))) t := by
  rw [← dotProduct_inv_mul_inv_self_eq_of_isHermitian hH v]
  exact hasDerivAt_dotProduct_inv_mulVec hM hdet v v

/-- Symmetric simplified derivative of `s ↦ v ⬝ᵥ (M s)⁻¹ *ᵥ v` when `(M t).PosDef`. -/
theorem hasDerivAt_dotProduct_inv_mulVec_self_of_posDef {M : ℝ → Matrix ι ι ℝ}
    {M' : Matrix ι ι ℝ} {t : ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hpd : (M t).PosDef) (v : ι → ℝ) :
    HasDerivAt (fun s ↦ v ⬝ᵥ (M s)⁻¹ *ᵥ v) (-(((M t)⁻¹ *ᵥ v) ⬝ᵥ M' *ᵥ ((M t)⁻¹ *ᵥ v))) t :=
  hasDerivAt_dotProduct_inv_mulVec_self_of_isHermitian hM hpd.isHermitian hpd.det_pos.ne' v

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM A x y

/-- Bilinear Euclidean inverse pairing derivative: `s ↦ ⟪x, (M s)⁻¹.toEuclideanLin y⟫` along
an invertible real matrix curve. -/
theorem hasDerivAt_inner_inv_toEuclideanLin_bilinear {M : ℝ → Matrix ι ι ℝ}
    {M' : Matrix ι ι ℝ} {t : ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hdet : (M t).det ≠ 0) (x y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ⟪x, (M s)⁻¹.toEuclideanLin y⟫)
      (-⟪x, ((M t)⁻¹ * M' * (M t)⁻¹).toEuclideanLin y⟫) t := by
  have heq : (fun s ↦ ⟪x, (M s)⁻¹.toEuclideanLin y⟫) =
      fun s ↦ x.ofLp ⬝ᵥ (M s)⁻¹ *ᵥ y.ofLp :=
    funext fun s ↦ inner_toEuclideanLin_eq_dotProduct (M s)⁻¹ x y
  rw [heq, inner_toEuclideanLin_eq_dotProduct]
  exact hasDerivAt_dotProduct_inv_mulVec hM hdet x.ofLp y.ofLp

/-- Derivative of the Euclidean inverse quadratic form `s ↦ ⟪x, (M s)⁻¹.toEuclideanLin x⟫`
along an invertible real matrix curve. -/
theorem hasDerivAt_inner_inv_toEuclideanLin {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hdet : (M t).det ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ⟪x, (M s)⁻¹.toEuclideanLin x⟫)
      (-⟪x, ((M t)⁻¹ * M' * (M t)⁻¹).toEuclideanLin x⟫) t :=
  hasDerivAt_inner_inv_toEuclideanLin_bilinear hM hdet x x

/-- Symmetric simplified derivative of `s ↦ ⟪x, (M s)⁻¹.toEuclideanLin x⟫` when `(M t).IsHermitian`
and `(M t).det ≠ 0`, equal to
`-⟪(M t)⁻¹.toEuclideanLin x, M'.toEuclideanLin ((M t)⁻¹.toEuclideanLin x)⟫`. -/
theorem hasDerivAt_inner_inv_toEuclideanLin_of_isHermitian {M : ℝ → Matrix ι ι ℝ}
    {M' : Matrix ι ι ℝ} {t : ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hH : (M t).IsHermitian) (hdet : (M t).det ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ⟪x, (M s)⁻¹.toEuclideanLin x⟫)
      (-⟪(M t)⁻¹.toEuclideanLin x, M'.toEuclideanLin ((M t)⁻¹.toEuclideanLin x)⟫) t := by
  have h1 := hasDerivAt_inner_inv_toEuclideanLin hM hdet x
  refine h1.congr_deriv ?_
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    dotProduct_inv_mul_inv_self_eq_of_isHermitian hH x.ofLp]
  rfl

/-- Symmetric simplified derivative of `s ↦ ⟪x, (M s)⁻¹.toEuclideanLin x⟫` when `(M t).PosDef`. -/
theorem hasDerivAt_inner_inv_toEuclideanLin_of_posDef {M : ℝ → Matrix ι ι ℝ}
    {M' : Matrix ι ι ℝ} {t : ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hpd : (M t).PosDef) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ⟪x, (M s)⁻¹.toEuclideanLin x⟫)
      (-⟪(M t)⁻¹.toEuclideanLin x, M'.toEuclideanLin ((M t)⁻¹.toEuclideanLin x)⟫) t :=
  hasDerivAt_inner_inv_toEuclideanLin_of_isHermitian hM hpd.isHermitian hpd.det_pos.ne' x

end MatrixCurveDeriv

/-! ### General Curve Derivative of `log det` -/

section LogDetCurveDeriv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasDerivAt_log_det_of_det_ne_zero_aux {M : ℝ → Matrix ι ι ℝ}
    {M' : Matrix ι ι ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (hdet : (M t).det ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (M s).det) (((M t)⁻¹ * M').trace) t := by
  open scoped Matrix.Norms.Operator in
  exact ((Matrix.hasFDerivAt_log_det_of_det_ne_zero hdet).comp_hasDerivAt t
    (by simpa only using! hM)).congr_deriv rfl

/-- Curve derivative of `log det`: if `M : ℝ → Matrix ι ι ℝ` has derivative `M'` at `t` and
`(M t).det ≠ 0`, then `s ↦ Real.log (M s).det` has derivative `((M t)⁻¹ * M').trace` at `t`. -/
theorem hasDerivAt_log_det_of_det_ne_zero {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hdet : (M t).det ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (M s).det) (((M t)⁻¹ * M').trace) t :=
  hasDerivAt_log_det_of_det_ne_zero_aux hM hdet

/-- Positive-definite curve derivative of `log det`: if `M : ℝ → Matrix ι ι ℝ` has derivative `M'`
at `t` and `(M t).PosDef`, then `s ↦ Real.log (M s).det` has derivative `((M t)⁻¹ * M').trace` at
`t`. -/
theorem hasDerivAt_log_det_of_posDef {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hpd : (M t).PosDef) :
    HasDerivAt (fun s ↦ Real.log (M s).det) (((M t)⁻¹ * M').trace) t :=
  hasDerivAt_log_det_of_det_ne_zero hM hpd.det_pos.ne'

/-- General entrywise curve derivative of `log det`: if every entry `s ↦ M s i j` has derivative
`M' i j` at `t` and `(M t).det ≠ 0`, then `s ↦ Real.log (M s).det` has derivative
`((M t)⁻¹ * M').trace` at `t`. -/
theorem hasDerivAt_log_det_comp {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hdet : (M t).det ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (M s).det) (((M t)⁻¹ * M').trace) t :=
  hasDerivAt_log_det_of_det_ne_zero (hasDerivAt_iff_forall_entry.mpr hM) hdet

/-- Positive-definite entrywise curve derivative of `log det`: if every entry `s ↦ M s i j` has
derivative `M' i j` at `t` and `(M t).PosDef`, then `s ↦ Real.log (M s).det` has derivative
`((M t)⁻¹ * M').trace` at `t`. -/
theorem hasDerivAt_log_det_comp_of_posDef {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hpd : (M t).PosDef) :
    HasDerivAt (fun s ↦ Real.log (M s).det) (((M t)⁻¹ * M').trace) t :=
  hasDerivAt_log_det_comp hM hpd.det_pos.ne'

end LogDetCurveDeriv

/-! ### Spatial Gradients of Matrix Quadratic and Log-Quadratic Forms -/

section SpatialGradients

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spatial gradient of the real matrix quadratic form `y ↦ ⟪y, A.toEuclideanLin y⟫` on
`EuclideanSpace ℝ ι`: its gradient at `x` is `(A + Aᵀ).toEuclideanLin x`. -/
theorem hasGradientAt_inner_toEuclideanLin (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y, A.toEuclideanLin y⟫)
      ((A + Aᵀ).toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hinner := (hasFDerivAt_id x).inner ℝ L.hasFDerivAt
  refine hinner.congr_fderiv ?_
  ext h
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, toEuclideanCLM_apply,
    InnerProductSpace.toDual_apply_apply, L]
  have hadj : ⟪x, A.toEuclideanLin h⟫ = ⟪Aᵀ.toEuclideanLin x, h⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
  rw [hadj]
  conv_lhs => rhs; rw [real_inner_comm]
  rw [← inner_add_left]
  congr 1
  ext i
  simp [toLpLin_apply, add_comm]

/-- Spatial gradient of the real symmetric matrix quadratic form `y ↦ ⟪y, A.toEuclideanLin y⟫` on
`EuclideanSpace ℝ ι`: when `A.IsHermitian`, its gradient at `x` is `(2 : ℝ) • A.toEuclideanLin x`.
-/
theorem hasGradientAt_inner_toEuclideanLin_of_isHermitian {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y, A.toEuclideanLin y⟫)
      ((2 : ℝ) • A.toEuclideanLin x) x := by
  have hsym : Aᵀ = A := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.eq
  convert hasGradientAt_inner_toEuclideanLin A x using 1
  rw [hsym, ← two_smul ℝ A]
  ext i
  simp [toLpLin_apply]

/-- Spatial gradient of the log-quadratic form on the positive orthant
`{x : EuclideanSpace ℝ ι | ∀ i, 0 < x i}` for a general real matrix `A`. -/
theorem hasGradientAt_inner_log_toEuclideanLin_general (A : Matrix ι ι ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ ι ↦
        ⟪WithLp.toLp 2 (fun i ↦ Real.log (y i)),
          A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Real.log (y i)))⟫)
      (WithLp.toLp 2 (fun i ↦
        (x i)⁻¹ * ((A + Aᵀ).toEuclideanLin (WithLp.toLp 2 (fun j ↦ Real.log (x j)))) i)) x := by
  have hlog : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun i ↦ Real.log (y i)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i ↦ (x i)⁻¹))) x :=
    PiLp.hasFDerivAt_log x (fun i ↦ (hx i).ne')
  have hquad := (hasGradientAt_inner_toEuclideanLin A
    (WithLp.toLp 2 (fun i ↦ Real.log (x i)))).hasFDerivAt
  have hcomp := hquad.comp x hlog
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    toEuclideanCLM_apply]
  have hadj : ⟪(A + Aᵀ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ Real.log (x i))),
      (diagonal fun i ↦ (x i)⁻¹).toEuclideanLin h⟫ =
      ⟪(diagonal fun i ↦ (x i)⁻¹).toEuclideanLin
        ((A + Aᵀ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ Real.log (x i)))), h⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  rw [hadj]
  congr 1
  ext i
  simp [toLpLin_apply, mulVec_diagonal]

/-- Spatial gradient of the log-quadratic form on the positive orthant
`{x : EuclideanSpace ℝ ι | ∀ i, 0 < x i}` when `A.IsHermitian`. -/
theorem hasGradientAt_inner_log_toEuclideanLin {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ ι ↦
        ⟪WithLp.toLp 2 (fun i ↦ Real.log (y i)),
          A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Real.log (y i)))⟫)
      (WithLp.toLp 2 (fun i ↦
        2 * (x i)⁻¹ * (A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ Real.log (x j)))) i)) x := by
  have hsym : Aᵀ = A := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.eq
  convert hasGradientAt_inner_log_toEuclideanLin_general A hx using 2
  ext i
  have hmul : ((A + Aᵀ).toEuclideanLin (WithLp.toLp 2 (fun j ↦ Real.log (x j)))) i =
      2 * (A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ Real.log (x j)))) i := by
    rw [hsym]
    simp [toLpLin_apply, two_mul]
  rw [hmul]
  ring

end SpatialGradients

/-! ### Positive-Definite Matrix Path Families -/

section PosDefPaths

section ExpPaths

variable {ι : Type*} [DecidableEq ι]

private lemma exp_neg_mem_Icc_zero_one {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

private lemma one_sub_exp_neg_mem_Icc_zero_one {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := exp_neg_mem_Icc_zero_one ht
  exact ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_id t).neg.exp

private lemma hasDerivAt_one_sub_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
  simpa using (hasDerivAt_exp_neg t).const_sub 1

/-- Convex exponential interpolation path between the identity and a positive-definite real matrix
`S`: for `0 ≤ t`, `Real.exp (-t) • 1 + (1 - Real.exp (-t)) • S` is positive definite. -/
theorem posDef_exp_neg_smul_add_one_sub {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp (-t) • (1 : Matrix ι ι ℝ) + (1 - Real.exp (-t)) • S).PosDef := by
  have hmem := one_sub_exp_neg_mem_Icc_zero_one ht
  simpa only [sub_sub_cancel] using (PosDef.one (n := ι) (R := ℝ)).one_sub_smul_add_smul hS hmem

/-- Entrywise time derivative of `s ↦ Real.exp (-s) • 1 + (1 - Real.exp (-s)) • S`. -/
theorem hasDerivAt_exp_neg_smul_add_one_sub_entry (S : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) • (1 : Matrix ι ι ℝ) + (1 - Real.exp (-s)) • S) i j)
      ((Real.exp (-t) • (S - 1)) i j) t := by
  have h1 := (hasDerivAt_exp_neg t).smul_const ((1 : Matrix ι ι ℝ) i j)
  have h2 := (hasDerivAt_one_sub_exp_neg t).smul_const (S i j)
  refine (h1.add h2).congr_deriv ?_
  simp only [smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- Time derivative of the convex exponential interpolation curve
`s ↦ Real.exp (-s) • 1 + (1 - Real.exp (-s)) • S` in `Matrix ι ι ℝ` (norm-independent product
topology). -/
theorem hasDerivAt_exp_neg_smul_add_one_sub [Finite ι] (S : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • (1 : Matrix ι ι ℝ) + (1 - Real.exp (-s)) • S)
      (Real.exp (-t) • (S - 1)) t := by
  rw [hasDerivAt_iff_forall_entry]
  exact hasDerivAt_exp_neg_smul_add_one_sub_entry S t

/-- Shifted exponential-identity positive-definite path: for `0 ≤ t` and `S.PosDef`,
`S + (1 - Real.exp (-t)) • 1` is positive definite. -/
theorem posDef_add_one_sub_exp_neg_smul {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    (S + (1 - Real.exp (-t)) • (1 : Matrix ι ι ℝ)).PosDef := by
  have hnonneg : 0 ≤ 1 - Real.exp (-t) := (one_sub_exp_neg_mem_Icc_zero_one ht).1
  exact hS.add_posSemidef ((PosSemidef.one (n := ι) (R := ℝ)).smul hnonneg)

/-- Entrywise time derivative of `s ↦ S + (1 - Real.exp (-s)) • 1`. -/
theorem hasDerivAt_add_one_sub_exp_neg_smul_entry (S : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ ↦ (S + (1 - Real.exp (-s)) • (1 : Matrix ι ι ℝ)) i j)
      ((Real.exp (-t) • (1 : Matrix ι ι ℝ)) i j) t := by
  have h := (hasDerivAt_const t (S i j)).add
    ((hasDerivAt_one_sub_exp_neg t).smul_const ((1 : Matrix ι ι ℝ) i j))
  refine h.congr_deriv ?_
  simp [smul_eq_mul]

/-- Time derivative of `s ↦ S + (1 - Real.exp (-s)) • 1` in `Matrix ι ι ℝ` (norm-independent
product topology). -/
theorem hasDerivAt_add_one_sub_exp_neg_smul [Finite ι] (S : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ S + (1 - Real.exp (-s)) • (1 : Matrix ι ι ℝ))
      (Real.exp (-t) • (1 : Matrix ι ι ℝ)) t := by
  rw [hasDerivAt_iff_forall_entry]
  exact hasDerivAt_add_one_sub_exp_neg_smul_entry S t

end ExpPaths

section VaryingEigenspaceCov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Concrete varying-eigenspace covariance matrix curve
`varyingEigenspaceCov B t = (1 + t ^ 3 / 3) • 1 + t • (B * Bᵀ) + (t ^ 2 / 2) • (B + Bᵀ)`,
equal to `1 + ∫_{0}^{t} (B + s • 1) * (B + s • 1)ᵀ ds`. -/
def varyingEigenspaceCov (B : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (1 + t ^ 3 / 3) • (1 : Matrix ι ι ℝ) + t • (B * Bᵀ) + (t ^ 2 / 2) • (B + Bᵀ)

/-- Definitional expansion of `Matrix.varyingEigenspaceCov`. -/
theorem varyingEigenspaceCov_def (B : Matrix ι ι ℝ) (t : ℝ) :
    varyingEigenspaceCov B t =
      (1 + t ^ 3 / 3) • (1 : Matrix ι ι ℝ) + t • (B * Bᵀ) + (t ^ 2 / 2) • (B + Bᵀ) :=
  rfl

@[simp, grind =]
theorem varyingEigenspaceCov_zero (B : Matrix ι ι ℝ) :
    varyingEigenspaceCov B 0 = 1 := by
  simp [varyingEigenspaceCov_def]

@[simp, grind =]
theorem varyingEigenspaceCov_transpose (B : Matrix ι ι ℝ) (t : ℝ) :
    (varyingEigenspaceCov B t)ᵀ = varyingEigenspaceCov B t := by
  simp only [varyingEigenspaceCov_def, transpose_add, transpose_smul, transpose_one,
    transpose_mul, transpose_transpose]
  rw [add_comm Bᵀ B]

/-- Every matrix `varyingEigenspaceCov B t` is real Hermitian (symmetric). -/
theorem varyingEigenspaceCov_isHermitian (B : Matrix ι ι ℝ) (t : ℝ) :
    (varyingEigenspaceCov B t).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm]
  exact varyingEigenspaceCov_transpose B t

private lemma dotProduct_varyingEigenspaceCov_sub_one_mulVec (B : Matrix ι ι ℝ) (t : ℝ)
    (x : ι → ℝ) :
    x ⬝ᵥ (varyingEigenspaceCov B t - 1) *ᵥ x =
      t * ((Bᵀ *ᵥ x + (t / 2) • x) ⬝ᵥ (Bᵀ *ᵥ x + (t / 2) • x) +
        (t ^ 2 / 12) * (x ⬝ᵥ x)) := by
  have hsub : varyingEigenspaceCov B t - 1 =
      (t ^ 3 / 3) • (1 : Matrix ι ι ℝ) + t • (B * Bᵀ) + (t ^ 2 / 2) • (B + Bᵀ) := by
    rw [varyingEigenspaceCov_def]
    have hsplit : (1 + t ^ 3 / 3) • (1 : Matrix ι ι ℝ) =
        (1 : Matrix ι ι ℝ) + (t ^ 3 / 3) • (1 : Matrix ι ι ℝ) := by
      rw [add_smul, one_smul]
    rw [hsplit]
    abel
  have hB1 : x ⬝ᵥ (B * Bᵀ) *ᵥ x = (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  have hB2 : x ⬝ᵥ B *ᵥ x = (Bᵀ *ᵥ x) ⬝ᵥ x := by
    rw [dotProduct_mulVec, mulVec_transpose]
  have hB3 : x ⬝ᵥ Bᵀ *ᵥ x = (Bᵀ *ᵥ x) ⬝ᵥ x := dotProduct_comm x (Bᵀ *ᵥ x)
  have hsq : (Bᵀ *ᵥ x + (t / 2) • x) ⬝ᵥ (Bᵀ *ᵥ x + (t / 2) • x) =
      (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) + t * ((Bᵀ *ᵥ x) ⬝ᵥ x) + (t ^ 2 / 4) * (x ⬝ᵥ x) := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm x (Bᵀ *ᵥ x)]
    ring
  rw [hsub, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    add_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_add, hB1, hB2, hB3, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsq]
  ring

/-- For every `B : Matrix ι ι ℝ` and every `t ≥ 0`, `varyingEigenspaceCov B t` is positive
definite. -/
theorem posDef_varyingEigenspaceCov (B : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (varyingEigenspaceCov B t).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (varyingEigenspaceCov_isHermitian B t) fun x hx ↦ ?_
  simp only [star_trivial]
  have hxx : 0 < x ⬝ᵥ x := by simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hx
  have hshift : 0 ≤ x ⬝ᵥ (varyingEigenspaceCov B t - 1) *ᵥ x := by
    rw [dotProduct_varyingEigenspaceCov_sub_one_mulVec]
    have hnn : 0 ≤ (Bᵀ *ᵥ x + (t / 2) • x) ⬝ᵥ (Bᵀ *ᵥ x + (t / 2) • x) := by
      simpa only [star_trivial] using dotProduct_star_self_nonneg (Bᵀ *ᵥ x + (t / 2) • x)
    exact mul_nonneg ht (add_nonneg hnn (mul_nonneg (by positivity) hxx.le))
  have hsplit : x ⬝ᵥ (varyingEigenspaceCov B t) *ᵥ x =
      x ⬝ᵥ x + x ⬝ᵥ (varyingEigenspaceCov B t - 1) *ᵥ x := by
    have h1 : (varyingEigenspaceCov B t) *ᵥ x = x + (varyingEigenspaceCov B t - 1) *ᵥ x := by
      rw [sub_mulVec, one_mulVec]; abel
    rw [h1, dotProduct_add]
  linarith

/-- For every `B : Matrix ι ι ℝ` and every `t > 0`, `varyingEigenspaceCov B t - 1` is strictly
positive definite. -/
theorem posDef_varyingEigenspaceCov_sub_one (B : Matrix ι ι ℝ) {t : ℝ} (ht : 0 < t) :
    (varyingEigenspaceCov B t - 1).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    ((varyingEigenspaceCov_isHermitian B t).sub isHermitian_one) fun x hx ↦ ?_
  simp only [star_trivial, dotProduct_varyingEigenspaceCov_sub_one_mulVec]
  have hxx : 0 < x ⬝ᵥ x := by simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hx
  have h1 : 0 ≤ (Bᵀ *ᵥ x + (t / 2) • x) ⬝ᵥ (Bᵀ *ᵥ x + (t / 2) • x) := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg (Bᵀ *ᵥ x + (t / 2) • x)
  have h2 : 0 < (t ^ 2 / 12) * (x ⬝ᵥ x) := mul_pos (by positivity) hxx
  exact mul_pos ht (add_pos_of_nonneg_of_pos h1 h2)

/-- Euclidean quadratic-form completing-the-square identity for `varyingEigenspaceCov B t - 1` on
`EuclideanSpace ℝ ι`. -/
theorem inner_varyingEigenspaceCov_sub_one_toEuclideanLin (B : Matrix ι ι ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, (varyingEigenspaceCov B t - 1).toEuclideanLin x⟫ =
      t * (‖Bᵀ.toEuclideanLin x + (t / 2) • x‖ ^ 2 + (t ^ 2 / 12) * ‖x‖ ^ 2) := by
  rw [inner_toEuclideanLin_eq_dotProduct, dotProduct_varyingEigenspaceCov_sub_one_mulVec,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, toLpLin_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct]

/-- Entrywise time derivative of `varyingEigenspaceCov B` at `t`, equal to
`((B + t • 1) * (B + t • 1)ᵀ) i j`. -/
theorem hasDerivAt_varyingEigenspaceCov_entry (B : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s ↦ varyingEigenspaceCov B s i j)
      (((B + t • (1 : Matrix ι ι ℝ)) * (B + t • (1 : Matrix ι ι ℝ))ᵀ) i j) t := by
  have hpoly : ∀ s : ℝ, varyingEigenspaceCov B s i j =
      (1 + s ^ 3 / 3) * (1 : Matrix ι ι ℝ) i j + s * (B * Bᵀ) i j +
        (s ^ 2 / 2) * (B + Bᵀ) i j := fun s ↦ by
    simp [varyingEigenspaceCov_def, smul_eq_mul]
    ring
  simp_rw [hpoly]
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 3 / 3) * (1 : Matrix ι ι ℝ) i j)
      (t ^ 2 * (1 : Matrix ι ι ℝ) i j) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_pow 3 t).div_const 3))
    refine (h.mul_const _).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ s * (B * Bᵀ) i j) ((B * Bᵀ) i j) t := by
    simpa using (hasDerivAt_id t).mul_const ((B * Bᵀ) i j)
  have hd3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * (B + Bᵀ) i j)
      (t * (B + Bᵀ) i j) t := by
    have h := (hasDerivAt_pow 2 t).div_const 2
    refine (h.mul_const _).congr_deriv ?_
    ring
  refine ((hd1.add hd2).add hd3).congr_deriv ?_
  have hexp : (B + t • (1 : Matrix ι ι ℝ)) * (B + t • (1 : Matrix ι ι ℝ))ᵀ =
      t ^ 2 • (1 : Matrix ι ι ℝ) + B * Bᵀ + t • (B + Bᵀ) := by
    rw [transpose_add, transpose_smul, transpose_one, mul_add, add_mul, add_mul,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, one_mul,
      smul_smul, ← sq, smul_add]
    abel
  rw [hexp]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Time derivative of `varyingEigenspaceCov B` in `Matrix ι ι ℝ` (norm-independent product
topology), equal to `(B + t • 1) * (B + t • 1)ᵀ`. -/
theorem hasDerivAt_varyingEigenspaceCov (B : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (varyingEigenspaceCov B)
      ((B + t • (1 : Matrix ι ι ℝ)) * (B + t • (1 : Matrix ι ι ℝ))ᵀ) t := by
  rw [hasDerivAt_iff_forall_entry]
  exact hasDerivAt_varyingEigenspaceCov_entry B t

/-- Entrywise integral identity:
`∫ s in (0 : ℝ)..t, ((B + s • 1) * (B + s • 1)ᵀ) i j = (varyingEigenspaceCov B t - 1) i j`. -/
theorem intervalIntegral_add_smul_one_mul_transpose_eq_varyingEigenspaceCov_sub_one
    (B : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    ∫ s in (0 : ℝ)..t, ((B + s • (1 : Matrix ι ι ℝ)) * (B + s • (1 : Matrix ι ι ℝ))ᵀ) i j =
      (varyingEigenspaceCov B t - 1) i j := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ ((B + s • (1 : Matrix ι ι ℝ)) * (B + s • (1 : Matrix ι ι ℝ))ᵀ) i j)
      MeasureTheory.volume 0 t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    have hcont : Continuous (fun s : ℝ ↦ (B + s • (1 : Matrix ι ι ℝ)) *
        (B + s • (1 : Matrix ι ι ℝ))ᵀ) := by
      fun_prop
    exact (continuous_apply_apply i j).comp hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_varyingEigenspaceCov_entry B s i j) hint
  simpa only [varyingEigenspaceCov_zero, Matrix.sub_apply] using hftc

end VaryingEigenspaceCov

end PosDefPaths

/-! ### Concrete `Fin 2` Witnesses -/

section CurveDerivWitnesses

/-- Positive `Fin 2` curve-derivative witness: along the diagonal curve `M s = diag(1 + s, 2 + s)`
at `t = 0`, `M 0` is positive definite, `s ↦ (M s)⁻¹ 0 0` has derivative `-1`, and
`s ↦ Real.log (M s).det` has derivative `3 / 2`. -/
theorem curveDeriv_pos_finTwo_witness :
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ diagonal ![1 + s, 2 + s]
    (M 0).PosDef ∧
      HasDerivAt (fun s ↦ (M s)⁻¹ 0 0) (-1) 0 ∧
      HasDerivAt (fun s ↦ Real.log (M s).det) (3 / 2) 0 := by
  intro M
  let M' : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
  have hM0 : (M 0).PosDef := by
    rw [posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hM_deriv : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [M, M'] using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    · simp [M, M', hasDerivAt_const]
    · simp [M, M', hasDerivAt_const]
    · simpa [M, M'] using (hasDerivAt_id (0 : ℝ)).const_add (2 : ℝ)
  have hinv := hasDerivAt_inv_entry_of_posDef hM_deriv hM0 0 0
  have hlog := hasDerivAt_log_det_comp_of_posDef hM_deriv hM0
  have hM0_inv : (M 0)⁻¹ = diagonal ![1, (2 : ℝ)⁻¹] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hinv_val : -((M 0)⁻¹ * M' * (M 0)⁻¹) 0 0 = -1 := by
    rw [hM0_inv]
    simp [M']
  have hlog_val : ((M 0)⁻¹ * M').trace = 3 / 2 := by
    rw [hM0_inv]
    simp only [M', diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hM0, hinv_val ▸ hinv, hlog_val ▸ hlog⟩

/-- Non-commuting `Fin 2` `varyingEigenspaceCov` witness: for the nilpotent shift
`B = [[0, 1], [0, 0]]`, both `varyingEigenspaceCov B 1` and `varyingEigenspaceCov B 2` are
positive definite, they do not commute, and `varyingEigenspaceCov B` satisfies the curve derivative
formula for `log det` at `t = 1`. -/
theorem varyingEigenspaceCov_noncommuting_finTwo_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    (varyingEigenspaceCov B 1).PosDef ∧
      (varyingEigenspaceCov B 2).PosDef ∧
      varyingEigenspaceCov B 1 * varyingEigenspaceCov B 2 ≠
        varyingEigenspaceCov B 2 * varyingEigenspaceCov B 1 ∧
      HasDerivAt (fun s ↦ Real.log (varyingEigenspaceCov B s).det)
        (((varyingEigenspaceCov B 1)⁻¹ *
          ((B + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            (B + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ)).trace) 1 := by
  intro B
  have h1 : (varyingEigenspaceCov B 1).PosDef := posDef_varyingEigenspaceCov B zero_le_one
  have h2 : (varyingEigenspaceCov B 2).PosDef := posDef_varyingEigenspaceCov B (by norm_num)
  have hnc : varyingEigenspaceCov B 1 * varyingEigenspaceCov B 2 ≠
      varyingEigenspaceCov B 2 * varyingEigenspaceCov B 1 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [varyingEigenspaceCov_def, Matrix.mul_apply, Fin.sum_univ_two, B] at h01
    norm_num at h01
  have hderiv : ∀ i j, HasDerivAt (fun s ↦ varyingEigenspaceCov B s i j)
      (((B + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (B + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ) i j) 1 :=
    fun i j ↦ hasDerivAt_varyingEigenspaceCov_entry B 1 i j
  have hlog := hasDerivAt_log_det_comp_of_posDef hderiv h1
  exact ⟨h1, h2, hnc, hlog⟩

/-- Negative singular `Fin 2` witness: along `M s = diag(s, 1)`, every entry is smooth at `0`,
`(M 0).det = 0`, and neither `s ↦ (M s)⁻¹ 0 0` nor `s ↦ Real.log (M s).det` is differentiable at
`0`. -/
theorem not_differentiableAt_inv_singular_finTwo_witness :
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ diagonal ![s, 1]
    (∀ i j, HasDerivAt (fun s ↦ M s i j) ((diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) 0) ∧
      (M 0).det = 0 ∧
      ¬ DifferentiableAt ℝ (fun s ↦ (M s)⁻¹ 0 0) 0 ∧
      ¬ DifferentiableAt ℝ (fun s ↦ Real.log (M s).det) 0 := by
  intro M
  have hM_deriv : ∀ i j, HasDerivAt (fun s ↦ M s i j)
      ((diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [M] using! hasDerivAt_id (0 : ℝ)
    · simp [M, hasDerivAt_const]
    · simp [M, hasDerivAt_const]
    · simp [M, hasDerivAt_const]
  have hdet0 : (M 0).det = 0 := by simp [M, det_diagonal]
  have hinv_eq : (fun s ↦ (M s)⁻¹ 0 0) = fun s : ℝ ↦ s⁻¹ := by
    funext s
    by_cases hs : s = 0
    · subst hs
      have h0 : ¬ IsUnit (M 0).det := by simp [hdet0]
      simp [nonsing_inv_apply_not_isUnit _ h0]
    · have hinv : (M s)⁻¹ = diagonal ![s⁻¹, 1] := by
        refine inv_eq_right_inv ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, hs]
      simp [hinv]
  have hlog_eq : (fun s ↦ Real.log (M s).det) = Real.log := by
    funext s
    simp [M, det_diagonal]
  have hnot_inv : ¬ DifferentiableAt ℝ (fun s ↦ (M s)⁻¹ 0 0) 0 := by
    rw [hinv_eq, differentiableAt_inv_iff]
    exact not_not.mpr rfl
  have hnot_log : ¬ DifferentiableAt ℝ (fun s ↦ Real.log (M s).det) 0 := by
    rw [hlog_eq]
    intro hdiff
    have hcont : ContinuousAt Real.log 0 := hdiff.continuousAt
    have htend : Filter.Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero (Real.log 0) htend
  exact ⟨hM_deriv, hdet0, hnot_inv, hnot_log⟩

/-- Concrete `Fin 2` spatial gradient witness for a symmetric log-quadratic form at
`x = WithLp.toLp 2 ![1, Real.exp 1]` with `A = diagonal ![2, 3]`. -/
theorem spatialGradient_inner_log_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.exp 1]
    A.IsHermitian ∧ (∀ i, 0 < x i) ∧
      HasGradientAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ⟪WithLp.toLp 2 (fun i ↦ Real.log (y i)),
            A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Real.log (y i)))⟫)
        (WithLp.toLp 2 ![0, 6 * (Real.exp 1)⁻¹]) x := by
  intro A x
  have hA : A.IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm]
    exact diagonal_transpose _
  have hx : ∀ i : Fin 2, 0 < x i := by
    intro i
    fin_cases i
    · simp [x]
    · simpa [x] using Real.exp_pos 1
  have hgrad := hasGradientAt_inner_log_toEuclideanLin hA hx
  have heq : WithLp.toLp 2 (fun i : Fin 2 ↦
      2 * (x i)⁻¹ * (A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ Real.log (x j)))) i) =
      WithLp.toLp 2 ![0, 6 * (Real.exp 1)⁻¹] := by
    ext i
    fin_cases i
    · simp [A, x, toLpLin_apply, mulVec_diagonal]
    · simp [A, x, toLpLin_apply, mulVec_diagonal]
      ring
  exact ⟨hA, hx, heq ▸ hgrad⟩

end CurveDerivWitnesses

end Matrix

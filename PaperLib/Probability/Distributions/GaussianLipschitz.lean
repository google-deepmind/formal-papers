/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Lipschitz Continuity of Positive-Definite Multivariate Gaussian Densities

Global Fréchet differentiability, uniform operator-norm derivative bounds, and global Lipschitz
continuity for positive-definite multivariate Gaussian probability density functions
`TauCeti.Probability.multivariateGaussianPDFReal m S` on `EuclideanSpace ℝ ι`
(`[Fintype ι] [DecidableEq ι]`).

## Main declarations

* `ProbabilityTheory.exists_pos_mul_norm_sq_le_inner_toEuclideanLin`,
  `ProbabilityTheory.exists_pos_mul_norm_sq_le_inner_toEuclideanLin_inv`: quadratic-form
  coercivity on `EuclideanSpace ℝ ι` for any positive-definite real matrix `S` and its inverse
  `S⁻¹`, handling both `IsEmpty ι` and `Nonempty ι` via compactness of the unit sphere.
* `ProbabilityTheory.nonneg_mul_exp_neg_half_sq_le_one`: elementary decay bound
  `u * Real.exp (-u ^ 2 / 2) ≤ 1` for `0 ≤ u`.
* `ProbabilityTheory.hasFDerivAt_multivariateGaussianPDFReal`,
  `ProbabilityTheory.differentiable_multivariateGaussianPDFReal`,
  `ProbabilityTheory.fderiv_multivariateGaussianPDFReal`: exact Fréchet differentiability and
  derivative of `TauCeti.Probability.multivariateGaussianPDFReal m S` for any symmetric `S`.
* `ProbabilityTheory.norm_fderiv_multivariateGaussianPDFReal_le`,
  `ProbabilityTheory.norm_fderiv_multivariateGaussianPDFReal_le_of_coercive`: uniform operator-norm
  bounds on `fderiv ℝ (TauCeti.Probability.multivariateGaussianPDFReal m S) x` when `S.PosDef`.
* `ProbabilityTheory.lipschitzWith_multivariateGaussianPDFReal`,
  `ProbabilityTheory.exists_lipschitzWith_multivariateGaussianPDFReal`,
  `ProbabilityTheory.lipschitzWith_multivariateGaussianPDFReal_smul_one`,
  `ProbabilityTheory.lipschitzWith_toLp_fin_two`,
  `ProbabilityTheory.exists_lipschitzWith_multivariateGaussianPDFReal_prod`: global Lipschitz
  continuity for arbitrary positive-definite covariance, explicit isotropic covariance
  `v • (1 : Matrix ι ι ℝ)` with `0 < v`, and planar `(ℝ × ℝ)` coordinate transfer.
* `ProbabilityTheory.hasFDerivAt_multivariateGaussianPDFReal_fin_two_std_zero`,
  `ProbabilityTheory.hasFDerivAt_multivariateGaussianPDFReal_fin_two_std_single`,
  `ProbabilityTheory.lipschitzWith_multivariateGaussianPDFReal_fin_two_std`,
  `ProbabilityTheory.not_lipschitzWith_zero_multivariateGaussianPDFReal_fin_two_std`,
  `ProbabilityTheory.not_exists_lipschitzWith_multivariateGaussianPDFReal_fin_two_neg_one`:
  positive and negative separation witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Megan Johnson, Jae-Hun Jung, *Instability of the Betti Sequence for Persistent Homology and a
  Stabilized Version of the Betti Sequence*, arXiv:2109.09218 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Positive-definite quadratic-form coercivity -/

section Coercivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Quadratic-form coercivity for positive-definite real matrices**: for any `S.PosDef` on
`EuclideanSpace ℝ ι`, there exists `c > 0` such that `c * ‖z‖ ^ 2 ≤ ⟪z, S.toEuclideanLin z⟫`
for all `z : EuclideanSpace ℝ ι`. Handles both `IsEmpty ι` and `Nonempty ι`. -/
theorem exists_pos_mul_norm_sq_le_inner_toEuclideanLin
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : EuclideanSpace ℝ ι, c * ‖z‖ ^ 2 ≤ ⟪z, S.toEuclideanLin z⟫ := by
  by_cases hι : IsEmpty ι
  · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
    have hz : z = 0 := PiLp.ext fun i ↦ isEmptyElim i
    simp [hz]
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    let K : Set (EuclideanSpace ℝ ι) := Metric.sphere (0 : EuclideanSpace ℝ ι) 1
    have hK_compact : IsCompact K := isCompact_sphere 0 1
    have hK_ne : K.Nonempty := by
      refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
      simp [K, PiLp.norm_single]
    let q : EuclideanSpace ℝ ι → ℝ := fun u ↦ ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫
    have hq_cont : Continuous q :=
      (continuous_id (X := EuclideanSpace ℝ ι)).inner (Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous
    obtain ⟨u₀, hu₀, hmin⟩ := hK_compact.exists_isMinOn hK_ne hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
    have hu₀_ofLp_ne : u₀.ofLp ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr hu₀_ne
    have hq_pos : 0 < q u₀ := by
      have hquad : q u₀ = star u₀.ofLp ⬝ᵥ S.mulVec u₀.ofLp := by
        dsimp only [q]
        rw [Matrix.inner_toEuclideanCLM, star_trivial]
      rw [hquad]
      exact hS.dotProduct_mulVec_pos hu₀_ofLp_ne
    refine ⟨q u₀, hq_pos, fun z ↦ ?_⟩
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : EuclideanSpace ℝ ι := ‖z‖⁻¹ • z
      have hu : u ∈ K := by
        simp [K, u, norm_smul, inv_mul_cancel₀ hznorm.ne']
      have hle : q u₀ ≤ q u := hmin hu
      have hqu : q u = ‖z‖⁻¹ ^ 2 * q z := by
        simp only [q, u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      have hmul := mul_le_mul_of_nonneg_right (hle.trans_eq hqu) (sq_nonneg ‖z‖)
      have hle_clm : q u₀ * ‖z‖ ^ 2 ≤ ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) S z⟫ := by
        refine hmul.trans_eq ?_
        rw [inv_pow, mul_comm ((‖z‖ ^ 2)⁻¹) (q z), mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero 2 hznorm.ne'), mul_one]
      simpa only [Matrix.toEuclideanCLM_apply] using hle_clm

/-- **Inverse quadratic-form coercivity**: for any positive-definite real matrix `S`, `S⁻¹` is
positive definite and hence satisfies `c * ‖z‖ ^ 2 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫` for some
`c > 0`. -/
theorem exists_pos_mul_norm_sq_le_inner_toEuclideanLin_inv
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : EuclideanSpace ℝ ι, c * ‖z‖ ^ 2 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫ :=
  exists_pos_mul_norm_sq_le_inner_toEuclideanLin hS.inv

end Coercivity

/-! ### Elementary exponential bound and Fréchet differentiability -/

section Derivative

/-- **Elementary Gaussian gradient scalar bound**: for every `u ≥ 0`,
`u * Real.exp (-u ^ 2 / 2) ≤ 1`, proved directly from `u ≤ u ^ 2 / 2 + 1 ≤ Real.exp (u ^ 2 / 2)`.
-/
theorem nonneg_mul_exp_neg_half_sq_le_one {u : ℝ} (hu : 0 ≤ u) :
    u * Real.exp (-u ^ 2 / 2) ≤ 1 := by
  have hquad : u ≤ u ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (u - 1)]
  have hexp : u ^ 2 / 2 + 1 ≤ Real.exp (u ^ 2 / 2) := Real.add_one_le_exp (u ^ 2 / 2)
  have hden_pos : 0 < u ^ 2 / 2 + 1 := by positivity
  have hneg : -u ^ 2 / 2 = -(u ^ 2 / 2) := by ring
  have hinv_exp : Real.exp (-u ^ 2 / 2) ≤ (u ^ 2 / 2 + 1)⁻¹ := by
    rw [hneg, Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hden_pos).mpr hexp
  calc u * Real.exp (-u ^ 2 / 2)
      ≤ u * (u ^ 2 / 2 + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv_exp hu
    _ ≤ 1 := mul_inv_le_one_of_le₀ hquad hden_pos.le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact Fréchet derivative of the multivariate Gaussian density**: for any real symmetric
matrix `S : Matrix ι ι ℝ`, `TauCeti.Probability.multivariateGaussianPDFReal m S` is Fréchet
differentiable at every `x : EuclideanSpace ℝ ι` with derivative
`-(TauCeti.Probability.multivariateGaussianPDFReal m S x • innerSL ℝ (S⁻¹.toEuclideanLin (x - m)))`.
-/
theorem hasFDerivAt_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (TauCeti.Probability.multivariateGaussianPDFReal m S)
      (-(TauCeti.Probability.multivariateGaussianPDFReal m S x •
        innerSL ℝ (S⁻¹.toEuclideanLin (x - m)))) x := by
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have hSinv_symm : S⁻¹.IsSymm := hS.inv
  have hA_symm : S⁻¹.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hSinv_symm)
  have hf₁ : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := (hasFDerivAt_id x).sub_const m
  have hf₂ : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ A (y - m))
      (A.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))) x :=
    A.hasFDerivAt.comp x hf₁
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y - m, A (y - m)⟫)
      ((2 : ℝ) • innerSL ℝ (A (x - m))) x := by
    convert hf₁.inner ℝ hf₂ using 1
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, A, Matrix.toEuclideanCLM_apply]
    have hsym : ⟪x - m, S⁻¹.toEuclideanLin h⟫ = ⟪S⁻¹.toEuclideanLin (x - m), h⟫ :=
      (hA_symm (x - m) h).symm
    rw [hsym, real_inner_comm h]
    ring
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ -⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫ / 2)
      (-innerSL ℝ (S⁻¹.toEuclideanLin (x - m))) x := by
    have hfun : (fun y : EuclideanSpace ℝ ι ↦ -⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫ / 2) =
        fun y ↦ (-2⁻¹ : ℝ) * ⟪y - m, A (y - m)⟫ := by
      ext y
      simp only [A, Matrix.toEuclideanCLM_apply]
      ring
    rw [hfun]
    convert hinner.const_mul (-2⁻¹ : ℝ) using 1
    ext h
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, A,
      Matrix.toEuclideanCLM_apply]
    ring
  have hexp := (hquad.exp).const_mul
    ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  convert hexp using 1
  · ext y
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  · rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [smul_neg, smul_smul]

/-- **Global differentiability of the multivariate Gaussian density** for any real symmetric matrix
`S`. -/
theorem differentiable_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    Differentiable ℝ (TauCeti.Probability.multivariateGaussianPDFReal m S) :=
  fun x ↦ (hasFDerivAt_multivariateGaussianPDFReal m hS x).differentiableAt

/-- **Explicit `fderiv` formula** for `TauCeti.Probability.multivariateGaussianPDFReal m S` when
`S` is real symmetric. -/
theorem fderiv_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (TauCeti.Probability.multivariateGaussianPDFReal m S) x =
      -(TauCeti.Probability.multivariateGaussianPDFReal m S x •
        innerSL ℝ (S⁻¹.toEuclideanLin (x - m))) :=
  (hasFDerivAt_multivariateGaussianPDFReal m hS x).fderiv

/-- **Uniform operator-norm derivative bound (intrinsic square-root form)**: for any
positive-definite covariance `S : Matrix ι ι ℝ`, the Fréchet derivative of
`TauCeti.Probability.multivariateGaussianPDFReal m S` has operator norm uniformly bounded by
`(2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) * ‖toEuclideanCLM (CFC.sqrt S)⁻¹‖`.
-/
theorem norm_fderiv_multivariateGaussianPDFReal_le
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (TauCeti.Probability.multivariateGaussianPDFReal m S) x‖ ≤
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹‖ := by
  have hS_symm : S.IsSymm := hS.isHermitian.eq
  rw [fderiv_multivariateGaussianPDFReal m hS_symm x, norm_neg, norm_smul,
    Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x),
    innerSL_apply_norm]
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hinv_mul : R⁻¹ * R⁻¹ = S⁻¹ := by rw [← Matrix.mul_inv_rev, hRR]
  have hconj : R⁻¹.conjTranspose * 1 * R⁻¹ = S⁻¹ := by
    rw [mul_one, hR_psd.isHermitian.inv.eq, hinv_mul]
  let w : EuclideanSpace ℝ ι := R⁻¹.toEuclideanLin (x - m)
  have hw_sq : ‖w‖ ^ 2 = ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← hconj,
      ← Matrix.inner_toEuclideanLin_toEuclideanLin R⁻¹ 1 (x - m)]
    simp [w]
  have hSinv_apply : S⁻¹.toEuclideanLin (x - m) = Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ w := by
    rw [Matrix.toEuclideanCLM_apply, ← hinv_mul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
  have hnorm_le : ‖S⁻¹.toEuclideanLin (x - m)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹‖ * ‖w‖ := by
    rw [hSinv_apply]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹).le_opNorm w
  have hc_nonneg : 0 ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [← hw_sq, mul_assoc]
  calc ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
        (Real.exp (-‖w‖ ^ 2 / 2) * ‖S⁻¹.toEuclideanLin (x - m)‖)
      ≤ ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-‖w‖ ^ 2 / 2) * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹‖ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnorm_le (Real.exp_nonneg _)) hc_nonneg
    _ = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹‖) * (‖w‖ * Real.exp (-‖w‖ ^ 2 / 2)) := by
        ring
    _ ≤ ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹‖) * 1 :=
        mul_le_mul_of_nonneg_left (nonneg_mul_exp_neg_half_sq_le_one (norm_nonneg w))
          (mul_nonneg hc_nonneg (norm_nonneg _))
    _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹‖ := mul_one _

/-- **Uniform operator-norm derivative bound (coercivity form)**: given any coercivity constant
`c > 0` for `S⁻¹` (`c * ‖z‖ ^ 2 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫`), the operator norm of the Fréchet
derivative of `TauCeti.Probability.multivariateGaussianPDFReal m S` is uniformly bounded by
`(2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) * (‖toEuclideanCLM S⁻¹‖ / √c)`.
-/
theorem norm_fderiv_multivariateGaussianPDFReal_le_of_coercive
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ z : EuclideanSpace ℝ ι, c * ‖z‖ ^ 2 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫)
    (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (TauCeti.Probability.multivariateGaussianPDFReal m S) x‖ ≤
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ / Real.sqrt c) := by
  have hS_symm : S.IsSymm := hS.isHermitian.eq
  rw [fderiv_multivariateGaussianPDFReal m hS_symm x, norm_neg, norm_smul,
    Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x),
    innerSL_apply_norm]
  let u : ℝ := Real.sqrt c * ‖x - m‖
  have hu_nonneg : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _)
  have hu_sq : u ^ 2 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    have h := hcoer (x - m)
    simpa only [u, mul_pow, Real.sq_sqrt hc.le] using h
  have hexp_le : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ Real.exp (-u ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hSinv_le : ‖S⁻¹.toEuclideanLin (x - m)‖ ≤
      (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ / Real.sqrt c) * u := by
    have hclm : ‖S⁻¹.toEuclideanLin (x - m)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ * ‖x - m‖ := by
      rw [← Matrix.toEuclideanCLM_apply]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).le_opNorm (x - m)
    refine hclm.trans_eq ?_
    have hsqrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    dsimp only [u]
    field_simp [hsqrt]
  have hc_nonneg : 0 ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  have hfac_nonneg : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ / Real.sqrt c :=
    div_nonneg (norm_nonneg _) (Real.sqrt_nonneg c)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  calc ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)) * ‖S⁻¹.toEuclideanLin (x - m)‖
      ≤ ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-u ^ 2 / 2)) *
          ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ / Real.sqrt c) * u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hc_nonneg) hSinv_le (norm_nonneg _)
          (mul_nonneg hc_nonneg (Real.exp_nonneg _))
    _ = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ / Real.sqrt c)) *
          (u * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ / Real.sqrt c)) * 1 :=
        mul_le_mul_of_nonneg_left (nonneg_mul_exp_neg_half_sq_le_one hu_nonneg)
          (mul_nonneg hc_nonneg hfac_nonneg)
    _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ / Real.sqrt c) := mul_one _

end Derivative

/-! ### Global Lipschitz continuity -/

section Lipschitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_smul_one_matrix {v : ℝ} (hv : v ≠ 0) :
    (v • (1 : Matrix ι ι ℝ))⁻¹ = v⁻¹ • (1 : Matrix ι ι ℝ) := by
  simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix ι ι ℝ) (Units.mk0 v hv)
    (by simp : IsUnit (1 : Matrix ι ι ℝ).det)

/-- **Explicit global Lipschitz continuity** of
`TauCeti.Probability.multivariateGaussianPDFReal m S` for any positive-definite covariance matrix
`S : Matrix ι ι ℝ`. -/
theorem lipschitzWith_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    LipschitzWith
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹‖).toNNReal
      (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  have hdiff := differentiable_multivariateGaussianPDFReal m hS.isHermitian.eq
  refine lipschitzOnWith_univ.mp <|
    convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le (fun x _ ↦ hdiff x) fun x _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hS.det_pos.le _)) (norm_nonneg _))]
  exact norm_fderiv_multivariateGaussianPDFReal_le m hS x

/-- **Global Lipschitz continuity** for any positive-definite multivariate Gaussian density
`TauCeti.Probability.multivariateGaussianPDFReal m S` on `EuclideanSpace ℝ ι`, obtained via
quadratic-form coercivity of `S⁻¹` and the mean value inequality on `Set.univ`. -/
theorem exists_lipschitzWith_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ L : ℝ≥0, LipschitzWith L (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_mul_norm_sq_le_inner_toEuclideanLin_inv hS
  let C : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ / Real.sqrt c)
  have hC : 0 ≤ C := by
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hS.det_pos.le _)) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg c))
  refine ⟨C.toNNReal, lipschitzOnWith_univ.mp ?_⟩
  refine convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ (differentiable_multivariateGaussianPDFReal m hS.isHermitian.eq) x) fun x _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC]
  exact norm_fderiv_multivariateGaussianPDFReal_le_of_coercive m hS hc hcoer x

/-- **Explicit isotropic Gaussian density Lipschitz constant**: for `S = v • (1 : Matrix ι ι ℝ)`
with `0 < v`, `TauCeti.Probability.multivariateGaussianPDFReal m S` is globally Lipschitz with
explicit constant `(2 * π * v) ^ (-(Fintype.card ι : ℝ) / 2) * v ^ (-(1 : ℝ) / 2)`. -/
theorem lipschitzWith_multivariateGaussianPDFReal_smul_one
    (m : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    LipschitzWith
      ((2 * π * v) ^ (-(Fintype.card ι : ℝ) / 2) * v ^ (-(1 : ℝ) / 2)).toNNReal
      (TauCeti.Probability.multivariateGaussianPDFReal m (v • (1 : Matrix ι ι ℝ))) := by
  let S : Matrix ι ι ℝ := v • (1 : Matrix ι ι ℝ)
  have hS_pos : S.PosDef := Matrix.PosDef.one.smul hv
  have hS_symm : S.IsSymm := hS_pos.isHermitian.eq
  have hC_nonneg :
      0 ≤ (2 * π * v) ^ (-(Fintype.card ι : ℝ) / 2) * v ^ (-(1 : ℝ) / 2) := by
    positivity
  refine lipschitzOnWith_univ.mp <| convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ differentiable_multivariateGaussianPDFReal m hS_symm x) fun x _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC_nonneg,
    fderiv_multivariateGaussianPDFReal m hS_symm x, norm_neg, norm_smul,
    Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x),
    innerSL_apply_norm]
  have hS_inv : S⁻¹ = v⁻¹ • (1 : Matrix ι ι ℝ) := inv_smul_one_matrix hv.ne'
  have hS_det : S.det = v ^ Fintype.card ι := by simp [S]
  have hpow : (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
      (2 * π * v) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_natCast v (Fintype.card ι),
      ← Real.rpow_mul hv.le]
    congr 2
    ring
  have hlin : S⁻¹.toEuclideanLin (x - m) = v⁻¹ • (x - m) := by
    rw [hS_inv, map_smul, LinearMap.smul_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hquad : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ = v⁻¹ * ‖x - m‖ ^ 2 := by
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_lin : ‖S⁻¹.toEuclideanLin (x - m)‖ = v⁻¹ * ‖x - m‖ := by
    rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]
  let u : ℝ := ‖x - m‖ / Real.sqrt v
  have hu_nonneg : 0 ≤ u := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg v)
  have hu_sq : -((v⁻¹ * ‖x - m‖ ^ 2) / 2) = -u ^ 2 / 2 := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt hv.le]
    field_simp [hv.ne']
  have hv_rpow : v ^ (-(1 : ℝ) / 2) = (Real.sqrt v)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hv.le]
    congr 1
    ring
  have hnorm_eq : v⁻¹ * ‖x - m‖ = u * v ^ (-(1 : ℝ) / 2) := by
    dsimp only [u]
    rw [hv_rpow, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_two, Real.sq_sqrt hv.le, mul_comm]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [hS_det, hpow, hquad, hnorm_lin, show -(v⁻¹ * ‖x - m‖ ^ 2) / 2 = -((v⁻¹ * ‖x - m‖ ^ 2) / 2)
    by ring, hu_sq, hnorm_eq]
  calc (2 * π * v) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-u ^ 2 / 2) *
        (u * v ^ (-(1 : ℝ) / 2))
      = ((2 * π * v) ^ (-(Fintype.card ι : ℝ) / 2) * v ^ (-(1 : ℝ) / 2)) *
          (u * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ ((2 * π * v) ^ (-(Fintype.card ι : ℝ) / 2) * v ^ (-(1 : ℝ) / 2)) * 1 :=
        mul_le_mul_of_nonneg_left (nonneg_mul_exp_neg_half_sq_le_one hu_nonneg) hC_nonneg
    _ = (2 * π * v) ^ (-(Fintype.card ι : ℝ) / 2) * v ^ (-(1 : ℝ) / 2) := mul_one _

/-- **Planar coordinate embedding Lipschitz bound**: the canonical map
`p ↦ WithLp.toLp 2 ![p.1, p.2]` from `ℝ × ℝ` (with the standard `L^∞` product metric) to
`EuclideanSpace ℝ (Fin 2)` is globally Lipschitz with constant `√2`. -/
theorem lipschitzWith_toLp_fin_two :
    LipschitzWith (Real.sqrt 2).toNNReal
      fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), dist_eq_norm]
  have hnorm : ‖(WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![q.1, q.2]‖ =
      Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have h1 : (p.1 - q.1) ^ 2 ≤ dist p q ^ 2 := by
    have hle : |p.1 - q.1| ≤ dist p q :=
      (Real.dist_eq p.1 q.1).symm ▸ (le_max_left (dist p.1 q.1) (dist p.2 q.2))
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (p.1 - q.1)]) hle
  have h2 : (p.2 - q.2) ^ 2 ≤ dist p q ^ 2 := by
    have hle : |p.2 - q.2| ≤ dist p q :=
      (Real.dist_eq p.2 q.2).symm ▸ (le_max_right (dist p.1 q.1) (dist p.2 q.2))
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (p.2 - q.2)]) hle
  rw [hnorm]
  calc Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
      ≤ Real.sqrt (2 * dist p q ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * dist p q := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq dist_nonneg]

/-- **Planar `(ℝ × ℝ)` global Lipschitz transfer**: for any mean `m : EuclideanSpace ℝ (Fin 2)` and
positive-definite covariance `S : Matrix (Fin 2) (Fin 2) ℝ`, the planar pullback
`p ↦ TauCeti.Probability.multivariateGaussianPDFReal m S (WithLp.toLp 2 ![p.1, p.2])` is globally
Lipschitz on `ℝ × ℝ` equipped with the standard product metric. -/
theorem exists_lipschitzWith_multivariateGaussianPDFReal_prod
    (m : EuclideanSpace ℝ (Fin 2)) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    ∃ L : ℝ≥0, LipschitzWith L fun p : ℝ × ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal m S (WithLp.toLp 2 ![p.1, p.2]) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_multivariateGaussianPDFReal m hS
  exact ⟨L * (Real.sqrt 2).toNNReal, hL.comp lipschitzWith_toLp_fin_two⟩

end Lipschitz

/-! ### Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Positive exact Fréchet derivative witness at the mean**: for the standard planar Gaussian
density on `EuclideanSpace ℝ (Fin 2)`, the Fréchet derivative at the mean `0` is `0`. -/
theorem hasFDerivAt_multivariateGaussianPDFReal_fin_two_std_zero :
    HasFDerivAt
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (0 : EuclideanSpace ℝ (Fin 2)) := by
  convert hasFDerivAt_multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2))
    (Matrix.isSymm_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm) 0
  simp only [sub_self, map_zero, smul_zero, neg_zero]

/-- **Positive exact Fréchet derivative witness off the mean**: for the standard planar Gaussian
density on `EuclideanSpace ℝ (Fin 2)`, the Fréchet derivative at `e₀ = EuclideanSpace.single 0 1`
is `-(((2 * π)⁻¹ * Real.exp (-1 / 2)) • innerSL ℝ (EuclideanSpace.single 0 1))`. -/
theorem hasFDerivAt_multivariateGaussianPDFReal_fin_two_std_single :
    HasFDerivAt
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (-(((2 * π)⁻¹ * Real.exp (-1 / 2)) •
        innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have h := hasFDerivAt_multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 2))
    (Matrix.isSymm_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hpdf : TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (EuclideanSpace.single 0 1) = (2 * π)⁻¹ * Real.exp (-1 / 2) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, Real.one_rpow, mul_one, inv_one,
      sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow]
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hlin : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin
      (EuclideanSpace.single 0 1 - 0) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  simpa only [hpdf, hlin] using h

/-- **Explicit planar standard Gaussian Lipschitz constant**: on `EuclideanSpace ℝ (Fin 2)`, the
standard multivariate Gaussian density has explicit global Lipschitz constant `(2 * π)⁻¹`. -/
theorem lipschitzWith_multivariateGaussianPDFReal_fin_two_std :
    LipschitzWith ((2 * π)⁻¹ : ℝ).toNNReal
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  convert lipschitzWith_multivariateGaussianPDFReal_smul_one
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one using 2
  · simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one, one_rpow]
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  · simp

/-- **Positive Lipschitz gap witness**: on `EuclideanSpace ℝ (Fin 2)`, the standard Gaussian density
strictly drops from `0` to `EuclideanSpace.single 0 1`, witnessing a positive Lipschitz gap and
refuting `LipschitzWith 0`. -/
theorem not_lipschitzWith_zero_multivariateGaussianPDFReal_fin_two_std :
    0 < TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 -
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (EuclideanSpace.single 0 1) ∧
    ¬ LipschitzWith 0
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let f := TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hf0 : f 0 = (2 * π)⁻¹ := by
    dsimp only [f]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, Real.one_rpow, mul_one,
      sub_zero, map_zero, inner_zero_right, neg_zero, zero_div, Real.exp_zero]
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hfe0 : f e₀ = (2 * π)⁻¹ * Real.exp (-1 / 2) := by
    dsimp only [f, e₀]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, Real.one_rpow, mul_one, inv_one,
      sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow]
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hgap : 0 < f 0 - f e₀ := by
    rw [hf0, hfe0, ← mul_one_sub]
    refine mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine ⟨hgap, fun h0 ↦ ?_⟩
  have hle := h0.dist_le_mul 0 e₀
  simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at hle
  change f 0 = f e₀ at hle
  linarith

/-- **Negative sharpness witness for positive definiteness**: for the negative-definite symmetric
matrix `S = -(1 : Matrix (Fin 2) (Fin 2) ℝ)` (which satisfies `S.IsSymm` and `S.det = 1 > 0` but
fails `S.PosDef`), `TauCeti.Probability.multivariateGaussianPDFReal 0 S` is unbounded and not
globally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_lipschitzWith_multivariateGaussianPDFReal_fin_two_neg_one :
    ¬ ∃ L : ℝ≥0, LipschitzWith L
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (-(1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rintro ⟨L, hL⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let f := TauCeti.Probability.multivariateGaussianPDFReal 0 S
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hS_det : S.det = 1 := by simp [S, Matrix.det_neg, Fintype.card_fin]
  have hS_inv : S⁻¹ = S := by
    rw [show S = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [S],
      inv_smul_one_matrix (by norm_num)]
    simp
  have hf_val (t : ℝ) : f (t • e₀) = (2 * π)⁻¹ * Real.exp (t ^ 2 / 2) := by
    dsimp only [f]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [sub_zero, Fintype.card_fin, Nat.cast_ofNat, hS_det, hS_inv, S]
    have hpow : (2 * π) ^ (-(2 : ℝ) / 2) * (1 : ℝ) ^ (-(1 : ℝ) / 2) = (2 * π)⁻¹ := by
      rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Real.one_rpow, mul_one]
    have hinner : -⟪t • e₀, (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (t • e₀)⟫ / 2 =
        t ^ 2 / 2 := by
      simp only [map_neg, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.neg_apply,
        LinearMap.id_apply, inner_neg_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one, neg_neg, conj_trivial]
      ring
    rw [hpow, hinner]
  let t : ℝ := 4 * π * ((L : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  have hbound := hL.dist_le_mul (t • e₀) 0
  have hdist_x : dist (t • e₀) 0 = t := by
    rw [dist_zero_right, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
  have hf0 : f 0 = (2 * π)⁻¹ := by simpa using hf_val 0
  have hdist_f : (2 * π)⁻¹ * (Real.exp (t ^ 2 / 2) - 1) ≤ dist (f (t • e₀)) (f 0) := by
    rw [hf_val t, hf0, Real.dist_eq,
      show (2 * π)⁻¹ * Real.exp (t ^ 2 / 2) - (2 * π)⁻¹ =
        (2 * π)⁻¹ * (Real.exp (t ^ 2 / 2) - 1) by ring]
    exact le_abs_self _
  have hexp_lb : t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) - 1 := by
    linarith [Real.add_one_le_exp (t ^ 2 / 2)]
  have h1 : (2 * π)⁻¹ * (t ^ 2 / 2) ≤ (L : ℝ) * t :=
    (mul_le_mul_of_nonneg_left hexp_lb (by positivity)).trans (hdist_f.trans (hbound.trans_eq
      (by rw [hdist_x])))
  have h2 : ((L : ℝ) + 1) * t ≤ (L : ℝ) * t := by
    refine le_trans ?_ h1
    dsimp only [t]
    field_simp [Real.pi_pos.ne']
    nlinarith [Real.pi_pos]
  nlinarith [ht_pos]

end Witnesses

end ProbabilityTheory

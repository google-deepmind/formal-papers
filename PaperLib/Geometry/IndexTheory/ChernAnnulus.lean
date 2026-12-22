/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.ChernDerivative
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.InnerProductSpace.Symmetric.Signature
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Flat Annulus Integral of Chern's Transgression Form

This module evaluates the local Euclidean annulus integral appearing when applying Stokes's theorem
to Chern's transgression `(2r - 1)`-form around an isolated nondegenerate zero of a vector field:

`∫_{ℝ^{2r}} d(χ(‖y‖)) ∧ η(T y / ‖T y‖) = sgn(det T) = (-1)^{sigNeg(T)}`,

where `χ : ℝ → ℝ` is a smooth radial transition from `0` on `(-∞, 1]` to `1` on `[2, ∞)`,
and `T : ℝ^{2r} ≃L[ℝ] ℝ^{2r}` is any continuous linear automorphism (in particular, the
Riemannian Hessian at a Morse critical point).

## Main definitions

* `TauCeti.chernCutoff`: smooth transition function `t ↦ Real.smoothTransition (t - 1)`.
* `TauCeti.stdOrientation`: the standard constant orientation on `EuclideanSpace ℝ (Fin (2 * r))`.
* `TauCeti.linearUnitField`: radial unit vector field `y ↦ ‖T y‖⁻¹ • T y` on `ℝ^{2r}`.
* `TauCeti.chernAnnulusForm`: the compactly supported top form
  `d(chernCutoff ‖·‖) ∧ chernTransgressionForm (stdOrientation r) hr (linearUnitField T)`.

## Main results

* `TauCeti.integralTopForm_castForm_mextDeriv_eq_zero`: degree-cast Stokes theorem on boundaryless
  manifolds.
* `TauCeti.integralTopForm_chernAnnulusForm_id`: the unit-sphere normalization integral equals `1`.
* `TauCeti.integralTopForm_chernAnnulusForm`: for any `T : ℝ^{2r} ≃L[ℝ] ℝ^{2r}`, the annulus
  integral equals `if 0 < LinearMap.det (T : _ →ₗ[ℝ] _) then 1 else -1`.
* `TauCeti.det_sign_eq_neg_one_pow_sigNeg`: for a symmetric invertible operator `T`, the sign of
  `det T` equals `(-1) ^ sigNeg Q` for the associated quadratic form `Q x = ⟪T x, x⟫_ℝ`.
-/

public section

noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Set Topology Filter
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

/-! ### Section 1: Smooth Radial Cutoff Function -/

section Cutoff

/-- Smooth radial transition function vanishing on `(-∞, 1]` and equal to `1` on `[2, ∞)`. -/
def chernCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (t - 1)

/-- Definitional unfolding of `chernCutoff`. -/
@[simp]
theorem chernCutoff_apply (t : ℝ) : chernCutoff t = Real.smoothTransition (t - 1) := by rfl

/-- `chernCutoff t = 0` for `t ≤ 1`. -/
theorem chernCutoff_eq_zero {t : ℝ} (ht : t ≤ 1) : chernCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `chernCutoff t = 1` for `2 ≤ t`. -/
theorem chernCutoff_eq_one {t : ℝ} (ht : 2 ≤ t) : chernCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `chernCutoff` is nonnegative everywhere. -/
theorem chernCutoff_nonneg (t : ℝ) : 0 ≤ chernCutoff t :=
  Real.smoothTransition.nonneg (t - 1)

/-- `chernCutoff` is bounded above by `1`. -/
theorem chernCutoff_le_one (t : ℝ) : chernCutoff t ≤ 1 :=
  Real.smoothTransition.le_one (t - 1)

/-- `chernCutoff` is smooth (`C^∞`). -/
theorem contDiff_chernCutoff : ContDiff ℝ ∞ chernCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The derivative of `chernCutoff` vanishes on `(-∞, 1)`. -/
theorem deriv_chernCutoff_eq_zero_of_lt {t : ℝ} (ht : t < 1) : deriv chernCutoff t = 0 := by
  have hev : chernCutoff =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact chernCutoff_eq_zero (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

/-- The derivative of `chernCutoff` vanishes on `(2, ∞)`. -/
theorem deriv_chernCutoff_eq_zero_of_gt {t : ℝ} (ht : 2 < t) : deriv chernCutoff t = 0 := by
  have hev : chernCutoff =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact chernCutoff_eq_one (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

/-- The derivative of `chernCutoff` vanishes on `(-∞, 1]`. -/
theorem deriv_chernCutoff_eq_zero_of_le {t : ℝ} (ht : t ≤ 1) : deriv chernCutoff t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact deriv_chernCutoff_eq_zero_of_lt hlt
  · have hcont : Continuous (deriv chernCutoff) :=
      (contDiff_chernCutoff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
    have htend :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcomp := (hcont.continuousAt (x := (1 : ℝ))).tendsto.comp htend
    have hzero :
        (fun n : ℕ ↦ deriv chernCutoff ((1 : ℝ) - 1 / ((n : ℝ) + 1))) = fun _ ↦ 0 := by
      funext n
      apply deriv_chernCutoff_eq_zero_of_lt
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [Function.comp_def, hzero] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds

/-- The derivative of `chernCutoff` vanishes on `[2, ∞)`. -/
theorem deriv_chernCutoff_eq_zero_of_ge {t : ℝ} (ht : 2 ≤ t) : deriv chernCutoff t = 0 := by
  rcases lt_or_eq_of_le ht with hgt | rfl
  · exact deriv_chernCutoff_eq_zero_of_gt hgt
  · have hcont : Continuous (deriv chernCutoff) :=
      (contDiff_chernCutoff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
    have htend :
        Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 : ℝ)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcomp := (hcont.continuousAt (x := (2 : ℝ))).tendsto.comp htend
    have hzero :
        (fun n : ℕ ↦ deriv chernCutoff ((2 : ℝ) + 1 / ((n : ℝ) + 1))) = fun _ ↦ 0 := by
      funext n
      apply deriv_chernCutoff_eq_zero_of_gt
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [Function.comp_def, hzero] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds

/-- The integral of `deriv chernCutoff` over `(0, ∞)` equals `1`. -/
theorem integral_deriv_chernCutoff : ∫ t in Ioi (0 : ℝ), deriv chernCutoff t = 1 := by
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans zero_lt_one ht.1
  have heq :
      ∫ t in Ioi (0 : ℝ), deriv chernCutoff t =
        ∫ t in Ioc (1 : ℝ) 2, deriv chernCutoff t := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      measurableSet_Ioi.nullMeasurableSet hsub ?_
    filter_upwards with t ht
    rw [Set.mem_sdiff, mem_Ioi, mem_Ioc] at ht
    by_cases h1 : t ≤ 1
    · exact deriv_chernCutoff_eq_zero_of_le h1
    · have hgt : 2 < t := by
        by_contra hle
        exact ht.2 ⟨lt_of_not_ge h1, le_of_not_gt hle⟩
      exact deriv_chernCutoff_eq_zero_of_gt hgt
  rw [heq, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hcd1 : ContDiff ℝ 1 chernCutoff :=
    contDiff_chernCutoff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (f := chernCutoff) (a := (1 : ℝ)) (b := 2)
    (fun x _ ↦ hcd1.differentiable one_ne_zero x)
    ((hcd1.continuous_deriv le_rfl).intervalIntegrable 1 2)
  rw [hftc, chernCutoff_eq_one le_rfl, chernCutoff_eq_zero le_rfl, sub_zero]

end Cutoff

/-! ### Section 2: Degree-Cast Stokes Theorem -/

section CastStokes

/-- Degree-cast boundaryless Stokes theorem: for `n + 1 = m`, the oriented integral of
`castForm h (mextDeriv φ)` vanishes for any compactly supported `C¹` `n`-form `φ`. -/
theorem integralTopForm_castForm_mextDeriv_eq_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    {n m : ℕ} (h : n + 1 = m) (o : Manifold.Orientation I M (Fin m))
    {φ : RoughForm I M ℝ n} (hφ : IsSmoothForm I 1 φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) φ)) :
    integralTopForm o (castForm h (mextDeriv φ)) = 0 := by
  subst h
  have hcast : castForm rfl (mextDeriv φ) = mextDeriv φ := by
    funext x; ext v; rw [castForm_apply]; rfl
  rw [hcast]
  exact integralTopForm_mextDeriv_eq_zero o hφ hc

end CastStokes

/-! ### Section 3: Flat Euclidean Transgression and Annulus Integral -/

section FlatAnnulus

/-- Standard constant orientation on `EuclideanSpace ℝ (Fin (2 * r))`. -/
def stdOrientation (r : ℕ) :
    Manifold.Orientation (𝓡 (2 * r)) (EuclideanSpace ℝ (Fin (2 * r))) (Fin (2 * r)) :=
  Manifold.Orientation.model (I := 𝓡 (2 * r))
    (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis.orientation (by simp)

/-- Unfolding lemma for `stdOrientation`. -/
theorem stdOrientation_def (r : ℕ) :
    stdOrientation r =
      Manifold.Orientation.model (I := 𝓡 (2 * r))
        (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis.orientation (by simp) := by
  rfl

/-- Standard basis viewed directly in `TangentSpace (𝓡 (2 * r)) y`. -/
private def stdTangentBasisFun {r : ℕ} (y : EuclideanSpace ℝ (Fin (2 * r))) :
    Module.Basis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) y) :=
  (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis

/-- Standard orthonormal basis viewed in `TangentSpace (𝓡 (2 * r)) y`. -/
private def stdTangentBasis {r : ℕ} (y : EuclideanSpace ℝ (Fin (2 * r))) :
    OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) y) :=
  (stdTangentBasisFun y).toOrthonormalBasis
    (orthonormal_iff_ite.mpr fun i j ↦
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).orthonormal i j)

private theorem stdTangentBasis_apply {r : ℕ} (y : EuclideanSpace ℝ (Fin (2 * r)))
    (i : Fin (2 * r)) :
    stdTangentBasis y i = EuclideanSpace.basisFun (Fin (2 * r)) ℝ i := by
  rw [stdTangentBasis, ← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
  rfl

private theorem stdTangentBasis_orientation {r : ℕ} (y : EuclideanSpace ℝ (Fin (2 * r))) :
    (stdTangentBasis y).toBasis.orientation = (stdOrientation r).orientationAt y := by
  rw [stdTangentBasis, Module.Basis.toBasis_toOrthonormalBasis]
  simp [stdTangentBasisFun, stdOrientation]
  rfl

/-- Normalized linear vector field `y ↦ ‖T y‖⁻¹ • T y` on `ℝ^{2r}`. -/
def linearUnitField {r : ℕ}
    (T : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r)))
    (y : EuclideanSpace ℝ (Fin (2 * r))) : TangentSpace (𝓡 (2 * r)) y :=
  ‖T y‖⁻¹ • T y

/-- Definitional evaluation of `linearUnitField`. -/
@[simp]
theorem linearUnitField_apply {r : ℕ}
    (T : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r)))
    (y : EuclideanSpace ℝ (Fin (2 * r))) :
    linearUnitField T y = ‖T y‖⁻¹ • T y := by rfl

/-- Compactly supported Euclidean annulus top form
`d(chernCutoff ‖·‖) ∧ η(linearUnitField T)`. -/
def chernAnnulusForm {r : ℕ} (hr : 1 ≤ r)
    (T : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) :
    RoughForm (𝓡 (2 * r)) (EuclideanSpace ℝ (Fin (2 * r))) ℝ (2 * r) :=
  castForm (by omega : 0 + 1 + (2 * r - 1) = 2 * r)
    ((mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun y ↦ chernCutoff ‖y‖))).wedge
      (chernTransgressionForm (stdOrientation r) hr (linearUnitField T)))

/-- Definitional unfolding of `chernAnnulusForm`. -/
theorem chernAnnulusForm_def {r : ℕ} (hr : 1 ≤ r)
    (T : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) :
    chernAnnulusForm hr T =
      castForm (by omega : 0 + 1 + (2 * r - 1) = 2 * r)
        ((mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun y ↦ chernCutoff ‖y‖))).wedge
          (chernTransgressionForm (stdOrientation r) hr (linearUnitField T))) := by rfl

/-- On any finite-dimensional real inner product space, `x ↦ chernCutoff ‖x‖` is `C^∞`. -/
theorem contDiff_chernCutoff_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    ContDiff ℝ ∞ (fun x : F ↦ chernCutoff ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1
  · have hev : (fun y : F ↦ chernCutoff ‖y‖) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_ball (x := (0 : F)) (ε := 1)).mem_nhds
        (by simpa [Metric.mem_ball] using hx)] with y hy
      exact chernCutoff_eq_zero (le_of_lt (by simpa [Metric.mem_ball] using hy))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at hx
    exact contDiff_chernCutoff.contDiffAt.comp x (contDiffAt_norm ℝ hx0)

/-- On Euclidean space, the radial cutoff `y ↦ chernCutoff ‖y‖` is globally `C^∞`. -/
theorem contMDiff_chernCutoff_norm (r : ℕ) :
    ContMDiff (𝓡 (2 * r)) 𝓘(ℝ, ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖y‖) :=
  contDiff_chernCutoff_norm.contMDiff

/-- Derivative of `x ↦ chernCutoff ‖x‖` away from `0`. -/
private theorem fderiv_chernCutoff_norm_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {y : F} (hy : y ≠ 0) (w : F) :
    fderiv ℝ (fun x : F ↦ chernCutoff ‖x‖) y w =
      deriv chernCutoff ‖y‖ * ‖y‖⁻¹ * ⟪y, w⟫_ℝ := by
  have h1 : HasDerivAt chernCutoff (deriv chernCutoff ‖y‖) ‖y‖ :=
    ((contDiff_chernCutoff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
      one_ne_zero ‖y‖).hasDerivAt
  have h2 := h1.comp_hasFDerivAt y (hasFDerivAt_norm_of_ne hy)
  change fderiv ℝ (chernCutoff ∘ norm) y w = _
  rw [h2.fderiv]
  simp [smul_apply, innerSL_apply_apply, mul_assoc]

/-- Derivative of `y ↦ ‖y‖⁻¹ • y` away from `0`. -/
private theorem hasFDerivAt_linearUnitField_one {r : ℕ}
    {y : EuclideanSpace ℝ (Fin (2 * r))} (hy : y ≠ 0) :
    HasFDerivAt (linearUnitField (1 : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] _))
      (((-(‖y‖⁻¹ ^ 3) • innerSL ℝ y).smulRight y) +
        ‖y‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * r)))) y := by
  have hnorm := hasFDerivAt_norm_of_ne hy
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hinv := (hasDerivAt_inv hy0).comp_hasFDerivAt y hnorm
  have hsmul := hinv.smul (hasFDerivAt_id y)
  have hder :
      ((-(‖y‖ ^ 2)⁻¹ • (‖y‖⁻¹ • innerSL ℝ y)).smulRight y +
        ‖y‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * r)))) =
      (((-(‖y‖⁻¹ ^ 3) • innerSL ℝ y).smulRight y) +
        ‖y‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * r)))) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1
    congr 1
    field_simp
  have hfun : (fun x : EuclideanSpace ℝ (Fin (2 * r)) ↦ ‖x‖⁻¹ • x) =
      ((fun t : ℝ ↦ t⁻¹) ∘ norm) • id :=
    funext fun x ↦ (Pi.smul_apply' x ((fun t : ℝ ↦ t⁻¹) ∘ norm) id).symm
  have hsmul' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (2 * r)) ↦ ‖x‖⁻¹ • x)
      (((-(‖y‖⁻¹ ^ 3) • innerSL ℝ y).smulRight y) +
        ‖y‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * r)))) y := by
    rw [hfun]
    refine hsmul.congr_fderiv ?_
    rw [← hder, add_comm]
    rfl
  exact hsmul'

/-- Smoothness of `linearUnitField T` on `{0}ᶜ`. -/
private theorem contMDiffOn_linearUnitField {r : ℕ}
    (T : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) :
    ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (linearUnitField T y))
      ({(0 : EuclideanSpace ℝ (Fin (2 * r)))}ᶜ) := by
  intro y hy
  have hTy : T y ≠ 0 := by
    intro h0; exact hy (Set.mem_singleton_iff.mpr (T.injective (h0.trans (map_zero T).symm)))
  have hcd : ContDiffAt ℝ ∞ (fun x ↦ ‖T x‖⁻¹ • T x) y := by
    have hT : ContDiffAt ℝ ∞ (fun z ↦ T z) y := T.contDiff.contDiffAt
    have hnorm : ContDiffAt ℝ ∞ (fun z ↦ ‖T z‖) y := hT.norm ℝ hTy
    have hinv : ContDiffAt ℝ ∞ (fun z ↦ ‖T z‖⁻¹) y :=
      hnorm.inv (norm_ne_zero_iff.mpr hTy)
    exact hinv.smul hT
  have hmd : ContMDiffAt (𝓡 (2 * r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r))) ∞
      (fun x ↦ ‖T x‖⁻¹ • T x) y := hcd.contMDiffAt
  exact ((contMDiffAt_section_iff y).mpr (by simpa [linearUnitField] using hmd)).contMDiffWithinAt

/-- On flat Euclidean space, all higher Chern forms `Φ_k` (`0 < k.1`) vanish identically. -/
theorem flat_chernPhi_eq_zero_of_pos {r : ℕ} (hr : 1 ≤ r)
    (s : Π y : EuclideanSpace ℝ (Fin (2 * r)), TangentSpace (𝓡 (2 * r)) y)
    {k : Fin r} (hk : 0 < k.val) (y : EuclideanSpace ℝ (Fin (2 * r))) :
    chernPhi (stdOrientation r) hr s k y = 0 := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let b := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  let constFrame : Fin (2 * r) → Π z : E, TangentSpace (𝓡 (2 * r)) z := fun i _ ↦ b i
  rw [chernPhi_eq_chernPhiFrame_at (stdOrientation r) hr s constFrame k y (stdTangentBasis y)
    (stdTangentBasis_orientation y) (fun i ↦ (stdTangentBasis_apply y i).symm)]
  ext v
  simp only [chernPhiFrame_apply, FunLike.coe_zero, Pi.zero_apply]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero; intro τ _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero; intro σ _
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k.val)) ?_
  simp

/-- On flat Euclidean space, `chernTransgressionForm` reduces to its `k = 0` term. -/
theorem flat_chernTransgressionForm_eq {r : ℕ} (hr : 1 ≤ r)
    (s : Π y : EuclideanSpace ℝ (Fin (2 * r)), TangentSpace (𝓡 (2 * r)) y)
    (y : EuclideanSpace ℝ (Fin (2 * r))) :
    chernTransgressionForm (stdOrientation r) hr s y =
      chernCoeff r ⟨0, hr⟩ • chernPhi (stdOrientation r) hr s ⟨0, hr⟩ y := by
  ext v
  rw [chernTransgressionForm_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · intro k _ hk
    have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h0 ↦ hk (Fin.ext h0))
    rw [flat_chernPhi_eq_zero_of_pos hr s hpos y]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On flat Euclidean space, `chernTransgressionForm` of a smooth unit vector field is closed. -/
theorem flat_mextDeriv_chernTransgressionForm_eq_zero {r : ℕ} (hr : 1 ≤ r)
    {U : Set (EuclideanSpace ℝ (Fin (2 * r)))} (hU : IsOpen U)
    {y : EuclideanSpace ℝ (Fin (2 * r))} (hy : y ∈ U)
    {s : Π z : EuclideanSpace ℝ (Fin (2 * r)), TangentSpace (𝓡 (2 * r)) z}
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun z ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) z (s z)) U)
    (hunit : ∀ z ∈ U, ‖s z‖ = 1) :
    mextDeriv (chernTransgressionForm (stdOrientation r) hr s) y = 0 := by
  have hcast := mextDeriv_chernTransgressionForm (stdOrientation r) hr hU hy hs hunit
  have hdens : chernGaussBonnetDensity (𝓡 (2 * r)) (EuclideanSpace ℝ (Fin (2 * r))) r
      finrank_euclideanSpace_fin y = 0 :=
    chernGaussBonnetDensity_normedSpace_eq_zero (EuclideanSpace ℝ (Fin (2 * r))) hr
      finrank_euclideanSpace_fin y
  rw [hdens, neg_zero, zero_smul] at hcast
  ext v
  have hv := DFunLike.congr_fun hcast (v ∘ Fin.cast (by omega : 2 * r = 2 * r - 1 + 1))
  rw [castForm_apply] at hv
  simpa [Function.comp_def] using hv

/-- On flat Euclidean space, `chernPhi _ hr s 0` is the determinant sum in the standard basis. -/
private theorem flat_chernPhi_zero_eq_det {r : ℕ} (hr : 1 ≤ r)
    {s : EuclideanSpace ℝ (Fin (2 * r)) → EuclideanSpace ℝ (Fin (2 * r))}
    {y : EuclideanSpace ℝ (Fin (2 * r))} (hs : DifferentiableAt ℝ s y)
    (v : Fin (2 * r - 1) → TangentSpace (𝓡 (2 * r)) y) :
    chernPhi (stdOrientation r) hr
        (fun z ↦ (s z : TangentSpace (𝓡 (2 * r)) z)) ⟨0, hr⟩ y v =
      ∑ τ : Equiv.Perm (Fin (2 * r - 1)), (Equiv.Perm.sign τ : ℝ) *
        (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis.det
          (Fin.cons (s y) (fun j ↦ fderiv ℝ s y (v (τ j))) ∘
            Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let b := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  let constFrame : Fin (2 * r) → Π z : E, TangentSpace (𝓡 (2 * r)) z := fun i _ ↦ b i
  let s' : Π z : E, TangentSpace (𝓡 (2 * r)) z := fun z ↦ s z
  let vv : Fin (2 * r - 1) → E := fun j ↦ v j
  change chernPhi (stdOrientation r) hr s' ⟨0, hr⟩ y v = _
  rw [chernPhi_eq_chernPhiFrame_at (stdOrientation r) hr s' constFrame ⟨0, hr⟩ y
    (stdTangentBasis y) (stdTangentBasis_orientation y)
    (fun i ↦ (stdTangentBasis_apply y i).symm), chernPhiFrame_apply]
  have hθ (i : Fin (2 * r)) (w : E) :
      ⟪(leviCivitaConnection (𝓡 (2 * r)) E) s' y (w : TangentSpace (𝓡 (2 * r)) y),
        constFrame i y⟫_ℝ = ⟪fderiv ℝ s y w, b i⟫_ℝ := by
    have hlc := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (V := s') (x := y) hs w
    change ⟪tangentSpaceCastModel (𝓡 (2 * r)) y
      ((leviCivitaConnection (𝓡 (2 * r)) E) s' y
        ((tangentSpaceCastModel (𝓡 (2 * r)) y).symm w)), b i⟫_ℝ =
      ⟪fderiv ℝ s y w, b i⟫_ℝ
    rw [hlc]
  simp only [pow_zero, div_one, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  let eperm := Equiv.permCongr
    (finCongr (by omega : 2 * r - 1 = 2 * (r - 1 - 0) + 1 + 2 * 0))
  refine (Equiv.sum_comp eperm _).symm.trans ?_
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Equiv.Perm.sign_permCongr]
  congr 1
  rw [Module.Basis.det_apply, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  have hzero : 2 * (r - 1 - 0) + 1 = 2 * r - 1 := by omega
  have hprod :
      (∏ j : Fin (2 * (r - 1 - 0) + 1),
        ⟪(leviCivitaConnection (𝓡 (2 * r)) E) s' y
          ((v ∘ Fin.cast (by omega)) (eperm τ (Fin.castAdd (2 * 0) j))),
          constFrame (σ ⟨j.val + 1, by have := j.isLt; omega⟩) y⟫_ℝ) =
      ∏ j : Fin (2 * r - 1),
        ⟪fderiv ℝ s y (vv (τ j)),
          b (σ ⟨j.val + 1, by have := j.isLt; omega⟩)⟫_ℝ := by
    refine (Fintype.prod_equiv (finCongr hzero.symm)
      (fun j ↦ ⟪fderiv ℝ s y (vv (τ j)),
        b (σ ⟨j.val + 1, by have := j.isLt; omega⟩)⟫_ℝ)
      (fun j ↦ ⟪(leviCivitaConnection (𝓡 (2 * r)) E) s' y
        ((v ∘ Fin.cast (by omega)) (eperm τ (Fin.castAdd (2 * 0) j))),
        constFrame (σ ⟨j.val + 1, by have := j.isLt; omega⟩) y⟫_ℝ) fun j ↦ ?_).symm
    have harg : (v ∘ Fin.cast (by omega))
        (eperm τ (Fin.castAdd (2 * 0) (finCongr hzero.symm j))) =
        (vv (τ j) : TangentSpace (𝓡 (2 * r)) y) := by
      simp only [Function.comp_apply, eperm, Equiv.permCongr_apply, finCongr_apply, vv]
      congr 1
    rw [harg, hθ]
    congr 2
  have hfirst :
      ⟪s' y, constFrame (σ ⟨0, by omega⟩) y⟫_ℝ =
        ⟪s y, b (σ ⟨0, by omega⟩)⟫_ℝ := rfl
  rw [hfirst, hprod]
  have hprod_split :
      (∏ i : Fin (2 * r), b.toBasis.toMatrix
        (Fin.cons (s y) (fun j ↦ fderiv ℝ s y (vv (τ j))) ∘
          Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) (σ i) i) =
      ⟪s y, b (σ ⟨0, by omega⟩)⟫_ℝ *
        ∏ j : Fin (2 * r - 1),
          ⟪fderiv ℝ s y (vv (τ j)), b (σ ⟨j.val + 1, by have := j.isLt; omega⟩)⟫_ℝ := by
    let eFin : Fin (2 * r - 1 + 1) ≃ Fin (2 * r) := finCongr (by omega)
    rw [← Fintype.prod_equiv eFin
      (fun i ↦ b.toBasis.toMatrix
        (Fin.cons (s y) (fun j ↦ fderiv ℝ s y (vv (τ j))) ∘
          Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) (σ (eFin i)) (eFin i))
      _ (fun _ ↦ rfl), Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Module.Basis.toMatrix_apply]
      have h0 : eFin 0 = ⟨0, by omega⟩ := Fin.ext (by simp [eFin])
      rw [h0]
      simp only [Function.comp_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
      have hcast0 : Fin.cast (by omega : 2 * r = 2 * r - 1 + 1) ⟨0, by omega⟩ = 0 :=
        Fin.ext (by simp)
      rw [hcast0, Fin.cons_zero, real_inner_comm]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Module.Basis.toMatrix_apply]
      have hj : eFin j.succ = ⟨j.val + 1, by have := j.isLt; omega⟩ := Fin.ext (by simp [eFin])
      rw [hj]
      simp only [Function.comp_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
      have hcastj : Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)
          ⟨j.val + 1, by have := j.isLt; omega⟩ = j.succ := Fin.ext (by simp)
      rw [hcastj, Fin.cons_succ, real_inner_comm]
  exact hprod_split.symm

/-- Adding multiples of the `0`-th column to all subsequent columns preserves an alternating map. -/
private theorem alternating_add_col_zero {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (D : F [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) (u₀ : F) (u : Fin n → F) (c : Fin n → ℝ) :
    D (Fin.cons u₀ (fun j ↦ c j • u₀ + u j)) = D (Fin.cons u₀ u) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ n),
      D (Fin.cons u₀ (fun j : Fin n ↦ if j.val < m then u j else c j • u₀ + u j)) =
      D (Fin.cons u₀ (fun j : Fin n ↦ c j • u₀ + u j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      let j₀ : Fin n := ⟨m, hm⟩
      let w : Fin (n + 1) → F :=
        Fin.cons u₀ (fun j : Fin n ↦ if j.val < m then u j else c j • u₀ + u j)
      have hupd_eq : Function.update w j₀.succ (u j₀) =
          Fin.cons u₀ (fun j : Fin n ↦ if j.val < m + 1 then u j else c j • u₀ + u j) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rw [Function.update_of_ne (Fin.succ_ne_zero j₀).symm]
          simp [w]
        · intro j
          by_cases hjj : j = j₀
          · subst hjj
            rw [Function.update_self, Fin.cons_succ]
            simp [j₀]
          · have hne : j.succ ≠ j₀.succ := fun h ↦ hjj (Fin.succ_injective _ h)
            have hlt : j.val < m + 1 ↔ j.val < m := by
              have hne' : j.val ≠ m := fun h ↦ hjj (Fin.ext h)
              omega
            rw [Function.update_of_ne hne]
            dsimp only [w]
            rw [Fin.cons_succ, Fin.cons_succ]
            simp [hlt]
      have hupd_add : Function.update w j₀.succ (c j₀ • u₀ + u j₀) = w := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rw [Function.update_of_ne (Fin.succ_ne_zero j₀).symm]
        · intro j
          by_cases hjj : j = j₀
          · subst hjj
            rw [Function.update_self]
            dsimp only [w]
            rw [Fin.cons_succ]
            simp [j₀]
          · have hne : j.succ ≠ j₀.succ := fun h ↦ hjj (Fin.succ_injective _ h)
            rw [Function.update_of_ne hne]
      have hzero : D (Function.update w j₀.succ u₀) = 0 := by
        refine D.map_eq_zero_of_eq (Function.update w j₀.succ u₀) (i := 0) (j := j₀.succ) ?_
          (Fin.succ_ne_zero j₀).symm
        rw [Function.update_of_ne (Fin.succ_ne_zero j₀).symm, Function.update_self]
        simp [w]
      have hstep : D w = D (Function.update w j₀.succ (u j₀)) := by
        conv_lhs => rw [← hupd_add]
        rw [D.map_update_add, D.map_update_smul, hzero, smul_zero, zero_add]
      rw [← hupd_eq, ← hstep, ih (Nat.le_of_succ_le hm)]
  have htop := hgen n le_rfl
  have h1 : (Fin.cons u₀ (fun j : Fin n ↦ if j.val < n then u j else c j • u₀ + u j) :
      Fin (n + 1) → F) = (Fin.cons u₀ u : Fin (n + 1) → F) := by
    funext i; refine Fin.cases rfl (fun j ↦ by simp) i
  rw [h1] at htop
  exact htop.symm

/-- Explicit formula for `chernPhi _ hr (linearUnitField 1) 0` away from `0`. -/
private theorem flat_chernPhi_zero_linearUnitField_one {r : ℕ} (hr : 1 ≤ r)
    {y : EuclideanSpace ℝ (Fin (2 * r))} (hy : y ≠ 0)
    (v : Fin (2 * r - 1) → TangentSpace (𝓡 (2 * r)) y) :
    chernPhi (stdOrientation r) hr (linearUnitField 1) ⟨0, hr⟩ y v =
      ((2 * r - 1).factorial : ℝ) * ‖y‖⁻¹ ^ (2 * r) *
        (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis.det
          (Fin.cons y (fun j ↦ (v j : EuclideanSpace ℝ (Fin (2 * r)))) ∘
            Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let b := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  let s1 : E → E := fun z ↦ linearUnitField 1 z
  let vv : Fin (2 * r - 1) → E := fun j ↦ v j
  have hfd : HasFDerivAt s1
      (((-(‖y‖⁻¹ ^ 3) • innerSL ℝ y).smulRight y) +
        ‖y‖⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    hasFDerivAt_linearUnitField_one hy
  change chernPhi (stdOrientation r) hr (fun z ↦ (s1 z : TangentSpace (𝓡 (2 * r)) z))
    ⟨0, hr⟩ y v = _
  rw [flat_chernPhi_zero_eq_det hr hfd.differentiableAt v]
  have hterm (τ : Equiv.Perm (Fin (2 * r - 1))) :
      (Equiv.Perm.sign τ : ℝ) *
        b.toBasis.det (Fin.cons (s1 y) (fun j ↦ fderiv ℝ s1 y (vv (τ j))) ∘
          Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) =
      ‖y‖⁻¹ ^ (2 * r) *
        b.toBasis.det (Fin.cons y vv ∘ Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) := by
    let D : E [⋀^Fin (2 * r - 1 + 1)]→ₗ[ℝ] ℝ :=
      b.toBasis.det.domDomCongr (finCongr (by omega : 2 * r = 2 * r - 1 + 1))
    have hD (w : Fin (2 * r - 1 + 1) → E) :
        b.toBasis.det (w ∘ Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) = D w := by
      simp [D, AlternatingMap.domDomCongr_apply]; rfl
    rw [hD, hD]
    have hs1y : s1 y = ‖y‖⁻¹ • y := by rfl
    have hfd_val (j : Fin (2 * r - 1)) :
        fderiv ℝ s1 y (vv (τ j)) =
          (-(‖y‖⁻¹ ^ 2 * ⟪y, vv (τ j)⟫_ℝ)) • s1 y + ‖y‖⁻¹ • vv (τ j) := by
      rw [hfd.fderiv, hs1y]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_smul, smul_eq_mul]
      congr 1
      congr 1
      ring
    simp_rw [hfd_val]
    rw [alternating_add_col_zero D (s1 y) (fun j ↦ ‖y‖⁻¹ • vv (τ j))]
    have hsmul :
        (Fin.cons (s1 y) (fun j ↦ ‖y‖⁻¹ • vv (τ j)) : Fin (2 * r - 1 + 1) → E) =
          fun i ↦ ‖y‖⁻¹ • (Fin.cons y (vv ∘ τ) : Fin (2 * r - 1 + 1) → E) i := by
      funext i; refine Fin.cases (by simp [hs1y]) (fun j ↦ by simp) i
    have hpow : ‖y‖⁻¹ ^ (2 * r - 1 + 1) = ‖y‖⁻¹ ^ (2 * r) := by congr 1; omega
    rw [hsmul, D.map_smul_univ (fun _ ↦ ‖y‖⁻¹), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hpow]
    -- Lift `τ` to a permutation of `Fin (2 * r - 1 + 1)` fixing `0`.
    let τ' : Equiv.Perm (Fin (2 * r - 1 + 1)) :=
      { toFun := Fin.cases 0 (fun j ↦ (τ j).succ)
        invFun := Fin.cases 0 (fun j ↦ (τ.symm j).succ)
        left_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i }
    have hcomp : Fin.cons y (vv ∘ τ) = Fin.cons y vv ∘ τ' := by
      funext i; refine Fin.cases (by simp [τ']) (fun j ↦ by simp [τ']) i
    have hsign_τ' : Equiv.Perm.sign τ' = Equiv.Perm.sign τ := by
      let p : Fin (2 * r - 1 + 1) → Prop := fun i ↦ i ≠ 0
      let f : Fin (2 * r - 1) ≃ Subtype p :=
        { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
          invFun := fun i ↦ i.val.pred i.property
          left_inv := fun j ↦ by simp
          right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.val i.property) }
      have hsucc : τ' = τ.extendDomain f := by
        ext i
        refine Fin.cases ?_ ?_ i
        · have h0 : τ.extendDomain f 0 = 0 :=
            Equiv.Perm.extendDomain_apply_not_subtype τ f (p := p) (not_not.mpr rfl)
          exact (congrArg Fin.val h0).symm
        · intro j
          have hj : τ.extendDomain f (f j) = f (τ j) :=
            Equiv.Perm.extendDomain_apply_image τ f j
          exact (congrArg Fin.val hj).symm
      rw [hsucc, Equiv.Perm.sign_extendDomain]
    rw [hcomp, D.map_perm, hsign_τ']
    simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul]
    have hs2 : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    calc
      (Equiv.Perm.sign τ : ℝ) *
          (‖y‖⁻¹ ^ (2 * r) * ((Equiv.Perm.sign τ : ℝ) * D (Fin.cons y vv)))
          = ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              (‖y‖⁻¹ ^ (2 * r) * D (Fin.cons y vv)) := by ring
      _ = ‖y‖⁻¹ ^ (2 * r) * D (Fin.cons y vv) := by rw [hs2, one_mul]
  change (∑ τ : Equiv.Perm (Fin (2 * r - 1)), (Equiv.Perm.sign τ : ℝ) *
      b.toBasis.det (Fin.cons (s1 y) (fun j ↦ fderiv ℝ s1 y (vv (τ j))) ∘
        Fin.cast (by omega : 2 * r = 2 * r - 1 + 1))) = _
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Pointwise evaluation of `chernAnnulusForm hr 1` on the standard orthonormal basis. -/
private theorem chernAnnulusForm_id_apply_basis {r : ℕ} (hr : 1 ≤ r)
    (y : EuclideanSpace ℝ (Fin (2 * r))) :
    chernAnnulusForm hr 1 y (stdTangentBasis y) =
      (((r - 1).factorial : ℝ) / (2 * Real.pi ^ r)) *
        deriv chernCutoff ‖y‖ * ‖y‖⁻¹ ^ (2 * r - 1) := by
  let b := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  by_cases hy : y = 0
  · subst hy
    have hd0 : mextDeriv (RoughForm.ofFunction (𝓡 (2 * r))
        (fun z : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖z‖)) 0 = 0 := by
      rw [mextDeriv_ofFunction_apply_eq_zero_iff, mfderiv_eq_fderiv]
      have hev : (fun z : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖z‖) =ᶠ[𝓝 0]
          Function.const _ (0 : ℝ) := by
        filter_upwards
          [(isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin (2 * r)))) (ε := 1)).mem_nhds
            (Metric.mem_ball_self zero_lt_one)] with z hz
        exact chernCutoff_eq_zero (le_of_lt (by simpa [Metric.mem_ball] using hz))
      rw [hev.fderiv_eq, fderiv_const]
      rfl
    rw [chernAnnulusForm_def, castForm_apply, RoughForm.wedge_apply, hd0]
    simp [deriv_chernCutoff_eq_zero_of_lt zero_lt_one]
  · rw [chernAnnulusForm_def, castForm_apply, RoughForm.wedge_apply]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, one_mul, smul_eq_mul, Units.smul_def,
      zsmul_eq_mul]
    have hterm (σ : Equiv.Perm (Fin (0 + 1 + (2 * r - 1)))) :
        let σ' : Equiv.Perm (Fin (2 * r)) :=
          Equiv.permCongr (finCongr (by omega : 0 + 1 + (2 * r - 1) = 2 * r)) σ
        (Equiv.Perm.sign σ : ℝ) *
          (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun z ↦ chernCutoff ‖z‖)) y
              (fun i ↦ (stdTangentBasis y ∘ Fin.cast (by omega))
                (σ (Fin.castAdd (2 * r - 1) i))) *
            chernTransgressionForm (stdOrientation r) hr (linearUnitField 1) y
              (fun j ↦ (stdTangentBasis y ∘ Fin.cast (by omega))
                (σ (Fin.natAdd (0 + 1) j)))) =
        chernCoeff r ⟨0, hr⟩ * ((2 * r - 1).factorial : ℝ) *
          deriv chernCutoff ‖y‖ * ‖y‖⁻¹ ^ (2 * r + 1) *
          ⟪y, b (σ' ⟨0, by omega⟩)⟫_ℝ ^ 2 := by
      intro σ'
      have harg1 : (fun i : Fin (0 + 1) ↦
          (stdTangentBasis y ∘ Fin.cast (by omega : 0 + 1 + (2 * r - 1) = 2 * r))
            (σ (Fin.castAdd (2 * r - 1) i))) =
          ![stdTangentBasis y (σ' ⟨0, by omega⟩)] := by
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        have hidx : Fin.cast (by omega : 0 + 1 + (2 * r - 1) = 2 * r)
            (σ (Fin.castAdd (2 * r - 1) 0)) = σ' ⟨0, by omega⟩ := by
          apply Fin.ext
          simp only [σ', Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
          exact congrArg Fin.val (congrArg σ (Fin.ext (by simp)))
        simp only [Function.comp_apply, Matrix.cons_val_zero, hidx]
      have hd_val :
          mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun z ↦ chernCutoff ‖z‖)) y
              ![stdTangentBasis y (σ' ⟨0, by omega⟩)] =
          deriv chernCutoff ‖y‖ * ‖y‖⁻¹ * ⟪y, b (σ' ⟨0, by omega⟩)⟫_ℝ := by
        rw [mextDeriv_ofFunction_apply, mfderiv_eq_fderiv, stdTangentBasis_apply]
        exact fderiv_chernCutoff_norm_apply hy (b (σ' ⟨0, by omega⟩))
      rw [harg1, hd_val, flat_chernTransgressionForm_eq hr,
        smul_apply, smul_eq_mul,
        flat_chernPhi_zero_linearUnitField_one hr hy]
      simp only [Function.comp_apply, stdTangentBasis_apply]
      change (Equiv.Perm.sign σ : ℝ) *
          (deriv chernCutoff ‖y‖ * ‖y‖⁻¹ * ⟪y, b (σ' ⟨0, by omega⟩)⟫_ℝ *
            (chernCoeff r ⟨0, hr⟩ *
              (((2 * r - 1).factorial : ℝ) * ‖y‖⁻¹ ^ (2 * r) *
                b.toBasis.det (Fin.cons y (fun j ↦ (⇑b ∘ Fin.cast (by omega))
                    (σ (Fin.natAdd (0 + 1) j))) ∘
                  Fin.cast (by omega : 2 * r = 2 * r - 1 + 1))))) = _
      -- Evaluate `b.det (Fin.cons y (b ∘ σ' ∘ succ))` as `⟪y, b (σ' 0)⟫ * sign σ'`.
      have hdet_val :
          b.toBasis.det (Fin.cons y (fun j ↦ (⇑b ∘ Fin.cast (by omega))
              (σ (Fin.natAdd (0 + 1) j))) ∘
            Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) =
          ⟪y, b (σ' ⟨0, by omega⟩)⟫_ℝ * (Equiv.Perm.sign σ' : ℝ) := by
        have hy_exp : y = ∑ i : Fin (2 * r), ⟪y, b i⟫_ℝ • b i := by
          have := (b.sum_repr' y).symm
          simpa [real_inner_comm] using this
        let D : EuclideanSpace ℝ (Fin (2 * r)) [⋀^Fin (2 * r - 1 + 1)]→ₗ[ℝ] ℝ :=
          b.toBasis.det.domDomCongr (finCongr (by omega : 2 * r = 2 * r - 1 + 1))
        have hD (w : Fin (2 * r - 1 + 1) → EuclideanSpace ℝ (Fin (2 * r))) :
            b.toBasis.det (w ∘ Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) = D w := by
          simp [D, AlternatingMap.domDomCongr_apply]; rfl
        rw [hD]
        have hcons_upd (w : EuclideanSpace ℝ (Fin (2 * r))) :
            Fin.cons w (fun j : Fin (2 * r - 1) ↦
                (⇑b ∘ Fin.cast (by omega)) (σ (Fin.natAdd (0 + 1) j))) =
              Function.update (b ∘ σ' ∘ Fin.cast (by omega : 2 * r - 1 + 1 = 2 * r)) 0 w := by
          funext i
          refine Fin.cases (by simp) (fun j ↦ ?_) i
          simp only [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero j),
            Function.comp_apply, σ', Equiv.permCongr_apply]
          congr 1; apply Fin.ext
          simp only [Fin.val_cast, finCongr_apply]
          exact congrArg Fin.val (congrArg σ (Fin.ext (by
            simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
            omega)))
        conv_lhs => rw [hcons_upd y, hy_exp, D.map_update_sum]
        rw [Finset.sum_eq_single (σ' ⟨0, by omega⟩)]
        · rw [D.map_update_smul, smul_eq_mul]
          congr 1
          have hupd_self :
              Function.update (b ∘ σ' ∘ Fin.cast (by omega : 2 * r - 1 + 1 = 2 * r)) 0
                (b (σ' ⟨0, by omega⟩)) =
              b ∘ σ' ∘ Fin.cast (by omega : 2 * r - 1 + 1 = 2 * r) := by
            funext i
            refine Fin.cases ?_ (fun j ↦ by simp) i
            simp only [Function.update_self, Function.comp_apply]
            rfl
          rw [hupd_self, ← hD]
          have hcomp : ((⇑b ∘ ⇑σ' ∘ Fin.cast (by omega : 2 * r - 1 + 1 = 2 * r)) ∘
              Fin.cast (by omega : 2 * r = 2 * r - 1 + 1)) = ⇑b ∘ ⇑σ' := by
            funext i; simp
          rw [hcomp, b.toBasis.det.map_perm, ← OrthonormalBasis.coe_toBasis, b.toBasis.det_self,
            Units.smul_def, zsmul_eq_mul, mul_one]
        · intro i _ hi
          rw [D.map_update_smul, smul_eq_mul]
          have hpre : (σ'.symm i).val ≠ 0 := by
            intro h0
            apply hi
            have h0' : σ'.symm i = ⟨0, by omega⟩ := Fin.ext h0
            simpa using congrArg σ' h0'
          let k0 : Fin (2 * r - 1 + 1) := Fin.cast (by omega) (σ'.symm i)
          have hk0 : k0 ≠ 0 := by
            intro h; exact hpre (by simpa [k0] using congrArg Fin.val h)
          have hzero : D (Function.update (b ∘ σ' ∘ Fin.cast (by omega)) 0 (b i)) = 0 := by
            refine D.map_eq_zero_of_eq _ (i := 0) (j := k0) ?_ hk0.symm
            simp only [Function.update_self, Function.update_of_ne hk0, Function.comp_apply, k0,
              Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply]
          rw [hzero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdet_val]
      have hsign_eq : (Equiv.Perm.sign σ' : ℝ) = (Equiv.Perm.sign σ : ℝ) := by
        simp [σ', Equiv.Perm.sign_permCongr]
      have hs2 : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign_eq]
      calc
        (Equiv.Perm.sign σ : ℝ) *
            (deriv chernCutoff ‖y‖ * ‖y‖⁻¹ * ⟪y, b (σ' ⟨0, by omega⟩)⟫_ℝ *
              (chernCoeff r ⟨0, hr⟩ *
                (((2 * r - 1).factorial : ℝ) * ‖y‖⁻¹ ^ (2 * r) *
                  (⟪y, b (σ' ⟨0, by omega⟩)⟫_ℝ * (Equiv.Perm.sign σ : ℝ)))))
            = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) *
                (chernCoeff r ⟨0, hr⟩ * ((2 * r - 1).factorial : ℝ) *
                  deriv chernCutoff ‖y‖ * (‖y‖⁻¹ ^ (2 * r) * ‖y‖⁻¹) *
                  ⟪y, b (σ' ⟨0, by omega⟩)⟫_ℝ ^ 2) := by ring
        _ = chernCoeff r ⟨0, hr⟩ * ((2 * r - 1).factorial : ℝ) *
              deriv chernCutoff ‖y‖ * ‖y‖⁻¹ ^ (2 * r + 1) *
              ⟪y, b (σ' ⟨0, by omega⟩)⟫_ℝ ^ 2 := by rw [hs2, one_mul, ← pow_succ]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    let eperm := Equiv.permCongr (finCongr (by omega : 0 + 1 + (2 * r - 1) = 2 * r))
    have hsum_sq :
        (∑ σ : Equiv.Perm (Fin (0 + 1 + (2 * r - 1))),
          ⟪y, b (eperm σ ⟨0, by omega⟩)⟫_ℝ ^ 2) =
        ((2 * r - 1).factorial : ℝ) * ‖y‖ ^ 2 := by
      rw [Equiv.sum_comp eperm (fun ρ ↦ ⟪y, b (ρ ⟨0, by omega⟩)⟫_ℝ ^ 2)]
      have hfib : (∑ ρ : Equiv.Perm (Fin (2 * r)), ⟪y, b (ρ ⟨0, by omega⟩)⟫_ℝ ^ 2) =
          ∑ i : Fin (2 * r), ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin (2 * r)) ↦
            ρ ⟨0, by omega⟩ = i), ⟪y, b i⟫_ℝ ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : Equiv.Perm (Fin (2 * r)) ↦
          ρ ⟨0, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ρ hρ ↦ ?_
        rw [(Finset.mem_filter.mp hρ).2]
      rw [hfib]
      have hcard (i : Fin (2 * r)) :
          (Finset.univ.filter (fun ρ : Equiv.Perm (Fin (2 * r)) ↦
            ρ ⟨0, by omega⟩ = i)).card = (2 * r - 1).factorial := by
        let sw := Equiv.swap (⟨0, by omega⟩ : Fin (2 * r)) i
        have hbij :
            (Finset.univ.filter (fun ρ : Equiv.Perm (Fin (2 * r)) ↦
              ρ ⟨0, by omega⟩ = i)).card =
            (Finset.univ.filter (fun ρ : Equiv.Perm (Fin (2 * r)) ↦
              ρ ⟨0, by omega⟩ = ⟨0, by omega⟩)).card := by
          refine Finset.card_bij (fun ρ _ ↦ sw * ρ) ?_ ?_ ?_
          · intro ρ hρ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, sw] at *
            rw [hρ, Equiv.swap_apply_right]
          · intro ρ₁ _ ρ₂ _ h; exact mul_left_cancel h
          · intro ρ hρ
            refine ⟨sw * ρ, ?_, by simp [sw, ← mul_assoc]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, sw] at *
            rw [hρ, Equiv.swap_apply_left]
        rw [hbij]
        have hfix : (Finset.univ.filter (fun ρ : Equiv.Perm (Fin (2 * r)) ↦
            ρ ⟨0, by omega⟩ = ⟨0, by omega⟩)).card =
            Fintype.card (Equiv.Perm {j : Fin (2 * r) // j ≠ ⟨0, by omega⟩}) := by
          let z0 : Fin (2 * r) := ⟨0, by omega⟩
          let eSub : {ρ : Equiv.Perm (Fin (2 * r)) // ρ z0 = z0} ≃
              Equiv.Perm {j : Fin (2 * r) // j ≠ z0} :=
            { toFun := fun ⟨ρ, hρ⟩ ↦
                { toFun := fun ⟨j, hj⟩ ↦
                    ⟨ρ j, fun h ↦ hj (ρ.injective (h.trans hρ.symm))⟩
                  invFun := fun ⟨j, hj⟩ ↦
                    ⟨ρ.symm j,
                      fun h ↦ hj (by simpa [h, hρ] using (ρ.apply_symm_apply j).symm)⟩
                  left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (ρ.symm_apply_apply j)
                  right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (ρ.apply_symm_apply j) }
              invFun := fun τ ↦
                ⟨{ toFun := fun j ↦ if hj : j = z0 then z0 else (τ ⟨j, hj⟩).val
                   invFun := fun j ↦ if hj : j = z0 then z0 else (τ.symm ⟨j, hj⟩).val
                   left_inv := fun j ↦ by
                     by_cases hj : j = z0
                     · simp [hj]
                     · simp [hj, (τ ⟨j, hj⟩).property]
                   right_inv := fun j ↦ by
                     by_cases hj : j = z0
                     · simp [hj]
                     · simp [hj, (τ.symm ⟨j, hj⟩).property] }, by simp⟩
              left_inv := fun ⟨ρ, hρ⟩ ↦ by
                apply Subtype.ext; ext j
                by_cases hj : j = z0
                · subst hj; simp [hρ]
                · simp [hj]
              right_inv := fun τ ↦ by
                ext ⟨j, hj⟩; simp [hj] }
          rw [← Fintype.card_subtype, Fintype.card_congr eSub]
        rw [hfix, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique]
      have hsum_norm : ∑ i : Fin (2 * r), ⟪y, b i⟫_ℝ ^ 2 = ‖y‖ ^ 2 := by
        simpa [real_inner_comm] using b.sum_sq_inner_right y
      calc
        ∑ i : Fin (2 * r), ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin (2 * r)) ↦
            ρ ⟨0, by omega⟩ = i), ⟪y, b i⟫_ℝ ^ 2
            = ∑ i : Fin (2 * r), ((2 * r - 1).factorial : ℝ) * ⟪y, b i⟫_ℝ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_const, hcard i, nsmul_eq_mul]
        _ = ((2 * r - 1).factorial : ℝ) * ‖y‖ ^ 2 := by rw [← Finset.mul_sum, hsum_norm]
    rw [hsum_sq, chernCoeff_zero hr]
    have hfac : ((2 * r - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hpow : ‖y‖⁻¹ ^ (2 * r + 1) * ‖y‖ ^ 2 = ‖y‖⁻¹ ^ (2 * r - 1) := by
      have h1 : 2 * r + 1 = (2 * r - 1) + 2 := by omega
      rw [h1, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hy0, one_pow, mul_one]
    calc
      ((2 * r - 1).factorial : ℝ)⁻¹ *
          ((((r - 1).factorial : ℝ) / (2 * Real.pi ^ r * ((2 * r - 1).factorial : ℝ)) *
            ((2 * r - 1).factorial : ℝ) * deriv chernCutoff ‖y‖ *
              ‖y‖⁻¹ ^ (2 * r + 1)) *
            (((2 * r - 1).factorial : ℝ) * ‖y‖ ^ 2))
          = (((r - 1).factorial : ℝ) / (2 * Real.pi ^ r)) *
              deriv chernCutoff ‖y‖ * (‖y‖⁻¹ ^ (2 * r + 1) * ‖y‖ ^ 2) := by
            field_simp
      _ = (((r - 1).factorial : ℝ) / (2 * Real.pi ^ r)) *
            deriv chernCutoff ‖y‖ * ‖y‖⁻¹ ^ (2 * r - 1) := by rw [hpow]

/-- `chernAnnulusForm hr T` is globally smooth on `EuclideanSpace ℝ (Fin (2 * r))`. -/
theorem isSmoothForm_chernAnnulusForm {r : ℕ} (hr : 1 ≤ r)
    (T : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) :
    IsSmoothForm (𝓡 (2 * r)) ∞ (chernAnnulusForm hr T) := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  rw [isSmoothForm_def]
  intro y
  by_cases hy : ‖y‖ < 1
  · have hzero : ∀ᶠ z in 𝓝 y, chernAnnulusForm hr T z = 0 := by
      filter_upwards [(isOpen_ball (x := (0 : E)) (ε := 1)).mem_nhds
        (by simpa [Metric.mem_ball] using hy)] with z hz
      have hdz : mextDeriv (RoughForm.ofFunction (𝓡 (2 * r))
          (fun w : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖w‖)) z = 0 := by
        rw [mextDeriv_ofFunction_apply_eq_zero_iff, mfderiv_eq_fderiv]
        have hev : (fun w : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖w‖) =ᶠ[𝓝 z]
            Function.const _ (0 : ℝ) := by
          filter_upwards [(isOpen_ball (x := (0 : E)) (ε := 1)).mem_nhds hz] with w hw
          exact chernCutoff_eq_zero (le_of_lt (by simpa [Metric.mem_ball] using hw))
        rw [hev.fderiv_eq, fderiv_const]; rfl
      ext v
      rw [chernAnnulusForm_def, castForm_apply, RoughForm.wedge_apply, hdz]
      simp
    have hmk : (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r)]→L[ℝ] ℝ) z
        (chernAnnulusForm hr T z)) =ᶠ[𝓝 y]
        fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r)]→L[ℝ] ℝ) z 0 :=
      hzero.mono fun z hz ↦ by simp [hz]
    exact (contMDiff_zeroSection ℝ
      (fun z : E ↦ TangentSpace (𝓡 (2 * r)) z [⋀^Fin (2 * r)]→L[ℝ] ℝ)
      y).congr_of_eventuallyEq hmk
  · have hy0 : y ≠ 0 := by intro h; subst h; simp at hy
    have hd_sm : ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod 𝓘(ℝ, E [⋀^Fin (0 + 1)]→L[ℝ] ℝ)) ∞
        (fun z ↦ TotalSpace.mk' (E [⋀^Fin (0 + 1)]→L[ℝ] ℝ) z
          (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun w ↦ chernCutoff ‖w‖)) z))
        y := by
      have hsm : IsSmoothForm (𝓡 (2 * r)) ∞
          (RoughForm.ofFunction (𝓡 (2 * r)) (fun w : E ↦ chernCutoff ‖w‖)) :=
        (isSmoothForm_ofFunction_iff (n := ∞)).2 (contMDiff_chernCutoff_norm r)
      exact (isSmoothForm_def _ _ |>.mp
        (isSmoothForm_mextDeriv hsm (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))) y
    have hη_sm : ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod 𝓘(ℝ, E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
        (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z
          (chernTransgressionForm (stdOrientation r) hr (linearUnitField T) z)) y :=
      contMDiffAt_chernTransgressionForm (stdOrientation r) hr isOpen_compl_singleton
        (Set.mem_compl_singleton_iff.mpr hy0) (contMDiffOn_linearUnitField T)
    exact contMDiffAt_castForm (by omega : 0 + 1 + (2 * r - 1) = 2 * r)
      (by
        simpa only [RoughForm.wedge_def] using
          hd_sm.wedgeWith_form (ContinuousLinearMap.mul ℝ ℝ) hη_sm)

/-- `chernAnnulusForm hr T` is supported in the closed ball of radius `2`. -/
theorem tsupport_chernAnnulusForm_subset {r : ℕ} (hr : 1 ≤ r)
    (T : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) :
    _root_.tsupport (α := EuclideanSpace ℝ (Fin (2 * r)) [⋀^Fin (2 * r)]→L[ℝ] ℝ)
      (chernAnnulusForm hr T) ⊆ closedBall 0 2 := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  by_contra hnot
  simp only [mem_closedBall, dist_zero_right, not_le] at hnot
  have hdy : mextDeriv (RoughForm.ofFunction (𝓡 (2 * r))
      (fun z : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖z‖)) y = 0 := by
    rw [mextDeriv_ofFunction_apply_eq_zero_iff, mfderiv_eq_fderiv]
    have hev : (fun z : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖z‖) =ᶠ[𝓝 y]
        Function.const _ (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnot] with z hz
      exact chernCutoff_eq_one (le_of_lt hz)
    rw [hev.fderiv_eq, fderiv_const]; rfl
  apply hy
  ext v
  change chernAnnulusForm hr T y v = 0
  rw [chernAnnulusForm_def, castForm_apply, RoughForm.wedge_apply, hdy]
  simp

/-- **Unit-sphere normalization**: the flat annulus integral of `chernAnnulusForm hr 1` is `1`. -/
theorem integralTopForm_chernAnnulusForm_id {r : ℕ} (hr : 1 ≤ r) :
    integralTopForm (stdOrientation r) (chernAnnulusForm hr 1) = 1 := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let b := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  have hsm : IsSmoothForm (𝓡 (2 * r)) 0 (chernAnnulusForm hr 1) :=
    (isSmoothForm_chernAnnulusForm hr 1).of_le (by simp)
  have hcomp : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * r)]→L[ℝ] ℝ)
      (chernAnnulusForm hr 1)) :=
    (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_chernAnnulusForm_subset hr 1)
  rw [stdOrientation, integralTopForm_model_eq_integral _ _ hsm hcomp b.toBasis rfl]
  have hpt : ∀ x : E, chernAnnulusForm hr 1 x b.toBasis =
      (((r - 1).factorial : ℝ) / (2 * Real.pi ^ r)) *
        deriv chernCutoff ‖x‖ * ‖x‖⁻¹ ^ (2 * r - 1) := fun x ↦ by
    have hbv : (b.toBasis : Fin (2 * r) → TangentSpace (𝓡 (2 * r)) x) = stdTangentBasis x := by
      funext i
      rw [stdTangentBasis_apply]
      rfl
    change chernAnnulusForm hr 1 x (b.toBasis : Fin (2 * r) → TangentSpace (𝓡 (2 * r)) x) = _
    rw [hbv]
    exact chernAnnulusForm_id_apply_basis hr x
  simp_rw [hpt]
  rw [b.addHaar_eq_volume]
  let f : ℝ → ℝ := fun t ↦
    (((r - 1).factorial : ℝ) / (2 * Real.pi ^ r)) * deriv chernCutoff t * t⁻¹ ^ (2 * r - 1)
  change ∫ x : E, f ‖x‖ ∂volume = 1
  let _ : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := volume) f]
  have hdim : Module.finrank ℝ E = 2 * r := finrank_euclideanSpace_fin
  rw [hdim]
  have hvol : volume.real (ball (0 : E) 1) = Real.pi ^ r / (r.factorial : ℝ) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hsqrt : (√Real.pi) ^ (2 * r) = Real.pi ^ r := by
      rw [pow_mul, Real.sq_sqrt Real.pi_pos.le]
    have hgam : Real.Gamma ((2 * r : ℕ) / (2 : ℝ) + 1) = (r.factorial : ℝ) := by
      have hdiv : ((2 * r : ℕ) : ℝ) / 2 = (r : ℝ) := by push_cast; ring
      rw [hdiv, Real.Gamma_nat_eq_factorial]
    rw [hsqrt, hgam, ENNReal.toReal_ofReal (by positivity)]
  have hrad : ∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) • f t =
      ((r - 1).factorial : ℝ) / (2 * Real.pi ^ r) := by
    have hcongr : EqOn (fun t : ℝ ↦ t ^ (2 * r - 1) • f t)
        (fun t : ℝ ↦ (((r - 1).factorial : ℝ) / (2 * Real.pi ^ r)) * deriv chernCutoff t)
        (Ioi 0) := by
      intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      simp only [f, smul_eq_mul]
      calc
        t ^ (2 * r - 1) *
            ((((r - 1).factorial : ℝ) / (2 * Real.pi ^ r)) *
              deriv chernCutoff t * t⁻¹ ^ (2 * r - 1))
            = (((r - 1).factorial : ℝ) / (2 * Real.pi ^ r)) *
                deriv chernCutoff t * (t * t⁻¹) ^ (2 * r - 1) := by rw [mul_pow]; ring
        _ = (((r - 1).factorial : ℝ) / (2 * Real.pi ^ r)) * deriv chernCutoff t := by
              rw [mul_inv_cancel₀ ht0, one_pow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_deriv_chernCutoff, mul_one]
  rw [hvol, hrad, nsmul_eq_mul, smul_eq_mul]
  have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [Nat.factorial_succ, Nat.cast_mul, show r - 1 + 1 = r by omega]
  have hne1 : Real.pi ^ r ≠ 0 := pow_ne_zero r Real.pi_ne_zero
  have hne2 : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac]
  push_cast
  field_simp

/-- Pullback compatibility of the flat transgression form along any linear automorphism `T`. -/
private theorem flat_chernTransgressionForm_linearUnitField_eq_mpullback {r : ℕ} (hr : 1 ≤ r)
    (T : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r)))
    {y : EuclideanSpace ℝ (Fin (2 * r))} (hy : y ≠ 0) :
    chernTransgressionForm (stdOrientation r) hr (linearUnitField T) y =
      mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T
        (chernTransgressionForm (stdOrientation r) hr (linearUnitField 1)) y := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  have hTy : T y ≠ 0 := by
    intro h0; exact hy (T.injective (h0.trans (map_zero T).symm))
  let s1 : E → E := fun z ↦ linearUnitField 1 z
  let sT : E → E := fun z ↦ linearUnitField T z
  have hs1 : DifferentiableAt ℝ s1 (T y) :=
    (hasFDerivAt_linearUnitField_one hTy).differentiableAt
  have hcomp_fun : sT = s1 ∘ T := by
    funext z; rfl
  have hsT : DifferentiableAt ℝ sT y := by
    rw [hcomp_fun]; exact hs1.comp y T.differentiableAt
  ext v
  rw [flat_chernTransgressionForm_eq hr, smul_apply, smul_eq_mul,
    mpullback_apply, flat_chernTransgressionForm_eq hr, smul_apply,
    smul_eq_mul]
  change chernCoeff r ⟨0, hr⟩ * chernPhi (stdOrientation r) hr
      (fun z ↦ (sT z : TangentSpace (𝓡 (2 * r)) z)) ⟨0, hr⟩ y v =
    chernCoeff r ⟨0, hr⟩ * chernPhi (stdOrientation r) hr
      (fun z ↦ (s1 z : TangentSpace (𝓡 (2 * r)) z)) ⟨0, hr⟩ (T y)
      (fun i ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) T y (v i))
  rw [flat_chernPhi_zero_eq_det hr hsT, flat_chernPhi_zero_eq_det hr hs1]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 2
  funext i
  simp only [Function.comp_apply]
  refine Fin.cases ?_ ?_ (Fin.cast (by omega : 2 * r = 2 * r - 1 + 1) i)
  · rfl
  · intro j
    simp only [Fin.cons_succ]
    let w : E := v (τ j)
    have hfd : fderiv ℝ sT y = (fderiv ℝ s1 (T y)).comp T.toContinuousLinearMap := by
      rw [hcomp_fun, fderiv_comp y hs1 T.differentiableAt, T.fderiv]
    have hmf : (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) T y (v (τ j)) : E) = T w := by
      rw [mfderiv_eq_fderiv, T.fderiv]
      rfl
    change fderiv ℝ sT y w =
      fderiv ℝ s1 (T y) (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) T y (v (τ j)) : E)
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hmf]

/-- **Linear Annulus Theorem**: for any continuous linear automorphism `T` of `ℝ^{2r}`,
the oriented integral of `chernAnnulusForm hr T` equals `+1` if `det T > 0` and `-1` if `det T < 0`.
-/
theorem integralTopForm_chernAnnulusForm {r : ℕ} (hr : 1 ≤ r)
    (T : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) :
    integralTopForm (stdOrientation r) (chernAnnulusForm hr T) =
      if 0 < LinearMap.det (T : EuclideanSpace ℝ (Fin (2 * r)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (2 * r))) then 1 else -1 := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let ηT := chernTransgressionForm (stdOrientation r) hr (linearUnitField T)
  let χ : E → ℝ := fun y ↦ chernCutoff ‖y‖
  let χT : E → ℝ := fun y ↦ chernCutoff ‖T y‖
  let φ : RoughForm (𝓡 (2 * r)) E ℝ (2 * r - 1) := fun y ↦ (χ y - χT y) • ηT y
  have hχ_sm : ContMDiff (𝓡 (2 * r)) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_chernCutoff_norm r
  have hχT_sm : ContMDiff (𝓡 (2 * r)) 𝓘(ℝ, ℝ) ∞ χT :=
    (contMDiff_chernCutoff_norm r).comp T.contDiff.contMDiff
  -- `φ` vanishes near `0` and outside a large ball, so it is smooth and compactly supported.
  let δ : ℝ := min 1 ((‖T.toContinuousLinearMap‖ + 1)⁻¹)
  have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hTy_lt_one : ∀ y ∈ ball (0 : E) δ, ‖T y‖ < 1 := by
    intro y hy
    have hyδ : ‖y‖ < δ := by simpa [Metric.mem_ball] using hy
    have hy2 : ‖y‖ < (‖T.toContinuousLinearMap‖ + 1)⁻¹ :=
      lt_of_lt_of_le hyδ (min_le_right _ _)
    have hle : ‖T y‖ ≤ ‖T.toContinuousLinearMap‖ * ‖y‖ :=
      T.toContinuousLinearMap.le_opNorm y
    have hpos : 0 < ‖T.toContinuousLinearMap‖ + 1 := by positivity
    have hmul : ‖T.toContinuousLinearMap‖ * ‖y‖ ≤
        ‖T.toContinuousLinearMap‖ * (‖T.toContinuousLinearMap‖ + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left hy2.le (norm_nonneg _)
    have hlt1 : ‖T.toContinuousLinearMap‖ * (‖T.toContinuousLinearMap‖ + 1)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ hpos]; linarith
    linarith
  have hnear0 : ∀ y ∈ ball (0 : E) δ, χ y - χT y = 0 := by
    intro y hy
    have hyδ : ‖y‖ < δ := by simpa [Metric.mem_ball] using hy
    have hy1 : ‖y‖ < 1 := lt_of_lt_of_le hyδ (min_le_left _ _)
    have hTy1 : ‖T y‖ < 1 := hTy_lt_one y hy
    dsimp only [χ, χT]
    rw [chernCutoff_eq_zero hy1.le, chernCutoff_eq_zero hTy1.le, sub_self]
  let R : ℝ := max 2 (2 * ‖T.symm.toContinuousLinearMap‖ + 1)
  have hout : ∀ y : E, R < ‖y‖ → χ y - χT y = 0 := by
    intro y hy
    have hy2 : 2 ≤ ‖y‖ := le_trans (le_max_left _ _) hy.le
    have hTy2 : 2 ≤ ‖T y‖ := by
      have hle : ‖y‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T y‖ := by
        simpa using T.symm.toContinuousLinearMap.le_opNorm (T y)
      have hyR : 2 * ‖T.symm.toContinuousLinearMap‖ + 1 < ‖y‖ :=
        lt_of_le_of_lt (le_max_right _ _) hy
      by_contra hlt
      push Not at hlt
      nlinarith [norm_nonneg T.symm.toContinuousLinearMap]
    dsimp only [χ, χT]
    rw [chernCutoff_eq_one hy2, chernCutoff_eq_one hTy2, sub_self]
  have hφ_sm : IsSmoothForm (𝓡 (2 * r)) 1 φ := by
    have hinf : IsSmoothForm (𝓡 (2 * r)) ∞ φ := by
      rw [isSmoothForm_def]
      intro y
      by_cases hy : y ∈ ball (0 : E) δ
      · have hmk :
            (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z (φ z)) =ᶠ[𝓝 y]
            fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z 0 := by
          filter_upwards [(isOpen_ball (x := (0 : E)) (ε := δ)).mem_nhds hy] with z hz
          simp [φ, hnear0 z hz]
        exact (contMDiff_zeroSection ℝ
          (fun z : E ↦ TangentSpace (𝓡 (2 * r)) z [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)
          y).congr_of_eventuallyEq hmk
      · have hy0 : y ≠ 0 := by
          intro h0; subst h0; exact hy (Metric.mem_ball_self hδ)
        have hη_sm : ContMDiffAt (𝓡 (2 * r))
            ((𝓡 (2 * r)).prod 𝓘(ℝ, E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
            (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z (ηT z)) y :=
          contMDiffAt_chernTransgressionForm (stdOrientation r) hr isOpen_compl_singleton
            (Set.mem_compl_singleton_iff.mpr hy0) (contMDiffOn_linearUnitField T)
        exact ((hχ_sm.contMDiffAt.sub hχT_sm.contMDiffAt).smul_section hη_sm)
    exact hinf.of_le (by simp)
  have hφ_comp : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) φ) := by
    refine (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    by_contra hnot
    simp only [mem_closedBall, dist_zero_right, not_le] at hnot
    exact hy (by change (χ y - χT y) • ηT y = 0; rw [hout y hnot, zero_smul])
  -- Compute `castForm _ (mextDeriv φ) = chernAnnulusForm hr T - T^* (chernAnnulusForm hr 1)`.
  have hdφ_eq : castForm (by omega : 2 * r - 1 + 1 = 2 * r) (mextDeriv φ) =
      chernAnnulusForm hr T -
        mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T (chernAnnulusForm hr 1) := by
    funext y
    by_cases hy : y ∈ ball (0 : E) δ
    · have h0φ : mextDeriv φ y = 0 := by
        have hev : ∀ᶠ z in 𝓝 y,
            φ z = (0 : RoughForm (𝓡 (2 * r)) E ℝ (2 * r - 1)) z := by
          filter_upwards [(isOpen_ball (x := (0 : E)) (ε := δ)).mem_nhds hy] with z hz
          dsimp only [φ]
          rw [hnear0 z hz, zero_smul]
          rfl
        rw [mextDeriv_congr_of_eventuallyEq hev, mextDeriv_zero]
        rfl
      have h0χ : mextDeriv (RoughForm.ofFunction (𝓡 (2 * r))
          (fun w : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖w‖)) y = 0 := by
        rw [mextDeriv_ofFunction_apply_eq_zero_iff, mfderiv_eq_fderiv]
        have hev : (fun w : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖w‖) =ᶠ[𝓝 y]
            Function.const _ (0 : ℝ) := by
          filter_upwards [(isOpen_ball (x := (0 : E)) (ε := δ)).mem_nhds hy] with z hz
          have hzδ : ‖z‖ < δ := by simpa [Metric.mem_ball] using hz
          exact chernCutoff_eq_zero (lt_of_lt_of_le hzδ (min_le_left _ _)).le
        rw [hev.fderiv_eq, fderiv_const]; rfl
      have h0χT : mextDeriv (RoughForm.ofFunction (𝓡 (2 * r))
          (fun w : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖w‖)) (T y) = 0 := by
        rw [mextDeriv_ofFunction_apply_eq_zero_iff, mfderiv_eq_fderiv]
        have hTy1 : ‖T y‖ < 1 := hTy_lt_one y hy
        have hev :
            (fun w : EuclideanSpace ℝ (Fin (2 * r)) ↦ chernCutoff ‖w‖) =ᶠ[𝓝 (T y)]
              Function.const _ (0 : ℝ) := by
          filter_upwards [(isOpen_ball (x := (0 : E)) (ε := 1)).mem_nhds
            (by simpa [Metric.mem_ball] using hTy1)] with z hz
          exact chernCutoff_eq_zero (le_of_lt (by simpa [Metric.mem_ball] using hz))
        rw [hev.fderiv_eq, fderiv_const]; rfl
      ext v
      rw [castForm_apply, Pi.sub_apply, sub_apply, h0φ,
        chernAnnulusForm_def, castForm_apply, mpullback_apply, chernAnnulusForm_def,
        castForm_apply, RoughForm.wedge_apply, RoughForm.wedge_apply, h0χ, h0χT]
      simp
    · have hy0 : y ≠ 0 := by intro h0; subst h0; exact hy (Metric.mem_ball_self hδ)
      have hη_sm : ContMDiffAt (𝓡 (2 * r))
          ((𝓡 (2 * r)).prod 𝓘(ℝ, E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
          (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z (ηT z)) y :=
        contMDiffAt_chernTransgressionForm (stdOrientation r) hr isOpen_compl_singleton
          (Set.mem_compl_singleton_iff.mpr hy0) (contMDiffOn_linearUnitField T)
      have hunit : ∀ z ∈ ({(0 : E)}ᶜ : Set E), ‖linearUnitField T z‖ = 1 := by
        intro z hz
        have hTz : T z ≠ 0 := fun h0 ↦ hz (Set.mem_singleton_iff.mpr
          (T.injective (h0.trans (map_zero T).symm)))
        rw [norm_eq_sqrt_real_inner]
        have hinner : ⟪linearUnitField T z, linearUnitField T z⟫_ℝ =
            ⟪‖T z‖⁻¹ • T z, ‖T z‖⁻¹ • T z⟫_ℝ := rfl
        rw [hinner, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTz), one_pow, Real.sqrt_one]
      have hdη0 : mextDeriv ηT y = 0 :=
        flat_mextDeriv_chernTransgressionForm_eq_zero hr isOpen_compl_singleton
          (Set.mem_compl_singleton_iff.mpr hy0) (contMDiffOn_linearUnitField T) hunit
      have hdiff_sub : MDifferentiableAt (𝓡 (2 * r)) 𝓘(ℝ, ℝ) (fun z ↦ χ z - χT z) y :=
        (hχ_sm.contMDiffAt.sub hχT_sm.contMDiffAt).mdifferentiableAt (by simp)
      have hdiff_η : MDifferentiableAt (𝓡 (2 * r))
          ((𝓡 (2 * r)).prod 𝓘(ℝ, E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ))
          (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z (ηT z)) y :=
        hη_sm.mdifferentiableAt (by simp)
      have hd_sub : mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (fun z ↦ χ z - χT z)) y =
          mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) χ) y -
            mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) χT) y := by
        ext w
        have hw : w = ![w 0] := funext fun i ↦ by
          have hi : i = 0 := Fin.ext (by omega)
          rw [hi]; simp
        rw [hw]
        simp only [sub_apply, mextDeriv_ofFunction_apply,
          mfderiv_eq_fderiv]
        have hf1 : DifferentiableAt ℝ χ y :=
          (hχ_sm.contMDiffAt.mdifferentiableAt (by simp)).differentiableAt
        have hf2 : DifferentiableAt ℝ χT y :=
          (hχT_sm.contMDiffAt.mdifferentiableAt (by simp)).differentiableAt
        exact congrFun (congrArg DFunLike.coe (fderiv_sub hf1 hf2)) (w 0)
      have hdχT : mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) χT) y =
          mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T
            (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) χ)) y := by
        ext w
        have hw : w = ![w 0] := funext fun i ↦ by
          have hi : i = 0 := Fin.ext (by omega)
          rw [hi]; simp
        rw [hw, mpullback_mextDeriv_ofFunction_apply
          ((T.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
          (hχ_sm.contMDiffAt.mdifferentiableAt (by simp))]
        rfl
      ext v
      rw [castForm_apply, mextDeriv_fun_smul hdiff_sub hdiff_η, hdη0,
        FunLike.coe_zero, Pi.zero_apply, mul_zero, add_zero, Pi.sub_apply,
        sub_apply, chernAnnulusForm_def, castForm_apply,
        mpullback_apply, chernAnnulusForm_def, castForm_apply]
      have hpb_w :
          (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) χ)).wedge
              (chernTransgressionForm (stdOrientation r) hr (linearUnitField 1)) (T y)
              ((fun i ↦ mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) T y (v i)) ∘
                Fin.cast (by omega : 0 + 1 + (2 * r - 1) = 2 * r)) =
          (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) χT)).wedge ηT y
              (v ∘ Fin.cast (by omega : 0 + 1 + (2 * r - 1) = 2 * r)) := by
        have hmp := congrFun (congrArg DFunLike.coe
          (congrFun (mpullback_wedge (I := 𝓡 (2 * r)) (I' := 𝓡 (2 * r)) (T : E → E)
            (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) χ))
            (chernTransgressionForm (stdOrientation r) hr (linearUnitField 1))) y))
          (v ∘ Fin.cast (by omega : 0 + 1 + (2 * r - 1) = 2 * r))
        rw [mpullback_apply] at hmp
        refine hmp.trans ?_
        simp only [RoughForm.wedge_apply, ← hdχT,
          ← flat_chernTransgressionForm_linearUnitField_eq_mpullback hr T hy0]
        rfl
      rw [hpb_w]
      simp only [RoughForm.wedge_apply, hd_sub, sub_apply, sub_mul,
        Finset.sum_sub_distrib, smul_sub, Function.comp_def, Fin.cast_cast]
      rfl
  -- Apply boundaryless Stokes theorem to `φ`.
  have hstokes := integralTopForm_castForm_mextDeriv_eq_zero
    (by omega : 2 * r - 1 + 1 = 2 * r) (stdOrientation r) hφ_sm hφ_comp
  rw [hdφ_eq] at hstokes
  have h1_int : IntegrableTopForm (chernAnnulusForm hr T) :=
    ((isSmoothForm_chernAnnulusForm hr T).of_le (m := 0) (by simp)).integrableTopForm
      ((isCompact_closedBall 0 2).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_chernAnnulusForm_subset hr T))
      (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis
  have h2_int : IntegrableTopForm
      (mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T (chernAnnulusForm hr 1)) := by
    have h1 : IntegrableTopForm (chernAnnulusForm hr 1) :=
      ((isSmoothForm_chernAnnulusForm hr 1).of_le (m := 0) (by simp)).integrableTopForm
        ((isCompact_closedBall 0 2).of_isClosed_subset (isClosed_tsupport _)
          (tsupport_chernAnnulusForm_subset hr 1))
        (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis
    have hinv : ∀ x : E, (mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) T.toHomeomorph x).IsInvertible :=
      fun x ↦ ⟨T, by
        ext v
        change T v = mfderiv (𝓡 (2 * r)) (𝓡 (2 * r)) T x v
        rw [mfderiv_eq_fderiv, T.fderiv]
        rfl⟩
    exact (T.toHomeomorph.isOpenEmbedding.integrableTopForm_mpullback_iff hinv rfl
      (by rw [T.toHomeomorph.surjective.range_eq]; exact Set.subset_univ _)).mpr h1
  have hsub_eq : integralTopForm (stdOrientation r)
      (chernAnnulusForm hr T - mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T (chernAnnulusForm hr 1)) =
      integralTopForm (stdOrientation r) (chernAnnulusForm hr T) -
        integralTopForm (stdOrientation r)
          (mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T (chernAnnulusForm hr 1)) := by
    have hneg_eq : -(mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T (chernAnnulusForm hr 1)) =
        (-1 : ℝ) • mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T (chernAnnulusForm hr 1) := by
      funext x; ext v; simp
    rw [sub_eq_add_neg, integralTopForm_add_of_integrable _ h1_int h2_int.neg,
      hneg_eq, integralTopForm_smul]
    ring
  rw [hsub_eq, sub_eq_zero] at hstokes
  rw [hstokes]
  have hdet_ne : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 := by
    have hmul :
        LinearMap.det (T : E →ₗ[ℝ] E) * LinearMap.det (T.symm : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp]
      convert LinearMap.det_id
      ext x
      simp
    exact left_ne_zero_of_mul_eq_one hmul
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · rw [ite_eq_right (not_lt.mpr hneg.le)]
    change integralTopForm (stdOrientation r)
      (mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T.toHomeomorph (chernAnnulusForm hr 1)) = -1
    rw [T.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationReversingAt
      (fun x ↦ Manifold.Orientation.isOrientationReversingAt_of_det_neg
        (stdOrientation r) T hneg x)
      (by rw [T.toHomeomorph.surjective.range_eq]; exact Set.subset_univ _),
      integralTopForm_chernAnnulusForm_id hr]
  · rw [ite_eq_left hpos]
    change integralTopForm (stdOrientation r)
      (mpullback (𝓡 (2 * r)) (𝓡 (2 * r)) T.toHomeomorph (chernAnnulusForm hr 1)) = 1
    rw [T.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
      (fun x ↦ Manifold.Orientation.isOrientationPreservingAt_of_det_pos
        (stdOrientation r) T hpos x)
      (by rw [T.toHomeomorph.surjective.range_eq]; exact Set.subset_univ _),
      integralTopForm_chernAnnulusForm_id hr]

end FlatAnnulus

/-! ### Section 4: Determinant Sign and Negative Inertia Index -/

section DetSign

/-- For a symmetric continuous linear automorphism `T` of a finite-dimensional real inner product
space and its quadratic form `Q x = ⟪T x, x⟫_ℝ`, the sign of `det T` equals
`(-1) ^ sigNeg Q`. -/
theorem det_sign_eq_neg_one_pow_sigNeg {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : F ≃L[ℝ] F) (hT : (T : F →ₗ[ℝ] F).IsSymmetric)
    (Q : QuadraticForm ℝ F) (hQ : ∀ x, Q x = ⟪T x, x⟫_ℝ) :
    (if 0 < LinearMap.det (T : F →ₗ[ℝ] F) then (1 : ℝ) else -1) =
      (-1 : ℝ) ^ sigNeg Q := by
  have hker : LinearMap.ker (T : F →ₗ[ℝ] F) = ⊥ :=
    LinearMap.ker_eq_bot_of_injective T.injective
  have hdet_ne : LinearMap.det (T : F →ₗ[ℝ] F) ≠ 0 := by
    have hmul :
        LinearMap.det (T : F →ₗ[ℝ] F) * LinearMap.det (T.symm : F →ₗ[ℝ] F) = 1 := by
      rw [← LinearMap.det_comp]
      convert LinearMap.det_id
      ext x
      simp
    exact left_ne_zero_of_mul_eq_one hmul
  have hsign := congrArg ((↑) : SignType → ℝ) (hT.sign_det_eq_neg_one_pow_sigNeg hker hQ)
  rw [SignType.coe_pow, SignType.coe_neg_one] at hsign
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · rw [ite_eq_right hneg.not_gt]
    simpa [sign_neg hneg] using hsign
  · rw [ite_eq_left hpos]
    simpa [sign_pos hpos] using hsign

end DetSign

end TauCeti

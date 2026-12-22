/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Poincare
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Sphere Poincaré Inequality and Polar Robin Energy Decomposition

Let `E` be a finite-dimensional real inner product space (`d = Module.finrank ℝ E`). This module
develops tangential gradient calculus on Euclidean spheres, proves the sharp Lichnerowicz–Obata
Poincaré inequality on `S^{d-1}`, and derives polar spherical-mean / angular-remainder mass and
weighted Robin energy decompositions on balls.

## Main declarations

* `TauCeti.tangentialGrad`, `TauCeti.inner_tangentialGrad_self`,
  `TauCeti.norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq`: tangential gradient projection
  and polar Pythagorean decomposition.
* `TauCeti.sphere_poincare_tangentialGrad`, `TauCeti.sphere_poincare_tangentialGrad_linear_eq`,
  `TauCeti.sphere_poincare_tangentialGrad_radius`: sharp sphere Poincaré inequality, linear-form
  equality, and radius-`r` scaling.
* `TauCeti.polarSphericalMean`, `TauCeti.angularRemainder`, `TauCeti.deriv_polarSphericalMean_zero`,
  `TauCeti.polar_weighted_robin_energy_ge`: radial spherical mean, angular remainder, regularity,
  mass split, and weighted Robin energy lower bound.
* `TauCeti.sphere_poincare_witness_coord_fin2`,
  `TauCeti.sphere_poincare_counterexample_const_fin2`: equality and sharpness witnesses on `ℝ²`.

## References

* Yi Gao, Kui Wang, Anqiang Zhu, *An isoperimetric inequality for the second Robin eigenvalue of
  the Weighted Laplacian*, arXiv:2602.19456 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set
open scoped ContDiff ENNReal Gradient Interval RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Tangential gradient projection and polar Pythagorean decomposition -/

section TangentialGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Tangential gradient projection.** At `x : E`, projects `gradient f x` orthogonally onto the
hyperplane perpendicular to the radial direction `‖x‖⁻¹ • x`. At `x = 0`, `‖0‖⁻¹ • 0 = 0`, so the
expression evaluates to `gradient f 0`. -/
def tangentialGrad (f : E → ℝ) (x : E) : E :=
  gradient f x - ⟪gradient f x, ‖x‖⁻¹ • x⟫_ℝ • (‖x‖⁻¹ • x)

/-- Unfolding identity for `TauCeti.tangentialGrad`. -/
theorem tangentialGrad_def (f : E → ℝ) (x : E) :
    tangentialGrad f x = gradient f x - ⟪gradient f x, ‖x‖⁻¹ • x⟫_ℝ • (‖x‖⁻¹ • x) := by
  rw [tangentialGrad]

/-- On the unit sphere `‖x‖ = 1`, `tangentialGrad f x = gradient f x - ⟪gradient f x, x⟫_ℝ • x`. -/
theorem tangentialGrad_of_norm_eq_one (f : E → ℝ) {x : E} (hx : ‖x‖ = 1) :
    tangentialGrad f x = gradient f x - ⟪gradient f x, x⟫_ℝ • x := by simp [tangentialGrad, hx]

/-- At the origin, the radial unit vector vanishes and `tangentialGrad f 0 = gradient f 0`. -/
@[simp, grind =]
theorem tangentialGrad_at_zero (f : E → ℝ) : tangentialGrad f (0 : E) = gradient f 0 := by
  simp [tangentialGrad]

/-- **Radial orthogonality of `tangentialGrad`.** At every point `x : E`, `tangentialGrad f x` is
orthogonal to `x`. -/
@[simp, grind =]
theorem inner_tangentialGrad_self (f : E → ℝ) (x : E) : ⟪tangentialGrad f x, x⟫_ℝ = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [tangentialGrad, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp; ring

/-- Symmetric form of radial orthogonality: `⟪x, tangentialGrad f x⟫_ℝ = 0`. -/
@[simp, grind =]
theorem inner_self_tangentialGrad (f : E → ℝ) (x : E) : ⟪x, tangentialGrad f x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_tangentialGrad_self]

/-- **Polar Pythagorean decomposition of the gradient.** Away from the origin (`x ≠ 0`), the
squared norm of `gradient f x` splits into its radial and tangential parts. -/
theorem norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq (f : E → ℝ) {x : E} (hx : x ≠ 0) :
    ‖gradient f x‖ ^ 2 = ⟪gradient f x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 + ‖tangentialGrad f x‖ ^ 2 := by
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  rw [tangentialGrad]; generalize ‖x‖⁻¹ • x = u at hu ⊢
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
  ring

/-- Unit-sphere specialization of the polar Pythagorean identity (`‖x‖ = 1`). -/
theorem norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq_of_norm_eq_one (f : E → ℝ)
    {x : E} (hx : ‖x‖ = 1) :
    ‖gradient f x‖ ^ 2 = ⟪gradient f x, x⟫_ℝ ^ 2 + ‖tangentialGrad f x‖ ^ 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  simpa [hx] using norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq f hx0

/-- The tangential gradient of a constant function vanishes everywhere. -/
@[simp] theorem tangentialGrad_const (c : ℝ) (x : E) : tangentialGrad (fun _ : E ↦ c) x = 0 := by
  simp [tangentialGrad]

/-- The tangential gradient of the zero function vanishes everywhere. -/
@[simp, grind =] theorem tangentialGrad_zero (x : E) : tangentialGrad (0 : E → ℝ) x = 0 := by
  simp [tangentialGrad]

/-- Negation commutes with `tangentialGrad`. -/
@[simp] theorem tangentialGrad_neg (f : E → ℝ) (x : E) :
    tangentialGrad (-f) x = -tangentialGrad f x := by
  simp only [tangentialGrad, gradient_neg, inner_neg_left, neg_smul, neg_sub]; abel

/-- Scalar multiplication commutes with `tangentialGrad`. -/
theorem tangentialGrad_const_smul (c : ℝ) (f : E → ℝ) (x : E) :
    tangentialGrad (c • f) x = c • tangentialGrad f x := by
  rw [tangentialGrad, tangentialGrad, gradient_const_smul, RCLike.conj_to_real,
    real_inner_smul_left, smul_sub, mul_smul]

/-- Additivity of `tangentialGrad` at a point where both functions are differentiable. -/
theorem tangentialGrad_add {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    tangentialGrad (f + g) x = tangentialGrad f x + tangentialGrad g x := by
  simp only [tangentialGrad, gradient_add hf hg, inner_add_left, add_smul]; abel

/-- Subtractivity of `tangentialGrad` at a point where both functions are differentiable. -/
theorem tangentialGrad_sub {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    tangentialGrad (f - g) x = tangentialGrad f x - tangentialGrad g x := by
  rw [sub_eq_add_neg, tangentialGrad_add hf hg.neg, tangentialGrad_neg, sub_eq_add_neg]

private lemma gradient_comp_smul_of_ne_zero {r : ℝ} (hr : r ≠ 0) (u : E → ℝ) (x : E) :
    gradient (fun y : E ↦ u (r • y)) x = r • gradient u (r • x) := by
  let e : E ≃L[ℝ] E := Units.mk0 r hr • ContinuousLinearEquiv.refl ℝ E
  refine ext_inner_right ℝ fun z ↦ ?_
  have hf := e.comp_right_fderiv (𝕜 := ℝ) (f := u) (x := x)
  have he : ∀ y : E, e y = r • y := fun _ ↦ rfl
  change ⟪gradient (u ∘ e) x, z⟫_ℝ = ⟪r • gradient u (r • x), z⟫_ℝ
  rw [← toDual_apply_apply, toDual_gradient, hf, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, he, he, map_smul, smul_eq_mul, real_inner_smul_left,
    ← toDual_apply_apply, toDual_gradient]

/-- **Positive dilation scaling of `tangentialGrad`.** For `0 < r`, pulling `u` back along
`y ↦ r • y` scales the tangential gradient by `r`. -/
theorem tangentialGrad_comp_smul_of_pos {r : ℝ} (hr : 0 < r) (u : E → ℝ) (x : E) :
    tangentialGrad (fun y : E ↦ u (r • y)) x = r • tangentialGrad u (r • x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gradient_comp_smul_of_ne_zero hr.ne']
  · have hunit : ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, mul_comm r⁻¹, mul_smul,
        inv_smul_smul₀ hr.ne']
    rw [tangentialGrad, tangentialGrad, gradient_comp_smul_of_ne_zero hr.ne', hunit,
      real_inner_smul_left, smul_sub, mul_smul]

/-- **Tangential gradient of a linear form.** For `v : E`, `y ↦ ⟪v, y⟫_ℝ` has constant gradient `v`,
so its tangential gradient is the orthogonal projection of `v` perpendicular to `x`. -/
theorem tangentialGrad_inner_left (v x : E) :
    tangentialGrad (fun y : E ↦ ⟪v, y⟫_ℝ) x = v - ⟪v, ‖x‖⁻¹ • x⟫_ℝ • (‖x‖⁻¹ • x) := by
  have hg : gradient (fun y : E ↦ ⟪v, y⟫_ℝ) x = v := by
    have hfd : fderiv ℝ (fun y : E ↦ ⟪v, y⟫_ℝ) x = innerSL ℝ v :=
      ((innerSL ℝ v).hasFDerivAt (x := x)).fderiv
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [← toDual_apply_apply, toDual_gradient, hfd, innerSL_apply_apply]
  simp [tangentialGrad, hg]

end TangentialGrad

/-! ### 2. Sharp Lichnerowicz–Obata Poincaré inequality on Euclidean spheres -/

section SpherePoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every continuous function on `sphere (0 : E) 1` is integrable against `μHE[finrank ℝ E - 1]`. -/
private lemma integrableOn_sphere_zero_one_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    {g : E → F} (hg : ContinuousOn g (sphere (0 : E) 1)) :
    IntegrableOn g (sphere (0 : E) 1) μHE[finrank ℝ E - 1] := by
  rw [IntegrableOn, euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integrable_map_iff]
  exact (hg.comp_continuous continuous_subtypeVal fun θ ↦
    θ.property).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Transport of `variance_le_sum_integral_fderiv_sq_pi` to `stdGaussian E` for compactly supported
`C¹` functions. -/
private lemma variance_le_integral_norm_gradient_sq_stdGaussian {F : E → ℝ}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) :
    variance F (stdGaussian E) ≤ ∫ y, ‖gradient F y‖ ^ 2 ∂(stdGaussian E) := by
  set d := finrank ℝ E; let b := stdOrthonormalBasis ℝ E
  let e₁ : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm
  let e₂ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := b.repr.symm
  let φ : (Fin d → ℝ) ≃L[ℝ] E := e₁.trans e₂.toContinuousLinearEquiv
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmap : μ.map φ = stdGaussian E := by
    have hφ : (φ : (Fin d → ℝ) → E) = (e₂ : EuclideanSpace ℝ (Fin d) → E) ∘
        ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)) := rfl
    rw [hφ, ← Measure.map_map e₂.continuous.measurable (MeasurableEquiv.toLp 2 _).measurable,
      MeasurableEquiv.coe_toLp, map_pi_eq_stdGaussian, stdGaussian_map]
  let G : (Fin d → ℝ) → ℝ := F ∘ φ
  obtain ⟨A, hA⟩ := hsupp.exists_bound_of_continuous hF.continuous
  obtain ⟨B, hB⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous (hF.continuous_fderiv one_ne_zero)
  have hφ_single (i : Fin d) : φ (Pi.single i 1) = b i := by
    change b.repr.symm (EuclideanSpace.single i 1) = b i; rw [OrthonormalBasis.repr_symm_single]
  have hG_fderiv (x : Fin d → ℝ) (i : Fin d) :
      fderiv ℝ G x (Pi.single i 1) = ⟪gradient F (φ x), b i⟫_ℝ := by
    have hf := φ.comp_right_fderiv (𝕜 := ℝ) (f := F) (x := x)
    change (fderiv ℝ (F ∘ φ) x) (Pi.single i 1) = ⟪gradient F (φ x), b i⟫_ℝ
    rw [hf, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hφ_single,
      ← toDual_apply_apply, toDual_gradient]
  have hdG_bd_pt (x : Fin d → ℝ) (i : Fin d) : |fderiv ℝ G x (Pi.single i 1)| ≤ B := by
    rw [hG_fderiv]
    exact ((abs_real_inner_le_norm _ _).trans_eq
      (show ‖gradient F (φ x)‖ * ‖b i‖ = ‖fderiv ℝ F (φ x)‖ by
        rw [b.orthonormal.1 i, mul_one, norm_gradient_eq_norm_fderiv])).trans (hB (φ x))
  have hpoinc := Probability.variance_le_sum_integral_fderiv_sq_pi (hF.comp φ.contDiff)
    ⟨A, fun x ↦ by simpa [G, Real.norm_eq_abs] using hA (φ x)⟩ ⟨B, hdG_bd_pt⟩
  have hparseval (x : Fin d → ℝ) :
      ∑ i : Fin d, fderiv ℝ G x (Pi.single i 1) ^ 2 = ‖gradient F (φ x)‖ ^ 2 := by
    simp_rw [hG_fderiv]; simpa [sq, real_inner_comm (gradient F (φ x)),
      real_inner_self_eq_norm_sq] using b.sum_inner_mul_inner (gradient F (φ x)) (gradient F (φ x))
  have hint_i (i : Fin d) : Integrable (fun x ↦ fderiv ℝ G x (Pi.single i 1) ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) (B ^ 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdG_bd_pt x i) 2
  have hemb : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
  rw [← hmap, variance_map hF.continuous.aemeasurable φ.continuous.aemeasurable]
  refine hpoinc.trans ?_
  change (∑ i : Fin d, ∫ x, fderiv ℝ G x (Pi.single i 1) ^ 2 ∂μ) ≤ _
  rw [← integral_finsetSum _ fun i _ ↦ hint_i i, hemb.integral_map]
  simp_rw [hparseval]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_norm_of_ne_zero {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext w; simp [two_smul])
  have hsqrt : HasDerivAt Real.sqrt ((2 * ‖x‖)⁻¹) (‖x‖ ^ 2) := by
    simpa [Real.sqrt_sq hr.le] using Real.hasDerivAt_sqrt (pow_pos hr 2).ne'
  refine ((hsqrt.comp_hasFDerivAt x hsq).congr_of_eventuallyEq
    (Eventually.of_forall fun y : E ↦ (Real.sqrt_sq (norm_nonneg y)).symm)).congr_fderiv ?_
  ext w; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  field_simp [hr.ne']

omit [MeasurableSpace E] [BorelSpace E] in
/-- Gradient of a radial-angular product `x ↦ ψ ‖x‖ * f (‖x‖⁻¹ • x)` away from the origin. -/
private lemma gradient_radial_mul_angular {ψ : ℝ → ℝ} {f : E → ℝ} {x : E}
    (hx : x ≠ 0) (hψ : DifferentiableAt ℝ ψ ‖x‖) (hf : DifferentiableAt ℝ f (‖x‖⁻¹ • x)) :
    gradient (fun y : E ↦ ψ ‖y‖ * f (‖y‖⁻¹ • y)) x =
      (deriv ψ ‖x‖ * f (‖x‖⁻¹ • x)) • (‖x‖⁻¹ • x) +
        (ψ ‖x‖ * ‖x‖⁻¹) • tangentialGrad f (‖x‖⁻¹ • x) := by
  set r := ‖x‖; have hr : 0 < r := norm_pos_iff.mpr hx
  set θ : E := r⁻¹ • x; have hθ : ‖θ‖ = 1 := norm_smul_inv_norm hx
  have hnorm_fd : HasFDerivAt (fun y : E ↦ ‖y‖) (innerSL ℝ θ) x := hasFDerivAt_norm_of_ne_zero hx
  have hψ_fd : HasFDerivAt (fun y : E ↦ ψ ‖y‖) (deriv ψ r • innerSL ℝ θ) x :=
    (hψ.hasDerivAt.comp_hasFDerivAt x hnorm_fd).congr_fderiv (by ext w; simp)
  have hunit_fd : HasFDerivAt (fun y : E ↦ ‖y‖⁻¹ • y)
      (r⁻¹ • (ContinuousLinearMap.id ℝ E - (innerSL ℝ θ).smulRight θ)) x := by
    have hinv : HasFDerivAt (fun y : E ↦ ‖y‖⁻¹) ((-(r ^ 2)⁻¹) • innerSL ℝ θ) x :=
      (hasDerivAt_inv hr.ne').comp_hasFDerivAt x hnorm_fd
    refine (hinv.smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, smul_sub, id_eq]
    have hx_eq : x = r • θ := (smul_inv_smul₀ hr.ne' x).symm
    change r⁻¹ • w + (-(r ^ 2)⁻¹ * ⟪θ, w⟫_ℝ) • x = r⁻¹ • w - r⁻¹ • ⟪θ, w⟫_ℝ • θ
    rw [hx_eq, smul_smul,
      show -(r ^ 2)⁻¹ * ⟪θ, w⟫_ℝ * r = -(r⁻¹ * ⟪θ, w⟫_ℝ) by field_simp [hr.ne'],
      neg_smul, mul_smul, ← sub_eq_add_neg]
  have hf_fd : HasFDerivAt (fun y : E ↦ f (‖y‖⁻¹ • y))
      (innerSL ℝ (r⁻¹ • tangentialGrad f θ)) x := by
    refine (HasFDerivAt.comp (f := fun y : E ↦ ‖y‖⁻¹ • y) x hf.hasFDerivAt hunit_fd).congr_fderiv ?_
    ext w
    have hgrad : ∀ z : E, fderiv ℝ f θ z = ⟪gradient f θ, z⟫_ℝ := fun z ↦ by
      rw [← toDual_apply_apply, toDual_gradient]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      map_smul, map_sub, smul_eq_mul, hgrad, tangentialGrad_of_norm_eq_one f hθ,
      inner_sub_right, real_inner_smul_right]; ring
  have hprod : HasGradientAt (fun y : E ↦ ψ ‖y‖ * f (‖y‖⁻¹ • y))
      ((deriv ψ r * f θ) • θ + (ψ r * r⁻¹) • tangentialGrad f θ) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hψ_fd.mul hf_fd).congr_fderiv ?_
    ext w; simp only [toDual_apply_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_add_left, real_inner_smul_left]; ring
  exact hprod.gradient

private lemma integrableOn_pow_mul_exp_half_sq (m : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ m * Real.exp (-r ^ 2 / 2)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by positivity) (s := (m : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) m])).congr_fun
      (fun r _ ↦ by dsimp only; rw [Real.rpow_natCast]; ring_nf) measurableSet_Ioi

private lemma gaussian_radial_moment_succ {d : ℕ} (hd : 1 ≤ d) :
    (∫ r in Ioi (0 : ℝ), r ^ (d + 1) * Real.exp (-r ^ 2 / 2)) =
      (d : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-r ^ 2 / 2) := by
  let Φ : ℝ → ℝ := fun r ↦ -(r ^ d * Real.exp (-r ^ 2 / 2))
  let Φ' : ℝ → ℝ := fun r ↦
    r ^ (d + 1) * Real.exp (-r ^ 2 / 2) - (d : ℝ) * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2))
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt Φ (Φ' r) r := fun r _ ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-r) r :=
      (((hasDerivAt_pow 2 r).neg).div_const (2 : ℝ)).congr_deriv (by ring)
    refine ((hasDerivAt_pow d r).mul (by simpa [mul_comm] using hq.exp)).neg.congr_deriv ?_
    have hpow : r ^ d * r = r ^ (d + 1) := by rw [← pow_succ]
    simp only [Φ']; linear_combination -Real.exp (-r ^ 2 / 2) * hpow
  have hΦ'_int : IntegrableOn Φ' (Ioi 0) := (integrableOn_pow_mul_exp_half_sq (d + 1)).sub
    ((integrableOn_pow_mul_exp_half_sq (d - 1)).const_mul (d : ℝ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous Φ).continuousWithinAt
    hderiv hΦ'_int (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hΦ'_int
      (integrableOn_pow_mul_exp_half_sq d).neg)
  rw [show Φ 0 = 0 by simp [Φ, zero_pow (by omega : d ≠ 0)], sub_zero,
    integral_sub (integrableOn_pow_mul_exp_half_sq (d + 1))
      ((integrableOn_pow_mul_exp_half_sq (d - 1)).const_mul (d : ℝ)), integral_const_mul] at hftc
  linarith

private lemma gaussian_radial_moment_pos (m : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-r ^ 2 / 2) := by
  have hint := integrableOn_pow_mul_exp_half_sq m
  have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := fun _ hr ↦ zero_lt_one.trans hr.1
  have h1 : ∫ _ in Ioo (1 : ℝ) 2, Real.exp (-2) ≤
      ∫ r in Ioo (1 : ℝ) 2, r ^ m * Real.exp (-r ^ 2 / 2) :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Ioo
      fun r hr ↦ by
        simpa using mul_le_mul (one_le_pow₀ hr.1.le) (Real.exp_le_exp.mpr
          (by nlinarith [hr.1, hr.2])) (Real.exp_pos _).le (pow_nonneg (by linarith [hr.1]) m)
  have h2 := setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by positivity)
    hsub.eventuallySubset
  have hpos : 0 < ∫ _ in Ioo (1 : ℝ) 2, Real.exp (-2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1), smul_eq_mul]; positivity
  exact hpos.trans_le (h1.trans h2)

private lemma exists_abs_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ)))
      fun t ht ↦ by
        rw [mem_Icc]; by_contra hnot; rcases not_and_or.mp hnot with hlt | hgt <;> push Not at *
        · exact ht (by rw [(EventuallyEq.symm (Eventually.mono (gt_mem_nhds hlt) fun _ hs ↦
            (Real.smoothTransition.zero_of_nonpos hs.le).symm)).deriv_eq]; simp)
        · exact ht (by rw [(EventuallyEq.symm (Eventually.mono (lt_mem_nhds hgt) fun _ hs ↦
            (Real.smoothTransition.one_of_one_le hs.le).symm)).deriv_eq]; simp)
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous
    ((Real.smoothTransition.contDiff (n := (1 : ℕ))).continuous_deriv le_rfl)
  exact ⟨max 0 C, le_max_left 0 C, fun t ↦
    le_trans (by simpa only [Real.norm_eq_abs] using hC t) (le_max_right 0 C)⟩

/-- **Sharp Lichnerowicz–Obata Poincaré Inequality on the Unit Sphere.**
For any finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` and
any `C¹` function `f : E → ℝ` with zero integral on `Metric.sphere (0 : E) 1` against
`μHE[d - 1]`,
`((d : ℝ) - 1) * ∫_{S^{d-1}} f(θ)² dμHE[d - 1] ≤ ∫_{S^{d-1}} ‖tangentialGrad f θ‖² dμHE[d - 1]`. -/
theorem sphere_poincare_tangentialGrad {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hmean : ∫ θ in sphere (0 : E) 1, f θ ∂μHE[finrank ℝ E - 1] = 0) :
    ((finrank ℝ E : ℝ) - 1) * ∫ θ in sphere (0 : E) 1, f θ ^ 2 ∂μHE[finrank ℝ E - 1] ≤
      ∫ θ in sphere (0 : E) 1, ‖tangentialGrad f θ‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  set d := finrank ℝ E
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [sphere_eq_empty_of_subsingleton one_ne_zero]; simp
  have hd : 1 ≤ d := Module.finrank_pos
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let uk : ℕ → ℝ → ℝ := fun k r ↦ Real.smoothTransition (2 * a k * r - 1)
  let vk : ℕ → ℝ → ℝ := fun k r ↦ Real.smoothTransition (a k + 1 - r)
  let ηk : ℕ → ℝ → ℝ := fun k r ↦ uk k r * vk k r
  let ψk : ℕ → ℝ → ℝ := fun k r ↦ r * ηk k r
  let Fk : ℕ → E → ℝ := fun k x ↦ ψk k ‖x‖ * f (‖x‖⁻¹ • x)
  have ha_pos (k : ℕ) : 0 < a k := by positivity
  have hη_smooth (k : ℕ) : ContDiff ℝ ∞ (ηk k) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hψ_smooth (k : ℕ) : ContDiff ℝ ∞ (ψk k) := contDiff_id.mul (hη_smooth k)
  have hFk_zero_ball (k : ℕ) {x : E} (hx : ‖x‖ ≤ (2 * a k)⁻¹) : Fk k x = 0 := by
    have hle : 2 * a k * ‖x‖ - 1 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * a k)
      rw [mul_inv_cancel₀ (by positivity)] at this; linarith
    simp [Fk, ψk, ηk, uk, Real.smoothTransition.zero_of_nonpos hle]
  have hFk_contDiff (k : ℕ) : ContDiff ℝ 1 (Fk k) := by
    rw [contDiff_iff_contDiffAt]; intro x
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E) (inv_pos.mpr (by positivity : 0 < 2 * a k))]
        with y hy using hFk_zero_ball k (mem_ball_zero_iff.mp hy).le
    · have hn : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖) x := contDiffAt_norm ℝ hx
      exact (((hψ_smooth k).of_le (by simp)).contDiffAt.comp x hn).mul
        (hf.contDiffAt.comp x ((hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id))
  have hFk_supp (k : ℕ) : HasCompactSupport (Fk k) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (a k + 1))
      fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
    have hv0 : vk k ‖x‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    exact hx (by simp [Fk, ψk, ηk, hv0])
  let cG : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2); have hcG_pos : 0 < cG := by positivity
  let w : ℝ → ℝ := fun r ↦ r ^ (d - 1) * Real.exp (-r ^ 2 / 2)
  have hpolar_gauss {H : E → ℝ} (hH : Continuous H) (hHc : HasCompactSupport H) :
      ∫ x, H x ∂(stdGaussian E) = cG * ∫ r in Ioi (0 : ℝ),
        w r * ∫ θ in sphere (0 : E) 1, H (r • θ) ∂μHE[d - 1] := by
    let ρ : E → ℝ := fun x ↦ cG * Real.exp (-‖x‖ ^ 2 / 2)
    have hd_eq : stdGaussian E = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x) := by
      simpa only [ρ, cG, d] using Probability.stdGaussian_eq_withDensity_norm E
    have hsmul : (fun x : E ↦ Real.toNNReal (ρ x) • H x) = fun x ↦ ρ x * H x := funext fun x ↦ by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul]
    rw [hd_eq, show (fun x : E ↦ ENNReal.ofReal (ρ x)) = fun x ↦ (Real.toNNReal (ρ x) : ℝ≥0∞) from
        funext fun _ ↦ rfl,
      integral_withDensity_eq_integral_smul (by fun_prop : Measurable ρ).real_toNNReal, hsmul]
    have hint : Integrable (fun x : E ↦ ρ x * H x) volume :=
      ((by fun_prop : Continuous ρ).mul hH).integrable_of_hasCompactSupport
        (hHc.mono' fun x hx ↦ by_contra fun hn ↦ hx (by simp [image_eq_zero_of_notMem_tsupport hn]))
    rw [integral_eq_integral_Ioi_setIntegral_sphere (0 : E) hint, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (d - 1) (0 : E) hr, smul_eq_mul,
      show ∫ θ in sphere (0 : E) 1, ρ (0 + r • θ) * H (0 + r • θ) ∂μHE[d - 1] =
          (cG * Real.exp (-r ^ 2 / 2)) * ∫ θ in sphere (0 : E) 1, H (r • θ) ∂μHE[d - 1] by
        rw [← integral_const_mul]; exact setIntegral_congr_fun isClosed_sphere.measurableSet
          fun θ hθ ↦ by simp only [ρ, zero_add, norm_smul, Real.norm_of_nonneg hr.le,
            mem_sphere_zero_iff_norm.mp hθ, mul_one] ]
    ring
  set If2 : ℝ := ∫ θ in sphere (0 : E) 1, f θ ^ 2 ∂μHE[d - 1]
  set Ig2 : ℝ := ∫ θ in sphere (0 : E) 1, ‖tangentialGrad f θ‖ ^ 2 ∂μHE[d - 1]
  have hf2_int : IntegrableOn (fun θ ↦ f θ ^ 2) (sphere (0 : E) 1) μHE[d - 1] :=
    integrableOn_sphere_zero_one_of_continuousOn (hf.continuous.pow 2).continuousOn
  have hg2_int : IntegrableOn (fun θ ↦ ‖tangentialGrad f θ‖ ^ 2) (sphere (0 : E) 1) μHE[d - 1] := by
    refine integrableOn_sphere_zero_one_of_continuousOn ?_
    have hunit : ContinuousOn (fun θ : E ↦ ‖θ‖⁻¹ • θ) (sphere (0 : E) 1) :=
      (ContinuousOn.inv₀ continuous_norm.continuousOn fun θ hθ h0 ↦ by
        have h1 := mem_sphere_zero_iff_norm.mp hθ; rw [h0] at h1; exact zero_ne_one h1).smul
        continuousOn_id
    have hgrad : ContinuousOn (gradient f) (sphere (0 : E) 1) :=
      (hf.continuous_gradient one_ne_zero).continuousOn
    exact (hgrad.sub ((hgrad.inner hunit).smul hunit)).norm.pow 2
  have hη_bd (k : ℕ) (r : ℝ) : 0 ≤ ηk k r ∧ ηk k r ≤ 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  obtain ⟨Cst, hCst_nn, hCst⟩ := exists_abs_deriv_smoothTransition_le
  let bnd : ℝ → ℝ := fun r ↦
    2 * (1 + 2 * Cst) ^ 2 * (r ^ (d - 1) * Real.exp (-r ^ 2 / 2)) +
      2 * Cst ^ 2 * (r ^ (d + 1) * Real.exp (-r ^ 2 / 2))
  have hbnd_int : IntegrableOn bnd (Ioi 0) :=
    ((integrableOn_pow_mul_exp_half_sq (d - 1)).const_mul _).add
      ((integrableOn_pow_mul_exp_half_sq (d + 1)).const_mul _)
  have hst_diff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero
  have hderiv_ψ_sq_w_le (k : ℕ) {r : ℝ} (hr : 0 < r) :
      ‖(deriv (ψk k) r) ^ 2 * w r‖ ≤ bnd r := by
    have hdu : HasDerivAt (uk k) (2 * a k * deriv Real.smoothTransition (2 * a k * r - 1)) r :=
      ((hst_diff _).hasDerivAt.comp r (by simpa using
        ((hasDerivAt_id r).const_mul (2 * a k)).sub_const 1)).congr_deriv (by ring)
    have hdv : HasDerivAt (vk k) (-deriv Real.smoothTransition (a k + 1 - r)) r :=
      ((hst_diff _).hasDerivAt.comp r
        (by simpa using (hasDerivAt_id r).const_sub (a k + 1))).congr_deriv (by ring)
    have hdψ : HasDerivAt (ψk k)
        (1 * ηk k r + r * (2 * a k * deriv Real.smoothTransition (2 * a k * r - 1) * vk k r +
          uk k r * (-deriv Real.smoothTransition (a k + 1 - r)))) r :=
      (hasDerivAt_id r).mul (hdu.mul hdv)
    have hv_nn := Real.smoothTransition.nonneg (a k + 1 - r)
    have hruk : |r * (2 * a k * deriv Real.smoothTransition (2 * a k * r - 1) * vk k r)| ≤
        2 * Cst := by
      by_cases hsmall : a k * r ≤ 1
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (by positivity : 0 < 2 * a k),
          abs_of_nonneg hv_nn]
        have h1 : r * (2 * a k * |deriv Real.smoothTransition (2 * a k * r - 1)| * vk k r) =
            2 * (a k * r) * (|deriv Real.smoothTransition (2 * a k * r - 1)| * vk k r) := by ring
        have h2 : |deriv Real.smoothTransition (2 * a k * r - 1)| * vk k r ≤ Cst * 1 :=
          mul_le_mul (hCst _) (Real.smoothTransition.le_one _) hv_nn hCst_nn
        rw [h1]
        nlinarith [mul_nonneg (abs_nonneg (deriv Real.smoothTransition (2 * a k * r - 1))) hv_nn]
      · push Not at hsmall
        have hev : Real.smoothTransition =ᶠ[𝓝 (2 * a k * r - 1)] fun _ ↦ (1 : ℝ) := by
          filter_upwards [lt_mem_nhds (by linarith : (1 : ℝ) < 2 * a k * r - 1)] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq]; simp [hCst_nn]
    have hrvk : |r * (uk k r * (-deriv Real.smoothTransition (a k + 1 - r)))| ≤ Cst * r := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hr,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      have h1 : uk k r * |deriv Real.smoothTransition (a k + 1 - r)| ≤ 1 * Cst :=
        mul_le_mul (Real.smoothTransition.le_one _) (hCst _) (abs_nonneg _) zero_le_one
      nlinarith
    have hb : |deriv (ψk k) r| ≤ (1 + 2 * Cst) + Cst * r := by
      rw [hdψ.deriv, one_mul, mul_add]
      have h1 := abs_add_le (ηk k r)
        (r * (2 * a k * deriv Real.smoothTransition (2 * a k * r - 1) * vk k r) +
          r * (uk k r * (-deriv Real.smoothTransition (a k + 1 - r))))
      have h2 := abs_add_le
        (r * (2 * a k * deriv Real.smoothTransition (2 * a k * r - 1) * vk k r))
        (r * (uk k r * (-deriv Real.smoothTransition (a k + 1 - r))))
      rw [abs_of_nonneg (hη_bd k r).1] at h1; linarith [(hη_bd k r).2]
    have hw_nn : 0 ≤ w r := by dsimp only [w]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
    have hsq : (deriv (ψk k) r) ^ 2 ≤ 2 * (1 + 2 * Cst) ^ 2 + 2 * Cst ^ 2 * r ^ 2 := by
      have h1 : (deriv (ψk k) r) ^ 2 ≤ ((1 + 2 * Cst) + Cst * r) ^ 2 :=
        sq_abs (deriv (ψk k) r) ▸ pow_le_pow_left₀ (abs_nonneg _) hb 2
      nlinarith [sq_nonneg ((1 + 2 * Cst) - Cst * r)]
    have hpow : r ^ 2 * r ^ (d - 1) = r ^ (d + 1) := by rw [← pow_add]; congr 1; omega
    exact (mul_le_mul_of_nonneg_right hsq hw_nn).trans_eq
      (by dsimp only [w, bnd]; linear_combination 2 * Cst ^ 2 * Real.exp (-r ^ 2 / 2) * hpow)
  have hη_sq_w_le (k : ℕ) {r : ℝ} (_ : 0 < r) : ‖(ηk k r) ^ 2 * w r‖ ≤ w r := by
    have hw_nn : 0 ≤ w r := by dsimp only [w]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
    exact mul_le_of_le_one_left hw_nn (pow_le_one₀ (hη_bd k r).1 (hη_bd k r).2)
  have hdψ_meas (k : ℕ) :
      AEStronglyMeasurable (fun r ↦ (deriv (ψk k) r) ^ 2 * w r) (volume.restrict (Ioi 0)) :=
    (((((hψ_smooth k).of_le (m := (1 : ℕ)) (by simp)).continuous_deriv le_rfl).pow 2).mul
      (by fun_prop : Continuous w)).aestronglyMeasurable
  have hη_meas (k : ℕ) :
      AEStronglyMeasurable (fun r ↦ (ηk k r) ^ 2 * w r) (volume.restrict (Ioi 0)) :=
    (((hη_smooth k).continuous.pow 2).mul (by fun_prop : Continuous w)).aestronglyMeasurable
  have hstep_k (k : ℕ) :
      (∫ r in Ioi (0 : ℝ), (ψk k r) ^ 2 * w r) * If2 ≤
        (∫ r in Ioi (0 : ℝ), (deriv (ψk k) r) ^ 2 * w r) * If2 +
          (∫ r in Ioi (0 : ℝ), (ηk k r) ^ 2 * w r) * Ig2 := by
    have hmean_Fk : ∫ x, Fk k x ∂(stdGaussian E) = 0 := by
      rw [hpolar_gauss (hFk_contDiff k).continuous (hFk_supp k)]
      have hzero : ∀ r ∈ Ioi (0 : ℝ), w r * ∫ θ in sphere (0 : E) 1, Fk k (r • θ) ∂μHE[d - 1] =
          0 := fun r (hr : 0 < r) ↦ by
        have hs : ∫ θ in sphere (0 : E) 1, Fk k (r • θ) ∂μHE[d - 1] =
            ψk k r * ∫ θ in sphere (0 : E) 1, f θ ∂μHE[d - 1] := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun isClosed_sphere.measurableSet fun θ hθ ↦ by
            simp [Fk, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hθ,
              inv_smul_smul₀ hr.ne']
        rw [hs, hmean, mul_zero, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, mul_zero]
    have hlhs : ∫ x, Fk k x ^ 2 ∂(stdGaussian E) =
        cG * ((∫ r in Ioi (0 : ℝ), (ψk k r) ^ 2 * w r) * If2) := by
      rw [hpolar_gauss (H := fun x : E ↦ Fk k x ^ 2) ((hFk_contDiff k).continuous.pow 2)
        ((hFk_supp k).mono' fun x hx ↦
          by_contra fun hn ↦ hx (by simp [image_eq_zero_of_notMem_tsupport hn])),
        ← integral_mul_const]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hs : ∫ θ in sphere (0 : E) 1, Fk k (r • θ) ^ 2 ∂μHE[d - 1] = (ψk k r) ^ 2 * If2 := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun isClosed_sphere.measurableSet fun θ hθ ↦ by
          simp only [Fk, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hθ,
            mul_one, inv_smul_smul₀ hr.ne', mul_pow]
      rw [hs]; ring
    have hrhs_int1 : IntegrableOn (fun r : ℝ ↦ (deriv (ψk k) r) ^ 2 * w r) (Ioi 0) :=
      hbnd_int.mono' (hdψ_meas k)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦ hderiv_ψ_sq_w_le k hr)
    have hrhs_int2 : IntegrableOn (fun r : ℝ ↦ (ηk k r) ^ 2 * w r) (Ioi 0) :=
      (integrableOn_pow_mul_exp_half_sq (d - 1)).mono' (hη_meas k)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦ hη_sq_w_le k hr)
    have hrhs : ∫ x, ‖gradient (Fk k) x‖ ^ 2 ∂(stdGaussian E) =
        cG * ((∫ r in Ioi (0 : ℝ), (deriv (ψk k) r) ^ 2 * w r) * If2 +
          (∫ r in Ioi (0 : ℝ), (ηk k r) ^ 2 * w r) * Ig2) := by
      rw [hpolar_gauss (H := fun x : E ↦ ‖gradient (Fk k) x‖ ^ 2)
        (((hFk_contDiff k).continuous_gradient one_ne_zero).norm.pow 2)
        ((hFk_supp k).gradient.mono' fun x hx ↦
          by_contra fun hn ↦ hx (by simp [image_eq_zero_of_notMem_tsupport hn]))]
      congr 1
      have hcongr_r : ∀ r ∈ Ioi (0 : ℝ),
          w r * ∫ θ in sphere (0 : E) 1, ‖gradient (Fk k) (r • θ)‖ ^ 2 ∂μHE[d - 1] =
            ((deriv (ψk k) r) ^ 2 * w r) * If2 + ((ηk k r) ^ 2 * w r) * Ig2 := fun r hr ↦ by
        have hpt : ∀ θ ∈ sphere (0 : E) 1, ‖gradient (Fk k) (r • θ)‖ ^ 2 =
            (deriv (ψk k) r) ^ 2 * f θ ^ 2 + (ηk k r) ^ 2 * ‖tangentialGrad f θ‖ ^ 2 := by
          intro θ hθ
          have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ
          have hθ0 : θ ≠ 0 := by rintro rfl; simp at hθ1
          have hg := gradient_radial_mul_angular (ψ := ψk k) (smul_ne_zero hr.ne' hθ0)
            ((((hψ_smooth k).of_le (m := (1 : ℕ)) (by simp)).differentiable one_ne_zero) _)
            (hf.differentiable one_ne_zero _)
          change ‖gradient (fun y : E ↦ ψk k ‖y‖ * f (‖y‖⁻¹ • y)) (r • θ)‖ ^ 2 = _
          rw [hg, show ‖r • θ‖ = r by simp [norm_smul, Real.norm_of_nonneg hr.le, hθ1],
            inv_smul_smul₀ hr.ne',
            show ψk k r * r⁻¹ = ηk k r by dsimp only [ψk]; field_simp [hr.ne'],
            norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
            inner_self_tangentialGrad, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, hθ1, mul_one, mul_pow, mul_pow, sq_abs, sq_abs]
          dsimp only [ηk]; ring
        rw [setIntegral_congr_fun isClosed_sphere.measurableSet hpt,
          integral_add (hf2_int.const_mul _) (hg2_int.const_mul _),
          integral_const_mul, integral_const_mul]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_r,
        integral_add (hrhs_int1.mul_const _) (hrhs_int2.mul_const _),
        integral_mul_const, integral_mul_const]
    have hpoinc := variance_le_integral_norm_gradient_sq_stdGaussian (hFk_contDiff k) (hFk_supp k)
    rw [variance_eq_sub ((hFk_contDiff k).continuous.memLp_of_hasCompactSupport (hFk_supp k)),
      hmean_Fk, zero_pow two_ne_zero, sub_zero] at hpoinc
    change ∫ x, Fk k x ^ 2 ∂stdGaussian E ≤ _ at hpoinc
    rw [hlhs, hrhs] at hpoinc; exact le_of_mul_le_mul_left hpoinc hcG_pos
  have hev_one {r : ℝ} (hr : 0 < r) :
      ∀ᶠ k : ℕ in atTop, ηk k r = 1 ∧ ψk k r = r ∧ deriv (ψk k) r = 1 := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max (2 / r) (r + 1)))] with k hk
    have hk_real : max (2 / r) (r + 1) ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have hak1 : 2 / r ≤ a k := by linarith [le_max_left (2 / r) (r + 1)]
    have hak2 : r + 1 ≤ a k := by linarith [le_max_right (2 / r) (r + 1)]
    have hloc : ψk k =ᶠ[𝓝 r] id := by
      filter_upwards [Ioo_mem_nhds (half_lt_self hr) (lt_add_one r)] with s hs
      have hu1 : 1 ≤ 2 * a k * s - 1 := by
        have h1 : 2 ≤ a k * r := (div_le_iff₀ hr).mp hak1; nlinarith [hs.1, ha_pos k]
      simp [ψk, ηk, uk, vk, Real.smoothTransition.one_of_one_le hu1,
        Real.smoothTransition.one_of_one_le (by linarith [hs.2] : 1 ≤ a k + 1 - s)]
    have hu1_r : 1 ≤ 2 * a k * r - 1 := by
      have h1 : 2 ≤ a k * r := (div_le_iff₀ hr).mp hak1; linarith
    exact ⟨by simp [ηk, uk, vk, Real.smoothTransition.one_of_one_le hu1_r,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ a k + 1 - r)],
      hloc.self_of_nhds, by rw [hloc.deriv_eq, deriv_id]⟩
  have hlim_ψ : Tendsto (fun k ↦ ∫ r in Ioi (0 : ℝ), (ψk k r) ^ 2 * w r) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), r ^ (d + 1) * Real.exp (-r ^ 2 / 2))) := by
    have hpow (r : ℝ) : r ^ 2 * w r = r ^ (d + 1) * Real.exp (-r ^ 2 / 2) := by
      dsimp only [w]
      have hp : r ^ 2 * r ^ (d - 1) = r ^ (d + 1) := by rw [← pow_add]; congr 1; omega
      linear_combination Real.exp (-r ^ 2 / 2) * hp
    refine tendsto_integral_of_dominated_convergence
      (fun r ↦ r ^ (d + 1) * Real.exp (-r ^ 2 / 2))
      (fun k ↦ (((hψ_smooth k).continuous.pow 2).mul
        (by fun_prop : Continuous w)).aestronglyMeasurable)
      (integrableOn_pow_mul_exp_half_sq (d + 1))
      (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
    · have hw_nn : 0 ≤ w r := by dsimp only [w]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
      exact (show (ψk k r) ^ 2 * w r = (ηk k r) ^ 2 * (r ^ 2 * w r) by
        dsimp only [ψk]; ring).trans_le
        ((mul_le_mul_of_nonneg_right (pow_le_one₀ (hη_bd k r).1 (hη_bd k r).2)
          (mul_nonneg (sq_nonneg r) hw_nn)).trans_eq (by rw [one_mul, hpow r]))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_one hr] with k hk; rw [hk.2.1, hpow r]
  have hlim_dψ : Tendsto (fun k ↦ ∫ r in Ioi (0 : ℝ), (deriv (ψk k) r) ^ 2 * w r) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), w r)) :=
    tendsto_integral_of_dominated_convergence bnd hdψ_meas hbnd_int
      (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦ hderiv_ψ_sq_w_le k hr)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
        tendsto_const_nhds.congr' (by filter_upwards [hev_one hr] with k hk; simp [hk.2.2]))
  have hlim_η : Tendsto (fun k ↦ ∫ r in Ioi (0 : ℝ), (ηk k r) ^ 2 * w r) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), w r)) :=
    tendsto_integral_of_dominated_convergence w hη_meas (integrableOn_pow_mul_exp_half_sq (d - 1))
      (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦ hη_sq_w_le k hr)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦
        tendsto_const_nhds.congr' (by filter_upwards [hev_one hr] with k hk; simp [hk.1]))
  have hlim := le_of_tendsto_of_tendsto' (hlim_ψ.mul_const If2)
    ((hlim_dψ.mul_const If2).add (hlim_η.mul_const Ig2)) hstep_k
  dsimp only [w] at hlim; rw [gaussian_radial_moment_succ hd] at hlim
  set J := ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-r ^ 2 / 2)
  exact le_of_mul_le_mul_left (by linarith : J * (((d : ℝ) - 1) * If2) ≤ J * Ig2)
    (gaussian_radial_moment_pos (d - 1))

private lemma volume_toSphere_eq_smul_uniformSphereMeasure [Nontrivial E] :
    (volume : Measure E).toSphere =
      (volume : Measure E).toSphere univ • Probability.uniformSphereMeasure E := by
  rw [Probability.uniformSphereMeasure_def, smul_smul,
    ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _), one_smul]

private lemma volume_toSphere_univ_toReal :
    ((volume : Measure E).toSphere univ).toReal = μHE[finrank ℝ E - 1].real (sphere (0 : E) 1) := by
  rw [measureReal_def, ← Measure.restrict_apply_univ (s := sphere (0 : E) 1),
    euclideanHausdorffMeasure_restrict_sphere,
    Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ]

/-- Every linear form `θ ↦ ⟪v, θ⟫_ℝ` has zero integral over `Metric.sphere (0 : E) 1` against
`μHE[Module.finrank ℝ E - 1]`. -/
theorem setIntegral_sphere_inner_left_eq_zero (v : E) :
    ∫ θ in sphere (0 : E) 1, ⟪v, θ⟫_ℝ ∂μHE[finrank ℝ E - 1] = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [sphere_eq_empty_of_subsingleton one_ne_zero]; simp
  rw [euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map,
    volume_toSphere_eq_smul_uniformSphereMeasure, integral_smul_measure,
    integral_inner ((Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
    Probability.integral_coe_uniformSphereMeasure, inner_zero_right, smul_zero]

/-- Second moment of a linear form on `Metric.sphere (0 : E) 1`:
`∫_{S^{d-1}} ⟪v, θ⟫² dμHE[d - 1] = (μHE[d - 1].real (S^{d-1}) / d) * ‖v‖²`. -/
theorem setIntegral_sphere_inner_left_sq (v : E) :
    ∫ θ in sphere (0 : E) 1, ⟪v, θ⟫_ℝ ^ 2 ∂μHE[finrank ℝ E - 1] =
      (μHE[finrank ℝ E - 1].real (sphere (0 : E) 1) / (finrank ℝ E : ℝ)) * ‖v‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [sphere_eq_empty_of_subsingleton one_ne_zero, Subsingleton.elim v 0]; simp
  rw [euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map,
    volume_toSphere_eq_smul_uniformSphereMeasure, integral_smul_measure, smul_eq_mul,
    volume_toSphere_univ_toReal]
  have hsq : (fun x : sphere (0 : E) 1 ↦ ⟪v, (x : E)⟫_ℝ ^ 2) =
      fun x : sphere (0 : E) 1 ↦ ⟪v, (x : E)⟫_ℝ * ⟪v, (x : E)⟫_ℝ := funext fun _ ↦ by ring
  rw [hsq, Probability.integral_inner_mul_inner_uniformSphereMeasure, real_inner_self_eq_norm_sq]
  ring

/-- **Equality in the Sphere Poincaré Inequality for Linear Forms.**
Every linear form `x ↦ ⟪v, x⟫_ℝ` has zero spherical integral and attains exact equality in
`TauCeti.sphere_poincare_tangentialGrad`: the first nonzero Laplace–Beltrami eigenspace on
`S^{d-1}` consists of restrictions of linear forms, with eigenvalue `d - 1`. -/
theorem sphere_poincare_tangentialGrad_linear_eq (v : E) :
    (∫ θ in sphere (0 : E) 1, ⟪v, θ⟫_ℝ ∂μHE[finrank ℝ E - 1] = 0) ∧
      ((finrank ℝ E : ℝ) - 1) *
          (∫ θ in sphere (0 : E) 1, ⟪v, θ⟫_ℝ ^ 2 ∂μHE[finrank ℝ E - 1]) =
        ∫ θ in sphere (0 : E) 1,
          ‖tangentialGrad (fun x : E ↦ ⟪v, x⟫_ℝ) θ‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  refine ⟨setIntegral_sphere_inner_left_eq_zero v, ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [sphere_eq_empty_of_subsingleton one_ne_zero]; simp
  set d := finrank ℝ E; have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hpt : ∀ θ ∈ sphere (0 : E) 1,
      ‖tangentialGrad (fun x : E ↦ ⟪v, x⟫_ℝ) θ‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, θ⟫_ℝ ^ 2 := fun θ hθ ↦ by
    have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ
    rw [tangentialGrad_inner_left, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, hθ1, inv_one, one_smul, hθ1, mul_one, sq_abs]; ring
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet hpt,
    integral_sub (integrableOn_sphere_zero_one_of_continuousOn
      (continuousOn_const : ContinuousOn (fun _ : E ↦ ‖v‖ ^ 2) _))
      (integrableOn_sphere_zero_one_of_continuousOn
        (by fun_prop : Continuous fun θ : E ↦ ⟪v, θ⟫_ℝ ^ 2).continuousOn),
    setIntegral_const, smul_eq_mul, setIntegral_sphere_inner_left_sq]
  dsimp only [d] at hd_ne ⊢; field_simp [hd_ne]

/-- **Rescaled Sphere Poincaré Inequality on `Metric.sphere (0 : E) r` (`0 < r`).**
For any `C¹` function `u : E → ℝ` with zero integral over `Metric.sphere (0 : E) r` against
`μHE[Module.finrank ℝ E - 1]`,
`(((d : ℝ) - 1) / r ^ 2) * ∫_{S_r} u² dμHE[d - 1] ≤ ∫_{S_r} ‖tangentialGrad u‖² dμHE[d - 1]`. -/
theorem sphere_poincare_tangentialGrad_radius {r : ℝ} (hr : 0 < r) {u : E → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hmean : ∫ y in sphere (0 : E) r, u y ∂μHE[finrank ℝ E - 1] = 0) :
    (((finrank ℝ E : ℝ) - 1) / r ^ 2) *
        (∫ y in sphere (0 : E) r, u y ^ 2 ∂μHE[finrank ℝ E - 1]) ≤
      ∫ y in sphere (0 : E) r, ‖tangentialGrad u y‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  set d := finrank ℝ E; let g : E → ℝ := fun θ ↦ u (r • θ)
  have hmean_g : ∫ θ in sphere (0 : E) 1, g θ ∂μHE[d - 1] = 0 := by
    rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (d - 1) (0 : E) hr, smul_eq_mul]
      at hmean
    simpa [g] using (mul_eq_zero.mp hmean).resolve_left (pow_ne_zero _ hr.ne')
  have hunit := sphere_poincare_tangentialGrad (hu.comp (contDiff_const.smul contDiff_id)) hmean_g
  have hlhs : ∫ y in sphere (0 : E) r, u y ^ 2 ∂μHE[d - 1] =
      r ^ (d - 1) * ∫ θ in sphere (0 : E) 1, g θ ^ 2 ∂μHE[d - 1] := by
    rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (d - 1) (0 : E) hr, smul_eq_mul]
    simp [g]
  have hrhs : ∫ y in sphere (0 : E) r, ‖tangentialGrad u y‖ ^ 2 ∂μHE[d - 1] =
      (r ^ (d - 1) / r ^ 2) * ∫ θ in sphere (0 : E) 1, ‖tangentialGrad g θ‖ ^ 2 ∂μHE[d - 1] := by
    rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (d - 1) (0 : E) hr, smul_eq_mul]
    have hpt : ∀ θ ∈ sphere (0 : E) 1,
        ‖tangentialGrad u (0 + r • θ)‖ ^ 2 = r⁻¹ ^ 2 * ‖tangentialGrad g θ‖ ^ 2 := fun θ _ ↦ by
      change ‖tangentialGrad u (0 + r • θ)‖ ^ 2 =
        r⁻¹ ^ 2 * ‖tangentialGrad (fun y ↦ u (r • y)) θ‖ ^ 2
      rw [zero_add, tangentialGrad_comp_smul_of_pos hr u θ, norm_smul, Real.norm_of_nonneg hr.le,
        mul_pow]; field_simp [hr.ne']
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hpt, integral_const_mul]
    field_simp [hr.ne']
  rw [hlhs, hrhs, show (((d : ℝ) - 1) / r ^ 2) * (r ^ (d - 1) *
        ∫ θ in sphere (0 : E) 1, g θ ^ 2 ∂μHE[d - 1]) =
      (r ^ (d - 1) / r ^ 2) * (((d : ℝ) - 1) * ∫ θ in sphere (0 : E) 1, g θ ^ 2 ∂μHE[d - 1]) by
      ring]
  exact mul_le_mul_of_nonneg_left hunit (by positivity)

end SpherePoincare

/-! ### 3. Polar spherical mean, angular remainder, and weighted Robin energy -/

section PolarSphericalMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- **Origin-centered radial spherical mean.** For `u : E → ℝ` and `r : ℝ`,
`polarSphericalMean u r` is the average of `θ ↦ u (r • θ)` over the unit sphere
`Metric.sphere (0 : E) 1` against `μHE[Module.finrank ℝ E - 1]`. -/
def polarSphericalMean (u : E → ℝ) (r : ℝ) : ℝ :=
  ⨍ θ in sphere (0 : E) 1, u (r • θ) ∂μHE[finrank ℝ E - 1]

omit [FiniteDimensional ℝ E] in
/-- Unfolding identity for `TauCeti.polarSphericalMean`. -/
theorem polarSphericalMean_def (u : E → ℝ) (r : ℝ) :
    polarSphericalMean u r = ⨍ θ in sphere (0 : E) 1, u (r • θ) ∂μHE[finrank ℝ E - 1] := by
  rw [polarSphericalMean]

omit [FiniteDimensional ℝ E] in
/-- **Zero-mean angular remainder.** At `x : E`, `angularRemainder u x` is the residual
`u x - polarSphericalMean u ‖x‖`. -/
def angularRemainder (u : E → ℝ) (x : E) : ℝ :=
  u x - polarSphericalMean u ‖x‖

omit [FiniteDimensional ℝ E] in
/-- Unfolding identity for `TauCeti.angularRemainder`. -/
theorem angularRemainder_def (u : E → ℝ) (x : E) :
    angularRemainder u x = u x - polarSphericalMean u ‖x‖ := by rw [angularRemainder]

private lemma euclideanHausdorffMeasure_sphere_zero_one_pos [Nontrivial E] :
    0 < μHE[finrank ℝ E - 1].real (sphere (0 : E) 1) :=
  ENNReal.toReal_pos
    (by rw [euclideanHausdorffMeasure_sphere_zero_one]
        exact (ENNReal.mul_pos (Nat.cast_pos.mpr Module.finrank_pos).ne'
          (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne').ne')
    (by rw [euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal]; exact ENNReal.ofReal_ne_top)

omit [FiniteDimensional ℝ E] in
private lemma euclideanHausdorffMeasure_sphere_real {r : ℝ} (hr : 0 < r) :
    μHE[finrank ℝ E - 1].real (sphere (0 : E) r) =
      r ^ (finrank ℝ E - 1) * μHE[finrank ℝ E - 1].real (sphere (0 : E) 1) := by
  rw [measureReal_def, ← Measure.restrict_apply_univ (s := sphere (0 : E) r),
    euclideanHausdorffMeasure_restrict_sphere_eq_smul_map (finrank ℝ E - 1) (0 : E) hr,
    _root_.smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, measureReal_def]

private lemma euclideanHausdorffMeasure_sphere_pos [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    0 < μHE[finrank ℝ E - 1].real (sphere (0 : E) r) :=
  mul_pos (pow_pos hr _) euclideanHausdorffMeasure_sphere_zero_one_pos |>.trans_eq
    (euclideanHausdorffMeasure_sphere_real hr).symm

private lemma setAverage_sphere_zero_one_eq_integral_uniformSphereMeasure (g : E → ℝ) :
    ⨍ θ in sphere (0 : E) 1, g θ ∂μHE[finrank ℝ E - 1] =
      ∫ θ : sphere (0 : E) 1, g (θ : E) ∂Probability.uniformSphereMeasure E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [sphere_eq_empty_of_subsingleton one_ne_zero]
  rw [setAverage_eq, smul_eq_mul, euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map,
    volume_toSphere_eq_smul_uniformSphereMeasure, integral_smul_measure, smul_eq_mul,
    volume_toSphere_univ_toReal, ← mul_assoc,
    inv_mul_cancel₀ (euclideanHausdorffMeasure_sphere_zero_one_pos (E := E)).ne', one_mul]

private lemma polarSphericalMean_eq_integral_uniformSphereMeasure (u : E → ℝ) (r : ℝ) :
    polarSphericalMean u r =
      ∫ θ : sphere (0 : E) 1, u (r • (θ : E)) ∂Probability.uniformSphereMeasure E :=
  setAverage_sphere_zero_one_eq_integral_uniformSphereMeasure (fun θ ↦ u (r • θ))

/-- At `r = 0`, the spherical mean equals `u 0` whenever `Nontrivial E`. -/
@[simp, grind =] theorem polarSphericalMean_zero [Nontrivial E] (u : E → ℝ) :
    polarSphericalMean u 0 = u 0 := by
  rw [polarSphericalMean_eq_integral_uniformSphereMeasure]
  simp only [zero_smul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- The spherical mean is an even function of the signed radius `r`. -/
@[simp] theorem polarSphericalMean_neg (u : E → ℝ) (r : ℝ) :
    polarSphericalMean u (-r) = polarSphericalMean u r := by
  rw [polarSphericalMean_eq_integral_uniformSphereMeasure,
    polarSphericalMean_eq_integral_uniformSphereMeasure]
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hf_mem : ∀ x ∈ sphere (0 : E) 1, f x ∈ sphere (0 : E) 1 := fun x hx ↦ by simpa [f] using hx
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f hf_mem
  have hinv : Function.Involutive g := fun θ ↦ Subtype.ext (neg_neg (θ : E))
  let e : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 :=
    ⟨⟨g, g, hinv, hinv⟩, f.continuous.measurable.subtype_map hf_mem,
      f.continuous.measurable.subtype_map hf_mem⟩
  have h1 : ∫ θ : sphere (0 : E) 1, u (r • (θ : E)) ∂Probability.uniformSphereMeasure E =
      ∫ θ : sphere (0 : E) 1, u (r • (e θ : E)) ∂Probability.uniformSphereMeasure E := by
    nth_rewrite 1 [← f.map_uniformSphereMeasure]
    exact e.measurableEmbedding.integral_map (fun θ ↦ u (r • (θ : E)))
  rw [h1]; exact integral_congr_ae (ae_of_all _ fun θ ↦ by
    dsimp only; rw [show (e θ : E) = -(θ : E) from rfl, smul_neg, neg_smul])

/-- For `0 < r`, `TauCeti.polarSphericalMean u r` equals the Hausdorff spherical average of `u` on
`Metric.sphere (0 : E) r`. -/
theorem polarSphericalMean_eq_average_sphere (u : E → ℝ) {r : ℝ} (hr : 0 < r) :
    polarSphericalMean u r = ⨍ y in sphere (0 : E) r, u y ∂μHE[finrank ℝ E - 1] := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [sphere_eq_empty_of_subsingleton one_ne_zero, sphere_eq_empty_of_subsingleton hr.ne',
      polarSphericalMean_def]
  rw [polarSphericalMean_def, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (finrank ℝ E - 1) (0 : E) hr,
    smul_eq_mul, euclideanHausdorffMeasure_sphere_real hr]
  simp only [zero_add]
  field_simp [pow_ne_zero (finrank ℝ E - 1) hr.ne',
    (euclideanHausdorffMeasure_sphere_zero_one_pos (E := E)).ne']

/-- Spherical mean of a constant function on a nontrivial space. -/
@[simp] theorem polarSphericalMean_const [Nontrivial E] (c r : ℝ) :
    polarSphericalMean (fun _ : E ↦ c) r = c := by
  rw [polarSphericalMean_eq_integral_uniformSphereMeasure, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]

/-- Additivity of `TauCeti.polarSphericalMean` for continuous functions. -/
theorem polarSphericalMean_add {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v) (r : ℝ) :
    polarSphericalMean (u + v) r = polarSphericalMean u r + polarSphericalMean v r := by
  have hi {w : E → ℝ} (hw : Continuous w) :
      Integrable (fun θ : sphere (0 : E) 1 ↦ w (r • (θ : E)))
        (Probability.uniformSphereMeasure E) :=
    integrableOn_univ.mp ((hw.comp (continuous_const.smul
      continuous_subtypeVal)).continuousOn.integrableOn_compact isCompact_univ)
  simp only [polarSphericalMean_eq_integral_uniformSphereMeasure, Pi.add_apply]
  exact integral_add (hi hu) (hi hv)

/-- Scalar multiplication commutes with `TauCeti.polarSphericalMean`. -/
theorem polarSphericalMean_const_smul (c : ℝ) (u : E → ℝ) (r : ℝ) :
    polarSphericalMean (c • u) r = c * polarSphericalMean u r := by
  simp only [polarSphericalMean_eq_integral_uniformSphereMeasure, Pi.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

/-- At the origin, `TauCeti.angularRemainder` vanishes whenever `Nontrivial E`. -/
@[simp, grind =] theorem angularRemainder_at_zero [Nontrivial E] (u : E → ℝ) :
    angularRemainder u (0 : E) = 0 := by simp [angularRemainder]

/-- The angular remainder of a constant function vanishes on a nontrivial space. -/
@[simp] theorem angularRemainder_const [Nontrivial E] (c : ℝ) (x : E) :
    angularRemainder (fun _ : E ↦ c) x = 0 := by simp [angularRemainder]

private lemma integrableOn_sphere_of_continuousOn {r : ℝ} (hr : 0 < r) {g : E → ℝ}
    (hg : ContinuousOn g (sphere (0 : E) r)) :
    IntegrableOn g (sphere (0 : E) r) μHE[finrank ℝ E - 1] := by
  rw [integrableOn_sphere_iff (finrank ℝ E - 1) (0 : E) hr]
  refine integrableOn_sphere_zero_one_of_continuousOn (hg.comp
    (continuous_const.add (continuous_const.smul continuous_id)).continuousOn fun θ hθ ↦ ?_)
  rw [mem_sphere_zero_iff_norm, zero_add, norm_smul, Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.mp hθ, mul_one]

/-- On every sphere `Metric.sphere (0 : E) r` (`0 < r`), a continuous function's angular remainder
has zero Hausdorff integral. -/
theorem setIntegral_angularRemainder_sphere {r : ℝ} (hr : 0 < r) {u : E → ℝ}
    (hu : ContinuousOn u (sphere (0 : E) r)) :
    ∫ y in sphere (0 : E) r, angularRemainder u y ∂μHE[finrank ℝ E - 1] = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [sphere_eq_empty_of_subsingleton hr.ne', Measure.restrict_empty, integral_zero_measure]
  have hcongr : ∀ y ∈ sphere (0 : E) r, angularRemainder u y = u y - polarSphericalMean u r :=
    fun y hy ↦ by rw [angularRemainder_def, mem_sphere_zero_iff_norm.mp hy]
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr,
    integral_sub (integrableOn_sphere_of_continuousOn hr hu)
      (integrableOn_sphere_of_continuousOn hr continuousOn_const),
    setIntegral_const, smul_eq_mul, polarSphericalMean_eq_average_sphere u hr, setAverage_eq,
    smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (euclideanHausdorffMeasure_sphere_pos (E := E) hr).ne', one_mul, sub_self]

/-- **Regularity of the radial spherical mean.** If `u : E → ℝ` is `C^n` (`n : ℕ∞`), then
`r ↦ polarSphericalMean u r` is `C^n` on `ℝ`. -/
theorem contDiff_polarSphericalMean {n : ℕ∞} {u : E → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (polarSphericalMean u) := by
  have heq : polarSphericalMean u = fun r ↦
      ∫ θ : sphere (0 : E) 1, (1 : ℝ) • u (r • (θ : E)) ∂Probability.uniformSphereMeasure E :=
    funext fun r ↦ by simp [polarSphericalMean_eq_integral_uniformSphereMeasure]
  rw [heq, ← contDiffOn_univ]
  exact contDiffOn_integral_smul_of_contDiffOn (integrable_const (1 : ℝ)) continuous_subtypeVal
    isOpen_univ (hu.comp (contDiff_fst.smul contDiff_snd)).contDiffOn (fun _ _ _ ↦ mem_univ _)

/-- **Radial derivative of the spherical mean.** If `u : E → ℝ` is `C¹`, then
`polarSphericalMean u` is differentiable at every `r : ℝ` with derivative equal to the spherical
average of `θ ↦ ⟪gradient u (r • θ), θ⟫_ℝ`. -/
theorem hasDerivAt_polarSphericalMean {u : E → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    HasDerivAt (polarSphericalMean u)
      (⨍ θ in sphere (0 : E) 1, ⟪gradient u (r • θ), θ⟫_ℝ ∂μHE[finrank ℝ E - 1]) r := by
  rw [show polarSphericalMean u =
      fun t ↦ ∫ θ : sphere (0 : E) 1, u (t • (θ : E)) ∂Probability.uniformSphereMeasure E from
      funext (polarSphericalMean_eq_integral_uniformSphereMeasure u),
    setAverage_sphere_zero_one_eq_integral_uniformSphereMeasure]
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (Probability.uniformSphereMeasure E) 0, integral_zero_measure]
    simp only [integral_zero_measure]; exact hasDerivAt_const r 0
  let F : ℝ → sphere (0 : E) 1 → ℝ := fun t θ ↦ u (t • (θ : E))
  let F' : ℝ → sphere (0 : E) 1 → ℝ := fun t θ ↦ ⟪gradient u (t • (θ : E)), (θ : E)⟫_ℝ
  have hgrad_cont : Continuous (gradient u) := hu.continuous_gradient one_ne_zero
  obtain ⟨B, hB⟩ := ((isCompact_closedBall r 1).prod (isCompact_univ : IsCompact
    (univ : Set (sphere (0 : E) 1)))).exists_bound_of_continuousOn
      ((hgrad_cont.comp (continuous_fst.smul
        (continuous_subtypeVal.comp continuous_snd))).norm.continuousOn)
  have hdiff (t : ℝ) (θ : sphere (0 : E) 1) : HasDerivAt (fun s ↦ F s θ) (F' t θ) t :=
    (HasFDerivAt.comp_hasDerivAt t ((hu.differentiable one_ne_zero _).hasGradientAt)
      (by simpa using (hasDerivAt_id t).smul_const (θ : E))).congr_deriv (by simp [F'])
  have hbound : ∀ᵐ θ ∂Probability.uniformSphereMeasure E, ∀ t ∈ ball r 1, ‖F' t θ‖ ≤ B :=
    ae_of_all _ fun θ t ht ↦ by
      have hle := hB (t, θ) ⟨ball_subset_closedBall ht, mem_univ _⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
      exact (Real.norm_eq_abs _).symm ▸ (abs_real_inner_le_norm _ _).trans
        (by simpa [mem_sphere_zero_iff_norm.mp θ.property] using hle)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r zero_lt_one)
    (Eventually.of_forall fun t ↦
      (hu.continuous.comp (continuous_const.smul continuous_subtypeVal)).aestronglyMeasurable)
    (integrableOn_univ.mp ((hu.continuous.comp
      (continuous_const.smul continuous_subtypeVal)).continuousOn.integrableOn_compact
      isCompact_univ))
    ((hgrad_cont.comp (continuous_const.smul continuous_subtypeVal)).inner
      continuous_subtypeVal).aestronglyMeasurable
    hbound (integrable_const B) (ae_of_all _ fun θ t _ ↦ hdiff t θ)).2

/-- Explicit formula for `deriv (polarSphericalMean u) r` when `u` is `C¹`. -/
theorem deriv_polarSphericalMean {u : E → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    deriv (polarSphericalMean u) r =
      ⨍ θ in sphere (0 : E) 1, ⟪gradient u (r • θ), θ⟫_ℝ ∂μHE[finrank ℝ E - 1] :=
  (hasDerivAt_polarSphericalMean hu r).deriv

/-- **Vanishing origin derivative of the spherical mean.** For any `C¹` function `u : E → ℝ`,
`deriv (polarSphericalMean u) 0 = 0`. -/
@[simp] theorem deriv_polarSphericalMean_zero {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    deriv (polarSphericalMean u) 0 = 0 := by
  rw [deriv_polarSphericalMean hu 0, setAverage_eq]
  simp only [zero_smul, setIntegral_sphere_inner_left_eq_zero, smul_zero]

/-- Fréchet derivative of `x ↦ polarSphericalMean u ‖x‖` away from the origin. -/
theorem hasFDerivAt_polarSphericalMean_norm_of_ne_zero {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ polarSphericalMean u ‖y‖)
      (deriv (polarSphericalMean u) ‖x‖ • innerSL ℝ (‖x‖⁻¹ • x)) x :=
  ((contDiff_polarSphericalMean hu).differentiable one_ne_zero ‖x‖).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_norm_of_ne_zero hx)

/-- Fréchet derivative of `x ↦ polarSphericalMean u ‖x‖` at the origin vanishes. -/
theorem hasFDerivAt_polarSphericalMean_norm_zero {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    HasFDerivAt (fun y : E ↦ polarSphericalMean u ‖y‖) (0 : E →L[ℝ] ℝ) (0 : E) := by
  have hdm : HasDerivAt (polarSphericalMean u) 0 0 := by
    simpa [deriv_polarSphericalMean_zero hu] using
      ((contDiff_polarSphericalMean hu).differentiable one_ne_zero 0).hasDerivAt
  have hlo := hasDerivAt_iff_isLittleO_nhds_zero.mp hdm
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; rw [Asymptotics.isLittleO_iff] at hlo
  filter_upwards [(by simpa using continuous_norm.tendsto (0 : E) :
    Tendsto (fun h : E ↦ ‖h‖) (𝓝 0) (𝓝 0)).eventually (hlo hc)] with h hh using by simpa using hh

/-- **Global `C¹` regularity of the radial spherical mean `x ↦ polarSphericalMean u ‖x‖`.** -/
theorem contDiff_polarSphericalMean_norm {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun x : E ↦ polarSphericalMean u ‖x‖) := by
  classical
  set m := polarSphericalMean u; have hm : ContDiff ℝ 1 m := contDiff_polarSphericalMean hu
  let G : E → (E →L[ℝ] ℝ) := fun x ↦ if x = 0 then 0 else deriv m ‖x‖ • innerSL ℝ (‖x‖⁻¹ • x)
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨G, continuous_iff_continuousAt.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, show G 0 = 0 by simp [G], tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun y : E ↦ |deriv m ‖y‖|) (fun y ↦ ?_) ?_
      · by_cases hy : y = 0
        · simp [G, hy]
        · have hop : ‖innerSL ℝ (‖y‖⁻¹ • y)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
              have hy1 : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm hy
              rw [innerSL_apply_apply]; simpa [hy1] using abs_real_inner_le_norm (‖y‖⁻¹ • y) w
          simp only [G, hy, ↓reduceIte, norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) hop
      · have h0 : |deriv m 0| = 0 := by simp [m, deriv_polarSphericalMean_zero hu]
        simpa [h0] using (((hm.continuous_deriv le_rfl).comp continuous_norm).abs.continuousAt
          (x := (0 : E))).tendsto
    · have hcont_on : ContinuousOn (fun y : E ↦ deriv m ‖y‖ • innerSL ℝ (‖y‖⁻¹ • y))
          {y : E | y ≠ 0} :=
        (((hm.continuous_deriv le_rfl).comp continuous_norm).continuousOn).smul
          ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_continuousOn
            ((ContinuousOn.inv₀ continuous_norm.continuousOn fun y hy ↦
              norm_ne_zero_iff.mpr hy).smul continuousOn_id))
      refine (hcont_on.continuousAt (isOpen_ne.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy; simp [G, hy]
  · by_cases hx : x = 0
    · subst hx; simpa [G] using hasFDerivAt_polarSphericalMean_norm_zero hu
    · simpa [G, hx] using hasFDerivAt_polarSphericalMean_norm_of_ne_zero hu hx

/-- **Global `C¹` regularity of the angular remainder `TauCeti.angularRemainder u`.** -/
theorem contDiff_angularRemainder {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (angularRemainder u) := hu.sub (contDiff_polarSphericalMean_norm hu)

/-- Gradient of `x ↦ polarSphericalMean u ‖x‖` at `x ≠ 0`. -/
theorem gradient_polarSphericalMean_norm {u : E → ℝ} (hu : ContDiff ℝ 1 u) {x : E} (hx : x ≠ 0) :
    gradient (fun y : E ↦ polarSphericalMean u ‖y‖) x =
      deriv (polarSphericalMean u) ‖x‖ • (‖x‖⁻¹ • x) := by
  have hfd := hasFDerivAt_polarSphericalMean_norm_of_ne_zero hu hx
  refine ext_inner_right ℝ fun w ↦ ?_
  simp only [← toDual_apply_apply, toDual_gradient, hfd.fderiv, smul_apply,
    innerSL_apply_apply, map_smul, smul_eq_mul]

/-- At the origin, the gradient of `x ↦ polarSphericalMean u ‖x‖` vanishes. -/
@[simp] theorem gradient_polarSphericalMean_norm_zero {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    gradient (fun y : E ↦ polarSphericalMean u ‖y‖) (0 : E) = 0 := by
  simp [gradient, (hasFDerivAt_polarSphericalMean_norm_zero hu).fderiv]

/-- The radial spherical mean has identically zero tangential gradient everywhere. -/
@[simp] theorem tangentialGrad_polarSphericalMean_norm {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E) :
    tangentialGrad (fun y : E ↦ polarSphericalMean u ‖y‖) x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [tangentialGrad_at_zero, gradient_polarSphericalMean_norm_zero hu]
  · have hx1 : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
    rw [tangentialGrad, gradient_polarSphericalMean_norm hu hx, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hx1, one_pow, mul_one, sub_self]

/-- The angular remainder has the same tangential gradient as `u` everywhere. -/
@[simp] theorem tangentialGrad_angularRemainder {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E) :
    tangentialGrad (angularRemainder u) x = tangentialGrad u x := by
  rw [show angularRemainder u = u - fun y : E ↦ polarSphericalMean u ‖y‖ from rfl,
    tangentialGrad_sub (hu.differentiable one_ne_zero x)
      ((contDiff_polarSphericalMean_norm hu).differentiable one_ne_zero x),
    tangentialGrad_polarSphericalMean_norm hu x, sub_zero]

/-- **Spherical `L²` mass decomposition.** For `0 < r` and `u` continuous on `sphere (0 : E) r`,
the spherical `L²` norm splits into the spherical-mean mass and the angular-remainder mass. -/
theorem setIntegral_sq_eq_radial_add_angular_sphere {r : ℝ} (hr : 0 < r) {u : E → ℝ}
    (hu : ContinuousOn u (sphere (0 : E) r)) :
    ∫ y in sphere (0 : E) r, u y ^ 2 ∂μHE[finrank ℝ E - 1] =
      μHE[finrank ℝ E - 1].real (sphere (0 : E) r) * polarSphericalMean u r ^ 2 +
        ∫ y in sphere (0 : E) r, angularRemainder u y ^ 2 ∂μHE[finrank ℝ E - 1] := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [sphere_eq_empty_of_subsingleton hr.ne']
  set m := polarSphericalMean u r; set v := angularRemainder u
  have hv_cont : ContinuousOn v (sphere (0 : E) r) :=
    (hu.sub (continuousOn_const : ContinuousOn (fun _ : E ↦ m) _)).congr fun y hy ↦ by
      simp only [v, m, angularRemainder, mem_sphere_zero_iff_norm.mp hy, Pi.sub_apply]
  have hpt : ∀ y ∈ sphere (0 : E) r, u y ^ 2 = m ^ 2 + 2 * m * v y + v y ^ 2 := fun y hy ↦ by
    have hsum : u y = m + v y := by
      simp only [m, v, angularRemainder, mem_sphere_zero_iff_norm.mp hy]; ring
    rw [hsum]; ring
  have h1 : IntegrableOn (fun _ : E ↦ m ^ 2) (sphere (0 : E) r) μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn hr continuousOn_const
  have h2 := (integrableOn_sphere_of_continuousOn hr hv_cont).const_mul (2 * m)
  have h3 := integrableOn_sphere_of_continuousOn hr (hv_cont.pow 2)
  have hadd1 := integral_add (h1.add h2) h3
  have hadd2 := integral_add h1 h2
  simp only [Pi.add_apply, Pi.pow_apply] at hadd1 hadd2
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet hpt, hadd1, hadd2,
    integral_const_mul, setIntegral_angularRemainder_sphere hr hu, mul_zero, add_zero,
    setIntegral_const, smul_eq_mul]

private lemma integrableOn_ball_of_bound {R : ℝ} {f : E → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (ball (0 : E) R))) {C : ℝ}
    (hC : ∀ x ∈ ball (0 : E) R, |f x| ≤ C) : IntegrableOn f (ball (0 : E) R) :=
  have : IsFiniteMeasure (volume.restrict (ball (0 : E) R)) := ⟨by simp [measure_ball_lt_top]⟩
  Integrable.of_bound hf C (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
    by simpa [Real.norm_eq_abs] using hC x hx)

private lemma integrableOn_ball_of_continuousOn_closedBall {R : ℝ} {f : E → ℝ}
    (hf : ContinuousOn f (closedBall (0 : E) R)) : IntegrableOn f (ball (0 : E) R) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

private lemma integrableOn_Ioo_setIntegral_sphere_of_ball {R : ℝ} {f : E → ℝ}
    (hf : IntegrableOn f (ball (0 : E) R)) :
    IntegrableOn (fun r ↦ ∫ y in sphere (0 : E) r, f y ∂μHE[finrank ℝ E - 1]) (Ioo 0 R) :=
  ((integrableOn_Ioi_setIntegral_sphere (0 : E)
    (hf.integrable_indicator measurableSet_ball)).mono_set
      (fun _ h ↦ h.1 : Ioo (0 : ℝ) R ⊆ Ioi 0)).congr_fun (fun r hr ↦
      setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ Set.indicator_of_mem
        (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hy]; exact hr.2) f) measurableSet_Ioo

omit [FiniteDimensional ℝ E] in
private lemma setIntegral_sphere_radial_mul (r : ℝ) (g : ℝ → ℝ) (h : E → ℝ) :
    ∫ y in sphere (0 : E) r, g ‖y‖ * h y ∂μHE[finrank ℝ E - 1] =
      g r * ∫ y in sphere (0 : E) r, h y ∂μHE[finrank ℝ E - 1] := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun isClosed_sphere.measurableSet
    fun y hy ↦ by rw [mem_sphere_zero_iff_norm.mp hy]

/-- **Radial--angular orthogonality on origin-centered balls.** Any continuous radial weight
`g ‖x‖` is `L²`-orthogonal to `angularRemainder u` on `ball (0 : E) R`. -/
theorem setIntegral_ball_weighted_mul_angularRemainder_eq_zero [Nontrivial E] {R : ℝ}
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) {u : E → ℝ} (hu : Continuous u) :
    ∫ x in ball (0 : E) R, g ‖x‖ * angularRemainder u x = 0 := by
  have hm_cont : Continuous (polarSphericalMean u) :=
    contDiff_zero.mp (contDiff_polarSphericalMean (contDiff_zero.mpr hu))
  have hint : IntegrableOn (fun x : E ↦ g ‖x‖ * angularRemainder u x) (ball 0 R) :=
    integrableOn_ball_of_continuousOn_closedBall
      ((hg.comp continuous_norm.continuousOn fun x hx ↦
        ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩).mul
        (hu.sub (hm_cont.comp continuous_norm)).continuousOn)
  rw [setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : E) R hint]
  have hzero : ∀ r ∈ Ioo (0 : ℝ) R,
      ∫ y in sphere (0 : E) r, g ‖y‖ * angularRemainder u y ∂μHE[finrank ℝ E - 1] = 0 :=
    fun r hr ↦ by rw [setIntegral_sphere_radial_mul,
      setIntegral_angularRemainder_sphere hr.1 hu.continuousOn, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]

/-- **Weighted `L²` mass split on origin-centered balls.** -/
theorem setIntegral_ball_weighted_sq_eq_radial_add_angular [Nontrivial E] {R : ℝ}
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 R)) {u : E → ℝ} (hu : Continuous u) :
    ∫ x in ball (0 : E) R, ρ ‖x‖ * u x ^ 2 =
      (∫ x in ball (0 : E) R, ρ ‖x‖ * polarSphericalMean u ‖x‖ ^ 2) +
        ∫ x in ball (0 : E) R, ρ ‖x‖ * angularRemainder u x ^ 2 := by
  have hm_cont : Continuous (polarSphericalMean u) :=
    contDiff_zero.mp (contDiff_polarSphericalMean (contDiff_zero.mpr hu))
  have hv_cont : Continuous (angularRemainder u) := hu.sub (hm_cont.comp continuous_norm)
  have hρ_n : ContinuousOn (fun x : E ↦ ρ ‖x‖) (closedBall 0 R) :=
    hρ.comp continuous_norm.continuousOn fun x hx ↦ ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩
  have hint_m : IntegrableOn (fun x : E ↦ ρ ‖x‖ * polarSphericalMean u ‖x‖ ^ 2) (ball 0 R) :=
    integrableOn_ball_of_continuousOn_closedBall
      (hρ_n.mul ((hm_cont.comp continuous_norm).pow 2).continuousOn)
  have hint_v : IntegrableOn (fun x : E ↦ ρ ‖x‖ * angularRemainder u x ^ 2) (ball 0 R) :=
    integrableOn_ball_of_continuousOn_closedBall (hρ_n.mul (hv_cont.pow 2).continuousOn)
  have hint_cross : IntegrableOn
      (fun x : E ↦ (2 * ρ ‖x‖ * polarSphericalMean u ‖x‖) * angularRemainder u x) (ball 0 R) :=
    integrableOn_ball_of_continuousOn_closedBall
      ((((continuousOn_const : ContinuousOn (fun _ : E ↦ (2 : ℝ)) (closedBall 0 R)).mul hρ_n).mul
        (hm_cont.comp continuous_norm).continuousOn).mul hv_cont.continuousOn)
  have hpt : ∀ x : E, ρ ‖x‖ * u x ^ 2 =
      (2 * ρ ‖x‖ * polarSphericalMean u ‖x‖) * angularRemainder u x +
        (ρ ‖x‖ * polarSphericalMean u ‖x‖ ^ 2 + ρ ‖x‖ * angularRemainder u x ^ 2) := fun x ↦ by
    have hsum : u x = polarSphericalMean u ‖x‖ + angularRemainder u x := by simp [angularRemainder]
    rw [hsum]; ring
  have hcross0 := setIntegral_ball_weighted_mul_angularRemainder_eq_zero
    (g := fun r ↦ 2 * ρ r * polarSphericalMean u r)
    ((continuousOn_const.mul hρ).mul hm_cont.continuousOn) hu
  have hadd1 := integral_add hint_cross (hint_m.add hint_v)
  have hadd2 := integral_add hint_m hint_v
  simp only [Pi.add_apply] at hadd1 hadd2
  simp_rw [hpt]; rw [hadd1, hadd2, hcross0, zero_add]

/-- **Spherical gradient energy lower bound.** On `Metric.sphere (0 : E) r` (`0 < r`), the
squared gradient energy splits radially and satisfies the rescaled sphere Poincaré bound. -/
theorem setIntegral_sphere_norm_gradient_sq_ge {r : ℝ} (hr : 0 < r) {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) :
    μHE[finrank ℝ E - 1].real (sphere (0 : E) r) * deriv (polarSphericalMean u) r ^ 2 +
        ∫ y in sphere (0 : E) r,
          ⟪gradient (angularRemainder u) y, r⁻¹ • y⟫_ℝ ^ 2 ∂μHE[finrank ℝ E - 1] +
        (((finrank ℝ E : ℝ) - 1) / r ^ 2) *
          ∫ y in sphere (0 : E) r, angularRemainder u y ^ 2 ∂μHE[finrank ℝ E - 1] ≤
      ∫ y in sphere (0 : E) r, ‖gradient u y‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [sphere_eq_empty_of_subsingleton hr.ne']
  set m := polarSphericalMean u; set v := angularRemainder u
  have hv_cd : ContDiff ℝ 1 v := contDiff_angularRemainder hu
  have hm_cd : ContDiff ℝ 1 (fun y : E ↦ m ‖y‖) := contDiff_polarSphericalMean_norm hu
  have hpt_rad : ∀ y ∈ sphere (0 : E) r,
      ⟪gradient u y, r⁻¹ • y⟫_ℝ = deriv m r + ⟪gradient v y, r⁻¹ • y⟫_ℝ := fun y hy ↦ by
    have hyr : ‖y‖ = r := mem_sphere_zero_iff_norm.mp hy
    have hy0 : y ≠ 0 := fun h0 ↦ hr.ne' (by rw [h0, norm_zero] at hyr; exact hyr.symm)
    have hg : gradient u y = deriv m r • (r⁻¹ • y) + gradient v y := by
      rw [show u = (fun z : E ↦ m ‖z‖) + v from funext fun z ↦ by simp [v, m, angularRemainder],
        gradient_add (hm_cd.differentiable one_ne_zero y) (hv_cd.differentiable one_ne_zero y),
        gradient_polarSphericalMean_norm hu hy0, hyr]
    have h1 : ⟪r⁻¹ • y, r⁻¹ • y⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hyr,
        inv_mul_cancel₀ hr.ne', one_pow]
    rw [hg, inner_add_left, real_inner_smul_left, h1, mul_one]
  have hmean_rad_u : ∫ y in sphere (0 : E) r, ⟪gradient u y, r⁻¹ • y⟫_ℝ ∂μHE[finrank ℝ E - 1] =
      μHE[finrank ℝ E - 1].real (sphere (0 : E) r) * deriv m r := by
    rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (finrank ℝ E - 1) (0 : E) hr,
      smul_eq_mul, setIntegral_congr_fun isClosed_sphere.measurableSet
        (fun θ _ ↦ by rw [zero_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]),
      deriv_polarSphericalMean hu r, setAverage_eq, smul_eq_mul,
      euclideanHausdorffMeasure_sphere_real hr]
    field_simp [(euclideanHausdorffMeasure_sphere_zero_one_pos (E := E)).ne']
  have hrad_cont : Continuous fun y : E ↦ ⟪gradient v y, r⁻¹ • y⟫_ℝ :=
    (hv_cd.continuous_gradient one_ne_zero).inner (continuous_const.smul continuous_id)
  have h2r : IntegrableOn (fun y : E ↦ ⟪gradient v y, r⁻¹ • y⟫_ℝ) (sphere (0 : E) r)
      μHE[finrank ℝ E - 1] := integrableOn_sphere_of_continuousOn hr hrad_cont.continuousOn
  have hmean_rad_v : ∫ y in sphere (0 : E) r, ⟪gradient v y, r⁻¹ • y⟫_ℝ ∂μHE[finrank ℝ E - 1] =
      0 := by
    have hadd := integral_add (integrableOn_sphere_of_continuousOn hr
      (continuousOn_const : ContinuousOn (fun _ : E ↦ deriv m r) _)) h2r
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hpt_rad, hadd, setIntegral_const,
      smul_eq_mul] at hmean_rad_u; linarith
  have hrad_sq : ∫ y in sphere (0 : E) r, ⟪gradient u y, r⁻¹ • y⟫_ℝ ^ 2 ∂μHE[finrank ℝ E - 1] =
      μHE[finrank ℝ E - 1].real (sphere (0 : E) r) * deriv m r ^ 2 +
        ∫ y in sphere (0 : E) r, ⟪gradient v y, r⁻¹ • y⟫_ℝ ^ 2 ∂μHE[finrank ℝ E - 1] := by
    have hpt2 : ∀ y ∈ sphere (0 : E) r, ⟪gradient u y, r⁻¹ • y⟫_ℝ ^ 2 =
        deriv m r ^ 2 + 2 * deriv m r * ⟪gradient v y, r⁻¹ • y⟫_ℝ +
          ⟪gradient v y, r⁻¹ • y⟫_ℝ ^ 2 := fun y hy ↦ by rw [hpt_rad y hy]; ring
    have h1 : IntegrableOn (fun _ : E ↦ deriv m r ^ 2) (sphere (0 : E) r) μHE[finrank ℝ E - 1] :=
      integrableOn_sphere_of_continuousOn hr continuousOn_const
    have h3 : IntegrableOn (fun y : E ↦ ⟪gradient v y, r⁻¹ • y⟫_ℝ ^ 2)
        (sphere (0 : E) r) μHE[finrank ℝ E - 1] :=
      integrableOn_sphere_of_continuousOn hr (hrad_cont.pow 2).continuousOn
    have hadd1 := integral_add (h1.add (h2r.const_mul (2 * deriv m r))) h3
    have hadd2 := integral_add h1 (h2r.const_mul (2 * deriv m r))
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hpt2, hadd1, hadd2,
      integral_const_mul, hmean_rad_v, mul_zero, add_zero, setIntegral_const, smul_eq_mul]
  have hpyth : ∫ y in sphere (0 : E) r, ‖gradient u y‖ ^ 2 ∂μHE[finrank ℝ E - 1] =
      (∫ y in sphere (0 : E) r, ⟪gradient u y, r⁻¹ • y⟫_ℝ ^ 2 ∂μHE[finrank ℝ E - 1]) +
        ∫ y in sphere (0 : E) r, ‖tangentialGrad u y‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
    have hpt : ∀ y ∈ sphere (0 : E) r, ‖gradient u y‖ ^ 2 =
        ⟪gradient u y, r⁻¹ • y⟫_ℝ ^ 2 + ‖tangentialGrad u y‖ ^ 2 := fun y hy ↦ by
      have hyr : ‖y‖ = r := mem_sphere_zero_iff_norm.mp hy
      have hy0 : y ≠ 0 := fun h0 ↦ hr.ne' (by rw [h0, norm_zero] at hyr; exact hyr.symm)
      simpa [hyr] using norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq u hy0
    have ha : IntegrableOn (fun y : E ↦ ⟪gradient u y, r⁻¹ • y⟫_ℝ ^ 2) (sphere (0 : E) r)
        μHE[finrank ℝ E - 1] := integrableOn_sphere_of_continuousOn hr
      (((hu.continuous_gradient one_ne_zero).inner
        (continuous_const.smul continuous_id)).pow 2).continuousOn
    have hb : IntegrableOn (fun y : E ↦ ‖tangentialGrad u y‖ ^ 2) (sphere (0 : E) r)
        μHE[finrank ℝ E - 1] := by
      refine integrableOn_sphere_of_continuousOn hr ?_
      have hunit : ContinuousOn (fun y : E ↦ ‖y‖⁻¹ • y) (sphere (0 : E) r) :=
        (ContinuousOn.inv₀ continuous_norm.continuousOn fun y hy h0 ↦ by
          have h1 := mem_sphere_zero_iff_norm.mp hy; rw [h0] at h1; exact hr.ne' h1.symm).smul
          continuousOn_id
      have hgrad : ContinuousOn (gradient u) (sphere (0 : E) r) :=
        (hu.continuous_gradient one_ne_zero).continuousOn
      exact (hgrad.sub ((hgrad.inner hunit).smul hunit)).norm.pow 2
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hpt, integral_add ha hb]
  have hpoinc := sphere_poincare_tangentialGrad_radius hr hv_cd
    (setIntegral_angularRemainder_sphere hr hu.continuous.continuousOn)
  have htan : ∫ y in sphere (0 : E) r, ‖tangentialGrad v y‖ ^ 2 ∂μHE[finrank ℝ E - 1] =
      ∫ y in sphere (0 : E) r, ‖tangentialGrad u y‖ ^ 2 ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet
      fun y _ ↦ by rw [tangentialGrad_angularRemainder hu y]
  linarith

/-- **Polar Weighted Robin Energy Lower Bound.** On `Metric.ball (0 : E) R` (`0 < R`), for any
`C¹` function `u : E → ℝ`, continuous nonnegative radial weight `ρ` on `[0, R]`, and Robin parameter
`α : ℝ`, the weighted Robin energy splits into the radial spherical-mean Robin energy and the
angular-remainder Robin energy with Hardy-type `((d - 1) / ‖x‖²) v(x)²` potential. -/
theorem polar_weighted_robin_energy_ge [Nontrivial E] {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) {ρ : ℝ → ℝ} (hρ_cont : ContinuousOn ρ (Icc 0 R))
    (hρ_nn : ∀ r ∈ Icc 0 R, 0 ≤ ρ r) (α : ℝ) :
    μHE[finrank ℝ E - 1].real (sphere (0 : E) 1) *
        (∫ r in Ioo (0 : ℝ) R, ρ r * r ^ (finrank ℝ E - 1) * deriv (polarSphericalMean u) r ^ 2) +
      α * ρ R * μHE[finrank ℝ E - 1].real (sphere (0 : E) R) * polarSphericalMean u R ^ 2 +
      (∫ x in ball (0 : E) R, ρ ‖x‖ *
        (⟪gradient (angularRemainder u) x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 +
          (((finrank ℝ E : ℝ) - 1) / ‖x‖ ^ 2) * angularRemainder u x ^ 2)) +
      α * ρ R * ∫ y in sphere (0 : E) R, angularRemainder u y ^ 2 ∂μHE[finrank ℝ E - 1] ≤
    (∫ x in ball (0 : E) R, ρ ‖x‖ * ‖gradient u x‖ ^ 2) +
      α * ρ R * ∫ y in sphere (0 : E) R, u y ^ 2 ∂μHE[finrank ℝ E - 1] := by
  set m := polarSphericalMean u; set v := angularRemainder u
  have hv_cd : ContDiff ℝ 1 v := contDiff_angularRemainder hu
  have hm_cd : ContDiff ℝ 1 m := contDiff_polarSphericalMean hu
  have hρ_n : ContinuousOn (fun x : E ↦ ρ ‖x‖) (closedBall 0 R) := hρ_cont.comp
    continuous_norm.continuousOn fun x hx ↦ ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩
  obtain ⟨Mρ, hMρ⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hρ_n
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hv_cd.continuous_gradient one_ne_zero).norm.continuousOn
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hv_cd.continuous_fderiv one_ne_zero).norm.continuousOn
  have hv_lip : ∀ x ∈ closedBall (0 : E) R, |v x| ≤ Mf * ‖x‖ := fun x hx ↦ by
    simpa [v, angularRemainder_at_zero, Real.norm_eq_abs] using
      (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := v) (f' := fderiv ℝ v)
        (fun y _ ↦ (hv_cd.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
        (fun y hy ↦ by simpa [Real.norm_eq_abs] using hMf y hy) (mem_closedBall_self hR.le) hx
  have hint_lhs1 : IntegrableOn (fun x : E ↦ ρ ‖x‖ * ‖gradient u x‖ ^ 2) (ball 0 R) :=
    integrableOn_ball_of_continuousOn_closedBall
      (hρ_n.mul ((hu.continuous_gradient one_ne_zero).norm.pow 2).continuousOn)
  have haesm_vrad : AEStronglyMeasurable (fun x : E ↦ ρ ‖x‖ *
      (⟪gradient v x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 + (((finrank ℝ E : ℝ) - 1) / ‖x‖ ^ 2) * v x ^ 2))
      (volume.restrict (ball 0 R)) :=
    ((hρ_n.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball).mul
      (((continuous_inner.measurable.comp ((hv_cd.continuous_gradient one_ne_zero).measurable.prodMk
        (continuous_norm.measurable.inv.smul measurable_id))).pow_const 2).add
        ((measurable_const.div (continuous_norm.measurable.pow_const 2)).mul
          (hv_cd.continuous.measurable.pow_const 2))).aestronglyMeasurable
  have hint_vrad : IntegrableOn (fun x : E ↦ ρ ‖x‖ *
      (⟪gradient v x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 + (((finrank ℝ E : ℝ) - 1) / ‖x‖ ^ 2) * v x ^ 2))
      (ball 0 R) := by
    refine integrableOn_ball_of_bound haesm_vrad (C := Mρ * (Mg ^ 2 + (finrank ℝ E : ℝ) * Mf ^ 2))
      fun x hx ↦ ?_
    have hxc := ball_subset_closedBall hx
    have hinner : ⟪gradient v x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 ≤ Mg ^ 2 := by
      have hu_le : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
        rcases eq_or_ne x 0 with rfl | hx0; · simp
        · exact (norm_smul_inv_norm hx0).le
      exact sq_abs ⟪gradient v x, ‖x‖⁻¹ • x⟫_ℝ ▸ pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hu_le
          (norm_nonneg _)).trans (by simpa using hMg x hxc))) 2
    have hd_ge : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
    have hhardy : (((finrank ℝ E : ℝ) - 1) / ‖x‖ ^ 2) * v x ^ 2 ≤ (finrank ℝ E : ℝ) * Mf ^ 2 := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp [mul_nonneg (Nat.cast_nonneg _) (sq_nonneg Mf)]
      · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hvx : v x ^ 2 ≤ (Mf * ‖x‖) ^ 2 :=
          sq_abs (v x) ▸ pow_le_pow_left₀ (abs_nonneg _) (hv_lip x hxc) 2
        exact calc (((finrank ℝ E : ℝ) - 1) / ‖x‖ ^ 2) * v x ^ 2
            ≤ (((finrank ℝ E : ℝ) - 1) / ‖x‖ ^ 2) * (Mf * ‖x‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hvx (div_nonneg (by linarith) (sq_nonneg _))
          _ = ((finrank ℝ E : ℝ) - 1) * Mf ^ 2 := by field_simp [hn.ne']
          _ ≤ (finrank ℝ E : ℝ) * Mf ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Mf)
    have hsum_nn : 0 ≤ ⟪gradient v x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 +
        (((finrank ℝ E : ℝ) - 1) / ‖x‖ ^ 2) * v x ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _))
    rw [abs_mul, abs_of_nonneg hsum_nn]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMρ x hxc) (add_le_add hinner hhardy)
      hsum_nn ((norm_nonneg (ρ ‖(0 : E)‖)).trans (hMρ 0 (mem_closedBall_self hR.le)))
  have hint_rad1d : IntegrableOn (fun r ↦ ρ r * r ^ (finrank ℝ E - 1) * deriv m r ^ 2) (Ioo 0 R) :=
    (((hρ_cont.mul (continuous_pow _).continuousOn).mul
      ((hm_cd.continuous_deriv le_rfl).pow 2).continuousOn).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hrhs_split : ∀ r ∈ Ioo (0 : ℝ) R,
      ∫ y in sphere (0 : E) r, ρ ‖y‖ * ‖gradient u y‖ ^ 2 ∂μHE[finrank ℝ E - 1] =
        ρ r * ∫ y in sphere (0 : E) r, ‖gradient u y‖ ^ 2 ∂μHE[finrank ℝ E - 1] :=
    fun r _ ↦ setIntegral_sphere_radial_mul r ρ _
  have hrhs_ball : ∫ x in ball (0 : E) R, ρ ‖x‖ * ‖gradient u x‖ ^ 2 =
      ∫ r in Ioo (0 : ℝ) R,
        ρ r * ∫ y in sphere (0 : E) r, ‖gradient u y‖ ^ 2 ∂μHE[finrank ℝ E - 1] := by
    rw [setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : E) R hint_lhs1]
    exact setIntegral_congr_fun measurableSet_Ioo hrhs_split
  have hrhs_int : IntegrableOn (fun r ↦
      ρ r * ∫ y in sphere (0 : E) r, ‖gradient u y‖ ^ 2 ∂μHE[finrank ℝ E - 1]) (Ioo 0 R) :=
    (integrableOn_Ioo_setIntegral_sphere_of_ball hint_lhs1).congr_fun hrhs_split measurableSet_Ioo
  have hv_split : ∀ r ∈ Ioo (0 : ℝ) R,
      ∫ y in sphere (0 : E) r, ρ ‖y‖ * (⟪gradient v y, ‖y‖⁻¹ • y⟫_ℝ ^ 2 +
          (((finrank ℝ E : ℝ) - 1) / ‖y‖ ^ 2) * v y ^ 2) ∂μHE[finrank ℝ E - 1] =
        ρ r * ((∫ y in sphere (0 : E) r, ⟪gradient v y, r⁻¹ • y⟫_ℝ ^ 2 ∂μHE[finrank ℝ E - 1]) +
          (((finrank ℝ E : ℝ) - 1) / r ^ 2) *
            ∫ y in sphere (0 : E) r, v y ^ 2 ∂μHE[finrank ℝ E - 1]) := fun r hr ↦ by
    have h1 : IntegrableOn (fun y : E ↦ ⟪gradient v y, r⁻¹ • y⟫_ℝ ^ 2) (sphere (0 : E) r)
        μHE[finrank ℝ E - 1] := integrableOn_sphere_of_continuousOn hr.1
      (((hv_cd.continuous_gradient one_ne_zero).inner
        (continuous_const.smul continuous_id)).pow 2).continuousOn
    have h2 : IntegrableOn (fun y : E ↦ (((finrank ℝ E : ℝ) - 1) / r ^ 2) * v y ^ 2)
        (sphere (0 : E) r) μHE[finrank ℝ E - 1] :=
      (integrableOn_sphere_of_continuousOn hr.1 (hv_cd.continuous.pow 2).continuousOn).const_mul _
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet
        (fun y hy ↦ by rw [mem_sphere_zero_iff_norm.mp hy]),
      integral_const_mul, integral_add h1 h2, integral_const_mul]
  have hlhs_v :
      ∫ x in ball (0 : E) R, ρ ‖x‖ * (⟪gradient v x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 +
          (((finrank ℝ E : ℝ) - 1) / ‖x‖ ^ 2) * v x ^ 2) =
        ∫ r in Ioo (0 : ℝ) R, ρ r *
          ((∫ y in sphere (0 : E) r, ⟪gradient v y, r⁻¹ • y⟫_ℝ ^ 2 ∂μHE[finrank ℝ E - 1]) +
          (((finrank ℝ E : ℝ) - 1) / r ^ 2) *
            ∫ y in sphere (0 : E) r, v y ^ 2 ∂μHE[finrank ℝ E - 1]) := by
    rw [setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : E) R hint_vrad]
    exact setIntegral_congr_fun measurableSet_Ioo hv_split
  have hlhs_v_int : IntegrableOn (fun r ↦ ρ r *
      ((∫ y in sphere (0 : E) r, ⟪gradient v y, r⁻¹ • y⟫_ℝ ^ 2 ∂μHE[finrank ℝ E - 1]) +
        (((finrank ℝ E : ℝ) - 1) / r ^ 2) *
          ∫ y in sphere (0 : E) r, v y ^ 2 ∂μHE[finrank ℝ E - 1])) (Ioo 0 R) :=
    (integrableOn_Ioo_setIntegral_sphere_of_ball hint_vrad).congr_fun hv_split measurableSet_Ioo
  have hrad_eq : ∀ r ∈ Ioo (0 : ℝ) R, μHE[finrank ℝ E - 1].real (sphere (0 : E) 1) *
      (ρ r * r ^ (finrank ℝ E - 1) * deriv m r ^ 2) =
        ρ r * (μHE[finrank ℝ E - 1].real (sphere (0 : E) r) * deriv m r ^ 2) := fun r hr ↦ by
    rw [euclideanHausdorffMeasure_sphere_real hr.1]; ring
  have hlhs_rad_eq : μHE[finrank ℝ E - 1].real (sphere (0 : E) 1) *
        (∫ r in Ioo (0 : ℝ) R, ρ r * r ^ (finrank ℝ E - 1) * deriv m r ^ 2) =
      ∫ r in Ioo (0 : ℝ) R,
        ρ r * (μHE[finrank ℝ E - 1].real (sphere (0 : E) r) * deriv m r ^ 2) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo hrad_eq
  have hlhs_rad_int : IntegrableOn
      (fun r ↦ ρ r * (μHE[finrank ℝ E - 1].real (sphere (0 : E) r) * deriv m r ^ 2)) (Ioo 0 R) :=
    IntegrableOn.congr_fun (hint_rad1d.const_mul _) hrad_eq measurableSet_Ioo
  have hball_ineq : μHE[finrank ℝ E - 1].real (sphere (0 : E) 1) *
          (∫ r in Ioo (0 : ℝ) R, ρ r * r ^ (finrank ℝ E - 1) * deriv m r ^ 2) +
        ∫ x in ball (0 : E) R, ρ ‖x‖ * (⟪gradient v x, ‖x‖⁻¹ • x⟫_ℝ ^ 2 +
            (((finrank ℝ E : ℝ) - 1) / ‖x‖ ^ 2) * v x ^ 2) ≤
      ∫ x in ball (0 : E) R, ρ ‖x‖ * ‖gradient u x‖ ^ 2 := by
    rw [hlhs_rad_eq, hlhs_v, hrhs_ball, ← integral_add hlhs_rad_int hlhs_v_int]
    refine setIntegral_mono_on (hlhs_rad_int.add hlhs_v_int) hrhs_int measurableSet_Ioo
      fun r hr ↦ ?_
    rw [← mul_add, ← add_assoc]
    exact mul_le_mul_of_nonneg_left (setIntegral_sphere_norm_gradient_sq_ge hr.1 hu)
      (hρ_nn r ⟨hr.1.le, hr.2.le⟩)
  have hbdry : α * ρ R * μHE[finrank ℝ E - 1].real (sphere (0 : E) R) * m R ^ 2 +
        α * ρ R * ∫ y in sphere (0 : E) R, v y ^ 2 ∂μHE[finrank ℝ E - 1] =
      α * ρ R * ∫ y in sphere (0 : E) R, u y ^ 2 ∂μHE[finrank ℝ E - 1] := by
    rw [setIntegral_sq_eq_radial_add_angular_sphere hR hu.continuous.continuousOn]; ring
  dsimp only [m, v] at hball_ineq hbdry; linarith [hball_ineq, hbdry]

end PolarSphericalMean

section Witnesses

private lemma area_sphere_fin2 :
    μHE[1].real (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 2 * Real.pi := by
  have hμ := euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := EuclideanSpace ℝ (Fin 2))
  rw [finrank_euclideanSpace_fin] at hμ; norm_num [Real.Gamma_one] at hμ
  rw [measureReal_def, hμ, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Equality witness on `EuclideanSpace ℝ (Fin 2)`.** The first coordinate projection
`f x = x 0` satisfies the zero-mean hypothesis and attains exact equality in
`TauCeti.sphere_poincare_tangentialGrad` with spherical `L²` energy `Real.pi`. -/
theorem sphere_poincare_witness_coord_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun x ↦ x 0
    ContDiff ℝ 1 f ∧ (∫ θ in sphere (0 : E) 1, f θ ∂μHE[1] = 0) ∧
      ((2 : ℝ) - 1) * (∫ θ in sphere (0 : E) 1, f θ ^ 2 ∂μHE[1]) =
        (∫ θ in sphere (0 : E) 1, ‖tangentialGrad f θ‖ ^ 2 ∂μHE[1]) ∧
      ∫ θ in sphere (0 : E) 1, f θ ^ 2 ∂μHE[1] = Real.pi := by
  intro E f; let v : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hf_eq : f = fun x : E ↦ ⟪v, x⟫_ℝ :=
    funext fun x ↦ by rw [EuclideanSpace.inner_single_left]; simp [f]
  have hlin := sphere_poincare_tangentialGrad_linear_eq v
  have h2 := setIntegral_sphere_inner_left_sq v
  rw [finrank_euclideanSpace_fin] at h2 hlin; simp only [Nat.reduceSub, Nat.cast_ofNat] at h2 hlin
  have hsq : ∫ θ in sphere (0 : E) 1, f θ ^ 2 ∂μHE[1] = Real.pi := by
    rw [show ∫ θ in sphere (0 : E) 1, f θ ^ 2 ∂μHE[1] =
        μHE[1].real (sphere (0 : E) 1) / 2 * ‖v‖ ^ 2 by simpa only [hf_eq] using h2,
      area_sphere_fin2, PiLp.norm_single, norm_one, one_pow, mul_one]; ring
  exact ⟨hf_eq ▸ (innerSL ℝ v).contDiff, by simpa only [hf_eq] using hlin.1,
    by simpa only [hf_eq] using hlin.2, hsq⟩

/-- **Hypothesis-sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`.** Dropping the zero-mean
hypothesis in `TauCeti.sphere_poincare_tangentialGrad` fails for the constant function `1`:
`∫_{S¹} ‖tangentialGrad 1‖² = 0 < 2π = (2 - 1) * ∫_{S¹} 1²`. -/
theorem sphere_poincare_counterexample_const_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let g : E → ℝ := fun _ ↦ 1
    ContDiff ℝ 1 g ∧
      (∫ θ in sphere (0 : E) 1, ‖tangentialGrad g θ‖ ^ 2 ∂μHE[1]) <
        ((2 : ℝ) - 1) * (∫ θ in sphere (0 : E) 1, g θ ^ 2 ∂μHE[1]) ∧
      ∫ θ in sphere (0 : E) 1, g θ ^ 2 ∂μHE[1] = 2 * Real.pi := by
  intro E g
  have hg_sq : ∫ θ in sphere (0 : E) 1, g θ ^ 2 ∂μHE[1] = 2 * Real.pi := by
    simp only [g, one_pow]; rw [setIntegral_const, smul_eq_mul, area_sphere_fin2, mul_one]
  refine ⟨contDiff_const, ?_, hg_sq⟩
  rw [show ∫ θ in sphere (0 : E) 1, ‖tangentialGrad g θ‖ ^ 2 ∂μHE[1] = 0 by simp [g], hg_sq]
  linarith [Real.pi_pos]

end Witnesses

end TauCeti

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Cylindrical Potentials, Fourier-Slice Theorem, and X-Ray Injectivity

Let `E` be a real inner product space and `ω ∈ E` a unit vector. This module develops the
orthogonal projection onto `ωᗮ`, the associated degenerate cylindrical quadratic potential, and
the `L¹` Fourier-slice and X-ray injectivity theorems tested against compactly supported continuous
functions:

1. **Orthogonal projection onto `ωᗮ`**: `TauCeti.orthoProjPerp ω x = x - ⟪x, ω⟫_ℝ • ω` and its
   continuous linear realization `TauCeti.orthoProjPerpCLM ω`, together with idempotency,
   self-adjointness, orthogonality to `ω`, invariance along `ℝ • ω`, smoothness, and vanishing
   determinant when `‖ω‖ = 1` in finite dimensions.
2. **Cylindrical quadratic potential**:
   `TauCeti.cylindricalPotential ω x = (1 / 2) * ‖orthoProjPerp ω x‖ ^ 2`, a globally convex `C^∞`
   function whose gradient is `orthoProjPerp ω` when `‖ω‖ = 1` and whose Aleksandrov Monge–Ampère
   measure vanishes on every open convex set `Ω ⊆ E`.
3. **Directional X-ray transform and Fubini / Fourier-slice identities**:
   `TauCeti.xrayTransform g ω x = ∫ s : ℝ, g (orthoProjPerp ω x + s • ω)` satisfies the projected
   test-function Fubini identity
   `∫ x, ψ (orthoProjPerp ω x) * g x = ∫ y : (ℝ ∙ ω)ᗮ, ψ y * xrayTransform g ω y`
   and the Fourier-slice identity identifying `𝓕 (fun x ↦ (g x : ℂ)) ξ` for `⟪ξ, ω⟫_ℝ = 0` with
   the `(ℝ ∙ ω)ᗮ`-Fourier integral of `xrayTransform g ω`.
4. **Projected-test X-ray injectivity on `L¹(E)`**: if `g ∈ L¹(E)` has vanishing projected test
   integrals `∫ x, ψ (orthoProjPerp ω x) * g x = 0` for all `ψ : C_c(E, ℝ)`, then its X-ray
   transform along `ω` vanishes almost everywhere on `(ℝ ∙ ω)ᗮ` and its Fourier transform vanishes
   on `ωᗮ`. Consequently, in dimension `2 ≤ Module.finrank ℝ E`, vanishing of these projected test
   integrals for every unit vector `ω` forces `g =ᵐ[volume] 0`, and two integrable functions on a
   measurable set `Ω` with identical projected test integrals agree almost everywhere on `Ω`.
5. **Non-vacuity and sharpness witnesses**: a concrete witness on `EuclideanSpace ℝ (Fin 2)` for
   `cylindricalPotential` (explicit value, gradient, and zero Monge–Ampère measure on the open unit
   disk), and a one-dimensional counterexample on `ℝ` (`Module.finrank ℝ ℝ = 1`) refuting X-ray
   injectivity without the hypothesis `2 ≤ Module.finrank ℝ E`.

## Main declarations

* `TauCeti.orthoProjPerp`, `TauCeti.orthoProjPerp_def`, `TauCeti.orthoProjPerp_apply`,
  `TauCeti.orthoProjPerpCLM`, `TauCeti.orthoProjPerp_orthoProjPerp`,
  `TauCeti.inner_orthoProjPerp_left`, `TauCeti.inner_orthoProjPerp_right`,
  `TauCeti.inner_orthoProjPerp_self`, `TauCeti.orthoProjPerp_eq_self_of_inner_eq_zero`,
  `TauCeti.continuous_orthoProjPerp`, `TauCeti.measurable_orthoProjPerp`,
  `TauCeti.det_orthoProjPerpCLM`.
* `TauCeti.cylindricalPotential`, `TauCeti.cylindricalPotential_def`,
  `TauCeti.cylindricalPotential_apply`, `TauCeti.convexOn_cylindricalPotential`,
  `TauCeti.convexOn_univ_cylindricalPotential`,
  `TauCeti.contDiff_cylindricalPotential`, `TauCeti.hasGradientAt_cylindricalPotential`,
  `TauCeti.gradient_cylindricalPotential`,
  `TauCeti.mongeAmpereMeasure_ite_cylindricalPotential_eq_zero`.
* `TauCeti.xrayTransform`, `TauCeti.xrayTransform_def`, `TauCeti.xrayTransform_apply`,
  `TauCeti.integrable_xrayTransform_restrict_orthogonal`,
  `TauCeti.integral_comp_orthoProjPerp_mul_eq`,
  `TauCeti.integral_compactlySupported_comp_orthoProjPerp_mul_eq`,
  `TauCeti.fourier_ofReal_eq_integral_xrayTransform`.
* `TauCeti.xrayTransform_ae_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero`,
  `TauCeti.fourier_ofReal_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero`,
  `TauCeti.ae_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero`,
  `TauCeti.ae_eq_restrict_of_forall_setIntegral_comp_orthoProjPerp_mul_eq`,
  `TauCeti.ae_eq_zero_euclideanSpace_of_forall_integral_comp_orthoProjPerp_mul_eq_zero`.
* `TauCeti.cylindricalPotential_witness_fin2`,
  `TauCeti.exists_integrable_not_ae_zero_forall_integral_orthoProjPerp_mul_eq_zero`.

## References

* Gunther Uhlmann, Philipp Zimmermann, *Recovery of Rough Sources in the Inverse Monge-Ampère
  Problem*, arXiv:2610.17519 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Measure Set Filter Metric Module
open scoped CompactlySupported ENNReal FourierTransform Gradient InnerProductSpace SchwartzMap

/-! ### 1. Orthogonal projection onto `ωᗮ` -/

section OrthoProjPerp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection `x ↦ x - ⟪x, ω⟫_ℝ • ω` onto the orthogonal complement `(ℝ ∙ ω)ᗮ` when `‖ω‖ = 1`. -/
def orthoProjPerp (ω x : E) : E :=
  x - ⟪x, ω⟫_ℝ • ω

/-- Definitional formula for `TauCeti.orthoProjPerp`. -/
theorem orthoProjPerp_def (ω : E) : orthoProjPerp ω = fun x ↦ x - ⟪x, ω⟫_ℝ • ω := by
  rfl

@[simp, grind =]
theorem orthoProjPerp_apply (ω x : E) : orthoProjPerp ω x = x - ⟪x, ω⟫_ℝ • ω := by
  rfl

/-- Continuous linear map realizing `TauCeti.orthoProjPerp ω`. -/
def orthoProjPerpCLM (ω : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ ω).smulRight ω

/-- Definitional formula for `TauCeti.orthoProjPerpCLM`. -/
theorem orthoProjPerpCLM_def (ω : E) :
    orthoProjPerpCLM ω = ContinuousLinearMap.id ℝ E - (innerSL ℝ ω).smulRight ω := by
  rfl

@[simp, grind =]
theorem orthoProjPerpCLM_apply (ω x : E) : orthoProjPerpCLM ω x = orthoProjPerp ω x := by
  simp [orthoProjPerpCLM, orthoProjPerp_apply, real_inner_comm]

@[grind =]
theorem orthoProjPerp_zero (ω : E) : orthoProjPerp ω 0 = 0 := by
  simp

theorem orthoProjPerp_add (ω x y : E) :
    orthoProjPerp ω (x + y) = orthoProjPerp ω x + orthoProjPerp ω y := by
  simpa only [orthoProjPerpCLM_apply] using (orthoProjPerpCLM ω).map_add x y

theorem orthoProjPerp_smul (ω : E) (c : ℝ) (x : E) :
    orthoProjPerp ω (c • x) = c • orthoProjPerp ω x := by
  simpa only [orthoProjPerpCLM_apply] using (orthoProjPerpCLM ω).map_smul c x

/-- For a unit vector `ω`, projecting `ω` onto `(ℝ ∙ ω)ᗮ` yields `0`. -/
theorem orthoProjPerp_self {ω : E} (hω : ‖ω‖ = 1) : orthoProjPerp ω ω = 0 := by
  simp [hω]

/-- For a unit vector `ω`, `orthoProjPerp ω x` is orthogonal to `ω`. -/
theorem inner_orthoProjPerp_self {ω : E} (hω : ‖ω‖ = 1) (x : E) :
    ⟪orthoProjPerp ω x, ω⟫_ℝ = 0 := by
  rw [orthoProjPerp_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
  ring

/-- For a unit vector `ω`, `orthoProjPerp ω x` lies in `(ℝ ∙ ω)ᗮ`. -/
theorem orthoProjPerp_mem_orthogonal {ω : E} (hω : ‖ω‖ = 1) (x : E) :
    orthoProjPerp ω x ∈ (ℝ ∙ ω)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (inner_orthoProjPerp_self hω x)

/-- Vectors orthogonal to `ω` are fixed by `orthoProjPerp ω`. -/
theorem orthoProjPerp_eq_self_of_inner_eq_zero {ω x : E} (hx : ⟪x, ω⟫_ℝ = 0) :
    orthoProjPerp ω x = x := by
  simp [hx]

/-- Idempotency of `orthoProjPerp ω` for a unit vector `ω`. -/
theorem orthoProjPerp_orthoProjPerp {ω : E} (hω : ‖ω‖ = 1) (x : E) :
    orthoProjPerp ω (orthoProjPerp ω x) = orthoProjPerp ω x :=
  orthoProjPerp_eq_self_of_inner_eq_zero (inner_orthoProjPerp_self hω x)

/-- Translating along a unit vector `ω` leaves `orthoProjPerp ω` unchanged. -/
theorem orthoProjPerp_add_smul {ω : E} (hω : ‖ω‖ = 1) (x : E) (s : ℝ) :
    orthoProjPerp ω (x + s • ω) = orthoProjPerp ω x := by
  rw [orthoProjPerp_add, orthoProjPerp_smul, orthoProjPerp_self hω, smul_zero, add_zero]

/-- Symmetry (self-adjointness) of `orthoProjPerp ω` in the left inner-product slot. -/
theorem inner_orthoProjPerp_left (ω x y : E) :
    ⟪orthoProjPerp ω x, y⟫_ℝ = ⟪x, orthoProjPerp ω y⟫_ℝ := by
  simp only [orthoProjPerp_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm ω y]
  ring

/-- Symmetry (self-adjointness) of `orthoProjPerp ω` in the right inner-product slot. -/
theorem inner_orthoProjPerp_right (ω x y : E) :
    ⟪x, orthoProjPerp ω y⟫_ℝ = ⟪orthoProjPerp ω x, y⟫_ℝ :=
  (inner_orthoProjPerp_left ω x y).symm

/-- Continuity of `orthoProjPerp ω`. -/
theorem continuous_orthoProjPerp (ω : E) : Continuous (orthoProjPerp ω) := by
  simpa only [← funext (orthoProjPerpCLM_apply ω)] using (orthoProjPerpCLM ω).continuous

/-- Measurability of `orthoProjPerp ω` on a Borel measurable space. -/
theorem measurable_orthoProjPerp [MeasurableSpace E] [BorelSpace E] (ω : E) :
    Measurable (orthoProjPerp ω) :=
  (continuous_orthoProjPerp ω).measurable

/-- Smoothness of `orthoProjPerp ω` to any regularity order. -/
theorem contDiff_orthoProjPerp (ω : E) {n : WithTop ℕ∞} : ContDiff ℝ n (orthoProjPerp ω) := by
  simpa only [← funext (orthoProjPerpCLM_apply ω)] using (orthoProjPerpCLM ω).contDiff

/-- Fréchet derivative of `orthoProjPerp ω` at every point `x : E`. -/
theorem hasFDerivAt_orthoProjPerp (ω x : E) :
    HasFDerivAt (orthoProjPerp ω) (orthoProjPerpCLM ω) x := by
  simpa only [← funext (orthoProjPerpCLM_apply ω)] using (orthoProjPerpCLM ω).hasFDerivAt

/-- In a finite-dimensional real inner product space, `orthoProjPerpCLM ω` is singular (has
determinant `0`) for every unit vector `ω`, since `ω ≠ 0` lies in its kernel. -/
theorem det_orthoProjPerpCLM [FiniteDimensional ℝ E] {ω : E} (hω : ‖ω‖ = 1) :
    (orthoProjPerpCLM ω).det = 0 := by
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hker
  have hmem : ω ∈ LinearMap.ker (orthoProjPerpCLM ω).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, orthoProjPerpCLM_apply]
    exact orthoProjPerp_self hω
  rw [hker, Submodule.mem_bot] at hmem
  rw [hmem, norm_zero] at hω
  exact zero_ne_one hω

end OrthoProjPerp

/-! ### 2. Cylindrical quadratic potential -/

section CylindricalPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cylindrical quadratic potential `x ↦ (1 / 2) * ‖orthoProjPerp ω x‖ ^ 2` invariant along
the direction `ω`. -/
def cylindricalPotential (ω x : E) : ℝ :=
  (1 / 2) * ‖orthoProjPerp ω x‖ ^ 2

/-- Definitional formula for `TauCeti.cylindricalPotential`. -/
theorem cylindricalPotential_def (ω : E) :
    cylindricalPotential ω = fun x ↦ (1 / 2) * ‖orthoProjPerp ω x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem cylindricalPotential_apply (ω x : E) :
    cylindricalPotential ω x = (1 / 2) * ‖orthoProjPerp ω x‖ ^ 2 := by
  rfl

/-- Nonnegativity of `cylindricalPotential`. -/
theorem cylindricalPotential_nonneg (ω x : E) : 0 ≤ cylindricalPotential ω x := by
  rw [cylindricalPotential_apply]
  positivity

/-- Translation invariance of `cylindricalPotential ω` along a unit vector `ω`. -/
theorem cylindricalPotential_add_smul {ω : E} (hω : ‖ω‖ = 1) (x : E) (s : ℝ) :
    cylindricalPotential ω (x + s • ω) = cylindricalPotential ω x := by
  rw [cylindricalPotential_apply, orthoProjPerp_add_smul hω, cylindricalPotential_apply]

/-- Convexity of `cylindricalPotential ω` on any convex set `Ω ⊆ E`. -/
theorem convexOn_cylindricalPotential (ω : E) {Ω : Set E} (hΩ : Convex ℝ Ω) :
    ConvexOn ℝ Ω (cylindricalPotential ω) := by
  have huniv : ConvexOn ℝ Set.univ (cylindricalPotential ω) := by
    have hq := (convexOn_mul_norm_sq_add (E := E) convex_univ (a := 1) zero_le_one 0).comp_linearMap
      (orthoProjPerpCLM ω).toLinearMap
    refine hq.congr fun x _ ↦ ?_
    simp [cylindricalPotential_apply]
  exact huniv.subset (subset_univ Ω) hΩ

/-- Global convexity of `cylindricalPotential ω` on `Set.univ`. -/
theorem convexOn_univ_cylindricalPotential (ω : E) :
    ConvexOn ℝ Set.univ (cylindricalPotential ω) :=
  convexOn_cylindricalPotential ω convex_univ

/-- Smoothness (`C^n` for any `n`, in particular `C^∞`) of `cylindricalPotential ω`. -/
theorem contDiff_cylindricalPotential (ω : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cylindricalPotential ω) := by
  have heq : cylindricalPotential ω = fun x ↦
      (1 / 2 : ℝ) * ⟪orthoProjPerp ω x, orthoProjPerp ω x⟫_ℝ := by
    ext x
    rw [cylindricalPotential_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.mul ((contDiff_orthoProjPerp ω).inner ℝ (contDiff_orthoProjPerp ω))

/-- Gradient computation for `cylindricalPotential ω`: for a unit vector `ω`,
`HasGradientAt (cylindricalPotential ω) (orthoProjPerp ω x) x` at every `x : E`. -/
theorem hasGradientAt_cylindricalPotential [CompleteSpace E] {ω : E} (hω : ‖ω‖ = 1) (x : E) :
    HasGradientAt (cylindricalPotential ω) (orthoProjPerp ω x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hbase : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + 0)
      ((InnerProductSpace.toDual ℝ E) (orthoProjPerp ω x)) (orthoProjPerp ω x) := by
    have hg := hasGradientAt_mul_norm_sq_add (E := E) 1 0 (orthoProjPerp ω x)
    rw [hasGradientAt_iff_hasFDerivAt, one_smul] at hg
    exact hg
  have hcomp : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖orthoProjPerp ω y‖ ^ 2 + 0)
      (((InnerProductSpace.toDual ℝ E) (orthoProjPerp ω x)).comp (orthoProjPerpCLM ω)) x :=
    hbase.comp x (hasFDerivAt_orthoProjPerp ω x)
  have hfun : (fun y : E ↦ (1 / 2 : ℝ) * ‖orthoProjPerp ω y‖ ^ 2 + 0) = cylindricalPotential ω := by
    ext y
    simp [cylindricalPotential_apply]
  have hlin : ((InnerProductSpace.toDual ℝ E) (orthoProjPerp ω x)).comp (orthoProjPerpCLM ω) =
      (InnerProductSpace.toDual ℝ E) (orthoProjPerp ω x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, orthoProjPerpCLM_apply,
      InnerProductSpace.toDual_apply_apply]
    rw [inner_orthoProjPerp_right, orthoProjPerp_orthoProjPerp hω]
  rwa [hfun, hlin] at hcomp

/-- Explicit gradient formula `∇ (cylindricalPotential ω) x = orthoProjPerp ω x` for a unit vector
`ω`. -/
theorem gradient_cylindricalPotential [CompleteSpace E] {ω : E} (hω : ‖ω‖ = 1) (x : E) :
    ∇ (cylindricalPotential ω) x = orthoProjPerp ω x :=
  (hasGradientAt_cylindricalPotential hω x).gradient

/-- **Zero Monge–Ampère measure of the cylindrical potential.** On any open convex subset `Ω` of a
finite-dimensional real inner product space `E`, for every unit vector `ω` and every additive Haar
measure `μ`, the Aleksandrov Monge–Ampère measure of `cylindricalPotential ω` (extended by `⊤` off
`Ω`) vanishes identically. -/
theorem mongeAmpereMeasure_ite_cylindricalPotential_eq_zero [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {ω : E} (hω : ‖ω‖ = 1) {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) :
    mongeAmpereMeasure μ
        (fun x ↦ if x ∈ Ω then (cylindricalPotential ω x : EReal) else ⊤) = 0 := by
  have hgrad : ∇ (cylindricalPotential ω) = orthoProjPerp ω :=
    funext (gradient_cylindricalPotential hω)
  have hH (x : E) : HasFDerivAt (∇ (cylindricalPotential ω)) (orthoProjPerpCLM ω) x := by
    rw [hgrad]
    exact hasFDerivAt_orthoProjPerp ω x
  rw [mongeAmpereMeasure_ite_eq_withDensity_det μ hΩ (convexOn_cylindricalPotential ω hΩc)
    (fun x _ ↦ (hasGradientAt_cylindricalPotential hω x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ (hH x).differentiableAt.differentiableWithinAt)]
  simp only [(hH _).fderiv, det_orthoProjPerpCLM hω, ENNReal.ofReal_zero]
  exact withDensity_zero

end CylindricalPotential

/-! ### 3. Directional X-ray transform and Fubini / Fourier-slice identities -/

section XRayTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directional X-ray transform of `g : E → ℝ` along `ω` evaluated at `x`, integrating `g` over
the line through `orthoProjPerp ω x` parallel to `ω`. -/
def xrayTransform (g : E → ℝ) (ω x : E) : ℝ :=
  ∫ s : ℝ, g (orthoProjPerp ω x + s • ω)

/-- Definitional formula for `TauCeti.xrayTransform`. -/
theorem xrayTransform_def (g : E → ℝ) (ω : E) :
    xrayTransform g ω = fun x ↦ ∫ s : ℝ, g (orthoProjPerp ω x + s • ω) := by
  rfl

@[simp, grind =]
theorem xrayTransform_apply (g : E → ℝ) (ω x : E) :
    xrayTransform g ω x = ∫ s : ℝ, g (orthoProjPerp ω x + s • ω) := by
  rfl

/-- Translation invariance of `xrayTransform g ω` along a unit vector `ω`. -/
theorem xrayTransform_add_smul (g : E → ℝ) {ω : E} (hω : ‖ω‖ = 1) (x : E) (t : ℝ) :
    xrayTransform g ω (x + t • ω) = xrayTransform g ω x := by
  rw [xrayTransform_apply, orthoProjPerp_add_smul hω, xrayTransform_apply]

/-- On `(ℝ ∙ ω)ᗮ`, `xrayTransform g ω y` simplifies to `∫ s : ℝ, g ((y : E) + s • ω)`. -/
theorem xrayTransform_coe_orthogonal (g : E → ℝ) (ω : E) (y : (ℝ ∙ ω)ᗮ) :
    xrayTransform g ω (y : E) = ∫ s : ℝ, g ((y : E) + s • ω) := by
  have hy : ⟪(y : E), ω⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
  rw [xrayTransform_apply, orthoProjPerp_eq_self_of_inner_eq_zero hy]

section FiniteDimensional

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fubini integrability of `xrayTransform g ω` restricted to `(ℝ ∙ ω)ᗮ` for `g ∈ L¹(E)` and
`‖ω‖ = 1`. -/
theorem integrable_xrayTransform_restrict_orthogonal {g : E → ℝ} (hg : Integrable g volume)
    {ω : E} (hω : ‖ω‖ = 1) :
    Integrable (fun y : (ℝ ∙ ω)ᗮ ↦ xrayTransform g ω (y : E)) volume := by
  have hprod : Integrable (fun p : (ℝ ∙ ω)ᗮ × ℝ ↦ g (orthogonalLineEquiv ω hω p))
      (volume.prod volume) :=
    (measurePreserving_orthogonalLineEquiv ω hω).integrable_comp_of_integrable hg
  have heq : (fun y : (ℝ ∙ ω)ᗮ ↦ xrayTransform g ω (y : E)) =
      fun y : (ℝ ∙ ω)ᗮ ↦ ∫ s : ℝ, g (orthogonalLineEquiv ω hω (y, s)) := by
    ext y
    rw [xrayTransform_coe_orthogonal]
    simp only [orthogonalLineEquiv_apply]
  rw [heq]
  exact hprod.integral_prod_left

/-- **Fubini identity for projected test integrals.** For `g ∈ L¹(E)`, a unit vector `ω`, and any
weight `ψ : E → ℝ` whose restriction to `(ℝ ∙ ω)ᗮ` is bounded and a.e. strongly measurable,
`∫ x, ψ (orthoProjPerp ω x) * g x = ∫ y : (ℝ ∙ ω)ᗮ, ψ y * xrayTransform g ω y`. -/
theorem integral_comp_orthoProjPerp_mul_eq {g : E → ℝ} (hg : Integrable g volume)
    {ω : E} (hω : ‖ω‖ = 1) {ψ : E → ℝ}
    (hψ : AEStronglyMeasurable (fun y : (ℝ ∙ ω)ᗮ ↦ ψ (y : E)) volume)
    {C : ℝ} (hC : ∀ y : (ℝ ∙ ω)ᗮ, ‖ψ (y : E)‖ ≤ C) :
    ∫ x : E, ψ (orthoProjPerp ω x) * g x =
      ∫ y : (ℝ ∙ ω)ᗮ, ψ (y : E) * xrayTransform g ω (y : E) := by
  have hmp := measurePreserving_orthogonalLineEquiv ω hω
  rw [← hmp.integral_comp (orthogonalLineEquiv ω hω).toHomeomorph.measurableEmbedding
    (fun x ↦ ψ (orthoProjPerp ω x) * g x)]
  have hcongr :
      (fun p : (ℝ ∙ ω)ᗮ × ℝ ↦
        ψ (orthoProjPerp ω (orthogonalLineEquiv ω hω p)) * g (orthogonalLineEquiv ω hω p)) =
      fun p : (ℝ ∙ ω)ᗮ × ℝ ↦ ψ (p.1 : E) * g (orthogonalLineEquiv ω hω p) := by
    ext ⟨y, s⟩
    have hy : ⟪(y : E), ω⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    rw [orthogonalLineEquiv_apply, orthoProjPerp_add_smul hω,
      orthoProjPerp_eq_self_of_inner_eq_zero hy]
  rw [hcongr, ← integral_mul_integral_line_eq hg ω hω hψ hC]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [xrayTransform_coe_orthogonal]

/-- Specialization of `TauCeti.integral_comp_orthoProjPerp_mul_eq` to compactly supported
continuous test functions `ψ : C_c(E, ℝ)`. -/
theorem integral_compactlySupported_comp_orthoProjPerp_mul_eq {g : E → ℝ}
    (hg : Integrable g volume) {ω : E} (hω : ‖ω‖ = 1) (ψ : C_c(E, ℝ)) :
    ∫ x : E, ψ (orthoProjPerp ω x) * g x =
      ∫ y : (ℝ ∙ ω)ᗮ, ψ (y : E) * xrayTransform g ω (y : E) := by
  let ψb := ψ.toBoundedContinuousFunction
  refine integral_comp_orthoProjPerp_mul_eq hg hω
    (ψ.continuous.comp continuous_subtypeVal).aestronglyMeasurable
    (C := ‖ψb‖) (fun y ↦ ψb.norm_coe_le_norm (y : E))

/-- **Fourier-slice identity for `xrayTransform`.** For `g ∈ L¹(E)`, a unit vector `ω`, and any
frequency `ξ : E` orthogonal to `ω`, the Fourier transform of `x ↦ (g x : ℂ)` at `ξ` equals the
`(ℝ ∙ ω)ᗮ`-Fourier integral of `xrayTransform g ω`. -/
theorem fourier_ofReal_eq_integral_xrayTransform {g : E → ℝ} (hg : Integrable g volume)
    {ω : E} (hω : ‖ω‖ = 1) {ξ : E} (hξ : ⟪ξ, ω⟫_ℝ = 0) :
    𝓕 (fun x : E ↦ (g x : ℂ)) ξ =
      ∫ y : (ℝ ∙ ω)ᗮ, Real.fourierChar (-⟪(y : E), ξ⟫_ℝ) • (xrayTransform g ω (y : E) : ℂ) := by
  have hgC : Integrable (fun x : E ↦ (g x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hg
  have hphaseInt : Integrable (fun x : E ↦ Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g x : ℂ)) volume :=
    (Real.fourierIntegral_convergent_iff ξ).mpr hgC
  have hmp := measurePreserving_orthogonalLineEquiv ω hω
  have hprod : Integrable
      (fun p : (ℝ ∙ ω)ᗮ × ℝ ↦
        Real.fourierChar (-⟪orthogonalLineEquiv ω hω p, ξ⟫_ℝ) •
          (g (orthogonalLineEquiv ω hω p) : ℂ))
      (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hphaseInt
  rw [Real.fourier_eq,
    ← hmp.integral_comp (orthogonalLineEquiv ω hω).toHomeomorph.measurableEmbedding
      (fun x ↦ Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g x : ℂ)),
    integral_prod _ hprod]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hinner (s : ℝ) : ⟪(y : E) + s • ω, ξ⟫_ℝ = ⟪(y : E), ξ⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_comm ξ ω, hξ, mul_zero, add_zero]
  simp only [orthogonalLineEquiv_apply, hinner, Circle.smul_def, integral_smul,
    integral_complex_ofReal, xrayTransform_coe_orthogonal]

end FiniteDimensional

end XRayTransform

/-! ### 4. Projected test-integral vanishing and X-ray injectivity on `L¹(E)` -/

section XRayInjectivity

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extend any compactly supported continuous function `φ : (ℝ ∙ ω)ᗮ → ℝ` to a compactly supported
continuous function `ψ : C_c(E, ℝ)` agreeing with `φ` on `(ℝ ∙ ω)ᗮ`. -/
private lemma exists_compactlySupported_extension_orthogonal {ω : E} (hω : ‖ω‖ = 1)
    {φ : (ℝ ∙ ω)ᗮ → ℝ} (hφ_cont : Continuous φ) (hφ_cpt : HasCompactSupport φ) :
    ∃ ψ : C_c(E, ℝ), ∀ y : (ℝ ∙ ω)ᗮ, ψ (y : E) = φ y := by
  let χ : ℝ → ℝ := fun t ↦ max (1 - |t|) 0
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_zero : χ 0 = 1 := by simp [χ]
  let e := orthogonalLineEquiv ω hω
  let f : E → ℝ := fun x ↦ φ (e.symm x).1 * χ (e.symm x).2
  have hf_cont : Continuous f :=
    (hφ_cont.comp (continuous_fst.comp e.symm.continuous)).mul
      (hχ_cont.comp (continuous_snd.comp e.symm.continuous))
  have hf_cpt : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hφ_cpt.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image e.continuous) ?_
    intro x hx
    rw [Function.mem_support] at hx
    have h1 : φ (e.symm x).1 ≠ 0 := left_ne_zero_of_mul hx
    have h2 : χ (e.symm x).2 ≠ 0 := right_ne_zero_of_mul hx
    have hmem1 : (e.symm x).1 ∈ tsupport φ := subset_tsupport φ h1
    have hmem2 : (e.symm x).2 ∈ Set.Icc (-1 : ℝ) 1 := by
      have hpos : 0 < 1 - |(e.symm x).2| := by
        by_contra hle
        push Not at hle
        exact h2 (max_eq_right hle)
      exact abs_le.mp (by linarith)
    exact ⟨e.symm x, ⟨hmem1, hmem2⟩, e.apply_symm_apply x⟩
  refine ⟨⟨⟨f, hf_cont⟩, hf_cpt⟩, fun y ↦ ?_⟩
  have hsymm : e.symm (y : E) = (y, 0) := by
    apply e.injective
    rw [e.apply_symm_apply]
    simp [e, orthogonalLineEquiv_apply]
  change f (y : E) = φ y
  simp only [f, hsymm, hχ_zero, mul_one]

/-- Every vector in a real inner product space of dimension at least `2` admits a unit orthogonal
vector. -/
private lemma exists_unit_inner_eq_zero_of_two_le_finrank [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) (ξ : E) :
    ∃ ω : E, ‖ω‖ = 1 ∧ ⟪ξ, ω⟫_ℝ = 0 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
  have hspan : Module.finrank ℝ (ℝ ∙ ξ) ≤ 1 := by
    simpa using finrank_span_le_card ({ξ} : Set E)
  have hpos : 0 < Module.finrank ℝ (ℝ ∙ ξ)ᗮ := by omega
  have : Nontrivial (ℝ ∙ ξ)ᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ ξ)ᗮ)
  have hwE : (w : E) ≠ 0 := by simpa using hw
  refine ⟨‖(w : E)‖⁻¹ • (w : E), norm_smul_inv_norm hwE, ?_⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      ((ℝ ∙ ξ)ᗮ.smul_mem ‖(w : E)‖⁻¹ w.property)

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `L¹` Fourier uniqueness for real-valued functions via distributional Fourier inversion. -/
private lemma ae_eq_zero_of_fourier_ofReal_eq_zero {g : E → ℝ} (hg : Integrable g volume)
    (hF : ∀ ξ : E, 𝓕 (fun x : E ↦ (g x : ℂ)) ξ = 0) :
    g =ᵐ[volume] 0 := by
  let gC : E → ℂ := fun x ↦ (g x : ℂ)
  have hgC : Integrable gC volume := Complex.ofRealCLM.integrable_comp hg
  have hg1 : MemLp gC 1 volume := memLp_one_iff_integrable.mpr hgC
  let u : Lp ℂ 1 (volume : Measure E) := hg1.toLp gC
  have hdist : 𝓕 (u : 𝓢'(E, ℂ)) = ((0 : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hgC hg1.coeFn_toLp φ,
      Lp.toTemperedDistribution_zero, zero_apply]
    simp [gC, hF]
  have hu0 : (u : E → ℂ) =ᵐ[volume] 𝓕⁻ ((0 : Lp ℂ 1 (volume : Measure E)) : E → ℂ) :=
    Lp.ae_eq_fourierInv_of_fourier_eq hdist
  have hinv0 : 𝓕⁻ ((0 : Lp ℂ 1 (volume : Measure E)) : E → ℂ) = 0 := by
    ext x
    rw [(Real.fourierInv_congr_ae (Lp.coeFn_zero ℂ 1 (volume : Measure E))) x, Real.fourierInv_eq]
    simp
  have hgC0 : gC =ᵐ[volume] 0 := hg1.coeFn_toLp.symm.trans (hu0.trans (by rw [hinv0]))
  filter_upwards [hgC0] with x hx
  exact Complex.ofReal_eq_zero.mp hx

/-- **Weak-to-strong X-ray vanishing.** If `g ∈ L¹(E)`, `‖ω‖ = 1`, and every compactly supported
continuous test function `ψ : C_c(E, ℝ)` satisfies `∫ x, ψ (orthoProjPerp ω x) * g x = 0`, then
`xrayTransform g ω` vanishes almost everywhere on `(ℝ ∙ ω)ᗮ`. -/
theorem xrayTransform_ae_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero {g : E → ℝ}
    (hg : Integrable g volume) {ω : E} (hω : ‖ω‖ = 1)
    (h : ∀ ψ : C_c(E, ℝ), ∫ x : E, ψ (orthoProjPerp ω x) * g x = 0) :
    (fun y : (ℝ ∙ ω)ᗮ ↦ xrayTransform g ω (y : E)) =ᵐ[volume] 0 := by
  have hint := integrable_xrayTransform_restrict_orthogonal hg hω
  refine hint.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
    fun φ hφ_cont hφ_cpt ↦ ?_
  obtain ⟨ψ, hψ⟩ := exists_compactlySupported_extension_orthogonal hω hφ_cont hφ_cpt
  have heq : (∫ y : (ℝ ∙ ω)ᗮ, φ y • xrayTransform g ω (y : E)) =
      ∫ y : (ℝ ∙ ω)ᗮ, ψ (y : E) * xrayTransform g ω (y : E) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [hψ y, smul_eq_mul]
  rw [heq, ← integral_compactlySupported_comp_orthoProjPerp_mul_eq hg hω ψ]
  exact h ψ

/-- **Projected-test Fourier-slice vanishing.** If `g ∈ L¹(E)`, `‖ω‖ = 1`, and
`∫ x, ψ (orthoProjPerp ω x) * g x = 0` for every `ψ : C_c(E, ℝ)`, then the Fourier transform of
`x ↦ (g x : ℂ)` vanishes at every frequency `ξ` orthogonal to `ω`. -/
theorem fourier_ofReal_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero {g : E → ℝ}
    (hg : Integrable g volume) {ω : E} (hω : ‖ω‖ = 1)
    (h : ∀ ψ : C_c(E, ℝ), ∫ x : E, ψ (orthoProjPerp ω x) * g x = 0)
    {ξ : E} (hξ : ⟪ξ, ω⟫_ℝ = 0) :
    𝓕 (fun x : E ↦ (g x : ℂ)) ξ = 0 := by
  rw [fourier_ofReal_eq_integral_xrayTransform hg hω hξ]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [xrayTransform_ae_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero
    hg hω h] with y hy
  have hy0 : xrayTransform g ω (y : E) = 0 := hy
  change Real.fourierChar (-⟪(y : E), ξ⟫_ℝ) • (xrayTransform g ω (y : E) : ℂ) = 0
  rw [hy0, Complex.ofReal_zero, smul_zero]

/-- **X-ray injectivity on `L¹(E)` in dimension at least `2`.** If `2 ≤ Module.finrank ℝ E`,
`g ∈ L¹(E)`, and `∫ x, ψ (orthoProjPerp ω x) * g x = 0` for every unit vector `ω` and every
`ψ : C_c(E, ℝ)`, then `g =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero
    (hd : 2 ≤ Module.finrank ℝ E) {g : E → ℝ} (hg : Integrable g volume)
    (h : ∀ ω : E, ‖ω‖ = 1 → ∀ ψ : C_c(E, ℝ), ∫ x : E, ψ (orthoProjPerp ω x) * g x = 0) :
    g =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_fourier_ofReal_eq_zero hg fun ξ ↦ ?_
  obtain ⟨ω, hω, hξω⟩ := exists_unit_inner_eq_zero_of_two_le_finrank hd ξ
  exact fourier_ofReal_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero hg hω (h ω hω) hξω

/-- **Two-function X-ray injectivity on a measurable domain.** In dimension
`2 ≤ Module.finrank ℝ E`, if `f₁, f₂ : E → ℝ` are integrable on a measurable set `Ω` and satisfy
`∫ x in Ω, ψ (orthoProjPerp ω x) * f₁ x = ∫ x in Ω, ψ (orthoProjPerp ω x) * f₂ x` for every unit
vector `ω` and every `ψ : C_c(E, ℝ)`, then `f₁ =ᵐ[volume.restrict Ω] f₂`. -/
theorem ae_eq_restrict_of_forall_setIntegral_comp_orthoProjPerp_mul_eq
    (hd : 2 ≤ Module.finrank ℝ E) {Ω : Set E} (hΩ : MeasurableSet Ω)
    {f₁ f₂ : E → ℝ} (hf₁ : IntegrableOn f₁ Ω volume) (hf₂ : IntegrableOn f₂ Ω volume)
    (h : ∀ ω : E, ‖ω‖ = 1 → ∀ ψ : C_c(E, ℝ),
      ∫ x in Ω, ψ (orthoProjPerp ω x) * f₁ x = ∫ x in Ω, ψ (orthoProjPerp ω x) * f₂ x) :
    f₁ =ᵐ[volume.restrict Ω] f₂ := by
  let g : E → ℝ := Ω.indicator (f₁ - f₂)
  have hg : Integrable g volume := (integrable_indicator_iff hΩ).mpr (hf₁.sub hf₂)
  have hg0 : g =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero hd hg fun ω hω ψ ↦ ?_
    let ψb := ψ.toBoundedContinuousFunction
    have hmul (f : E → ℝ) (hf : IntegrableOn f Ω volume) :
        IntegrableOn (fun x ↦ ψ (orthoProjPerp ω x) * f x) Ω volume :=
      hf.bdd_mul (ψ.continuous.comp (continuous_orthoProjPerp ω)).aestronglyMeasurable
        (.of_forall fun x ↦ ψb.norm_coe_le_norm (orthoProjPerp ω x))
    have hind : (fun x : E ↦ ψ (orthoProjPerp ω x) * g x) =
        Ω.indicator (fun x ↦ ψ (orthoProjPerp ω x) * f₁ x - ψ (orthoProjPerp ω x) * f₂ x) := by
      ext x
      by_cases hx : x ∈ Ω
      · simp [g, hx, mul_sub]
      · simp [g, hx]
    rw [hind, integral_indicator hΩ, integral_sub (hmul f₁ hf₁) (hmul f₂ hf₂), h ω hω ψ, sub_self]
  have hres : g =ᵐ[volume.restrict Ω] 0 := ae_restrict_of_ae hg0
  filter_upwards [hres, ae_restrict_mem hΩ] with x hx hxΩ
  have hx' : f₁ x - f₂ x = 0 := by simpa [g, hxΩ] using hx
  exact sub_eq_zero.mp hx'

end XRayInjectivity

section EuclideanSpecialization

/-- Explicit `EuclideanSpace ℝ (Fin n)` specialization of `L¹` X-ray injectivity for `2 ≤ n`. -/
theorem ae_eq_zero_euclideanSpace_of_forall_integral_comp_orthoProjPerp_mul_eq_zero
    {n : ℕ} (hn : 2 ≤ n) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g volume)
    (h : ∀ ω : EuclideanSpace ℝ (Fin n), ‖ω‖ = 1 →
      ∀ ψ : C_c(EuclideanSpace ℝ (Fin n), ℝ),
        ∫ x : EuclideanSpace ℝ (Fin n), ψ (orthoProjPerp ω x) * g x = 0) :
    g =ᵐ[volume] 0 := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  exact ae_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero hd hg h

end EuclideanSpecialization

/-! ### 5. Non-vacuity and one-dimensional sharpness witnesses -/

section Witnesses

/-- **Positive two-dimensional witness** on `EuclideanSpace ℝ (Fin 2)`: along the first coordinate
unit vector `e₀`, `cylindricalPotential e₀` is nontrivial (`cylindricalPotential e₀ e₁ = 1 / 2`),
has gradient `orthoProjPerp e₀`, and has vanishing Aleksandrov Monge–Ampère measure on the open
unit disk. -/
theorem cylindricalPotential_witness_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ‖e₀‖ = 1 ∧
      cylindricalPotential e₀ e₁ = 1 / 2 ∧
      ∇ (cylindricalPotential e₀) e₁ = orthoProjPerp e₀ e₁ ∧
      mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ if ‖x‖ < 1 then (cylindricalPotential e₀ x : EReal) else ⊤) = 0 := by
  intro e₀ e₁
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hinner : ⟪e₁, e₀⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hball : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < 1} =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right]
  refine ⟨he₀, ?_, gradient_cylindricalPotential he₀ e₁, ?_⟩
  · rw [cylindricalPotential_apply, orthoProjPerp_eq_self_of_inner_eq_zero hinner, he₁]
    norm_num
  · exact mongeAmpereMeasure_ite_cylindricalPotential_eq_zero volume he₀
      (Ω := {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < 1})
      (by rw [hball]; exact Metric.isOpen_ball)
      (by rw [hball]; exact convex_ball 0 1)

/-- In one dimension (`ℝ`), projecting along any unit vector collapses every point to `0`. -/
theorem orthoProjPerp_real_eq_zero {ω : ℝ} (hω : ‖ω‖ = 1) (x : ℝ) :
    orthoProjPerp ω x = 0 := by
  have hsq : ω ^ 2 = 1 := by
    rw [Real.norm_eq_abs] at hω
    nlinarith [sq_abs ω]
  rw [orthoProjPerp_apply, RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul]
  calc
    x - ω * x * ω = x * (1 - ω ^ 2) := by ring
    _ = 0 := by rw [hsq, sub_self, mul_zero]

/-- **One-dimensional sharpness counterexample** (`Module.finrank ℝ ℝ = 1`): on `ℝ`, the odd
integrable function `g = (Set.Ioo (-1) 1).indicator id` is not almost everywhere zero, yet its
projected test integrals `∫ x, ψ (orthoProjPerp ω x) * g x` vanish for every unit vector `ω` and
every `ψ : C_c(ℝ, ℝ)`. Thus `2 ≤ Module.finrank ℝ E` is sharp in
`TauCeti.ae_eq_zero_of_forall_integral_comp_orthoProjPerp_mul_eq_zero`. -/
theorem exists_integrable_not_ae_zero_forall_integral_orthoProjPerp_mul_eq_zero :
    ∃ g : ℝ → ℝ,
      Integrable g volume ∧
      (∀ ω : ℝ, ‖ω‖ = 1 → ∀ ψ : C_c(ℝ, ℝ), ∫ x : ℝ, ψ (orthoProjPerp ω x) * g x = 0) ∧
      ¬ (g =ᵐ[volume] 0) := by
  let g : ℝ → ℝ := (Set.Ioo (-1 : ℝ) 1).indicator id
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hg_odd (x : ℝ) : g (-x) = -g x := by
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · have hnx : -x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp [g, hx, hnx]
    · have hnx : -x ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [g, hx, hnx]
  have hg_integral : ∫ x : ℝ, g x = 0 := by
    have hneg : ∫ x : ℝ, g x = -(∫ x : ℝ, g x) := by
      calc
        ∫ x : ℝ, g x = ∫ x : ℝ, g (-x) := (integral_neg_eq_self g volume).symm
        _ = ∫ x : ℝ, -g x := by simp_rw [hg_odd]
        _ = -(∫ x : ℝ, g x) := integral_neg g
    linarith
  have hvanish : ∀ ω : ℝ, ‖ω‖ = 1 → ∀ ψ : C_c(ℝ, ℝ),
      ∫ x : ℝ, ψ (orthoProjPerp ω x) * g x = 0 := by
    intro ω hω ψ
    simp_rw [orthoProjPerp_real_eq_zero hω]
    rw [integral_const_mul, hg_integral, mul_zero]
  have hnot_ae : ¬ (g =ᵐ[volume] 0) := by
    intro hae
    have hpos : 0 < volume (Set.Ioo (0 : ℝ) 1) := by
      rw [Real.volume_Ioo]
      norm_num
    have hzero : volume (Set.Ioo (0 : ℝ) 1) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
      have hxI : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have hgx : g x = x := by simp [g, hxI]
      change g x ≠ 0
      rw [hgx]
      exact ne_of_gt hx.1
    exact hpos.ne' hzero
  exact ⟨g, hg_int, hvanish, hnot_ae⟩

end Witnesses

end TauCeti

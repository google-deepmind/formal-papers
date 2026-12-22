/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import PaperLib.Geometry.Riemannian.SphereSobolev.Compactness
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Equatorial Stereographic Conformal Transform on `W^{1,p}(Sⁿ)`

This module develops the conformal stereographic pullback `T_z f` on `W^{1,p}(Sⁿ)` (`1 < p < n`)
and its membership in `D^{1,p}_0(ℝⁿ)`, critical `L^{p*}` isometry, conformal `C¹` and weak
gradient identities, almost-everywhere and away-from-support pole theorems, chart comparison on
spherical caps away from `z`, and the general-dimension conformal Talenti-profile pullback
identity `T_z 1 = 2^((n - 2)/2) · talentiRaw n 2` (with critical `L^{p*}` mass
`roundSphereVolume n`). All declarations live in `namespace PaperLib` and rely strictly on
standard Lean axioms.

## Main declarations

* `PaperLib.stereoConformalFactor`, `PaperLib.stereoTransform`, `PaperLib.stereoTransformInv`.
* `PaperLib.integrable_abs_stereoTransform_rpow_sobolevConjugate_iff`,
  `PaperLib.integral_abs_stereoTransform_rpow_sobolevConjugate`,
  `PaperLib.eLpNorm_stereoTransform_sobolevConjugate`,
  `PaperLib.memLp_stereoTransform_sobolevConjugate_iff`,
  `PaperLib.integral_abs_rpow_eq_stereoTransform`.
* `PaperLib.stereoPullbackTangent`, `PaperLib.stereoGradient`,
  `PaperLib.gradient_stereoTransform_of_contMDiff`,
  `PaperLib.norm_fderiv_stereoTransform_of_contMDiff`,
  `PaperLib.integral_norm_fderiv_stereoTransform_rpow_of_contMDiff`,
  `PaperLib.norm_mgradient_eq_fderiv_stereoTransform_sub`,
  `PaperLib.norm_tangent_eq_stereoGradient_sub`.
* `PaperLib.hasWeakFDerivOn_stereoTransform_of_hasWeakMGradientLp`,
  `PaperLib.sobolevConjugate_inv_add_finrank_inv`,
  `PaperLib.exists_d1p0_stereoTransform_of_memLp_drift`,
  `PaperLib.ae_memLp_stereoDrift_of_hasWeakMGradientLp`,
  `PaperLib.ae_exists_d1p0_stereoTransform_of_hasWeakMGradientLp`,
  `PaperLib.exists_d1p0_stereoTransform_of_ae_eq_zero_on_sphereBall`.
* `PaperLib.stereoConformalFactor_bounds_on_sphereBall`,
  `PaperLib.norm_equatorialStereo_le_on_sphereBall`,
  `PaperLib.norm_sub_equatorialStereoInv_bounds`,
  `PaperLib.sphereDist_equatorialStereoInv_bounds_on_sphereBall`,
  `PaperLib.stereoTransform_const_one_eq_talentiRaw_two`,
  `PaperLib.integral_abs_stereoTransform_const_one_rpow_sobolevConjugate`.

## References

* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer, 1998.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, AMS, 2000.
* G. Talenti, *Best constant in Sobolev inequality*, Ann. Mat. Pura Appl. (4) 110 (1976),
  353–372.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace PaperLib

/-! ### Section 1: Conformal Factor and Stereographic Transform -/

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (n : ℕ) [Fact (finrank ℝ E = n + 1)]

/-- Equatorial stereographic conformal factor `Ω(y) = 2 / (1 + ‖y‖²)` on `ℝⁿ`. -/
def stereoConformalFactor {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ℝ := 2 / (1 + ‖y‖ ^ 2)

theorem stereoConformalFactor_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    stereoConformalFactor y = 2 / (1 + ‖y‖ ^ 2) := (rfl)

@[simp, grind =] theorem stereoConformalFactor_zero {n : ℕ} :
    stereoConformalFactor (0 : EuclideanSpace ℝ (Fin n)) = 2 := by simp [stereoConformalFactor_def]

/-- Positivity of `stereoConformalFactor`: `0 < Ω(y)`. -/
theorem stereoConformalFactor_pos {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    0 < stereoConformalFactor y := by rw [stereoConformalFactor_def]; positivity

/-- Global upper bound `stereoConformalFactor y ≤ 2`. -/
theorem stereoConformalFactor_le_two {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    stereoConformalFactor y ≤ 2 := div_le_self zero_le_two (le_add_of_nonneg_right (sq_nonneg _))

/-- `stereoOmega z (equatorialStereoInv n z y) = stereoConformalFactor y`. -/
theorem stereoOmega_equatorialStereoInv_eq_conformalFactor (z : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    stereoOmega z (equatorialStereoInv n z y) = stereoConformalFactor y :=
  stereoOmega_equatorialStereoInv n z y

/-- `stereoConformalFactor (equatorialStereo n z x) = stereoOmega z x` for `x ≠ z`. -/
theorem stereoConformalFactor_equatorialStereo {z x : sphere (0 : E) 1} (hx : x ≠ z) :
    stereoConformalFactor (equatorialStereo n z x) = stereoOmega z x := by
  rw [← stereoOmega_equatorialStereoInv_eq_conformalFactor n z (equatorialStereo n z x),
    equatorialStereoInv_equatorialStereo n hx]

/-- Smoothness (`C^∞`) of `stereoConformalFactor`. -/
theorem contDiff_stereoConformalFactor {n : ℕ} : ContDiff ℝ ∞ (stereoConformalFactor (n := n)) :=
  contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun _ ↦ by positivity

/-- Continuity of `stereoConformalFactor`. -/
theorem continuous_stereoConformalFactor {n : ℕ} :
    Continuous (stereoConformalFactor (n := n)) := contDiff_stereoConformalFactor.continuous

/-- Fréchet derivative of `stereoConformalFactor`: `DΩ(y) w = -(4 / (1 + ‖y‖²)²) ⟪y, w⟫`. -/
theorem hasFDerivAt_stereoConformalFactor {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (stereoConformalFactor (n := n))
      ((-(4 / (1 + ‖y‖ ^ 2) ^ 2)) • innerSL ℝ y) y := by
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖u‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ y) y := by
    convert (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add (1 : ℝ) using 1
    ext w; simp [nsmul_eq_mul]
  convert ((((hasDerivAt_inv (by positivity)).comp_hasFDerivAt y h1).const_mul
    (2 : ℝ)).congr_of_eventuallyEq (.of_forall fun u ↦ by
      rw [stereoConformalFactor_def, Function.comp_apply, div_eq_mul_inv] :
      stereoConformalFactor (n := n) =ᶠ[𝓝 y] _)) using 1
  ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring

/-- Euclidean gradient of `log ∘ stereoConformalFactor`: `∇ (log Ω)(y) = -Ω(y) • y`. -/
theorem gradient_log_stereoConformalFactor {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log (stereoConformalFactor u)) y =
      (-stereoConformalFactor y) • y := by
  have hlog : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log (stereoConformalFactor u))
      ((stereoConformalFactor y)⁻¹ • ((-(4 / (1 + ‖y‖ ^ 2) ^ 2)) • innerSL ℝ y)) y := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_log (stereoConformalFactor_pos y).ne').comp_hasFDerivAt y
        (hasFDerivAt_stereoConformalFactor y)
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, hlog.fderiv]
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, stereoConformalFactor_def,
    smul_eq_mul]
  have : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Conformal stereographic pullback `T_z f(y) = Ω(y) ^ ((n - p) / p) * f (Φ_z y)`. -/
def stereoTransform (p : ℝ) (z : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  stereoConformalFactor y ^ (((n : ℝ) - p) / p) * f (equatorialStereoInv n z y)

theorem stereoTransform_def (p : ℝ) (z : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : stereoTransform n p z f y =
      stereoConformalFactor y ^ (((n : ℝ) - p) / p) * f (equatorialStereoInv n z y) := (rfl)

/-- Inverse conformal stereographic transform (`0` at `x = z`). -/
def stereoTransformInv (p : ℝ) (z : sphere (0 : E) 1) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : sphere (0 : E) 1) : ℝ := by
  classical exact if x = z then 0
    else stereoOmega z x ^ (-(((n : ℝ) - p) / p)) * g (equatorialStereo n z x)

theorem stereoTransformInv_def (p : ℝ) (z : sphere (0 : E) 1) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : sphere (0 : E) 1) : stereoTransformInv n p z g x = by
      classical exact if x = z then 0
        else stereoOmega z x ^ (-(((n : ℝ) - p) / p)) * g (equatorialStereo n z x) := (rfl)

@[simp, grind =] theorem stereoTransform_zero (p : ℝ) (z : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) : stereoTransform n p z 0 y = 0 := by simp [stereoTransform_def]

@[simp, grind =] theorem stereoTransform_add (p : ℝ) (z : sphere (0 : E) 1)
    (f₁ f₂ : sphere (0 : E) 1 → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    stereoTransform n p z (f₁ + f₂) y =
      stereoTransform n p z f₁ y + stereoTransform n p z f₂ y := by
  simp only [stereoTransform_def, Pi.add_apply, mul_add]

@[simp, grind =] theorem stereoTransform_sub (p : ℝ) (z : sphere (0 : E) 1)
    (f₁ f₂ : sphere (0 : E) 1 → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    stereoTransform n p z (f₁ - f₂) y =
      stereoTransform n p z f₁ y - stereoTransform n p z f₂ y := by
  simp only [stereoTransform_def, Pi.sub_apply, mul_sub]

@[simp, grind =] theorem stereoTransform_neg (p : ℝ) (z : sphere (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    stereoTransform n p z (-f) y = -stereoTransform n p z f y := by
  simp only [stereoTransform_def, Pi.neg_apply, mul_neg]

@[simp, grind =] theorem stereoTransform_smul (p : ℝ) (z : sphere (0 : E) 1) (c : ℝ)
    (f : sphere (0 : E) 1 → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    stereoTransform n p z (c • f) y = c * stereoTransform n p z f y := by
  simp only [stereoTransform_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Nonnegativity preservation for `stereoTransform`. -/
theorem stereoTransform_nonneg (p : ℝ) (z : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ}
    (hf : ∀ x, 0 ≤ f x) (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ stereoTransform n p z f y :=
  mul_nonneg (Real.rpow_nonneg (stereoConformalFactor_pos y).le _) (hf _)

@[simp, grind =] theorem stereoTransformInv_self (p : ℝ) (z : sphere (0 : E) 1)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : stereoTransformInv n p z g z = 0 := by
  simp [stereoTransformInv_def]

/-- Formula for `stereoTransformInv` away from the pole (`x ≠ z`). -/
theorem stereoTransformInv_of_ne (p : ℝ) {z x : sphere (0 : E) 1}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hx : x ≠ z) : stereoTransformInv n p z g x =
      stereoOmega z x ^ (-(((n : ℝ) - p) / p)) * g (equatorialStereo n z x) := by
  simp [stereoTransformInv_def, hx]

@[simp, grind =] theorem stereoTransform_stereoTransformInv (p : ℝ) (z : sphere (0 : E) 1)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    stereoTransform n p z (stereoTransformInv n p z g) y = g y := by
  rw [stereoTransform_def, stereoTransformInv_of_ne n p g (equatorialStereoInv_ne n z y),
    stereoOmega_equatorialStereoInv_eq_conformalFactor, equatorialStereo_equatorialStereoInv,
    ← mul_assoc, ← Real.rpow_add (stereoConformalFactor_pos y), add_neg_cancel, Real.rpow_zero,
    one_mul]

@[simp, grind =] theorem stereoTransformInv_stereoTransform (p : ℝ) {z x : sphere (0 : E) 1}
    (f : sphere (0 : E) 1 → ℝ) (hx : x ≠ z) :
    stereoTransformInv n p z (stereoTransform n p z f) x = f x := by
  rw [stereoTransformInv_of_ne n p _ hx, stereoTransform_def,
    equatorialStereoInv_equatorialStereo n hx, stereoConformalFactor_equatorialStereo n hx,
    ← mul_assoc, ← Real.rpow_add (stereoOmega_pos_iff.mpr hx), neg_add_cancel, Real.rpow_zero,
    one_mul]

end BasicDefs

/-! ### Section 2: Critical `L^{p*}` Isometry and Subcritical `L^p` Pullback -/

section LpPullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (n : ℕ) [Fact (finrank ℝ E = n + 1)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_stereoTransform_rpow_sobolevConjugate {p : ℝ} (hp : 0 < p) (hpn : p < n)
    (z : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    |stereoTransform n p z f y| ^ sobolevConjugate n p =
      (2 / (1 + ‖y‖ ^ 2)) ^ n * |f (equatorialStereoInv n z y)| ^ sobolevConjugate n p := by
  have hΩ := stereoConformalFactor_pos y
  rw [stereoTransform_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hΩ _),
    Real.mul_rpow (Real.rpow_pos_of_pos hΩ _).le (abs_nonneg _), ← Real.rpow_mul hΩ.le,
    sub_div_mul_sobolevConjugate hp.ne' hpn, Real.rpow_natCast, stereoConformalFactor_def]

private theorem volume_ac_withDensity_stereo (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪
      volume.withDensity (fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ n)) :=
  withDensity_absolutelyContinuous' (by fun_prop)
    (.of_forall fun _ ↦ (ENNReal.ofReal_pos.mpr (by positivity)).ne')

private theorem quasiMeasurePreserving_equatorialStereoInv (hn : 1 ≤ n) (z : sphere (0 : E) 1) :
    QuasiMeasurePreserving (equatorialStereoInv n z) volume
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
  ⟨(measurableEmbedding_equatorialStereoInv n z).measurable.aemeasurable, by
    rw [← map_withDensity_equatorialStereoInv n hn z]
    exact (volume_ac_withDensity_stereo n).map
      (measurableEmbedding_equatorialStereoInv n z).measurable⟩

private theorem aestronglyMeasurable_comp_equatorialStereoInv_iff {F : Type*}
    [TopologicalSpace F] (hn : 1 ≤ n) (z : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → F} :
    AEStronglyMeasurable (fun y ↦ f (equatorialStereoInv n z y)) volume ↔
      AEStronglyMeasurable f (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  rw [← map_withDensity_equatorialStereoInv n hn z,
    (measurableEmbedding_equatorialStereoInv n z).aestronglyMeasurable_map_iff]
  exact ⟨fun h ↦ h.mono_ac (withDensity_absolutelyContinuous _ _),
    fun h ↦ h.mono_ac (volume_ac_withDensity_stereo n)⟩

private theorem aestronglyMeasurable_stereoTransform_iff (hn : 1 ≤ n) (p : ℝ)
    (z : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ} :
    AEStronglyMeasurable (stereoTransform n p z f) volume ↔
      AEStronglyMeasurable f (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  have hc (α : ℝ) : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ stereoConformalFactor y ^ α) :=
    continuous_stereoConformalFactor.rpow_const fun y ↦ Or.inl (stereoConformalFactor_pos y).ne'
  rw [← aestronglyMeasurable_comp_equatorialStereoInv_iff n hn z]
  refine ⟨fun h ↦ ((hc (-(((n : ℝ) - p) / p))).aestronglyMeasurable.mul h).congr
      (.of_forall fun y ↦ ?_), fun h ↦ (hc (((n : ℝ) - p) / p)).aestronglyMeasurable.mul h⟩
  simp only [Pi.mul_apply, stereoTransform_def, ← mul_assoc,
    ← Real.rpow_add (stereoConformalFactor_pos y), neg_add_cancel, Real.rpow_zero, one_mul]

/-- Critical `L^{p*}` integrability equivalence for `stereoTransform` (`1 ≤ n`, `0 < p < n`). -/
theorem integrable_abs_stereoTransform_rpow_sobolevConjugate_iff (hn : 1 ≤ n) {p : ℝ}
    (hp : 0 < p) (hpn : p < n) (z : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ} :
    Integrable (fun y ↦ |stereoTransform n p z f y| ^ sobolevConjugate n p) volume ↔
      Integrable (fun x ↦ |f x| ^ sobolevConjugate n p)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  rw [integrable_riemannianVolume_sphere_iff_equatorialStereo n hn z]
  exact integrable_congr (.of_forall fun y ↦ by
    simpa only [smul_eq_mul] using abs_stereoTransform_rpow_sobolevConjugate n hp hpn z f y)

/-- **Exact critical `L^{p*}` isometry**: `∫ |T_z f|^{p*} = ∫_{Sⁿ} |f|^{p*} dV`. -/
theorem integral_abs_stereoTransform_rpow_sobolevConjugate (hn : 1 ≤ n) {p : ℝ}
    (hp : 0 < p) (hpn : p < n) (z : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin n), |stereoTransform n p z f y| ^ sobolevConjugate n p =
      ∫ x : sphere (0 : E) 1, |f x| ^ sobolevConjugate n p
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  rw [integral_riemannianVolume_sphere_eq_equatorialStereo n hn z]
  exact integral_congr_ae (.of_forall fun y ↦ by
    simpa only [smul_eq_mul] using abs_stereoTransform_rpow_sobolevConjugate n hp hpn z f y)

/-- **Exact critical `eLpNorm` isometry** for `stereoTransform`. -/
theorem eLpNorm_stereoTransform_sobolevConjugate (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) (hpn : p < n)
    (z : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) :
    eLpNorm (stereoTransform n p z f) (ENNReal.ofReal (sobolevConjugate n p)) volume =
      eLpNorm f (ENNReal.ofReal (sobolevConjugate n p))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  by_cases hmeas : AEStronglyMeasurable f (riemannianVolume (𝓡 n) (sphere (0 : E) 1))
  · have hpos := sobolevConjugate_pos hp hpn
    have hne : ENNReal.ofReal (sobolevConjugate n p) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    rw [eLpNorm_eq_eLpNorm' hne ENNReal.ofReal_ne_top
        ((aestronglyMeasurable_stereoTransform_iff n hn p z).mpr hmeas),
      eLpNorm_eq_eLpNorm' hne ENNReal.ofReal_ne_top hmeas, eLpNorm', eLpNorm',
      ENNReal.toReal_ofReal hpos.le, lintegral_riemannianVolume_sphere_eq_equatorialStereo n hn z]
    congr 1; refine lintegral_congr fun y ↦ ?_
    simp only [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpos.le,
      abs_stereoTransform_rpow_sobolevConjugate n hp hpn z f y]
    rw [ENNReal.ofReal_mul (by positivity)]
  · rw [eLpNorm_of_not_aestronglyMeasurable
      (by rwa [aestronglyMeasurable_stereoTransform_iff n hn p z]),
      eLpNorm_of_not_aestronglyMeasurable hmeas]

/-- Critical `MemLp` equivalence for `stereoTransform` (`1 ≤ n`, `0 < p < n`). -/
theorem memLp_stereoTransform_sobolevConjugate_iff (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) (hpn : p < n)
    (z : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ} :
    MemLp (stereoTransform n p z f) (ENNReal.ofReal (sobolevConjugate n p)) volume ↔
      MemLp f (ENNReal.ofReal (sobolevConjugate n p))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  have hpos : 0 < ENNReal.ofReal (sobolevConjugate n p) :=
    ENNReal.ofReal_pos.mpr (sobolevConjugate_pos hp hpn)
  rw [memLp_iff_eLpNorm_of_pos hpos, memLp_iff_eLpNorm_of_pos hpos,
    eLpNorm_stereoTransform_sobolevConjugate n hn hp hpn z f]

/-- **Subcritical `L^p` weighted pullback**:
`∫_{Sⁿ} |f|^p dV = ∫_{ℝⁿ} (2 / (1 + ‖y‖²))^p * |T_z f(y)|^p dy`. -/
theorem integral_abs_rpow_eq_stereoTransform (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    (z : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) :
    ∫ x : sphere (0 : E) 1, |f x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (2 / (1 + ‖y‖ ^ 2)) ^ p * |stereoTransform n p z f y| ^ p := by
  rw [integral_riemannianVolume_sphere_eq_equatorialStereo n hn z]
  refine integral_congr_ae (.of_forall fun y ↦ ?_); have hΩ := stereoConformalFactor_pos y
  simp only [smul_eq_mul, stereoTransform_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hΩ _),
    Real.mul_rpow (Real.rpow_pos_of_pos hΩ _).le (abs_nonneg _), ← Real.rpow_mul hΩ.le, ← mul_assoc]
  rw [← stereoConformalFactor_def, ← Real.rpow_add hΩ,
    show p + ((n : ℝ) - p) / p * p = (n : ℝ) by rw [div_mul_cancel₀ _ hp.ne']; ring,
    Real.rpow_natCast]

end LpPullback

/-! ### Section 3: Conformal Gradient Identity for `C¹` Functions -/

section C1Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (n : ℕ) [Fact (finrank ℝ E = n + 1)]

/-- Coordinate pullback of `v ∈ T_{Φ_z y} Sⁿ` to `ℝⁿ` via `⟪ξ, w⟫ = ⟪v, d(Φ_z)_y w⟫`. -/
def stereoPullbackTangent (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n))
    (v : TangentSpace (𝓡 n) (equatorialStereoInv n z y)) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    ((innerSL ℝ v).comp (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y))

/-- Defining inner-product relation `⟪stereoPullbackTangent n z y v, w⟫ = ⟪v, d(Φ_z)_y w⟫`. -/
theorem inner_stereoPullbackTangent (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n))
    (v : TangentSpace (𝓡 n) (equatorialStereoInv n z y)) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪stereoPullbackTangent n z y v, w⟫_ℝ =
      ⟪v, mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y w⟫_ℝ := by
  rw [stereoPullbackTangent, InnerProductSpace.toDual_symm_apply]; rfl

@[simp] theorem stereoPullbackTangent_zero (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    stereoPullbackTangent n z y 0 = 0 :=
  ext_inner_right ℝ fun w ↦ by simp [inner_stereoPullbackTangent]

@[simp] theorem stereoPullbackTangent_add (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n))
    (v₁ v₂ : TangentSpace (𝓡 n) (equatorialStereoInv n z y)) :
    stereoPullbackTangent n z y (v₁ + v₂) =
      stereoPullbackTangent n z y v₁ + stereoPullbackTangent n z y v₂ :=
  ext_inner_right ℝ fun w ↦ by simp [inner_stereoPullbackTangent, inner_add_left]

@[simp] theorem stereoPullbackTangent_sub (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n))
    (v₁ v₂ : TangentSpace (𝓡 n) (equatorialStereoInv n z y)) :
    stereoPullbackTangent n z y (v₁ - v₂) =
      stereoPullbackTangent n z y v₁ - stereoPullbackTangent n z y v₂ :=
  ext_inner_right ℝ fun w ↦ by simp [inner_stereoPullbackTangent, inner_sub_left]

@[simp] theorem stereoPullbackTangent_smul (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (v : TangentSpace (𝓡 n) (equatorialStereoInv n z y)) :
    stereoPullbackTangent n z y (c • v) = c • stereoPullbackTangent n z y v :=
  ext_inner_right ℝ fun w ↦ by simp [inner_stereoPullbackTangent, real_inner_smul_left]

/-- **Conformal norm identity**: `‖stereoPullbackTangent n z y v‖ = Ω(y) * ‖v‖`. -/
theorem norm_stereoPullbackTangent (z : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n))
    (v : TangentSpace (𝓡 n) (equatorialStereoInv n z y)) :
    ‖stereoPullbackTangent n z y v‖ = stereoConformalFactor y * ‖v‖ := by
  set Ω := stereoConformalFactor y; have hΩ : 0 < Ω := stereoConformalFactor_pos y
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) (equatorialStereoInv n z y) :=
    LinearIsometry.toLinearIsometryEquiv
      { toLinearMap := Ω⁻¹ • (mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y).toLinearMap
        norm_map' a := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [← real_inner_self_eq_norm_sq]
          change ⟪Ω⁻¹ • mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y a,
            Ω⁻¹ • mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y a⟫_ℝ = ‖a‖ ^ 2
          rw [real_inner_smul_left, real_inner_smul_right, inner_mfderiv_equatorialStereoInv,
            ← stereoConformalFactor_def, real_inner_self_eq_norm_sq]
          change Ω⁻¹ * (Ω⁻¹ * (Ω ^ 2 * ‖a‖ ^ 2)) = ‖a‖ ^ 2
          have : Ω ≠ 0 := hΩ.ne'; field_simp } rfl
  have heq : stereoPullbackTangent n z y v = Ω • e.symm v := by
    apply ext_inner_right ℝ; intro w
    rw [inner_stereoPullbackTangent, real_inner_smul_left, ← e.inner_map_map (e.symm v) w,
      e.apply_symm_apply]
    change ⟪v, mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y w⟫_ℝ =
      Ω * ⟪v, Ω⁻¹ • mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y w⟫_ℝ
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hΩ.ne', one_mul]
  rw [heq, norm_smul, Real.norm_of_nonneg hΩ.le, e.symm.norm_map]

/-- Pullback of `mgradient (𝓡 n) f` along `Φ_z` equals `∇ (f ∘ Φ_z)`. -/
theorem stereoPullbackTangent_mgradient (z : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (y : EuclideanSpace ℝ (Fin n)) :
    stereoPullbackTangent n z y (Manifold.mgradient (𝓡 n) f (equatorialStereoInv n z y)) =
      ∇ (f ∘ equatorialStereoInv n z) y := by
  apply ext_inner_right ℝ; intro w
  rw [inner_stereoPullbackTangent, Manifold.inner_mgradient, inner_gradient_left]
  exact (ContinuousLinearMap.comp_apply _ _ w).symm.trans ((DFunLike.congr_fun
    (mvfderiv_comp y ((hf _).mdifferentiableAt one_ne_zero)
      ((contMDiff_equatorialStereoInv n z).mdifferentiable (by simp) y)) w).symm.trans
    (mvfderiv_eq_fderiv_apply (f ∘ equatorialStereoInv n z) y w))

/-- Pullback of `stereoDrift n p z` along `Φ_z` equals `((n - p) / p) • ∇ (log ∘ Ω)`. -/
theorem stereoPullbackTangent_stereoDrift (p : ℝ) (z : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    stereoPullbackTangent n z y (stereoDrift n p z (equatorialStereoInv n z y)) =
      (((n : ℝ) - p) / p) •
        ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log (stereoConformalFactor u)) y := by
  set x := equatorialStereoInv n z y
  have hgrad_h : Manifold.mgradient (𝓡 n) (fun q : sphere (0 : E) 1 ↦ ⟪(z : E), (q : E)⟫_ℝ) x =
      (sphereTangentEquiv x).symm
        ⟨(z : E) - ⟪(x : E), (z : E)⟫_ℝ • (x : E), sub_inner_smul_mem_orthogonal z x⟩ := by
    apply (sphereTangentEquiv x).injective; apply Subtype.ext
    rw [LinearIsometryEquiv.apply_symm_apply, ← mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
      mvfderiv_coe_mgradient_inner_coe_sphere]
    change (z : E) - ⟪(z : E), (x : E)⟫_ℝ • (x : E) = (z : E) - ⟪(x : E), (z : E)⟫_ℝ • (x : E)
    rw [real_inner_comm]
  have hdrift_eq : stereoDrift n p z x =
      (-(((n : ℝ) - p) / p) * (stereoConformalFactor y)⁻¹) •
        Manifold.mgradient (𝓡 n) (fun q : sphere (0 : E) 1 ↦ ⟪(z : E), (q : E)⟫_ℝ) x := by
    rw [hgrad_h, stereoDrift_def, one_sub_inner_equatorialStereoInv n z y, ← map_smul]; rfl
  have hcont_h : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun q : sphere (0 : E) 1 ↦ ⟪(z : E), (q : E)⟫_ℝ) :=
    ((innerSL ℝ (z : E)).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := 1))).congr
      fun _ ↦ innerSL_apply_apply ℝ _ _
  have hcomp_eq : (fun q : sphere (0 : E) 1 ↦ ⟪(z : E), (q : E)⟫_ℝ) ∘ equatorialStereoInv n z =
      fun u ↦ 1 - stereoConformalFactor u := funext fun u ↦ by
    have h1 := one_sub_inner_equatorialStereoInv n z u; rw [real_inner_comm] at h1
    simp only [Function.comp_apply, stereoConformalFactor_def]; linarith
  rw [hdrift_eq, stereoPullbackTangent_smul, stereoPullbackTangent_mgradient n z hcont_h y,
    hcomp_eq]
  apply ext_inner_right ℝ; intro w
  have hfderiv := ((hasFDerivAt_stereoConformalFactor y).const_sub (1 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl : (fun u ↦ 1 - stereoConformalFactor u) =ᶠ[𝓝 y] _)
  rw [real_inner_smul_left, real_inner_smul_left, inner_gradient_left,
    gradient_log_stereoConformalFactor, real_inner_smul_left, hfderiv.fderiv]
  simp only [neg_apply, smul_apply, innerSL_apply_apply, stereoConformalFactor_def, smul_eq_mul]
  have : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Pulled-back Euclidean gradient vector field associated with weak gradient `g` and `f`. -/
def stereoGradient (p : ℝ) (z : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ)
    (g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  stereoConformalFactor y ^ (((n : ℝ) - p) / p) • stereoPullbackTangent n z y
    (g (equatorialStereoInv n z y) +
      f (equatorialStereoInv n z y) • stereoDrift n p z (equatorialStereoInv n z y))

theorem stereoGradient_def (p : ℝ) (z : sphere (0 : E) 1) (f : sphere (0 : E) 1 → ℝ)
    (g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x) (y : EuclideanSpace ℝ (Fin n)) :
    stereoGradient n p z f g y = stereoConformalFactor y ^ (((n : ℝ) - p) / p) •
      stereoPullbackTangent n z y (g (equatorialStereoInv n z y) +
        f (equatorialStereoInv n z y) • stereoDrift n p z (equatorialStereoInv n z y)) := (rfl)

/-- **Exact pointwise norm identity for `stereoGradient`**. -/
theorem norm_stereoGradient {p : ℝ} (hp : p ≠ 0) (z : sphere (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ) (g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖stereoGradient n p z f g y‖ = stereoConformalFactor y ^ ((n : ℝ) / p) *
      ‖g (equatorialStereoInv n z y) +
        f (equatorialStereoInv n z y) • stereoDrift n p z (equatorialStereoInv n z y)‖ := by
  have hΩ := stereoConformalFactor_pos y
  rw [stereoGradient_def, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hΩ _).le,
    norm_stereoPullbackTangent, ← mul_assoc, ← Real.rpow_add_one hΩ.ne']
  congr 2; field_simp; ring

private theorem gradient_stereoConformalFactor_rpow {n : ℕ} (α : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ stereoConformalFactor u ^ α) y =
      (stereoConformalFactor y ^ α * α) •
        ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log (stereoConformalFactor u)) y := by
  have hΩ := stereoConformalFactor_pos y
  have hpow := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hΩ.ne')).comp_hasFDerivAt y
    (hasFDerivAt_stereoConformalFactor y)
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left,
    (show HasFDerivAt (fun u ↦ stereoConformalFactor u ^ α) _ y from hpow).fderiv,
    real_inner_smul_left, gradient_log_stereoConformalFactor, real_inner_smul_left]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [Real.rpow_sub hΩ, Real.rpow_one, stereoConformalFactor_def]
  have : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- **Exact `C¹` gradient identity**: `∇ (T_z f)(y) = stereoGradient n p z f (mgradient f) y`. -/
theorem gradient_stereoTransform_of_contMDiff (p : ℝ) (z : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (stereoTransform n p z f) y =
      stereoGradient n p z f (Manifold.mgradient (𝓡 n) f) y := by
  set α : ℝ := ((n : ℝ) - p) / p
  have hpow_diff : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin n) ↦
      stereoConformalFactor u ^ α) y :=
    ((contDiff_stereoConformalFactor.rpow_const_of_ne fun u ↦
      (stereoConformalFactor_pos u).ne').differentiable (by simp)) y
  have hf_diff : DifferentiableAt ℝ (f ∘ equatorialStereoInv n z) y :=
    ((hf.comp ((contMDiff_equatorialStereoInv n z).of_le le_top)).contDiff.differentiable
      one_ne_zero) y
  have hfun : stereoTransform n p z f =
      (fun u ↦ stereoConformalFactor u ^ α) * (f ∘ equatorialStereoInv n z) :=
    funext fun u ↦ stereoTransform_def n p z f u
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, hfun, (hpow_diff.hasFDerivAt.mul hf_diff.hasFDerivAt).fderiv,
    stereoGradient_def, stereoPullbackTangent_add, stereoPullbackTangent_smul,
    stereoPullbackTangent_mgradient n z hf y, stereoPullbackTangent_stereoDrift n p z y]
  simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left,
    ← inner_gradient_left (𝕜 := ℝ), smul_eq_mul, Function.comp_apply]
  rw [gradient_stereoConformalFactor_rpow α y, real_inner_smul_left]; ring

/-- **Pointwise Fréchet derivative norm identity for `C¹` functions**. -/
theorem norm_fderiv_stereoTransform_of_contMDiff {p : ℝ} (hp : p ≠ 0) (z : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (y : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (stereoTransform n p z f) y‖ = (2 / (1 + ‖y‖ ^ 2)) ^ ((n : ℝ) / p) *
      ‖Manifold.mgradient (𝓡 n) f (equatorialStereoInv n z y) +
        f (equatorialStereoInv n z y) • stereoDrift n p z (equatorialStereoInv n z y)‖ := by
  rw [← norm_gradient_eq_norm_fderiv, gradient_stereoTransform_of_contMDiff n p z hf y,
    norm_stereoGradient n hp, stereoConformalFactor_def]

/-- Inverse gradient identity for general `(f, g)` in terms of `stereoGradient`. -/
theorem norm_tangent_eq_stereoGradient_sub {p : ℝ} (hp : p ≠ 0) (z : sphere (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ) (g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖g (equatorialStereoInv n z y)‖ = stereoConformalFactor y ^ (-((n : ℝ) / p)) *
      ‖stereoGradient n p z f g y - (((n : ℝ) - p) / p * stereoTransform n p z f y) •
        ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log (stereoConformalFactor u)) y‖ := by
  have hΩ := stereoConformalFactor_pos y
  have hdiff : stereoGradient n p z f g y -
      (((n : ℝ) - p) / p * stereoTransform n p z f y) •
        ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log (stereoConformalFactor u)) y =
      stereoConformalFactor y ^ (((n : ℝ) - p) / p) •
        stereoPullbackTangent n z y (g (equatorialStereoInv n z y)) := by
    rw [stereoGradient_def, stereoPullbackTangent_add, stereoPullbackTangent_smul,
      stereoPullbackTangent_stereoDrift n p z y, stereoTransform_def, smul_add, smul_smul,
      smul_smul, mul_comm (((n : ℝ) - p) / p), mul_assoc, add_sub_cancel_right]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hΩ _).le,
    norm_stereoPullbackTangent, ← mul_assoc, ← mul_assoc, mul_assoc (stereoConformalFactor y ^ _),
    ← Real.rpow_add_one hΩ.ne', ← Real.rpow_add hΩ,
    show -((n : ℝ) / p) + (((n : ℝ) - p) / p + 1) = 0 by field_simp; ring, Real.rpow_zero, one_mul]

/-- **Inverse pointwise gradient identity** for `C¹` functions. -/
theorem norm_mgradient_eq_fderiv_stereoTransform_sub {p : ℝ} (hp : p ≠ 0) (z : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (y : EuclideanSpace ℝ (Fin n)) :
    ‖Manifold.mgradient (𝓡 n) f (equatorialStereoInv n z y)‖ =
      stereoConformalFactor y ^ (-((n : ℝ) / p)) *
        ‖∇ (stereoTransform n p z f) y - (((n : ℝ) - p) / p * stereoTransform n p z f y) •
          ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.log (stereoConformalFactor u)) y‖ := by
  rw [gradient_stereoTransform_of_contMDiff n p z hf y]
  exact norm_tangent_eq_stereoGradient_sub n hp z f (Manifold.mgradient (𝓡 n) f) y

/-- **Integral conformal gradient identity for `stereoGradient`** (`1 ≤ n`, `0 < p`). -/
theorem integral_norm_stereoGradient_rpow [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) (z : sphere (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ) (g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖stereoGradient n p z f g y‖ ^ p =
      ∫ x : sphere (0 : E) 1, ‖g x + f x • stereoDrift n p z x‖ ^ p
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  rw [integral_riemannianVolume_sphere_eq_equatorialStereo n hn z]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hΩ := stereoConformalFactor_pos y
  simpa only [smul_eq_mul] using by
    rw [norm_stereoGradient n hp.ne', Real.mul_rpow (Real.rpow_pos_of_pos hΩ _).le (norm_nonneg _),
      ← Real.rpow_mul hΩ.le, div_mul_cancel₀ _ hp.ne', Real.rpow_natCast, stereoConformalFactor_def]

/-- **Integral conformal gradient identity for `C¹` functions** (`1 ≤ n`, `0 < p`). -/
theorem integral_norm_fderiv_stereoTransform_rpow_of_contMDiff [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) (z : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (stereoTransform n p z f) y‖ ^ p =
      ∫ x : sphere (0 : E) 1, ‖Manifold.mgradient (𝓡 n) f x + f x • stereoDrift n p z x‖ ^ p
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  rw [← integral_norm_stereoGradient_rpow n hn hp z f (Manifold.mgradient (𝓡 n) f)]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [← norm_gradient_eq_norm_fderiv, gradient_stereoTransform_of_contMDiff n p z hf])

end C1Gradient

/-! ### Section 4: Weak Sobolev Lift to `D^{1,p}_0(ℝⁿ)` -/

section WeakSobolevLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (n : ℕ) [Fact (finrank ℝ E = n + 1)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem extChartAt_neg_symm_two_smul (z : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    (extChartAt (𝓡 n) (-z)).symm ((2 : ℝ) • y) = equatorialStereoInv n z y := by
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
    chartAt_sphere, neg_neg, equatorialStereoInv_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem stereoPullbackTangent_eq_two_smul_chartGradientRep (z : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) (g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x) :
    stereoPullbackTangent n z y (g (equatorialStereoInv n z y)) =
      (2 : ℝ) • Manifold.chartGradientRep (I := 𝓡 n) (-z) ((2 : ℝ) • y)
        (g ((extChartAt (𝓡 n) (-z)).symm ((2 : ℝ) • y))) := by
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hfun : equatorialStereoInv n z = (extChartAt (𝓡 n) (-z)).symm ∘ L :=
    funext fun u ↦ (extChartAt_neg_symm_two_smul n z u).symm
  have hsymm : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (-z)).symm (L y) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (-z)).contMDiffAt
      (by simp [chartAt_sphere, stereographic'_target])).mdifferentiableAt one_ne_zero
  have hcomp : mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y =
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (-z)).symm (L y)).comp
        (mfderiv (𝓡 n) (𝓡 n) L y) := by
    rw [hfun]; exact mfderiv_comp y hsymm L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hch : (extChartAt (𝓡 n) (-z)).symm (L y) = equatorialStereoInv n z y :=
    extChartAt_neg_symm_two_smul n z y
  apply ext_inner_right ℝ; intro w
  rw [inner_stereoPullbackTangent, real_inner_smul_left, Manifold.inner_chartGradientRep]
  have happly : mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y w =
      (2 : ℝ) • mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (-z)).symm (L y) w := by
    have h1 := DFunLike.congr_fun hcomp w
    have hmfL : mfderiv (𝓡 n) (𝓡 n) L y w = (2 : ℝ) • (w : TangentSpace (𝓡 n) (L y)) := by
      rw [L.hasFDerivAt.hasMFDerivAt.mfderiv]; rfl
    change mfderiv (𝓡 n) (𝓡 n) (equatorialStereoInv n z) y w =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (-z)).symm (L y) (mfderiv (𝓡 n) (𝓡 n) L y w) at h1
    rw [h1, hmfL]; exact ContinuousLinearMap.map_smul
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (-z)).symm (L y))
      (2 : ℝ) (w : TangentSpace (𝓡 n) (L y))
  have hinner : ∀ {x₁ x₂ : sphere (0 : E) 1}, x₁ = x₂ → ∀ (v₁ : TangentSpace (𝓡 n) x₁)
      (v₂ : TangentSpace (𝓡 n) x₂), HEq v₁ v₂ → ⟪g x₁, v₁⟫_ℝ = ⟪g x₂, v₂⟫_ℝ := by
    rintro x _ rfl v _ h; cases eq_of_heq h; rfl
  rw [hinner hch.symm _ ((2 : ℝ) • mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (-z)).symm (L y) w)
    (heq_of_eq happly), real_inner_smul_right]; rfl

/-- **Weak Fréchet derivative of `stereoTransform` on `ℝⁿ`** for `1 < p`. -/
theorem hasWeakFDerivOn_stereoTransform_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    (z : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ}
    {g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : Manifold.HasWeakMGradientLp (𝓡 n) p f g) :
    HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin n))) (⊤ : Opens _)
      (stereoTransform n p z f) (fun y ↦ innerSL ℝ (stereoGradient n p z f g y)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  refine hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun V hVc _ ↦ ?_
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := ((2 : ℝ) • ·), invFun := ((2 : ℝ)⁻¹ • ·)
      left_inv := fun y ↦ by dsimp only; rw [smul_smul]; norm_num
      right_inv := fun y ↦ by dsimp only; rw [smul_smul]; norm_num
      map_add' := fun _ _ ↦ smul_add _ _ _, map_smul' := fun _ _ ↦ smul_comm _ _ _
      continuous_toFun := continuous_const_smul _, continuous_invFun := continuous_const_smul _ }
  have hA (y : EuclideanSpace ℝ (Fin n)) : A y = (2 : ℝ) • y := rfl
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨A '' (V : Set _), A.isOpenMap _ V.isOpen⟩
  have hΩ_cpt : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    change IsCompact (closure (A.toHomeomorph '' (V : Set _)))
    rw [← A.toHomeomorph.image_closure]; exact hVc.image A.continuous
  obtain ⟨U, hUv, hUg⟩ := hW.exists_w1p_pullback hp (-z) Ω hΩ_cpt
    (by simp [chartAt_sphere, stereographic'_target])
  have hweak_pull : HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin n))) V
      (fun y ↦ (W1p.value U) (A y))
      (fun y ↦ (innerSL ℝ ((W1p.gradient U) (A y))).comp (A : _ →L[ℝ] _)) := by
    simpa only [add_zero] using (W1p.hasWeakFDerivOn U).comp_continuousLinearEquiv_add A 0
      (fun y hy ↦ by dsimp only; rw [add_zero]; exact mem_image_of_mem A hy)
  have hqmp : QuasiMeasurePreserving A
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (V : Set _))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω : Set _)) := by
    have hq0 : QuasiMeasurePreserving (⇑A) (volume : Measure (EuclideanSpace ℝ (Fin n))) volume :=
      Measure.quasiMeasurePreserving_smul (μ := volume) two_ne_zero
    refine ⟨A.continuous.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
    rw [Measure.map_apply A.continuous.measurable hs,
      Measure.restrict_apply (A.continuous.measurable hs)]
    rw [Measure.restrict_apply hs] at h0
    refine measure_mono_null (fun y hy ↦ ?_) (hq0.preimage_null h0)
    exact ⟨hy.1, mem_image_of_mem A hy.2⟩
  have hweak_f : HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin n))) V
      (fun y ↦ f (equatorialStereoInv n z y))
      (fun y ↦ innerSL ℝ (stereoPullbackTangent n z y (g (equatorialStereoInv n z y)))) := by
    refine (hweak_pull.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hqmp.ae_eq_comp hUv] with y hy
      simpa only [Function.comp_apply, hA, extChartAt_neg_symm_two_smul] using hy
    · filter_upwards [hqmp.ae_eq_comp hUg] with y hy
      simp only [Function.comp_apply] at hy
      rw [hy, stereoPullbackTangent_eq_two_smul_chartGradientRep n z y g]; ext w
      change ⟪Manifold.chartGradientRep (I := 𝓡 n) (-z) (A y)
          (g ((extChartAt (𝓡 n) (-z)).symm (A y))), A w⟫_ℝ =
        ⟪(2 : ℝ) • Manifold.chartGradientRep (I := 𝓡 n) (-z) ((2 : ℝ) • y)
          (g ((extChartAt (𝓡 n) (-z)).symm ((2 : ℝ) • y))), w⟫_ℝ
      rw [hA, hA, real_inner_smul_left, real_inner_smul_right]
  have hψ : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦
      stereoConformalFactor y ^ (((n : ℝ) - p) / p)) :=
    contDiff_stereoConformalFactor.rpow_const_of_ne fun y ↦ (stereoConformalFactor_pos y).ne'
  refine ((hweak_f.contDiff_smul_gradient hψ).congr_ae (.of_forall fun _ ↦ rfl)).congr_ae_deriv
    (.of_forall fun y ↦ ?_)
  dsimp only; congr 1
  rw [stereoGradient_def, stereoPullbackTangent_add, stereoPullbackTangent_smul,
    stereoPullbackTangent_stereoDrift n p z y, smul_add, smul_smul,
    gradient_stereoConformalFactor_rpow (((n : ℝ) - p) / p) y, smul_smul, smul_smul]
  congr 2; ring

private theorem memLp_stereoGradient_of_memLp_drift (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    (z : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ}
    {g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : Manifold.HasWeakMGradientLp (𝓡 n) p f g)
    (hdrift : MemLp (fun x ↦ ‖f x • stereoDrift n p z x‖) (ENNReal.ofReal p)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1))) :
    MemLp (stereoGradient n p z f g) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hmeas : AEStronglyMeasurable (stereoGradient n p z f g) volume := by
    have hloc : LocallyIntegrable (fun y ↦ innerSL ℝ (stereoGradient n p z f g y)) volume := by
      simpa only [Opens.coe_top, locallyIntegrableOn_univ] using
        (hasWeakFDerivOn_stereoTransform_of_hasWeakMGradientLp n hp z hW).locallyIntegrableOn_deriv
    rw [show stereoGradient n p z f g =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
          fun y ↦ innerSL ℝ (stereoGradient n p z f g y) from funext fun y ↦ by
        apply ext_inner_right ℝ; intro w; simp [InnerProductSpace.toDual_symm_apply]]
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp_aestronglyMeasurable
      hloc.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas hpE0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  have hsum_int : Integrable (fun x ↦ ‖g x + f x • stereoDrift n p z x‖ ^ p)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
    have hd_int : Integrable (fun x ↦ ‖f x • stereoDrift n p z x‖ ^ p)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (norm_nonneg _)] using
        hdrift.integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top
    have hmeas_sum : AEStronglyMeasurable (fun x ↦ ‖g x + f x • stereoDrift n p z x‖ ^ p)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
      rw [← aestronglyMeasurable_comp_equatorialStereoInv_iff n hn z]
      refine ((continuous_stereoConformalFactor.rpow_const fun y ↦
        Or.inl (stereoConformalFactor_pos y).ne' :
          Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ stereoConformalFactor y ^ (-(n : ℝ))
        ).aestronglyMeasurable.mul
        (hmeas.norm.aemeasurable.pow_const p).aestronglyMeasurable).congr (.of_forall fun y ↦ ?_)
      have hΩpos := stereoConformalFactor_pos y
      simp only [Pi.mul_apply, norm_stereoGradient n hp0.ne',
        Real.mul_rpow (Real.rpow_pos_of_pos hΩpos _).le (norm_nonneg _),
        ← Real.rpow_mul hΩpos.le, div_mul_cancel₀ _ hp0.ne', ← mul_assoc,
        ← Real.rpow_add hΩpos, neg_add_cancel, Real.rpow_zero, one_mul]
    refine (((hW.integrable_norm_rpow hp0).add hd_int).const_mul ((2 : ℝ) ^ p)).mono'
      hmeas_sum (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    set a := ‖g x‖; set b := ‖f x • stereoDrift n p z x‖
    have htri : ‖g x + f x • stereoDrift n p z x‖ ≤ 2 * max a b :=
      (norm_add_le _ _).trans (by linarith [le_max_left a b, le_max_right a b])
    refine (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans ?_
    rw [Real.mul_rpow zero_le_two (le_trans (norm_nonneg _) (le_max_left a b))]
    gcongr; rcases max_choice a b with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  rw [integrable_riemannianVolume_sphere_iff_equatorialStereo n hn z] at hsum_int
  refine hsum_int.congr (.of_forall fun y ↦ ?_); dsimp only
  have hΩpos := stereoConformalFactor_pos y
  rw [norm_stereoGradient n hp0.ne',
    Real.mul_rpow (Real.rpow_pos_of_pos hΩpos _).le (norm_nonneg _), ← Real.rpow_mul hΩpos.le,
    div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast, stereoConformalFactor_def, smul_eq_mul]

/-- Exponent relation `(p*)⁻¹ + n⁻¹ = p⁻¹` in `ℝ≥0∞` for `1 < p < n`. -/
theorem sobolevConjugate_inv_add_finrank_inv (n : ℕ) {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
        (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ =
      (ENNReal.ofReal p)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_inv_of_pos hn0,
    ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpstar_pos.le) (inv_nonneg.mpr hn0.le)]
  congr 1; simpa only [one_div] using one_div_sobolevConjugate_add_one_div hp0 hpn

private theorem exists_testFunction_approx_bump_mul {n : ℕ} {p R C ε : ℝ}
    (hp : 1 < p) (hpn : p < n) (hε : 0 < ε) [Fact (1 ≤ ENNReal.ofReal p)]
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hG : MemLp G (ENNReal.ofReal p) volume)
    (hweak : HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin n))) (⊤ : Opens _)
      F (fun y ↦ innerSL ℝ (G y)))
    (hχ_sm : ContDiff ℝ ∞ χ) (hχ_nn : ∀ y, 0 ≤ χ y) (hχ_le : ∀ y, χ y ≤ 1)
    (hχ_zero : ∀ y, R ≤ ‖y‖ → χ y = 0) (hχ_gzero : ∀ y, R < ‖y‖ → ∇ χ y = 0)
    (hχ_gle : ∀ y, ‖∇ χ y‖ ≤ C) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      eLpNorm ((φ : EuclideanSpace ℝ (Fin n) → ℝ) - fun y ↦ χ y * F y)
          (ENNReal.ofReal (sobolevConjugate n p)) volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) - fun y ↦ χ y • G y + F y • ∇ χ y)
          (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε := by
  set pE := ENNReal.ofReal p; set pStarE := ENNReal.ofReal (sobolevConjugate n p)
  have hexp := sobolevConjugate_inv_add_finrank_inv n hp hpn
  have : Fact (1 ≤ pStarE) := ⟨by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_lt_sobolevConjugate hp hpn).le⟩
  let μT := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
    ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))
  have hμT : μT = volume := by simp [μT]
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R
  have hF_B : MemLp (B.indicator (fun y ↦ ‖F y‖)) pE volume := by
    have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact measure_closedBall_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))⟩
    exact (memLp_indicator_iff_restrict (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (measurableSet_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))).nullMeasurableSet).2
      ((hF.norm.restrict B).mono_exponent
        (ENNReal.ofReal_le_ofReal (lt_sobolevConjugate (zero_lt_one.trans hp) hpn).le))
  have hval_mem : MemLp (fun y ↦ χ y * F y) pE μT := by
    rw [hμT]; refine hF_B.mono' (hχ_sm.continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nn y)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_le y)
    · rw [hχ_zero y (by simpa [B, mem_closedBall_zero_iff] using hy : R < ‖y‖).le, zero_mul,
        norm_zero, indicator_of_notMem hy]
  have hgrad_mem : MemLp (fun y ↦ χ y • G y + F y • ∇ χ y) pE μT := by
    rw [hμT]; refine MemLp.add (hG.norm.mono'
      (hχ_sm.continuous.aestronglyMeasurable.smul hG.aestronglyMeasurable) (.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nn y)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_le y)))
      ((hF_B.const_mul C).mono'
        (hF.aestronglyMeasurable.smul (hχ_sm.continuous_gradient (by simp)).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_))
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, norm_smul, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hχ_gle y) (abs_nonneg _)
    · rw [hχ_gzero y (by simpa [B, mem_closedBall_zero_iff] using hy), smul_zero, norm_zero,
        indicator_of_notMem hy, mul_zero]
  have hD_mem : MemLp (fun y ↦ innerSL ℝ (χ y • G y + F y • ∇ χ y)) pE μT :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).comp_memLp' hgrad_mem
  obtain ⟨w, hwv, hwg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hval_mem hD_mem (by simpa only [smul_eq_mul] using hweak.contDiff_smul_gradient hχ_sm)
  have hwg' : (W1p.gradient w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μT]
      (fun y ↦ χ y • G y + F y • ∇ χ y) := hwg.mono fun y hy ↦ by
    rw [hy]; apply ext_inner_right ℝ; intro v; exact InnerProductSpace.toDual_symm_apply (x := v)
  let S := W1p.sobolevEmbeddingTopL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (p := pE) (pstar := pStarE) ENNReal.ofReal_ne_top hexp
  obtain ⟨φ, hφ⟩ := Metric.mem_closure_range_iff.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := pE) ENNReal.ofReal_ne_top w)
    (ε / (‖S‖ + 1)) (by positivity)
  rw [dist_comm, dist_eq_norm] at hφ
  let d := W1p.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ pE φ - w
  refine ⟨φ, ?_, ?_⟩
  · have h1 : ‖S d‖ ≤ (‖S‖ + 1) * (ε / (‖S‖ + 1)) := (S.le_opNorm d).trans
      (mul_le_mul (by linarith) hφ.le (norm_nonneg d) (by positivity))
    have hnorm_le : ‖S d‖ ≤ ε := by
      linarith [mul_div_cancel₀ ε (by positivity : (‖S‖ : ℝ) + 1 ≠ 0)]
    have h3 : (W1p.value (W1p.ofTestFunctionₗ volume ⊤ pE φ) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μT] (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [hμT]; exact W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := pE) φ
    have hae : (S d : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μT]
        ((φ : EuclideanSpace ℝ (Fin n) → ℝ) - fun y ↦ χ y * F y) := by
      filter_upwards [W1p.coeFn_sobolevEmbeddingTopL (mu := volume) (p := pE) (pstar := pStarE)
        ENNReal.ofReal_ne_top hexp d, W1p.value_sub_ae (W1p.ofTestFunctionₗ volume ⊤ pE φ) w,
        h3, hwv] with y h1' h2' h3' h4'
      rw [h1', h2', Pi.sub_apply, Pi.sub_apply, h3', h4']
    rw [← hμT, ← eLpNorm_congr_ae hae, ← ENNReal.ofReal_toReal (Lp.memLp (S d)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Lp.norm_def] using hnorm_le)
  · have hgnorm_le : ‖W1p.gradient d‖ ≤ ε := (W1p.norm_gradient_le d).trans
      (hφ.le.trans (div_le_self hε.le (by linarith [norm_nonneg S])))
    have h3 : (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ pE φ) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μT]
        ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [hμT]; exact W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := pE) φ
    have hae : (W1p.gradient d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μT]
        (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) - fun y ↦ χ y • G y + F y • ∇ χ y) := by
      filter_upwards [W1p.gradient_sub_ae (W1p.ofTestFunctionₗ volume ⊤ pE φ) w, h3, hwg'] with
        y h2' h3' h4'
      rw [h2', Pi.sub_apply, Pi.sub_apply, h3', h4']
    rw [← hμT, ← eLpNorm_congr_ae hae,
      ← ENNReal.ofReal_toReal (Lp.memLp (W1p.gradient d)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Lp.norm_def] using hgnorm_le)

private theorem tendsto_eLpNorm_smul_gradient_cutoff {n : ℕ} {p Cχ : ℝ}
    (hp : 1 < p) (hpn : p < n) (hCχ_nn : 0 ≤ Cχ) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (sobolevConjugate n p)) volume)
    {χ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hχ_sm : ∀ k, ContDiff ℝ ∞ (χ k))
    (hχ_gle : ∀ (k : ℕ) y, ‖∇ (χ k) y‖ ≤ Cχ / ((k : ℝ) + 1))
    (hχ_gin : ∀ (k : ℕ) y, ‖y‖ < (k : ℝ) + 1 → ∇ (χ k) y = 0)
    (hχ_gout : ∀ (k : ℕ) y, 2 * ((k : ℝ) + 1) < ‖y‖ → ∇ (χ k) y = 0) :
    Tendsto (fun k ↦ eLpNorm (fun y ↦ F y • ∇ (χ k) y) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  set pE := ENNReal.ofReal p; set pStarE := ENNReal.ofReal (sobolevConjugate n p)
  have hn_pos : 0 < n := by
    have : (1 : ℝ) < n := hp.trans hpn; exact_mod_cast (by linarith : (0 : ℝ) < n)
  let A (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {y | (k : ℝ) + 1 ≤ ‖y‖}
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  let Kvol : ℝ≥0∞ :=
    ENNReal.ofReal Cχ * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) ^ (1 / (n : ℝ))
  have hKvol_ne : Kvol ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne)
  have hbound (k : ℕ) : eLpNorm (fun y ↦ F y • ∇ (χ k) y) pE volume ≤
      Kvol * eLpNorm ((A k).indicator F) pStarE volume := by
    let R : ℝ := (k : ℝ) + 1; have hR : 0 < R := by positivity
    let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (2 * R)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have : ENNReal.HolderTriple pStarE (ENNReal.ofReal (n : ℝ)) pE :=
      ⟨by simpa [pStarE, pE, finrank_euclideanSpace_fin] using
        sobolevConjugate_inv_add_finrank_inv n hp hpn⟩
    have h1 : eLpNorm (fun y ↦ F y • ∇ (χ k) y) pE volume ≤ eLpNorm (((A k).indicator F) •
        (B.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ Cχ / R))) pE volume := by
      refine eLpNorm_mono_eNorm (hF.aestronglyMeasurable.smul
        ((hχ_sm k).continuous_gradient (by simp)).aestronglyMeasurable) fun y ↦ ?_
      by_cases h1' : ‖y‖ < R
      · rw [hχ_gin k y h1', smul_zero, eNorm_zero]; exact bot_le
      · push Not at h1'; by_cases h2' : 2 * R < ‖y‖
        · rw [hχ_gout k y h2', smul_zero, eNorm_zero]; exact bot_le
        · push Not at h2'
          change ‖F y • ∇ (χ k) y‖ₑ ≤
            ‖(A k).indicator F y • B.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ Cχ / R) y‖ₑ
          rw [indicator_of_mem (show y ∈ A k from h1'),
            indicator_of_mem (show y ∈ B from mem_closedBall_zero_iff.2 h2'),
            eNorm_smul, eNorm_smul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (div_nonneg hCχ_nn hR.le), ← ofReal_norm]
          gcongr; exact hχ_gle k y
    have h2 := eLpNorm_smul_le_mul_eLpNorm (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (p := pStarE) (q := ENNReal.ofReal (n : ℝ)) (r := pE)
      (hF.aestronglyMeasurable.indicator (hA_meas k))
      ((aestronglyMeasurable_const (b := Cχ / R)).indicator hB_meas)
    have hB_norm : eLpNorm (B.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ Cχ / R))
        (ENNReal.ofReal (n : ℝ)) volume = Kvol := by
      rw [eLpNorm_indicator_const hB_meas.nullMeasurableSet
        (ENNReal.ofReal_pos.mpr (by exact_mod_cast hn_pos)).ne' ENNReal.ofReal_ne_top,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg hCχ_nn hR.le),
        ENNReal.toReal_ofReal (by positivity)]
      have ha := Measure.addHaar_closedBall (volume : Measure (EuclideanSpace ℝ (Fin n))) 0
        (show 0 ≤ 2 * R by positivity)
      have hb := Measure.addHaar_closedBall (volume : Measure (EuclideanSpace ℝ (Fin n))) 0
        (show (0 : ℝ) ≤ 2 by positivity)
      rw [finrank_euclideanSpace_fin] at ha hb
      have hvol_scale : volume B =
          ENNReal.ofReal (R ^ n) * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) := by
        dsimp only [B]; rw [ha, hb, mul_pow, mul_comm (2 ^ n), ENNReal.ofReal_mul (by positivity),
          mul_assoc]
      rw [hvol_scale, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast R n,
        ← Real.rpow_mul hR.le, mul_one_div_cancel (by exact_mod_cast hn_pos.ne' : (n : ℝ) ≠ 0),
        Real.rpow_one, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hCχ_nn hR.le),
        div_mul_cancel₀ _ hR.ne']
    exact (h1.trans h2).trans_eq (by rw [hB_norm, mul_comm])
  have htail : Tendsto (fun k ↦ eLpNorm ((A k).indicator F) pStarE volume) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_eLpNorm_sub_of_ae_tendsto (C := 1)
      (g := (0 : EuclideanSpace ℝ (Fin n) → ℝ)) ENNReal.ofReal_ne_top
      (.of_forall fun k ↦ hF.aestronglyMeasurable.indicator (hA_meas k)) hF
      (.of_forall fun k ↦ .of_forall fun y ↦ by by_cases hy : y ∈ A k <;> simp [hy])
      (.of_forall fun y ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖y‖] with k hk
        simp [show y ∉ A k by simp [A]; linarith])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul htail (Or.inr hKvol_ne))
    (fun _ ↦ bot_le) hbound

private theorem exists_d1p0_of_memLp_and_hasWeakFDerivOn {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemLp F (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hG : MemLp G (ENNReal.ofReal p) volume)
    (hweak : HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin n))) (⊤ : Opens _)
      F (fun y ↦ innerSL ℝ (G y))) :
    ∃ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
      (D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] F ∧
      (u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume] G := by
  set pE := ENNReal.ofReal p; set pStarE := ENNReal.ofReal (sobolevConjugate n p)
  have hexp := sobolevConjugate_inv_add_finrank_inv n hp hpn
  have : Fact (1 ≤ pStarE) := ⟨by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_lt_sobolevConjugate hp hpn).le⟩
  let χ₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨Cχ, hCχ⟩ := (((χ₀.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm).bddAbove_range_of_hasCompactSupport ((χ₀.hasCompactSupport.fderiv ℝ).norm)
  let χ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ := χ₀ (((k : ℝ) + 1)⁻¹ • y)
  have hχ_sm (k : ℕ) : ContDiff ℝ ∞ (χ k) := χ₀.contDiff.comp (contDiff_const_smul _)
  have hχ_one (k : ℕ) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ (k : ℝ) + 1) : χ k y = 1 := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply χ₀.one_of_mem_closedBall; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk]; simpa [χ₀] using hy
  have hχ_zero (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) (hy : 2 * ((k : ℝ) + 1) ≤ ‖y‖) :
      χ k y = 0 := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply χ₀.zero_of_le_dist; rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hk), le_inv_mul_iff₀ hk]; change ((k : ℝ) + 1) * 2 ≤ ‖y‖; linarith
  have hχ_gle (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ‖∇ (χ k) y‖ ≤ Cχ / ((k : ℝ) + 1) := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [norm_gradient_eq_norm_fderiv]
    change ‖fderiv ℝ (fun u ↦ χ₀ (((k : ℝ) + 1)⁻¹ • u)) y‖ ≤ Cχ / ((k : ℝ) + 1)
    rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hCχ ⟨_, rfl⟩) (inv_nonneg.2 hk.le)
  have hχ_gin (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ < (k : ℝ) + 1) : ∇ (χ k) y = 0 := by
    have hev : χ k =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)) fun _ hu ↦
        hχ_one k (mem_ball_zero_iff.1 hu).le
    rw [hev.gradient_eq, gradient_fun_const]
  have hχ_gout (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) (hy : 2 * ((k : ℝ) + 1) < ‖y‖) :
      ∇ (χ k) y = 0 := by
    have hev : χ k =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hy) fun _ hu ↦ hχ_zero k _ hu.le
    rw [hev.gradient_eq, gradient_fun_const]
  choose φSeq hφ_val hφ_grad using fun k : ℕ ↦
    exists_testFunction_approx_bump_mul (R := 2 * ((k : ℝ) + 1)) hp hpn
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hF hG hweak (hχ_sm k)
      (fun _ ↦ χ₀.nonneg) (fun _ ↦ χ₀.le_one) (hχ_zero k) (hχ_gout k) (hχ_gle k)
  have hχ_sub_le (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ENNReal.ofReal |χ k y - 1| ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr
      ⟨by linarith [χ₀.nonneg (x := ((k : ℝ) + 1)⁻¹ • y)],
        by linarith [χ₀.le_one (x := ((k : ℝ) + 1)⁻¹ • y)]⟩)
  have htrunc_val : Tendsto (fun k ↦ eLpNorm ((fun y ↦ χ k y * F y) - F) pStarE volume)
      atTop (𝓝 0) := tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) ENNReal.ofReal_ne_top
    (.of_forall fun k ↦ (hχ_sm k).continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable) hF
    (.of_forall fun k ↦ .of_forall fun y ↦ by
      rw [show χ k y * F y - F y = (χ k y - 1) * F y by ring, Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.coe_ofNat]
      exact mul_le_mul_of_nonneg_right (hχ_sub_le k y) bot_le)
    (.of_forall fun y ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖y‖] with k hk
      rw [hχ_one k (by linarith), one_mul])
  have htrunc_grad1 : Tendsto (fun k ↦ eLpNorm ((fun y ↦ χ k y • G y) - G) pE volume)
      atTop (𝓝 0) := tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) ENNReal.ofReal_ne_top
    (.of_forall fun k ↦ (hχ_sm k).continuous.aestronglyMeasurable.smul hG.aestronglyMeasurable) hG
    (.of_forall fun k ↦ .of_forall fun y ↦ by
      rw [show χ k y • G y - G y = (χ k y - 1) • G y by module, eNorm_smul,
        Real.eNorm_eq_ofReal_abs, ENNReal.coe_ofNat]
      exact mul_le_mul_of_nonneg_right (hχ_sub_le k y) bot_le)
    (.of_forall fun y ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖y‖] with k hk
      rw [hχ_one k (by linarith), one_smul])
  have htrunc_grad2 := tendsto_eLpNorm_smul_gradient_cutoff hp hpn
    ((norm_nonneg _).trans (hCχ ⟨0, rfl⟩)) hF hχ_sm hχ_gle hχ_gin hχ_gout
  have h1div : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let μT := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
    ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))
  have hμT : μT = volume := by simp [μT]
  have hfun_tend : Tendsto (fun k ↦ eLpNorm ((φSeq k : EuclideanSpace ℝ (Fin n) → ℝ) - F)
      pStarE μT) atTop (𝓝 0) := by
    rw [hμT]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h1div.add htrunc_val) (fun _ ↦ bot_le) fun k ↦ ?_
    rw [show ((φSeq k : EuclideanSpace ℝ (Fin n) → ℝ) - F) =
        ((φSeq k : EuclideanSpace ℝ (Fin n) → ℝ) - fun y ↦ χ k y * F y) +
          ((fun y ↦ χ k y * F y) - F) from funext fun _ ↦ by simp]
    exact (eLpNorm_add_le Fact.out).trans (add_le_add (hφ_val k) le_rfl)
  have hgrad_tend : Tendsto (fun k ↦ eLpNorm (∇ (φSeq k : EuclideanSpace ℝ (Fin n) → ℝ) - G)
      pE μT) atTop (𝓝 0) := by
    rw [hμT]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (h1div.add htrunc_grad1).add htrunc_grad2)
      (fun _ ↦ bot_le) fun k ↦ ?_
    rw [show (∇ (φSeq k : EuclideanSpace ℝ (Fin n) → ℝ) - G) =
        ((∇ (φSeq k : EuclideanSpace ℝ (Fin n) → ℝ) - fun y ↦ χ k y • G y + F y • ∇ (χ k) y) +
          ((fun y ↦ χ k y • G y) - G)) + (fun y ↦ F y • ∇ (χ k) y) from
      funext fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; abel]
    exact (eLpNorm_add_le Fact.out).trans (add_le_add
      ((eLpNorm_add_le Fact.out).trans (add_le_add (hφ_grad k) le_rfl)) le_rfl)
  obtain ⟨u, huv, hug⟩ := D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto (mu := volume)
    (Omega := ⊤) (p := pE) (pstar := pStarE) ENNReal.ofReal_ne_top hexp
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hF)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hG) φSeq hfun_tend hgrad_tend
  exact ⟨u, by simpa only [Opens.coe_top, Measure.restrict_univ] using huv,
    by simpa only [Opens.coe_top, Measure.restrict_univ] using hug⟩

/-- **Membership of `T_z f` in `D^{1,p}_0(ℝⁿ)`**: if `1 < p < n`, `HasWeakMGradientLp (𝓡 n) p f g`,
and `f • stereoDrift n p z ∈ L^p(Sⁿ)`, then `T_z f` lifts to `D1p0 volume ⊤ (ENNReal.ofReal p)`
with exact `L^{p*}` and `L^p` gradient norms. -/
theorem exists_d1p0_stereoTransform_of_memLp_drift {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)] (z : sphere (0 : E) 1) {f : sphere (0 : E) 1 → ℝ}
    {g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : Manifold.HasWeakMGradientLp (𝓡 n) p f g)
    (hdrift : MemLp (fun x ↦ ‖f x • stereoDrift n p z x‖) (ENNReal.ofReal p)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1))) :
    ∃ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
      (D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] stereoTransform n p z f ∧
      (u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
        stereoGradient n p z f g ∧
      ‖u‖ ^ p = ∫ x : sphere (0 : E) 1, ‖g x + f x • stereoDrift n p z x‖ ^ p
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ∧
      ‖D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv n hp hpn) u‖ ^
          sobolevConjugate n p = ∫ x : sphere (0 : E) 1, |f x| ^ sobolevConjugate n p
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  set pStar := sobolevConjugate n p; have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < n := hp.trans hpn; exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hpStar_pos : 0 < pStar := sobolevConjugate_pos hp0 hpn
  have hf_star_S : MemLp f (ENNReal.ofReal pStar) (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
    let pStarNN : ℝ≥0 := ⟨pStar, hpStar_pos.le⟩
    obtain ⟨_, hC⟩ := Manifold.exists_eLpNorm_le_mul_of_hasWeakMGradientLp (I := 𝓡 n)
      (M := sphere (0 : E) 1) hp (by simpa [finrank_euclideanSpace_fin] using hpn)
      (p' := pStarNN) (by exact_mod_cast (one_lt_sobolevConjugate hp hpn).le)
      (by rw [finrank_euclideanSpace_fin]; exact le_rfl)
    have hpStarE_eq : (pStarNN : ℝ≥0∞) = ENNReal.ofReal pStar :=
      (ENNReal.ofReal_coe_nnreal (p := pStarNN)).symm
    simpa only [hpStarE_eq] using (hC hW).1
  obtain ⟨u, huv, hug⟩ := exists_d1p0_of_memLp_and_hasWeakFDerivOn hp hpn
    ((memLp_stereoTransform_sobolevConjugate_iff n hn1 hp0 hpn z).mpr hf_star_S)
    (memLp_stereoGradient_of_memLp_drift n hn1 hp z hW hdrift)
    (hasWeakFDerivOn_stereoTransform_of_hasWeakMGradientLp n hp z hW)
  refine ⟨u, huv, hug, ?_, ?_⟩
  · have hnorm := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top u.val
    simp only [Opens.coe_top, Measure.restrict_univ, ENNReal.toReal_ofReal hp0.le] at hnorm
    rw [← Submodule.norm_coe, ← hnorm, integral_congr_ae (hug.mono fun y hy ↦ by
      change ‖(u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p =
        ‖stereoGradient n p z f g y‖ ^ p; rw [hy]),
      integral_norm_stereoGradient_rpow n hn1 hp0 z f g]
  · have hnorm := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
      ENNReal.ofReal_ne_top
      (D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv n hp hpn) u)
    simp only [Opens.coe_top, Measure.restrict_univ, ENNReal.toReal_ofReal hpStar_pos.le] at hnorm
    rw [← hnorm, integral_congr_ae (huv.mono fun y hy ↦ by
      change ‖(D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) y‖ ^ pStar = |stereoTransform n p z f y| ^ pStar
      rw [hy, Real.norm_eq_abs]),
      integral_abs_stereoTransform_rpow_sobolevConjugate n hn1 hp0 hpn z f]

end WeakSobolevLift

/-! ### Section 5: Pole Selection (a.e. Pole and Away-from-Support Pole) -/

section PoleSelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (n : ℕ) [Fact (finrank ℝ E = n + 1)]

private theorem measurable_norm_stereoDrift_prod (p : ℝ) :
    Measurable (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ‖stereoDrift n p q.1 q.2‖) := by
  rw [show (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ‖stereoDrift n p q.1 q.2‖) =
      fun q ↦ ‖(-(((n : ℝ) - p) / p) * (1 - ⟪(q.2 : E), (q.1 : E)⟫_ℝ)⁻¹) •
        ((q.1 : E) - ⟪(q.2 : E), (q.1 : E)⟫_ℝ • (q.2 : E))‖ from funext fun ⟨z, x⟩ ↦ by
    rw [← (sphereTangentEquiv x).norm_map, ← Submodule.norm_coe]
    exact congrArg norm (coe_sphereTangentEquiv_stereoDrift n p z x)]
  have h1 : Measurable (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ (q.1 : E)) :=
    (continuous_subtypeVal.comp continuous_fst).measurable
  have h2 : Measurable (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ (q.2 : E)) :=
    (continuous_subtypeVal.comp continuous_snd).measurable
  have hinn : Measurable (fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ⟪(q.2 : E), (q.1 : E)⟫_ℝ) :=
    (continuous_inner.comp ((continuous_subtypeVal.comp continuous_snd).prodMk
      (continuous_subtypeVal.comp continuous_fst))).measurable
  exact ((measurable_const.mul ((measurable_const.sub hinn).inv)).smul (h1.sub (hinn.smul h2))).norm

private theorem aestronglyMeasurable_norm_smul_stereoDrift (p : ℝ) (z : sphere (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (riemannianVolume (𝓡 n) (sphere (0 : E) 1))) :
    AEStronglyMeasurable (fun x ↦ ‖f x • stereoDrift n p z x‖)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
  (hf.norm.mul ((measurable_norm_stereoDrift_prod n p).comp
    ((measurable_const (a := z)).prodMk measurable_id)).aestronglyMeasurable).congr
    (.of_forall fun x ↦ by simp only [Pi.mul_apply, Function.comp_apply, id_eq, norm_smul])

/-- **Almost-everywhere pole drift integrability** (`1 < p < n`). -/
theorem ae_memLp_stereoDrift_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {f : sphere (0 : E) 1 → ℝ} {g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : Manifold.HasWeakMGradientLp (𝓡 n) p f g) :
    ∀ᵐ z ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1),
      MemLp (fun x ↦ ‖f x • stereoDrift n p z x‖) (ENNReal.ofReal p)
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  set dV := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have : IsFiniteMeasure dV := isFiniteMeasure_riemannianVolume_sphere
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hf_lp : MemLp f (ENNReal.ofReal p) dV := ((Manifold.hasWeakMGradientLp_iff ..).mp hW).1
  have hf_int : Integrable (fun x ↦ |f x| ^ p) dV := by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hf_lp.integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top
  have hdrift_meas := (measurable_norm_stereoDrift_prod (E := E) n p).pow_const p
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  let x₀ : sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩
  let C_drift : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (‖stereoDrift n p z x₀‖ ^ p) ∂dV
  have hC_lt : C_drift < ⊤ := by
    rw [show C_drift = ENNReal.ofReal (∫ z, ‖stereoDrift n p z x₀‖ ^ p ∂dV) from
      (ofReal_integral_eq_lintegral_ofReal (integrable_norm_stereoDrift_rpow p hp0 hpn x₀)
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)).symm]
    exact ENNReal.ofReal_lt_top
  have hC_eq (x : sphere (0 : E) 1) :
      ∫⁻ z, ENNReal.ofReal (‖stereoDrift n p z x‖ ^ p) ∂dV = C_drift := by
    dsimp only [C_drift]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_stereoDrift_rpow p hp0 hpn x)
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_stereoDrift_rpow p hp0 hpn x₀)
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      integral_norm_stereoDrift_rpow_eq p p x x₀]
  let F : sphere (0 : E) 1 × sphere (0 : E) 1 → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (|f q.2| ^ p) * ENNReal.ofReal (‖stereoDrift n p q.1 q.2‖ ^ p)
  have hF_meas : AEMeasurable F (dV.prod dV) :=
    (((hf_lp.aestronglyMeasurable.norm.aemeasurable.pow_const
      p).ennreal_ofReal).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      hdrift_meas.ennreal_ofReal.aemeasurable
  have htonelli : ∫⁻ z, (∫⁻ x, F (z, x) ∂dV) ∂dV < ⊤ := by
    rw [← lintegral_prod _ hF_meas, lintegral_prod_symm _ hF_meas]
    have hinner (x : sphere (0 : E) 1) :
        ∫⁻ z, F (z, x) ∂dV = ENNReal.ofReal (|f x| ^ p) * C_drift := by
      have hm : Measurable (fun z : sphere (0 : E) 1 ↦
          ENNReal.ofReal (‖stereoDrift n p z x‖ ^ p)) :=
        (hdrift_meas.comp (measurable_id.prodMk (measurable_const (a := x)))).ennreal_ofReal
      dsimp only [F]; rw [lintegral_const_mul _ hm, hC_eq x]
    simp_rw [hinner]
    rw [lintegral_mul_const' _ _ hC_lt.ne, ← ofReal_integral_eq_lintegral_ofReal hf_int
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_lt
  filter_upwards [ae_lt_top' (AEMeasurable.lintegral_prod_right' hF_meas) htonelli.ne] with z hz
  rw [memLp_iff_eLpNorm_of_ne_zero hpE0, eLpNorm_eq_eLpNorm' hpE0 ENNReal.ofReal_ne_top
    (aestronglyMeasurable_norm_smul_stereoDrift n p z hf_lp.aestronglyMeasurable), eLpNorm',
    ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_of_eq_of_lt ?_ hz).ne
  refine lintegral_congr fun x ↦ ?_; dsimp only [F]
  rw [Real.eNorm_eq_ofReal_abs, abs_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
    norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p)]

/-- **Almost-everywhere pole `D^{1,p}_0` lift**: for almost every pole `z ∈ Sⁿ`, `T_z f` lifts to
`D1p0 volume ⊤ (ENNReal.ofReal p)` with exact `L^{p*}` and `L^p` gradient norms. -/
theorem ae_exists_d1p0_stereoTransform_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)] {f : sphere (0 : E) 1 → ℝ}
    {g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : Manifold.HasWeakMGradientLp (𝓡 n) p f g) :
    ∀ᵐ z ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1),
      ∃ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        (D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv n hp hpn) u :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] stereoTransform n p z f ∧
        (u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
          stereoGradient n p z f g ∧
        ‖u‖ ^ p = ∫ x : sphere (0 : E) 1, ‖g x + f x • stereoDrift n p z x‖ ^ p
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ∧
        ‖D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv n hp hpn) u‖ ^
            sobolevConjugate n p = ∫ x : sphere (0 : E) 1, |f x| ^ sobolevConjugate n p
              ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
  (ae_memLp_stereoDrift_of_hasWeakMGradientLp n hp hpn hW).mono fun z hz ↦
    exists_d1p0_stereoTransform_of_memLp_drift n hp hpn z hW hz

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniform bound on `‖stereoDrift n p z x‖` outside a geodesic ball `sphereBallVolume z r`
(`0 < r`). -/
theorem norm_stereoDrift_le_of_notMem_sphereBall {p : ℝ} (hp0 : 0 < p) (hpn : p ≤ n)
    {z x : sphere (0 : E) 1} {r : ℝ} (hr : 0 < r) (hx : x ∉ sphereBallVolume z r) :
    ‖stereoDrift n p z x‖ ≤ (((n : ℝ) - p) / p) * (Real.pi / r) := by
  have hge : r ≤ sphereDist x z := by simpa [mem_sphereBall] using hx
  rw [norm_stereoDrift_eq n hp0 hpn (sphereDist_pos_iff.mp (hr.trans_le hge))]
  have hsin_low : r / Real.pi ≤ Real.sin (sphereDist x z / 2) :=
    ((div_le_div_of_nonneg_right hge Real.pi_pos.le).trans_eq (by ring)).trans
      (Real.mul_le_sin (by linarith [sphereDist_nonneg x z]) (by linarith [sphereDist_le_pi x z]))
  have hsin_pos : 0 < Real.sin (sphereDist x z / 2) := (div_pos hr Real.pi_pos).trans_le hsin_low
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) hp0.le)
  exact ((div_le_div_of_nonneg_right (Real.cos_le_one _) hsin_pos.le).trans
    (one_div_le_one_div_of_le (div_pos hr Real.pi_pos) hsin_low)).trans_eq (one_div_div r Real.pi)

/-- **Away-from-support pole theorem**: if `f =ᵐ 0` on `sphereBallVolume z r` (`r > 0`), then
`T_z f` vanishes a.e. outside `closedBall 0 R` and lifts to `D1p0 volume ⊤ (ENNReal.ofReal p)`. -/
theorem exists_d1p0_stereoTransform_of_ae_eq_zero_on_sphereBall {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)] (z : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r)
    {f : sphere (0 : E) 1 → ℝ} {g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : Manifold.HasWeakMGradientLp (𝓡 n) p f g)
    (hzero : ∀ᵐ x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1), x ∈ sphereBallVolume z r → f x = 0) :
    ∃ (R : ℝ) (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      0 < R ∧ (∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ∉ closedBall 0 R →
        stereoTransform n p z f y = 0) ∧
      (D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv n hp hpn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] stereoTransform n p z f ∧
      (u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
        stereoGradient n p z f g ∧
      ‖u‖ ^ p = ∫ x : sphere (0 : E) 1, ‖g x + f x • stereoDrift n p z x‖ ^ p
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ∧
      ‖D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv n hp hpn) u‖ ^
          sobolevConjugate n p = ∫ x : sphere (0 : E) 1, |f x| ^ sobolevConjugate n p
            ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  set dV := riemannianVolume (𝓡 n) (sphere (0 : E) 1); have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < n := hp.trans hpn; exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hf_lp : MemLp f (ENNReal.ofReal p) dV := ((Manifold.hasWeakMGradientLp_iff ..).mp hW).1
  let M : ℝ := (((n : ℝ) - p) / p) * (Real.pi / r)
  have hdrift : MemLp (fun x ↦ ‖f x • stereoDrift n p z x‖) (ENNReal.ofReal p) dV := by
    refine (hf_lp.norm.const_mul M).mono'
      (aestronglyMeasurable_norm_smul_stereoDrift n p z hf_lp.aestronglyMeasurable) ?_
    filter_upwards [hzero] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, mul_comm M]
    by_cases hball : x ∈ sphereBallVolume z r
    · rw [hx hball, abs_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (norm_stereoDrift_le_of_notMem_sphereBall n hp0 hpn.le hr hball) (abs_nonneg _)
  obtain ⟨u, huv, hug, hnorm_u, hnorm_star⟩ :=
    exists_d1p0_stereoTransform_of_memLp_drift n hp hpn z hW hdrift
  let r' : ℝ := min r (Real.pi / 2); let R : ℝ := Real.tan ((Real.pi - r') / 2) + 1
  have hr'_pos : 0 < r' := lt_min hr (by linarith [Real.pi_pos])
  have hr'_le : r' ≤ r := min_le_left _ _
  have hr'_lt_pi : r' < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hR_pos : 0 < R := by
    have ht := Real.tan_pos_of_pos_of_lt_pi_div_two (x := (Real.pi - r') / 2)
      (by linarith) (by linarith)
    dsimp only [R]; linarith
  refine ⟨R, u, hR_pos, ?_, huv, hug, hnorm_u, hnorm_star⟩
  filter_upwards [(quasiMeasurePreserving_equatorialStereoInv n hn1 z).ae hzero] with y hy hyR
  have hgt : R < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hyR
  have h1 := Real.arctan_strictMono (show Real.tan ((Real.pi - r') / 2) < ‖y‖ by linarith)
  rw [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)] at h1
  rw [stereoTransform_def, hy (by rw [mem_sphereBall, sphereDist_equatorialStereoInv n z y]
                                  linarith), mul_zero]

end PoleSelection

/-! ### Section 6: Uniform Chart Comparison on Caps Away from the Pole -/

section ChartComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (n : ℕ) [Fact (finrank ℝ E = n + 1)]

/-- Triangle inequality for spherical geodesic distance `sphereDist`. -/
theorem sphereDist_triangle (a b c : sphere (0 : E) 1) :
    sphereDist a c ≤ sphereDist a b + sphereDist b c := by
  by_cases hsum : Real.pi ≤ sphereDist a b + sphereDist b c
  · exact (sphereDist_le_pi a c).trans hsum
  · push Not at hsum
    rw [← Real.strictAntiOn_cos.le_iff_ge
      ⟨by linarith [sphereDist_nonneg a b, sphereDist_nonneg b c], hsum.le⟩
      ⟨sphereDist_nonneg a c, sphereDist_le_pi a c⟩,
      cos_sphereDist, Real.cos_add, cos_sphereDist, cos_sphereDist]
    let u : E := (a : E) - ⟪(a : E), (b : E)⟫_ℝ • (b : E)
    let v : E := (c : E) - ⟪(c : E), (b : E)⟫_ℝ • (b : E)
    have hnorm_orth (p q : sphere (0 : E) 1) :
        ‖(p : E) - ⟪(p : E), (q : E)⟫_ℝ • (q : E)‖ = Real.sin (sphereDist p q) := by
      have hc : ⟪(p : E), (q : E)⟫_ℝ = Real.cos (sphereDist p q) := (cos_sphereDist p q).symm
      have hc' : ⟪(q : E), (p : E)⟫_ℝ = Real.cos (sphereDist p q) := by rw [real_inner_comm, hc]
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
        (sphereDist_nonneg p q) (sphereDist_le_pi p q))).mp ?_
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere q, mul_one, sq_abs, hc, hc']
      nlinarith [Real.sin_sq_add_cos_sq (sphereDist p q)]
    have hinner_uv : ⟪u, v⟫_ℝ =
        ⟪(a : E), (c : E)⟫_ℝ - ⟪(a : E), (b : E)⟫_ℝ * ⟪(b : E), (c : E)⟫_ℝ := by
      have : ⟪(b : E), (c : E)⟫_ℝ = ⟪(c : E), (b : E)⟫_ℝ := real_inner_comm _ _
      simp only [u, v, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b, one_pow,
        mul_one, this]; ring
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm u v)
    rw [hinner_uv, hnorm_orth a b, hnorm_orth c b, sphereDist_symm c b] at hcs; linarith

/-- **Conformal factor bounds on a cap away from the pole `z`**. -/
theorem stereoConformalFactor_bounds_on_sphereBall {z ξ x : sphere (0 : E) 1} {δ r : ℝ}
    (hδ : 0 < δ) (hξ : δ ≤ sphereDist ξ z) (hr : r ≤ δ / 2) (hx : x ∈ sphereBallVolume ξ r) :
    2 * Real.sin (δ / 4) ^ 2 ≤ stereoConformalFactor (equatorialStereo n z x) ∧
      stereoConformalFactor (equatorialStereo n z x) ≤ 2 := by
  have hx' : sphereDist ξ x < r := by rwa [sphereDist_symm, ← mem_sphereBall]
  have hdist_lower : δ / 2 ≤ sphereDist x z := by linarith [sphereDist_triangle ξ x z]
  refine ⟨?_, stereoConformalFactor_le_two _⟩
  rw [stereoConformalFactor_equatorialStereo n (sphereDist_pos_iff.mp (by linarith)),
    stereoOmega_eq_two_mul_sin_sq]
  have hδpi : δ ≤ Real.pi := hξ.trans (sphereDist_le_pi _ _)
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
    (by linarith [sphereDist_le_pi x z]) (show δ / 4 ≤ sphereDist x z / 2 by linarith)
  nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := δ / 4) (by linarith) (by linarith)]

/-- **Uniform Euclidean radius bound on a cap away from the pole `z`**. -/
theorem norm_equatorialStereo_le_on_sphereBall {z ξ x : sphere (0 : E) 1} {δ r : ℝ}
    (hδ : 0 < δ) (hξ : δ ≤ sphereDist ξ z) (hr : r ≤ δ / 2) (hx : x ∈ sphereBallVolume ξ r) :
    ‖equatorialStereo n z x‖ ≤ 1 / Real.sin (δ / 4) := by
  have hlow := (stereoConformalFactor_bounds_on_sphereBall n hδ hξ hr hx).1
  rw [stereoConformalFactor_def, le_div_iff₀ (by positivity)] at hlow
  have hδpi : δ ≤ Real.pi := hξ.trans (sphereDist_le_pi _ _)
  have hsin_pos : 0 < Real.sin (δ / 4) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h1 : 1 + ‖equatorialStereo n z x‖ ^ 2 ≤ 1 / Real.sin (δ / 4) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hsin_pos 2)]; nlinarith
  rw [div_pow, one_pow]; linarith

/-- **Bi-Lipschitz chordal chart comparison on `closedBall 0 R`**. -/
theorem norm_sub_equatorialStereoInv_bounds (z : sphere (0 : E) 1) {R : ℝ}
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} (hy₁ : ‖y₁‖ ≤ R) (hy₂ : ‖y₂‖ ≤ R) :
    2 / (1 + R ^ 2) * ‖y₁ - y₂‖ ≤
        ‖(equatorialStereoInv n z y₁ : E) - (equatorialStereoInv n z y₂ : E)‖ ∧
      ‖(equatorialStereoInv n z y₁ : E) - (equatorialStereoInv n z y₂ : E)‖ ≤ 2 * ‖y₁ - y₂‖ := by
  refine ⟨?_, norm_sub_equatorialStereoInv_le n z y₁ y₂⟩
  have hsq_eq : ‖(equatorialStereoInv n z y₁ : E) - (equatorialStereoInv n z y₂ : E)‖ ^ 2 =
      4 * ‖y₁ - y₂‖ ^ 2 / ((1 + ‖y₁‖ ^ 2) * (1 + ‖y₂‖ ^ 2)) := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
      show (1 : ℝ) ^ 2 - 2 * ⟪(equatorialStereoInv n z y₁ : E),
        (equatorialStereoInv n z y₂ : E)⟫_ℝ + 1 ^ 2 =
        2 * (1 - ⟪(equatorialStereoInv n z y₁ : E), (equatorialStereoInv n z y₂ : E)⟫_ℝ) by ring,
      one_sub_inner_equatorialStereoInv_equatorialStereoInv]; ring
  have h1 : 1 + ‖y₁‖ ^ 2 ≤ 1 + R ^ 2 := by nlinarith [norm_nonneg y₁]
  have h2 : 1 + ‖y₂‖ ^ 2 ≤ 1 + R ^ 2 := by nlinarith [norm_nonneg y₂]
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [hsq_eq, mul_pow, div_pow, show (2 : ℝ) ^ 2 / (1 + R ^ 2) ^ 2 * ‖y₁ - y₂‖ ^ 2 =
    4 * ‖y₁ - y₂‖ ^ 2 / (1 + R ^ 2) ^ 2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [sq_nonneg ‖y₁‖, sq_nonneg ‖y₂‖])

/-- **Geodesic-to-Euclidean bi-Lipschitz comparison on `closedBall 0 R`**. -/
theorem sphereDist_equatorialStereoInv_bounds_on_sphereBall (z : sphere (0 : E) 1) {R : ℝ}
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} (hy₁ : ‖y₁‖ ≤ R) (hy₂ : ‖y₂‖ ≤ R) :
    2 / (1 + R ^ 2) * ‖y₁ - y₂‖ ≤
        sphereDist (equatorialStereoInv n z y₁) (equatorialStereoInv n z y₂) ∧
      sphereDist (equatorialStereoInv n z y₁) (equatorialStereoInv n z y₂) ≤
        Real.pi * ‖y₁ - y₂‖ := by
  have ⟨hlow, hhigh⟩ := norm_sub_equatorialStereoInv_bounds n z hy₁ hy₂
  refine ⟨hlow.trans (norm_sub_le_sphereDist _ _), ?_⟩
  have hmul := mul_le_mul_of_nonneg_left ((two_div_pi_mul_sphereDist_le_norm_sub
    (equatorialStereoInv n z y₁) (equatorialStereoInv n z y₂)).trans hhigh)
    (show 0 ≤ Real.pi / 2 by positivity)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hL : Real.pi / 2 * (2 / Real.pi *
      sphereDist (equatorialStereoInv n z y₁) (equatorialStereoInv n z y₂)) =
      sphereDist (equatorialStereoInv n z y₁) (equatorialStereoInv n z y₂) := by field_simp
  linarith

end ChartComparison

/-! ### Section 7: Constant Pullback and Talenti Profile Identity (`p = 2`) -/

section TalentiPullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (n : ℕ) [Fact (finrank ℝ E = n + 1)]

/-- **Conformal Talenti-profile pullback of `1` at `p = 2` in dimension `n`**:
`T_z 1(y) = 2 ^ ((n - 2) / 2) * talentiRaw n 2 ‖y‖` for every `y ∈ ℝⁿ`. -/
theorem stereoTransform_const_one_eq_talentiRaw_two (z : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    stereoTransform n 2 z (fun _ ↦ (1 : ℝ)) y =
      (2 : ℝ) ^ (((n : ℝ) - 2) / 2) * talentiRaw n 2 ‖y‖ := by
  rw [stereoTransform_def, stereoConformalFactor_def, talentiRaw_def, mul_one,
    show (2 : ℝ) / ((2 : ℝ) - 1) = 2 by norm_num,
    show -((n : ℝ) - 2) / 2 = -(((n : ℝ) - 2) / 2) by ring,
    Real.div_rpow zero_le_two (by positivity), Real.rpow_neg (by positivity),
    div_eq_mul_inv, Real.rpow_two]

/-- **Critical `L^{p*}` mass of the constant pullback `T_z 1`**: for `1 ≤ n` and `0 < p < n`,
`∫_{ℝⁿ} |T_z 1|^{p*} = roundSphereVolume n`. -/
theorem integral_abs_stereoTransform_const_one_rpow_sobolevConjugate [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) (hpn : p < n)
    (z : sphere (0 : E) 1) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      |stereoTransform n p z (fun _ ↦ (1 : ℝ)) y| ^ sobolevConjugate n p =
        roundSphereVolume n := by
  rw [integral_abs_stereoTransform_rpow_sobolevConjugate n hn hp hpn z]
  simp only [abs_one, Real.one_rpow, integral_const, smul_eq_mul, mul_one,
    ← riemannianTotalVolume_def, riemannianTotalVolume_sphere_eq_roundSphereVolume]

example (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    (∀ y : EuclideanSpace ℝ (Fin 3), stereoTransform 3 2 z (fun _ ↦ (1 : ℝ)) y =
      (2 : ℝ) ^ ((1 : ℝ) / 2) * talentiRaw 3 2 ‖y‖) ∧
    ∫ y : EuclideanSpace ℝ (Fin 3),
      |stereoTransform 3 2 z (fun _ ↦ (1 : ℝ)) y| ^ sobolevConjugate 3 2 =
        roundSphereVolume 3 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  refine ⟨fun y ↦ ?_,
    integral_abs_stereoTransform_const_one_rpow_sobolevConjugate 3 (by omega)
      (by norm_num) (by norm_num) z⟩
  rw [stereoTransform_const_one_eq_talentiRaw_two 3 z y]
  norm_num

end TalentiPullback

end PaperLib

end

module

public import PaperLib.Analysis.HyperbolicHarmonic.Laplacian

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral

/-!
# Hyperbolic Poisson Kernel, Boundary Radon–Nikodym Jacobian, and Dirichlet Problem

On a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E`, the
hyperbolic Poisson kernel `InnerProductSpace.hyperbolicPoissonKernel` and integral operator
`InnerProductSpace.hyperbolicPoissonIntegral` specialize `InnerProductSpace.genPoissonKernel` and
`InnerProductSpace.genPoissonIntegral` to `(α, β) = (n - 1, n - 1)`.

This module establishes the kernel Möbius cocycle, the boundary Radon–Nikodym Jacobian of Stoll's
unit-sphere Möbius homeomorphism `InnerProductSpace.realBallMobiusSphere` (both for the unnormalized
surface measure `(volume : Measure E).toSphere` and for the normalized probability measure
`TauCeti.Probability.uniformSphereMeasure E`), total mass normalization, `L^∞` contraction,
Möbius and orthogonal equivariance, `C^∞` smoothness, hyperbolic harmonicity of
`hyperbolicPoissonIntegral f`, uniform radial and non-tangential boundary convergence, and existence
and uniqueness of the continuous Dirichlet problem for `Δ_h` on `Metric.closedBall (0 : E) 1`.

## Main declarations

* `InnerProductSpace.hyperbolicPoissonKernel`, `InnerProductSpace.hyperbolicPoissonIntegral`:
  the hyperbolic Poisson kernel `P_{n - 1, n - 1}(x, y)` and integral operator against
  `TauCeti.Probability.uniformSphereMeasure E`, together with `EuclideanSpace ℝ (Fin n)` bridges.
* `InnerProductSpace.genPoissonKernel_realBallMobius_mul`,
  `InnerProductSpace.hyperbolicPoissonKernel_realBallMobius_mul`:
  diagonal `(α, α)` and hyperbolic Poisson kernel Möbius cocycle identities.
* `InnerProductSpace.map_withDensity_hyperbolicPoissonKernel_toSphere_volume`,
  `InnerProductSpace.map_withDensity_hyperbolicPoissonKernel_uniformSphereMeasure`:
  boundary Radon–Nikodym Jacobian of `realBallMobiusSphere`.
* `InnerProductSpace.integral_hyperbolicPoissonKernel`,
  `InnerProductSpace.integral_genPoissonKernel_hyperbolic`,
  `InnerProductSpace.hyperbolicPoissonIntegral_const`,
  `InnerProductSpace.abs_hyperbolicPoissonIntegral_le`:
  total mass normalization, constant reproduction, and `L^∞` contraction.
* `InnerProductSpace.integrable_comp_realBallMobiusSphere_mul_genPoissonKernel_iff`,
  `InnerProductSpace.integral_comp_realBallMobiusSphere_mul_genPoissonKernel`,
  `InnerProductSpace.hyperbolicPoissonIntegral_comp_realBallMobiusSphere`,
  `InnerProductSpace.hyperbolicPoissonIntegral_comp_linearIsometryEquiv`:
  sphere change of variables and Möbius / orthogonal equivariance.
* `InnerProductSpace.contDiffOn_genPoissonIntegral`,
  `InnerProductSpace.contDiffOn_hyperbolicPoissonIntegral`,
  `InnerProductSpace.hasFDerivAt_genPoissonIntegral`,
  `InnerProductSpace.laplacian_genPoissonIntegral`,
  `InnerProductSpace.hyperbolicLaplacian_genPoissonIntegral`,
  `InnerProductSpace.isHyperbolicHarmonic_hyperbolicPoissonIntegral`:
  `C^∞` smoothness, differentiation under the integral sign, and hyperbolic harmonicity.
* `InnerProductSpace.tendsto_uniformly_hyperbolicPoissonIntegral_smul`,
  `InnerProductSpace.tendsto_hyperbolicPoissonIntegral_nhdsWithin_ball`,
  `InnerProductSpace.exists_isHyperbolicHarmonic_continuousOn_closedBall_eq`,
  `InnerProductSpace.eqOn_closedBall_of_isHyperbolicHarmonic_continuousOn`,
  `InnerProductSpace.eqOn_hyperbolicPoissonIntegral_of_isHyperbolicHarmonic_continuousOn`:
  uniform radial and boundary convergence, and continuous Dirichlet existence, uniqueness, and
  representation for `Δ_h`.

## References

* Adel Khalfallah, Bojana Purtić, Miodrag Mateljević, *Schwarz-Pick Lemma for Harmonic and
  Hyperbolic Harmonic Functions*, arXiv:2111.02618 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace InnerProductSpace

open Filter Function Laplacian MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Hyperbolic Poisson Kernel, Integral Operator, and Kernel Cocycle -/

section DefsAndCocycle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hyperbolic Poisson kernel `P_h(x, y) = P_{dim E - 1, dim E - 1}(x, y)` on a real inner
product space `E`. -/
def hyperbolicPoissonKernel (x y : E) : ℝ :=
  genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) x y

/-- Explicit defining formula for `InnerProductSpace.hyperbolicPoissonKernel`. -/
theorem hyperbolicPoissonKernel_def (x y : E) :
    hyperbolicPoissonKernel x y =
      genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) x y := rfl

/-- On `EuclideanSpace ℝ (Fin n)`, `hyperbolicPoissonKernel` equals
`genPoissonKernel ((n : ℝ) - 1) ((n : ℝ) - 1)`. -/
@[simp, grind =]
theorem hyperbolicPoissonKernel_euclideanSpace_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonKernel x y = genPoissonKernel ((n : ℝ) - 1) ((n : ℝ) - 1) x y := by
  rw [hyperbolicPoissonKernel_def, finrank_euclideanSpace_fin]

/-- In positive dimension `1 ≤ Module.finrank ℝ E`, `hyperbolicPoissonKernel x y` equals the
integer power `((1 - ‖x‖ ^ 2) / ‖x - y‖ ^ 2) ^ (Module.finrank ℝ E - 1)`. -/
theorem hyperbolicPoissonKernel_eq_pow (hd : 1 ≤ Module.finrank ℝ E) (x y : E) :
    hyperbolicPoissonKernel x y =
      ((1 - ‖x‖ ^ 2) / ‖x - y‖ ^ 2) ^ (Module.finrank ℝ E - 1) := by
  rw [hyperbolicPoissonKernel_def, genPoissonKernel_hyperbolic_eq_pow hd]

/-- At `x = 0` and any unit vector `y` (`‖y‖ = 1`), `hyperbolicPoissonKernel 0 y = 1`. -/
theorem hyperbolicPoissonKernel_zero_left {y : E} (hy : ‖y‖ = 1) :
    hyperbolicPoissonKernel 0 y = 1 :=
  genPoissonKernel_zero_left _ _ hy

/-- Strict positivity of `hyperbolicPoissonKernel x y` for `x ∈ ball 0 1` and `y ∈ sphere 0 1`. -/
theorem hyperbolicPoissonKernel_pos {x y : E} (hx : x ∈ ball (0 : E) 1)
    (hy : y ∈ sphere (0 : E) 1) : 0 < hyperbolicPoissonKernel x y :=
  genPoissonKernel_pos _ _ hx hy

/-- Nonnegativity of `hyperbolicPoissonKernel x y` for `x ∈ ball 0 1` and `y ∈ sphere 0 1`. -/
theorem hyperbolicPoissonKernel_nonneg {x y : E} (hx : x ∈ ball (0 : E) 1)
    (hy : y ∈ sphere (0 : E) 1) : 0 ≤ hyperbolicPoissonKernel x y :=
  genPoissonKernel_nonneg _ _ hx hy

/-- Continuity of `y ↦ hyperbolicPoissonKernel x y` on `sphere (0 : E) 1` for `x ∈ ball 0 1`. -/
theorem continuous_hyperbolicPoissonKernel_on_sphere {x : E} (hx : x ∈ ball (0 : E) 1) :
    Continuous (fun y : sphere (0 : E) 1 ↦ hyperbolicPoissonKernel x (y : E)) :=
  continuous_genPoissonKernel_on_sphere _ _ hx

/-- Orthogonal invariance of `InnerProductSpace.hyperbolicPoissonKernel` under any linear isometric
equivalence. -/
theorem hyperbolicPoissonKernel_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) (x y : E) :
    hyperbolicPoissonKernel (L x) (L y) = hyperbolicPoissonKernel x y := by
  rw [hyperbolicPoissonKernel_def, hyperbolicPoissonKernel_def, L.toLinearEquiv.finrank_eq,
    genPoissonKernel_linearIsometryEquiv]

/-- **Diagonal `(α, α)`-Poisson kernel Möbius cocycle**: for every real exponent `α`, poles
`a, z ∈ ball (0 : E) 1`, and boundary point `y ∈ sphere (0 : E) 1`,
`genPoissonKernel α α (realBallMobius a z) (realBallMobius a y) * genPoissonKernel α α a y =
genPoissonKernel α α z y`. -/
theorem genPoissonKernel_realBallMobius_mul (α : ℝ) {a z y : E}
    (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    genPoissonKernel α α (realBallMobius a z) (realBallMobius a y) *
        genPoissonKernel α α a y =
      genPoissonKernel α α z y := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdaz : 0 < realBallMobiusDenom a z :=
    realBallMobiusDenom_pos_of_mem_ball_closedBall ha (ball_subset_closedBall hz)
  have hday_eq : realBallMobiusDenom a y = ‖a - y‖ ^ 2 := by
    rw [realBallMobiusDenom_eq_add_norm_sub_sq, hy1, one_pow, sub_self, mul_zero, zero_add]
  have hay_pos : 0 < ‖a - y‖ ^ 2 :=
    hday_eq ▸ realBallMobiusDenom_pos_of_mem_ball_closedBall ha (sphere_subset_closedBall hy)
  have hzy_pos : 0 < ‖z - y‖ ^ 2 := by
    have hle : 1 - ‖z‖ ≤ ‖z - y‖ := by
      simpa only [hy1, norm_sub_rev] using norm_sub_norm_le y z
    exact sq_pos_of_pos (by linarith)
  have hφz : realBallMobius a z ∈ ball (0 : E) 1 := mapsTo_ball_realBallMobius ha hz
  have hφy : realBallMobius a y ∈ sphere (0 : E) 1 := mapsTo_sphere_realBallMobius ha hy
  have hφz_pos : 0 < 1 - ‖realBallMobius a z‖ ^ 2 := by
    have h := mem_ball_zero_iff.mp hφz; nlinarith [norm_nonneg (realBallMobius a z)]
  have hφzy_pos : 0 < ‖realBallMobius a z - realBallMobius a y‖ ^ 2 := by
    have h :=
      norm_realBallMobius_sub_sq ha (ball_subset_closedBall hz) (sphere_subset_closedBall hy)
    rw [h, hday_eq]
    positivity
  have hrpow_ratio : ∀ {x w : E}, 0 < 1 - ‖x‖ ^ 2 → 0 < ‖x - w‖ ^ 2 →
      genPoissonKernel α α x w = ((1 - ‖x‖ ^ 2) / ‖x - w‖ ^ 2) ^ α := fun {x w} h1 h2 ↦ by
    rw [genPoissonKernel_def, Real.rpow_mul (norm_nonneg (x - w)), Real.rpow_two,
      Real.div_rpow h1.le h2.le]
  rw [hrpow_ratio hφz_pos hφzy_pos, hrpow_ratio ha_pos hay_pos, hrpow_ratio hz_pos hzy_pos,
    ← Real.mul_rpow (div_nonneg hφz_pos.le hφzy_pos.le) (div_nonneg ha_pos.le hay_pos.le)]
  congr 1
  rw [one_sub_norm_realBallMobius_sq_of_mem_ball_closedBall ha (ball_subset_closedBall hz),
    norm_realBallMobius_sub_sq ha (ball_subset_closedBall hz) (sphere_subset_closedBall hy),
    hday_eq]
  have h1 : realBallMobiusDenom a z ≠ 0 := hdaz.ne'
  have h2 : ‖a - y‖ ^ 2 ≠ 0 := hay_pos.ne'
  have h3 : 1 - ‖a‖ ^ 2 ≠ 0 := ha_pos.ne'
  have h4 : ‖z - y‖ ^ 2 ≠ 0 := hzy_pos.ne'
  have hnorm_a_y : 0 < ‖a - y‖ := by
    have hle : 1 - ‖a‖ ≤ ‖a - y‖ := by
      simpa only [hy1, norm_sub_rev] using norm_sub_norm_le y a
    linarith
  field_simp [h1, h2, h3, h4, hnorm_a_y.ne']

/-- **Hyperbolic Poisson kernel Möbius cocycle**: for `a, z ∈ ball (0 : E) 1` and
`y ∈ sphere (0 : E) 1`, `P_h(φ_a(z), φ_a(y)) * P_h(a, y) = P_h(z, y)`. -/
theorem hyperbolicPoissonKernel_realBallMobius_mul {a z y : E}
    (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    hyperbolicPoissonKernel (realBallMobius a z) (realBallMobius a y) *
        hyperbolicPoissonKernel a y =
      hyperbolicPoissonKernel z y :=
  genPoissonKernel_realBallMobius_mul _ ha hz hy

end DefsAndCocycle

section KernelHarmonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Hyperbolic harmonicity of `x ↦ hyperbolicPoissonKernel x y` on `ball (0 : E) 1` in positive
dimension `1 ≤ Module.finrank ℝ E` for `y ∈ sphere (0 : E) 1`. -/
theorem isHyperbolicHarmonic_hyperbolicPoissonKernel (hd : 1 ≤ Module.finrank ℝ E) {y : E}
    (hy : y ∈ sphere (0 : E) 1) :
    IsHyperbolicHarmonic (fun x : E ↦ hyperbolicPoissonKernel x y) :=
  isHyperbolicHarmonic_genPoissonKernel hd hy

end KernelHarmonicity

section IntegralAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The hyperbolic Poisson integral `P_h[f](x) = P_{dim E - 1, dim E - 1}[f](x)` of boundary data
`f : Metric.sphere (0 : E) 1 → ℝ` against `TauCeti.Probability.uniformSphereMeasure E`. -/
def hyperbolicPoissonIntegral (f : sphere (0 : E) 1 → ℝ) (x : E) : ℝ :=
  genPoissonIntegral ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) f x

/-- Explicit defining formula for `InnerProductSpace.hyperbolicPoissonIntegral` in terms of
`InnerProductSpace.genPoissonIntegral`. -/
theorem hyperbolicPoissonIntegral_def (f : sphere (0 : E) 1 → ℝ) (x : E) :
    hyperbolicPoissonIntegral f x =
      genPoissonIntegral ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) f x := rfl

/-- Explicit integral formula for `InnerProductSpace.hyperbolicPoissonIntegral` against
`InnerProductSpace.hyperbolicPoissonKernel`. -/
theorem hyperbolicPoissonIntegral_eq_integral (f : sphere (0 : E) 1 → ℝ) (x : E) :
    hyperbolicPoissonIntegral f x =
      ∫ y : sphere (0 : E) 1,
        hyperbolicPoissonKernel x (y : E) * f y ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [hyperbolicPoissonIntegral_def, genPoissonIntegral_def]
  simp_rw [hyperbolicPoissonKernel_def]

/-- On `EuclideanSpace ℝ (Fin n)`, `hyperbolicPoissonIntegral` coincides with
`genPoissonIntegral ((n : ℝ) - 1) ((n : ℝ) - 1)`. -/
@[simp, grind =]
theorem hyperbolicPoissonIntegral_euclideanSpace_eq {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral f x = genPoissonIntegral ((n : ℝ) - 1) ((n : ℝ) - 1) f x := by
  rw [hyperbolicPoissonIntegral_def, finrank_euclideanSpace_fin]

/-- Integrability of `y ↦ hyperbolicPoissonKernel x y * f y` for `x ∈ ball (0 : E) 1` and
integrable `f`. -/
theorem integrable_hyperbolicPoissonKernel_mul {x : E} (hx : x ∈ ball (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ} (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    Integrable (fun y : sphere (0 : E) 1 ↦ hyperbolicPoissonKernel x (y : E) * f y)
      (TauCeti.Probability.uniformSphereMeasure E) :=
  integrable_genPoissonKernel_mul _ _ hx hf

/-- At `x = 0`, `hyperbolicPoissonIntegral f 0` equals the uniform sphere average of `f`. -/
theorem hyperbolicPoissonIntegral_zero_left (f : sphere (0 : E) 1 → ℝ) :
    hyperbolicPoissonIntegral f 0 =
      ∫ y : sphere (0 : E) 1, f y ∂TauCeti.Probability.uniformSphereMeasure E :=
  genPoissonIntegral_zero_left _ _ f

/-- `hyperbolicPoissonIntegral` of identically zero boundary data is zero. -/
theorem hyperbolicPoissonIntegral_zero (x : E) :
    hyperbolicPoissonIntegral (fun _ : sphere (0 : E) 1 ↦ 0) x = 0 :=
  genPoissonIntegral_zero _ _ x

/-- Additivity of `hyperbolicPoissonIntegral` on integrable boundary data for `x ∈ ball 0 1`. -/
theorem hyperbolicPoissonIntegral_add {x : E} (hx : x ∈ ball (0 : E) 1)
    {f₁ f₂ : sphere (0 : E) 1 → ℝ}
    (hf₁ : Integrable f₁ (TauCeti.Probability.uniformSphereMeasure E))
    (hf₂ : Integrable f₂ (TauCeti.Probability.uniformSphereMeasure E)) :
    hyperbolicPoissonIntegral (f₁ + f₂) x =
      hyperbolicPoissonIntegral f₁ x + hyperbolicPoissonIntegral f₂ x :=
  genPoissonIntegral_add _ _ hx hf₁ hf₂

/-- Subtraction of `hyperbolicPoissonIntegral` on integrable boundary data for `x ∈ ball 0 1`. -/
theorem hyperbolicPoissonIntegral_sub {x : E} (hx : x ∈ ball (0 : E) 1)
    {f₁ f₂ : sphere (0 : E) 1 → ℝ}
    (hf₁ : Integrable f₁ (TauCeti.Probability.uniformSphereMeasure E))
    (hf₂ : Integrable f₂ (TauCeti.Probability.uniformSphereMeasure E)) :
    hyperbolicPoissonIntegral (f₁ - f₂) x =
      hyperbolicPoissonIntegral f₁ x - hyperbolicPoissonIntegral f₂ x :=
  genPoissonIntegral_sub _ _ hx hf₁ hf₂

/-- Negation commutes with `InnerProductSpace.hyperbolicPoissonIntegral`. -/
theorem hyperbolicPoissonIntegral_neg (f : sphere (0 : E) 1 → ℝ) (x : E) :
    hyperbolicPoissonIntegral (-f) x = -hyperbolicPoissonIntegral f x :=
  genPoissonIntegral_neg _ _ f x

/-- Real scalar multiplication commutes with `InnerProductSpace.hyperbolicPoissonIntegral`. -/
theorem hyperbolicPoissonIntegral_smul (c : ℝ) (f : sphere (0 : E) 1 → ℝ) (x : E) :
    hyperbolicPoissonIntegral (c • f) x = c • hyperbolicPoissonIntegral f x :=
  genPoissonIntegral_smul _ _ c f x

/-- Almost-everywhere equal boundary data have equal hyperbolic Poisson integrals. -/
theorem hyperbolicPoissonIntegral_congr_ae {f₁ f₂ : sphere (0 : E) 1 → ℝ}
    (h : f₁ =ᶠ[ae (TauCeti.Probability.uniformSphereMeasure E)] f₂) (x : E) :
    hyperbolicPoissonIntegral f₁ x = hyperbolicPoissonIntegral f₂ x :=
  genPoissonIntegral_congr_ae _ _ h x

/-- **Orthogonal equivariance of `hyperbolicPoissonIntegral`**: precomposing boundary data with a
linear isometric equivalence `L : E ≃ₗᵢ[ℝ] F` evaluates `hyperbolicPoissonIntegral` at `L x`. -/
theorem hyperbolicPoissonIntegral_comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E ≃ₗᵢ[ℝ] F) (f : sphere (0 : F) 1 → ℝ) (x : E) :
    hyperbolicPoissonIntegral (fun y : sphere (0 : E) 1 ↦ f ⟨L y, by simp⟩) x =
      hyperbolicPoissonIntegral f (L x) := by
  rw [hyperbolicPoissonIntegral_def, hyperbolicPoissonIntegral_def, L.toLinearEquiv.finrank_eq,
    genPoissonIntegral_comp_linearIsometryEquiv]

end IntegralAPI

/-! ### 2. Boundary Radon–Nikodym Jacobian, Mass One, and Möbius Equivariance -/

section BoundaryMeasure

private lemma intervalIntegrable_radialWeight {α : ℝ} (hα : 0 < α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun r : ℝ ↦ 2 * α * r * (1 - r ^ 2) ^ (α - 1)) volume a b := by
  have hint01 : IntervalIntegrable (fun r : ℝ ↦ 2 * α * r * (1 - r ^ 2) ^ (α - 1))
      volume 0 1 := by
    have hrpow : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (α - 1)) volume 0 1 := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume (1 - 1) (1 - 0) := by
        simpa using intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := α - 1)
          (by linarith)
      simpa using (h1.comp_sub_left 1).symm
    refine (hrpow.const_mul (2 * α * max 1 (2 ^ (α - 1)))).mono_fun'
      (((measurable_const.mul measurable_id).mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const
          (α - 1))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le zero_le_one] at hr
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [Real.norm_of_nonneg (mul_nonneg (by nlinarith [hr.1]) (Real.rpow_nonneg h1r2 _)),
      show (1 - r ^ 2) ^ (α - 1) = (1 - r) ^ (α - 1) * (1 + r) ^ (α - 1) by
        rw [← Real.mul_rpow h1r (by linarith [hr.1])]; congr 1; ring]
    have h1pr_le : (1 + r) ^ (α - 1) ≤ max 1 (2 ^ (α - 1)) := by
      by_cases hα1 : 0 ≤ α - 1
      · exact (Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) hα1).trans
          (le_max_right _ _)
      · push Not at hα1
        have hle : (1 + r) ^ (α - 1) ≤ (1 : ℝ) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hr.1]) hα1.le
        rw [Real.one_rpow] at hle; exact hle.trans (le_max_left _ _)
    calc 2 * α * r * ((1 - r) ^ (α - 1) * (1 + r) ^ (α - 1))
      _ ≤ 2 * α * ((1 - r) ^ (α - 1) * max 1 (2 ^ (α - 1))) :=
          mul_le_mul (by nlinarith [hr.2])
            (mul_le_mul_of_nonneg_left h1pr_le (Real.rpow_nonneg h1r _))
            (mul_nonneg (Real.rpow_nonneg h1r _) (Real.rpow_nonneg (by linarith [hr.1]) _))
            (by positivity)
      _ = 2 * α * max 1 (2 ^ (α - 1)) * (1 - r) ^ (α - 1) := by ring
  exact hint01.mono_set (uIcc_subset_uIcc (by simp [ha, hab.trans hb]) (by simp [ha.trans hab, hb]))

private lemma integral_Ioo_radialWeight {α : ℝ} (hα : 0 < α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∫ r in Ioo a b, 2 * α * r * (1 - r ^ 2) ^ (α - 1) = (1 - a ^ 2) ^ α - (1 - b ^ 2) ^ α := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  let F : ℝ → ℝ := fun r ↦ -((1 - r ^ 2) ^ α)
  have hderiv : ∀ r ∈ Ioo a b, HasDerivAt F (2 * α * r * (1 - r ^ 2) ^ (α - 1)) r := fun r hr ↦ by
    have hpos : 0 < 1 - r ^ 2 := by nlinarith [ha, hb, hr.1, hr.2]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_sub 1
    have h3 := (h1.rpow_const (p := α) (Or.inl hpos.ne')).neg
    rwa [show -(-(2 * r) * α * (1 - r ^ 2) ^ (α - 1)) =
      2 * α * r * (1 - r ^ 2) ^ (α - 1) by ring] at h3
  have hcont : ContinuousOn F (Icc 0 1) :=
    ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun _ _ ↦ Or.inr hα.le).neg
  have hsub : Ioo a b ⊆ Icc 0 1 := fun x hx ↦ ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    (intervalIntegrable_radialWeight hα ha hab.le hb)
    (((hcont a ⟨ha, hab.le.trans hb⟩).tendsto.mono_left (nhdsWithin_mono a hsub)).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hab)))
    (((hcont b ⟨ha.trans hab.le, hb⟩).tendsto.mono_left (nhdsWithin_mono b hsub)).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hab)))]; dsimp only [F]; ring

private lemma integrableOn_mul_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) {w g : X → ℝ} (hw : IntegrableOn w s μ)
    (hw_nn : ∀ x ∈ s, 0 ≤ w x) (hg_meas : AEStronglyMeasurable g (μ.restrict s))
    {C : ℝ} (hg_le : ∀ x ∈ s, ‖g x‖ ≤ C) :
    IntegrableOn (fun x ↦ w x * g x) s μ := by
  refine (hw.const_mul C).mono' (hw.aestronglyMeasurable.mul hg_meas) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [norm_mul, Real.norm_of_nonneg (hw_nn x hx), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hg_le x hx) (hw_nn x hx)

private lemma tendsto_rpow_sub_one_abs {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ ↦ |c ^ α - 1|) (𝓝[>] 0) (𝓝 0) := by
  have hc0 : Tendsto (fun α : ℝ ↦ c ^ α) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.rpow_zero] using
      (Real.continuousAt_const_rpow (b := (0 : ℝ)) hc.ne').tendsto.mono_left nhdsWithin_le_nhds
  simpa using (hc0.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs

private lemma tendsto_integral_Ioo_radialWeight_mul {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun α : ℝ ↦ ∫ r in Ioo (0 : ℝ) 1, (2 * α * r * (1 - r ^ 2) ^ (α - 1)) * φ r)
      (𝓝[>] 0) (𝓝 (φ 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hM_nn : 0 ≤ M := (norm_nonneg (φ 1)).trans (hM 1 ⟨zero_le_one, le_rfl⟩)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hφ 1 ⟨zero_le_one, le_rfl⟩)
    (ε / 2) (half_pos hε)
  let δ : ℝ := max (1 / 2) (1 - η / 2)
  have hδ0 : 0 < δ := lt_max_of_lt_left (by norm_num)
  have hδ1 : δ < 1 := max_lt (by norm_num) (by linarith)
  have hφ_close : ∀ r ∈ Icc δ 1, |φ r - φ 1| ≤ ε / 2 := fun r hr ↦ by
    have hdist : dist r 1 < η := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2), hr.1]
    exact Real.dist_eq (φ r) (φ 1) ▸ (hη ⟨hδ0.le.trans hr.1, hr.2⟩ hdist).le
  have hbase_pos : 0 < 1 - δ ^ 2 := by nlinarith
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), (2 * M + 1) * |(1 - δ ^ 2) ^ α - 1| < ε / 2 := by
    have hlim : Tendsto (fun α : ℝ ↦ (2 * M + 1) * |(1 - δ ^ 2) ^ α - 1|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_rpow_sub_one_abs hbase_pos).const_mul (2 * M + 1)
    exact (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).mono fun α hα ↦ by
      rw [Real.dist_eq, sub_zero] at hα; exact (le_abs_self _).trans_lt hα
  filter_upwards [self_mem_nhdsWithin, hev] with α hα hα_small
  have hα_pos : 0 < α := hα
  let w : ℝ → ℝ := fun r ↦ 2 * α * r * (1 - r ^ 2) ^ (α - 1)
  have hw_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r := fun r hr ↦
    mul_nonneg (by nlinarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
  have hw_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → IntegrableOn w (Ioo a b) volume :=
    fun a b ha hab hb ↦
      (intervalIntegrable_radialWeight hα_pos ha hab hb).1.mono_set Ioo_subset_Ioc_self
  have hφ_sub_le : ∀ r ∈ Icc (0 : ℝ) 1, ‖φ r - φ 1‖ ≤ 2 * M := fun r hr ↦
    (norm_sub_le _ _).trans (by linarith [hM r hr, hM 1 ⟨zero_le_one, le_rfl⟩])
  have hwφ_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntegrableOn (fun r ↦ w r * (φ r - φ 1)) (Ioo a b) volume := fun a b ha hab hb ↦
    integrableOn_mul_of_bound measurableSet_Ioo (hw_int a b ha hab hb)
      (fun r hr ↦ hw_nn r ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩)
      (((hφ.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb))).aestronglyMeasurable
        measurableSet_Ioo).sub aestronglyMeasurable_const)
      fun r hr ↦ hφ_sub_le r ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
  have hw_tot : ∫ r in Ioo (0 : ℝ) 1, w r = 1 := by
    simpa [w, Real.one_rpow, Real.zero_rpow hα_pos.ne'] using
      integral_Ioo_radialWeight hα_pos le_rfl zero_lt_one le_rfl
  have hsub : (∫ r in Ioo (0 : ℝ) 1, w r * φ r) - φ 1 =
      ∫ r in Ioo (0 : ℝ) 1, w r * (φ r - φ 1) := by
    have hint1 := integrableOn_mul_of_bound measurableSet_Ioo (hw_int 0 1 le_rfl zero_le_one le_rfl)
      hw_nn ((hφ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      fun r hr ↦ hM r (Ioo_subset_Icc_self hr)
    rw [show ∫ r in Ioo (0 : ℝ) 1, w r * (φ r - φ 1) =
        (∫ r in Ioo (0 : ℝ) 1, w r * φ r) - ∫ r in Ioo (0 : ℝ) 1, w r * φ 1 by
      rw [← integral_sub hint1 ((hw_int 0 1 le_rfl zero_le_one le_rfl).mul_const (φ 1))]
      congr 1; ext r; ring, integral_mul_const, hw_tot, one_mul]
  have hsplit : ∫ r in Ioo (0 : ℝ) 1, w r * (φ r - φ 1) =
      (∫ r in Ioo (0 : ℝ) δ, w r * (φ r - φ 1)) + ∫ r in Ioo δ 1, w r * (φ r - φ 1) := by
    have h1 : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo 0 δ ∪ Ioo δ 1 := by
      rw [show Ioo (0 : ℝ) δ ∪ Ioo δ 1 = Ioo 0 1 \ {δ} by
        ext x; simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hδ1⟩, h2.ne⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨⟨hδ0.trans h1, h2⟩, h1.ne'⟩),
          fun ⟨⟨h1, h2⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨h1, ·⟩) (⟨·, h2⟩)⟩]
      exact (MeasureTheory.sdiff_ae_eq_self.mpr
        (measure_mono_null inter_subset_right (measure_singleton δ))).symm
    rw [setIntegral_congr_set h1, setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦
        (h1.2.trans h2.1).false) measurableSet_Ioo
      (hwφ_int 0 δ le_rfl hδ0.le hδ1.le) (hwφ_int δ 1 hδ0.le hδ1.le le_rfl)]
  have hpow_le : (1 - δ ^ 2) ^ α ≤ 1 := Real.rpow_le_one hbase_pos.le (by nlinarith) hα_pos.le
  have hleft : |∫ r in Ioo (0 : ℝ) δ, w r * (φ r - φ 1)| < ε / 2 := by
    have hw_left : ∫ r in Ioo (0 : ℝ) δ, w r = 1 - (1 - δ ^ 2) ^ α := by
      simpa [w, Real.one_rpow] using integral_Ioo_radialWeight hα_pos le_rfl hδ0 hδ1.le
    refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (hwφ_int 0 δ le_rfl hδ0.le hδ1.le).norm
        ((hw_int 0 δ le_rfl hδ0.le hδ1.le).const_mul (2 * M + 1)) measurableSet_Ioo fun r hr ↦ ?_
        ).trans (by rw [integral_const_mul, hw_left]))).trans_lt ?_
    · have hwn := hw_nn r ⟨hr.1, hr.2.trans hδ1⟩
      rw [norm_mul, Real.norm_of_nonneg hwn, mul_comm (2 * M + 1)]
      exact mul_le_mul_of_nonneg_left
        ((hφ_sub_le r ⟨hr.1.le, (hr.2.trans hδ1).le⟩).trans (by linarith)) hwn
    · rwa [abs_of_nonpos (sub_nonpos.mpr hpow_le), neg_sub] at hα_small
  have hright : |∫ r in Ioo δ 1, w r * (φ r - φ 1)| ≤ ε / 2 := by
    have hw_right : ∫ r in Ioo δ 1, w r = (1 - δ ^ 2) ^ α := by
      simpa [w, Real.zero_rpow hα_pos.ne'] using integral_Ioo_radialWeight hα_pos hδ0.le hδ1 le_rfl
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (hwφ_int δ 1 hδ0.le hδ1.le le_rfl).norm
        ((hw_int δ 1 hδ0.le hδ1.le le_rfl).const_mul (ε / 2)) measurableSet_Ioo fun r hr ↦ ?_
        ).trans (by rw [integral_const_mul, hw_right]; nlinarith))
    have hwn := hw_nn r ⟨hδ0.trans hr.1, hr.2⟩
    rw [norm_mul, Real.norm_of_nonneg hwn, Real.norm_eq_abs, mul_comm (ε / 2)]
    exact mul_le_mul_of_nonneg_left (hφ_close r ⟨hr.1.le, hr.2.le⟩) hwn
  rw [Real.dist_eq, hsub, hsplit]; exact (abs_add_le _ _).trans_lt (by linarith)

section RadialHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma radial_extension_of_sphere (f : sphere (0 : E) 1 → ℝ) (hf : Continuous f) :
    ∃ G : E → ℝ, Continuous G ∧ ∀ u : sphere (0 : E) 1, G u = f u := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hunit : ∀ {y : E}, y ≠ 0 → ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := fun {y} hy ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg y),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  let G : E → ℝ := fun x ↦ if hx : x = 0 then 0 else ‖x‖ * f ⟨‖x‖⁻¹ • x, hunit hx⟩
  refine ⟨G, continuous_iff_continuousAt.mpr fun x ↦ ?_, fun u ↦ by
    simp [G, ne_zero_of_mem_sphere one_ne_zero u, norm_eq_of_mem_sphere u]⟩
  by_cases hx : x = 0
  · subst hx
    rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hE | hNE
    · rw [show G = 0 from funext fun y ↦ by
        by_cases hy : y = 0; · simp [G, hy]
        · exact False.elim (hE.false ⟨‖y‖⁻¹ • y, hunit hy⟩)]
      exact continuousAt_const
    · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
      have hM_nn : 0 ≤ M := (norm_nonneg (f hNE.some)).trans (hM _ (mem_univ _))
      rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε / (M + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
      rw [dist_zero_right] at hy; rw [Real.dist_eq]
      by_cases hy0 : y = 0
      · simp [G, hy0, hε]
      · let uy : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, hunit hy0⟩
        have hGy : G y = ‖y‖ * f uy := by simp only [G, hy0, ↓reduceDIte, uy]
        have hG0 : G 0 = 0 := by simp only [G, ↓reduceDIte]
        rw [hGy, hG0, sub_zero, abs_mul, abs_norm]
        have hfy : |f uy| ≤ M := by simpa [Real.norm_eq_abs] using hM uy (mem_univ uy)
        exact (by nlinarith [norm_nonneg y] : ‖y‖ * |f uy| ≤ ‖y‖ * (M + 1)).trans_lt
          ((mul_lt_mul_of_pos_right hy (by positivity)).trans_eq
            (div_mul_cancel₀ ε (by positivity)))
  · let dir : E → sphere (0 : E) 1 := fun y ↦
      if hy : y = 0 then ⟨‖x‖⁻¹ • x, hunit hx⟩ else ⟨‖y‖⁻¹ • y, hunit hy⟩
    have hdir : ContinuousAt dir x := by
      rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
      refine ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul
        continuousAt_id).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      have hy0 : y ≠ 0 := hy
      change ‖y‖⁻¹ • y = (dir y : E); simp only [dir, hy0, ↓reduceDIte]
    refine (continuous_norm.continuousAt.mul (hf.continuousAt.comp hdir)).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hy0 : y ≠ 0 := hy
    change ‖y‖ * f (dir y) = G y; simp only [dir, G, hy0, ↓reduceDIte]

omit [FiniteDimensional ℝ E] in
private lemma realBallMobius_sphere_of_finrank_eq_one (hd1 : Module.finrank ℝ E = 1)
    {a y : E} (ha : a ∈ ball (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    realBallMobius a y = -y := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hd1
  let b := stdOrthonormalBasis ℝ E
  let e₀ : E := b ⟨0, by omega⟩
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have htop : ℝ ∙ e₀ = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton he₀_ne).trans hd1.symm)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : a ∈ ℝ ∙ e₀)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : y ∈ ℝ ∙ e₀)
  have ht2 : t ^ 2 = 1 := by
    have h1 := mem_sphere_zero_iff_norm.mp hy
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs] at h1
    nlinarith [sq_abs t]
  have hden_ne : realBallMobiusDenom (s • e₀) (t • e₀) ≠ 0 :=
    realBallMobiusDenom_ne_zero_of_mem_ball_closedBall ha (sphere_subset_closedBall hy)
  have hinner_e : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hden_val : realBallMobiusDenom (s • e₀) (t • e₀) = 1 - 2 * s * t + s ^ 2 := by
    rw [realBallMobiusDenom_def, real_inner_smul_left, real_inner_smul_right, hinner_e,
      norm_smul, norm_smul, he₀_norm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, sq_abs, sq_abs, ht2]
    ring
  rw [realBallMobius_eq_alt]
  have hnum : (1 - 2 * ⟪s • e₀, t • e₀⟫ + ‖t • e₀‖ ^ 2) • (s • e₀) -
      (1 - ‖s • e₀‖ ^ 2) • (t • e₀) = (-(realBallMobiusDenom (s • e₀) (t • e₀) * t)) • e₀ := by
    rw [hden_val, real_inner_smul_left, real_inner_smul_right, hinner_e, norm_smul, norm_smul,
      he₀_norm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      sq_abs, sq_abs, one_pow, mul_one, ht2, smul_smul, smul_smul, ← sub_smul]
    congr 1
    calc (1 - 2 * (s * t) + 1) * s - (1 - s ^ 2) * t
        = 2 * s * 1 - 2 * s ^ 2 * t - t + s ^ 2 * t := by ring
      _ = 2 * s * t ^ 2 - 2 * s ^ 2 * t - t + s ^ 2 * t := by rw [ht2]
      _ = -((1 - 2 * s * t + s ^ 2) * t) := by ring
  rw [hnum, smul_smul, show (realBallMobiusDenom (s • e₀) (t • e₀))⁻¹ *
      -(realBallMobiusDenom (s • e₀) (t • e₀) * t) = -t by field_simp [hden_ne], neg_smul]

end RadialHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrableOn_ball_one_sub_norm_sq_rpow (hd : 2 ≤ Module.finrank ℝ E)
    {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : E ↦ (1 - ‖x‖ ^ 2) ^ (α - 1)) (ball (0 : E) 1) volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [MeasureTheory.integrableOn_fun_norm_addHaar (volume : Measure E)
    (f := fun r : ℝ ↦ (1 - r ^ 2) ^ (α - 1))]
  have hw :=
    (intervalIntegrable_radialWeight hα le_rfl zero_le_one le_rfl).1.mono_set Ioo_subset_Ioc_self
  refine (hw.const_mul (2 * α)⁻¹).mono'
    (((measurable_id.pow_const _).smul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const
        (α - 1))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hrpow : r ^ (Module.finrank ℝ E - 1) ≤ r := by
    simpa using pow_le_pow_of_le_one hr.1.le hr.2.le (by omega : 1 ≤ Module.finrank ℝ E - 1)
  rw [smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (Real.rpow_nonneg h1r2 _))]
  exact (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg h1r2 _)).trans_eq
    (by field_simp [hα.ne'])

private lemma tendsto_ball_radial_limit (hd : 2 ≤ Module.finrank ℝ E) {H : E → ℝ}
    (hH : ContinuousOn H (closedBall (0 : E) 1)) :
    Tendsto (fun α : ℝ ↦ 2 * α *
        ∫ x in ball (0 : E) 1, (1 - ‖x‖ ^ 2) ^ (α - 1) * H x)
      (𝓝[>] 0) (𝓝 (∫ u : sphere (0 : E) 1, H u ∂(volume : Measure E).toSphere)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set n : ℕ := Module.finrank ℝ E
  let ψ : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : E) 1, H (r • (u : E)) ∂(volume : Measure E).toSphere
  let φ : ℝ → ℝ := fun r ↦ r ^ (n - 2) * ψ r
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hH
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_id.pow (n - 2)).mul hH.integral_toSphere_smul
  have hlim := tendsto_integral_Ioo_radialWeight_mul hφ_cont
  rw [show φ 1 = ∫ u : sphere (0 : E) 1, H u ∂(volume : Measure E).toSphere by simp [φ, ψ]] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα_pos : 0 < α := hα
  have hint := integrableOn_mul_of_bound measurableSet_ball
    (integrableOn_ball_one_sub_norm_sq_rpow hd hα_pos)
    (fun x hx ↦ Real.rpow_nonneg (by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]) _)
    ((hH.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    fun x hx ↦ hM x (ball_subset_closedBall hx)
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hnorm_smul : ∀ u : sphere (0 : E) 1, ‖r • (u : E)‖ = r := fun u ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.1.le]
  have hinner : ∫ u : sphere (0 : E) 1,
      (1 - ‖r • (u : E)‖ ^ 2) ^ (α - 1) * H (r • (u : E)) ∂(volume : Measure E).toSphere =
      (1 - r ^ 2) ^ (α - 1) * ψ r := by simp_rw [hnorm_smul, integral_const_mul]; rfl
  rw [smul_eq_mul, hinner, show r ^ (n - 1) = r * r ^ (n - 2) by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]]; dsimp only [φ]; ring

private lemma integral_toSphere_eq_integral_comp_realBallMobiusSphere
    (hd : 1 ≤ Module.finrank ℝ E) {a : E} (ha : a ∈ ball (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ) (hf : Continuous f) :
    ∫ w : sphere (0 : E) 1, f w ∂(volume : Measure E).toSphere =
      ∫ η : sphere (0 : E) 1,
        hyperbolicPoissonKernel a (η : E) * f (realBallMobiusSphere ha η)
        ∂(volume : Measure E).toSphere := by
  let σ := (volume : Measure E).toSphere
  rcases eq_or_ne (Module.finrank ℝ E) 1 with hd1 | hd_ne1
  · let N : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let eN : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 :=
      { toFun := Subtype.map N fun x hx ↦ by simpa using hx
        invFun := Subtype.map N.symm fun x hx ↦ by simpa using hx
        left_inv := fun x ↦ Subtype.ext (N.symm_apply_apply x)
        right_inv := fun x ↦ Subtype.ext (N.apply_symm_apply x)
        measurable_toFun := N.continuous.measurable.subtype_map fun x hx ↦ by simpa using hx
        measurable_invFun := N.symm.continuous.measurable.subtype_map fun x hx ↦ by simpa using hx }
    have hmap : σ.map eN = σ := by
      have hN := N.map_toSphere (volume : Measure E)
      rw [N.measurePreserving.map_eq] at hN
      exact hN
    change ∫ w : sphere (0 : E) 1, f w ∂σ = _
    conv_lhs => rw [← hmap]
    rw [eN.measurableEmbedding.integral_map]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    have hker : hyperbolicPoissonKernel a (η : E) = 1 := by
      rw [hyperbolicPoissonKernel_eq_pow hd, hd1, Nat.sub_self, pow_zero]
    have hmob : realBallMobiusSphere ha η = eN η := by
      ext; exact realBallMobius_sphere_of_finrank_eq_one hd1 ha η.property
    dsimp only
    rw [hker, one_mul, hmob]
  · have hd2 : 2 ≤ Module.finrank ℝ E := by omega
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    set n : ℕ := Module.finrank ℝ E
    obtain ⟨G, hG_cont, hG_sphere⟩ := radial_extension_of_sphere f hf
    let Q : E → ℝ := fun z ↦ (1 - ‖a‖ ^ 2) / realBallMobiusDenom a z
    have ha1 : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
    have hQ_pos : ∀ z ∈ closedBall (0 : E) 1, 0 < Q z := fun z hz ↦
      div_pos ha1 (realBallMobiusDenom_pos_of_mem_ball_closedBall ha hz)
    have hden_cont : Continuous (realBallMobiusDenom a) := by
      rw [funext (realBallMobiusDenom_def a)]; fun_prop
    have hQ_cont : ContinuousOn Q (closedBall (0 : E) 1) :=
      continuousOn_const.div hden_cont.continuousOn
        fun z hz ↦ realBallMobiusDenom_ne_zero_of_mem_ball_closedBall ha hz
    have hQ_sph : ∀ η : sphere (0 : E) 1, Q η ^ (n - 1) = hyperbolicPoissonKernel a η := fun η ↦ by
      have hday : realBallMobiusDenom a (η : E) = ‖a - (η : E)‖ ^ 2 := by
        rw [realBallMobiusDenom_eq_add_norm_sub_sq, norm_eq_of_mem_sphere η, one_pow, sub_self,
          mul_zero, zero_add]
      rw [hyperbolicPoissonKernel_eq_pow hd]
      dsimp only [Q, n]
      rw [hday]
    let H : E → ℝ := fun z ↦ Q z ^ (n - 1) * G (realBallMobius a z)
    have hH_cont : ContinuousOn H (closedBall (0 : E) 1) :=
      (hQ_cont.pow (n - 1)).mul
        (hG_cont.comp_continuousOn (contDiffOn_realBallMobius_closedBall (k := 1) ha).continuousOn)
    have hLHS_lim : Tendsto (fun α : ℝ ↦ 2 * α *
        ∫ w in ball (0 : E) 1, (1 - ‖w‖ ^ 2) ^ (α - 1) * G w)
        (𝓝[>] 0) (𝓝 (∫ w : sphere (0 : E) 1, f w ∂σ)) := by
      simpa only [hG_sphere] using tendsto_ball_radial_limit hd2 hG_cont.continuousOn
    have hH_lim : Tendsto (fun α : ℝ ↦ 2 * α *
        ∫ z in ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * H z)
        (𝓝[>] 0) (𝓝 (∫ η : sphere (0 : E) 1,
          hyperbolicPoissonKernel a η * f (realBallMobiusSphere ha η) ∂σ)) := by
      have hH_sph : ∀ η : sphere (0 : E) 1,
          H η = hyperbolicPoissonKernel a η * f (realBallMobiusSphere ha η) := fun η ↦ by
        dsimp only [H]; rw [hQ_sph η, ← realBallMobiusSphere_apply ha η, hG_sphere]
      simpa only [hH_sph] using tendsto_ball_radial_limit hd2 hH_cont
    have hcov : ∀ α : ℝ, 0 < α →
        ∫ w in ball (0 : E) 1, (1 - ‖w‖ ^ 2) ^ (α - 1) * G w =
          ∫ z in ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z) := fun α _ ↦ by
      have himg : realBallMobius a '' ball (0 : E) 1 = ball (0 : E) 1 := by
        ext w; exact ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ mapsTo_ball_realBallMobius ha hz,
          fun hw ↦ ⟨realBallMobius a w, mapsTo_ball_realBallMobius ha hw,
            realBallMobius_realBallMobius ha (ball_subset_closedBall hw)⟩⟩
      have hinj : InjOn (realBallMobius a) (ball (0 : E) 1) := fun z₁ hz₁ z₂ hz₂ h ↦ by
        have := congrArg (realBallMobius a) h
        rwa [realBallMobius_realBallMobius ha (ball_subset_closedBall hz₁),
          realBallMobius_realBallMobius ha (ball_subset_closedBall hz₂)] at this
      have hfd : ∀ z ∈ ball (0 : E) 1,
          HasFDerivWithinAt (realBallMobius a)
            (fderiv ℝ (realBallMobius a) z : E →L[ℝ] E) (ball (0 : E) 1) z := fun z hz ↦
        (differentiableAt_realBallMobius ha (ball_subset_closedBall hz)).hasFDerivAt
          |>.hasFDerivWithinAt
      conv_lhs => rw [← himg]
      rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
        hfd hinj]
      refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      have hz_cl := ball_subset_closedBall hz
      have hQz : 0 < Q z := hQ_pos z hz_cl
      have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
      have hdet : |(fderiv ℝ (realBallMobius a) z : E →L[ℝ] E).det| = Q z ^ n := by
        rw [ContinuousLinearMap.det]
        exact abs_det_fderiv_realBallMobius ha hz_cl
      rw [smul_eq_mul, hdet, one_sub_norm_realBallMobius_sq_of_mem_ball_closedBall ha hz_cl,
        show (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / realBallMobiusDenom a z = Q z * (1 - ‖z‖ ^ 2) by
          dsimp only [Q]; ring, Real.mul_rpow hQz.le h1z]
      have hpow_eq : Q z ^ n * Q z ^ (α - 1) = Q z ^ α * Q z ^ (n - 1) := by
        rw [← Real.rpow_natCast (Q z) n, ← Real.rpow_natCast (Q z) (n - 1),
          ← Real.rpow_add hQz, ← Real.rpow_add hQz]
        congr 1; rw [Nat.cast_sub hd, Nat.cast_one]; ring
      dsimp only [H]
      calc Q z ^ n * (Q z ^ (α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 1) * G (realBallMobius a z))
          = (Q z ^ n * Q z ^ (α - 1)) * (1 - ‖z‖ ^ 2) ^ (α - 1) * G (realBallMobius a z) := by ring
        _ = (1 - ‖z‖ ^ 2) ^ (α - 1) *
              (Q z ^ α * (Q z ^ (n - 1) * G (realBallMobius a z))) := by rw [hpow_eq]; ring
    have hcomp_B : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
    have hB_ne : (closedBall (0 : E) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨z_min, hz_min, hmin⟩ := hcomp_B.exists_isMinOn hB_ne hQ_cont
    obtain ⟨z_max, hz_max, hmax⟩ := hcomp_B.exists_isMaxOn hB_ne hQ_cont
    obtain ⟨MH, hMH⟩ := hcomp_B.exists_bound_of_continuousOn hH_cont
    let mQ : ℝ := Q z_min; let MQ : ℝ := Q z_max
    have hmQ_pos : 0 < mQ := hQ_pos z_min hz_min
    have hMQ_pos : 0 < MQ := hQ_pos z_max hz_max
    let δQ : ℝ → ℝ := fun α ↦ max |mQ ^ α - 1| |MQ ^ α - 1|
    have hδQ_lim : Tendsto δQ (𝓝[>] 0) (𝓝 0) := by
      simpa [δQ] using (tendsto_rpow_sub_one_abs hmQ_pos).max (tendsto_rpow_sub_one_abs hMQ_pos)
    have h1_lim : Tendsto (fun α : ℝ ↦ 2 * α *
        ∫ z in ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1))
        (𝓝[>] 0) (𝓝 (∫ _ : sphere (0 : E) 1, (1 : ℝ) ∂σ)) := by
      simpa only [mul_one] using tendsto_ball_radial_limit hd2 (H := fun _ ↦ 1) continuousOn_const
    have hdiff_lim : Tendsto (fun α : ℝ ↦
        (2 * α * ∫ z in ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z)) -
          (2 * α * ∫ z in ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * H z))
        (𝓝[>] 0) (𝓝 0) := by
      have hprod_lim : Tendsto (fun α : ℝ ↦ MH * δQ α *
          (2 * α * ∫ z in ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1))) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((hδQ_lim.const_mul MH).mul h1_lim)
      refine squeeze_zero_norm' ?_ hprod_lim
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hα_pos : 0 < α := hα
      have hQ_unif : ∀ z ∈ closedBall (0 : E) 1, |Q z ^ α - 1| ≤ δQ α := fun z hz ↦ by
        have hlo : mQ ^ α ≤ Q z ^ α := Real.rpow_le_rpow hmQ_pos.le (hmin hz) hα_pos.le
        have hhi : Q z ^ α ≤ MQ ^ α := Real.rpow_le_rpow (hQ_pos z hz).le (hmax hz) hα_pos.le
        exact abs_le.mpr
          ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (mQ ^ α - 1)]),
            le_trans (by linarith [le_abs_self (MQ ^ α - 1)]) (le_max_right _ _)⟩
      have hint_base := integrableOn_ball_one_sub_norm_sq_rpow hd2 hα_pos
      have hw_ball_nn : ∀ z ∈ ball (0 : E) 1, 0 ≤ (1 - ‖z‖ ^ 2) ^ (α - 1) := fun z hz ↦
        Real.rpow_nonneg (by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]) _
      have hint_H : IntegrableOn (fun z : E ↦ (1 - ‖z‖ ^ 2) ^ (α - 1) * H z)
          (ball 0 1) volume :=
        integrableOn_mul_of_bound measurableSet_ball hint_base hw_ball_nn
          ((hH_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
          fun z hz ↦ hMH z (ball_subset_closedBall hz)
      have hint_QH : IntegrableOn (fun z : E ↦ (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z))
          (ball 0 1) volume :=
        integrableOn_mul_of_bound measurableSet_ball hint_base hw_ball_nn
          (g := fun z : E ↦ Q z ^ α * H z)
          ((((hQ_cont.mono ball_subset_closedBall).rpow_const fun _ _ ↦
            Or.inr hα_pos.le).aestronglyMeasurable measurableSet_ball).mul
            ((hH_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball))
          (C := MQ ^ α * MH) fun z hz ↦ by
            have hz_cl := ball_subset_closedBall hz
            rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hQ_pos z hz_cl).le _)]
            exact mul_le_mul (Real.rpow_le_rpow (hQ_pos z hz_cl).le (hmax hz_cl) hα_pos.le)
              (hMH z hz_cl) (norm_nonneg _) (Real.rpow_nonneg hMQ_pos.le _)
      rw [← mul_sub, ← integral_sub hint_QH hint_H, norm_mul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α)]
      have hbound : ‖∫ z in ball (0 : E) 1,
          ((1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z) - (1 - ‖z‖ ^ 2) ^ (α - 1) * H z)‖ ≤
          (MH * δQ α) * ∫ z in ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) := by
        refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
          (hint_QH.sub hint_H).norm (hint_base.const_mul (MH * δQ α)) measurableSet_ball
          fun z hz ↦ ?_).trans (integral_const_mul _ _).le)
        have hz_cl := ball_subset_closedBall hz
        rw [Pi.sub_apply, show (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z) -
            (1 - ‖z‖ ^ 2) ^ (α - 1) * H z =
            (1 - ‖z‖ ^ 2) ^ (α - 1) * ((Q z ^ α - 1) * H z) by ring,
          norm_mul, norm_mul, Real.norm_of_nonneg (hw_ball_nn z hz), Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul (hQ_unif z hz_cl) (hMH z hz_cl) (norm_nonneg _)
            (le_trans (abs_nonneg _) (le_max_left _ _))) (hw_ball_nn z hz)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)
    have hRHS_lim : Tendsto (fun α : ℝ ↦ 2 * α *
        ∫ z in ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z))
        (𝓝[>] 0) (𝓝 (∫ η : sphere (0 : E) 1,
          hyperbolicPoissonKernel a η * f (realBallMobiusSphere ha η) ∂σ)) := by
      have hadd := hdiff_lim.add hH_lim; rw [zero_add] at hadd
      exact hadd.congr fun α ↦ sub_add_cancel _ _
    have hLHS_eq : (fun α : ℝ ↦ 2 * α *
        ∫ w in ball (0 : E) 1, (1 - ‖w‖ ^ 2) ^ (α - 1) * G w) =ᶠ[𝓝[>] 0]
        (fun α : ℝ ↦ 2 * α *
          ∫ z in ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z)) := by
      filter_upwards [self_mem_nhdsWithin] with α hα; rw [hcov α hα]
    exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hLHS_eq.symm)

/-- **Boundary Radon–Nikodym Jacobian of `realBallMobiusSphere` (unnormalized surface measure)**:
in positive dimension `1 ≤ Module.finrank ℝ E`, for every `a ∈ ball (0 : E) 1`, pushing forward
`volume.toSphere` weighted by `y ↦ ENNReal.ofReal (hyperbolicPoissonKernel a y)` along
`realBallMobiusSphere ha` yields `volume.toSphere`. -/
theorem map_withDensity_hyperbolicPoissonKernel_toSphere_volume (hd : 1 ≤ Module.finrank ℝ E)
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    (((volume : Measure E).toSphere).withDensity
      (fun y ↦ ENNReal.ofReal (hyperbolicPoissonKernel a (y : E)))).map
      (realBallMobiusSphere ha) = (volume : Measure E).toSphere := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  let w : sphere (0 : E) 1 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (hyperbolicPoissonKernel a (y : E))
  have hw_cont := continuous_hyperbolicPoissonKernel_on_sphere ha
  have hw_meas : Measurable w := hw_cont.measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ y ∂σ, w y < (⊤ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  have hfin_wd : IsFiniteMeasure (σ.withDensity w) := by
    constructor; rw [withDensity_apply _ MeasurableSet.univ]
    refine (setLIntegral_mono' MeasurableSet.univ fun y _ ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y (mem_univ _)))).trans_lt ?_
    simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ univ)]
  have hfin_map : IsFiniteMeasure ((σ.withDensity w).map (realBallMobiusSphere ha)) :=
    Measure.isFiniteMeasure_map (σ.withDensity w) (realBallMobiusSphere ha)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let e := (realBallMobiusSphere ha).toMeasurableEquiv
  have he : (realBallMobiusSphere ha : sphere (0 : E) 1 → sphere (0 : E) 1) = ⇑e := rfl
  rw [he, e.measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt,
    show (fun y : sphere (0 : E) 1 ↦ (w y).toReal • f (e y)) =
      fun y : sphere (0 : E) 1 ↦
        hyperbolicPoissonKernel a (y : E) * f (realBallMobiusSphere ha y) by
      ext y; simp only [w, e, Homeomorph.toMeasurableEquiv_coe, smul_eq_mul,
        ENNReal.toReal_ofReal (hyperbolicPoissonKernel_nonneg ha y.property)]]
  exact (integral_toSphere_eq_integral_comp_realBallMobiusSphere hd ha f f.continuous).symm

/-- **Boundary Radon–Nikodym Jacobian of `realBallMobiusSphere` (uniform probability measure)**:
in positive dimension `1 ≤ Module.finrank ℝ E`, for every `a ∈ ball (0 : E) 1`, pushing forward
`uniformSphereMeasure E` weighted by `y ↦ ENNReal.ofReal (hyperbolicPoissonKernel a y)` along
`realBallMobiusSphere ha` yields `uniformSphereMeasure E`. -/
theorem map_withDensity_hyperbolicPoissonKernel_uniformSphereMeasure (hd : 1 ≤ Module.finrank ℝ E)
    {a : E} (ha : a ∈ ball (0 : E) 1) :
    ((TauCeti.Probability.uniformSphereMeasure E).withDensity
      (fun y ↦ ENNReal.ofReal (hyperbolicPoissonKernel a (y : E)))).map
      (realBallMobiusSphere ha) = TauCeti.Probability.uniformSphereMeasure E := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, withDensity_smul_measure,
    Measure.map_smul _ (realBallMobiusSphere ha).continuous.measurable.aemeasurable,
    map_withDensity_hyperbolicPoissonKernel_toSphere_volume hd ha]

/-- **Total mass normalization of `hyperbolicPoissonKernel`**: in positive dimension
`1 ≤ Module.finrank ℝ E`, for every `a ∈ ball (0 : E) 1`,
`∫ y, hyperbolicPoissonKernel a y ∂uniformSphereMeasure E = 1`. -/
theorem integral_hyperbolicPoissonKernel (hd : 1 ≤ Module.finrank ℝ E) {a : E}
    (ha : a ∈ ball (0 : E) 1) :
    ∫ y : sphere (0 : E) 1,
      hyperbolicPoissonKernel a (y : E) ∂TauCeti.Probability.uniformSphereMeasure E = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h1 := congrArg (fun μ : Measure (sphere (0 : E) 1) ↦ μ univ)
    (map_withDensity_hyperbolicPoissonKernel_uniformSphereMeasure hd ha)
  rw [Measure.map_apply (realBallMobiusSphere ha).continuous.measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    measure_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y ↦ hyperbolicPoissonKernel_nonneg ha y.property)
    (continuous_hyperbolicPoissonKernel_on_sphere ha).aestronglyMeasurable, h1, ENNReal.toReal_one]

/-- Total mass normalization of `genPoissonKernel (dim E - 1) (dim E - 1)` in positive dimension
`1 ≤ Module.finrank ℝ E` for `a ∈ ball (0 : E) 1`. -/
theorem integral_genPoissonKernel_hyperbolic (hd : 1 ≤ Module.finrank ℝ E) {a : E}
    (ha : a ∈ ball (0 : E) 1) :
    ∫ y : sphere (0 : E) 1,
      genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) a (y : E)
        ∂TauCeti.Probability.uniformSphereMeasure E = 1 :=
  integral_hyperbolicPoissonKernel hd ha

/-- In positive dimension `1 ≤ Module.finrank ℝ E`, `hyperbolicPoissonIntegral` reproduces constant
functions throughout `ball (0 : E) 1`. -/
theorem hyperbolicPoissonIntegral_const (hd : 1 ≤ Module.finrank ℝ E) (c : ℝ) {x : E}
    (hx : x ∈ ball (0 : E) 1) :
    hyperbolicPoissonIntegral (fun _ : sphere (0 : E) 1 ↦ c) x = c := by
  rw [hyperbolicPoissonIntegral_eq_integral, integral_mul_const,
    integral_hyperbolicPoissonKernel hd hx, one_mul]

/-- `L^∞` contraction bound for `hyperbolicPoissonIntegral`: in dimension `1 ≤ Module.finrank ℝ E`,
if `|f y| ≤ M` `σ^0`-a.e. with `0 ≤ M`, then `|hyperbolicPoissonIntegral f x| ≤ M` for all
`x ∈ ball (0 : E) 1`. -/
theorem abs_hyperbolicPoissonIntegral_le (hd : 1 ≤ Module.finrank ℝ E) {M : ℝ} (hM : 0 ≤ M)
    {f : sphere (0 : E) 1 → ℝ}
    (hf : ∀ᵐ y ∂TauCeti.Probability.uniformSphereMeasure E, |f y| ≤ M)
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    |hyperbolicPoissonIntegral f x| ≤ M := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  rw [hyperbolicPoissonIntegral_eq_integral]
  by_cases hint : Integrable (fun y : sphere (0 : E) 1 ↦ hyperbolicPoissonKernel x (y : E) * f y) σ
  · have hP_nn : ∀ y : sphere (0 : E) 1, 0 ≤ hyperbolicPoissonKernel x (y : E) :=
      fun y ↦ hyperbolicPoissonKernel_nonneg hx y.property
    have hP_int : Integrable (fun y : sphere (0 : E) 1 ↦ hyperbolicPoissonKernel x (y : E)) σ :=
      (continuous_hyperbolicPoissonKernel_on_sphere hx).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint.norm
      (hP_int.mul_const M) ?_).trans (by
        rw [integral_mul_const, integral_hyperbolicPoissonKernel hd hx, one_mul]))
    filter_upwards [hf] with y hy
    rw [norm_mul, Real.norm_of_nonneg (hP_nn y), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hy (hP_nn y)
  · rw [integral_undef hint, abs_zero]; exact hM

/-- **Integrability transfer under `realBallMobiusSphere`**: in dimension `1 ≤ Module.finrank ℝ E`,
`y ↦ f (realBallMobiusSphere ha y) * genPoissonKernel (dim E - 1) (dim E - 1) a y` is integrable
against `uniformSphereMeasure E` if and only if `f` is. -/
theorem integrable_comp_realBallMobiusSphere_mul_genPoissonKernel_iff
    (hd : 1 ≤ Module.finrank ℝ E) {a : E} (ha : a ∈ ball (0 : E) 1) {f : sphere (0 : E) 1 → ℝ} :
    Integrable
        (fun y : sphere (0 : E) 1 ↦
          f (realBallMobiusSphere ha y) *
            genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1)
              a (y : E))
        (TauCeti.Probability.uniformSphereMeasure E) ↔
      Integrable f (TauCeti.Probability.uniformSphereMeasure E) := by
  let w : sphere (0 : E) 1 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (hyperbolicPoissonKernel a (y : E))
  have hw_meas : Measurable w :=
    (continuous_hyperbolicPoissonKernel_on_sphere ha).measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ y ∂TauCeti.Probability.uniformSphereMeasure E, w y < (⊤ : ℝ≥0∞) :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  conv_rhs => rw [← map_withDensity_hyperbolicPoissonKernel_uniformSphereMeasure hd ha]
  let e := (realBallMobiusSphere ha).toMeasurableEquiv
  have he : (realBallMobiusSphere ha : sphere (0 : E) 1 → sphere (0 : E) 1) = ⇑e := rfl
  rw [he, e.measurableEmbedding.integrable_map_iff, integrable_withDensity_iff hw_meas hw_lt]
  refine integrable_congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [w, Function.comp_apply]
  rw [ENNReal.toReal_ofReal (hyperbolicPoissonKernel_nonneg ha y.property),
    hyperbolicPoissonKernel_def]

/-- **Change of variables on `sphere (0 : E) 1` under `realBallMobiusSphere`**: in dimension
`1 ≤ Module.finrank ℝ E`, for `a ∈ ball (0 : E) 1` and any `f : sphere (0 : E) 1 → ℝ`,
`∫ w, f w ∂σ^0 = ∫ y, f (φ_a(y)) * P_{n-1, n-1}(a, y) ∂σ^0`. -/
theorem integral_comp_realBallMobiusSphere_mul_genPoissonKernel (hd : 1 ≤ Module.finrank ℝ E)
    {a : E} (ha : a ∈ ball (0 : E) 1) (f : sphere (0 : E) 1 → ℝ) :
    ∫ w : sphere (0 : E) 1, f w ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ y : sphere (0 : E) 1,
        f (realBallMobiusSphere ha y) *
          genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) a (y : E)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  let w : sphere (0 : E) 1 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (hyperbolicPoissonKernel a (y : E))
  have hw_meas : Measurable w :=
    (continuous_hyperbolicPoissonKernel_on_sphere ha).measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ y ∂TauCeti.Probability.uniformSphereMeasure E, w y < (⊤ : ℝ≥0∞) :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  conv_lhs => rw [← map_withDensity_hyperbolicPoissonKernel_uniformSphereMeasure hd ha]
  let e := (realBallMobiusSphere ha).toMeasurableEquiv
  have he : (realBallMobiusSphere ha : sphere (0 : E) 1 → sphere (0 : E) 1) = ⇑e := rfl
  rw [he, e.measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  congr 1; ext y
  dsimp only [w, e, Homeomorph.toMeasurableEquiv_coe]
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hyperbolicPoissonKernel_nonneg ha y.property),
    hyperbolicPoissonKernel_def, mul_comm]

/-- **Möbius equivariance of `hyperbolicPoissonIntegral`**: in positive dimension
`1 ≤ Module.finrank ℝ E`, for all `a, z ∈ ball (0 : E) 1` and `f : sphere (0 : E) 1 → ℝ`,
`hyperbolicPoissonIntegral (f ∘ realBallMobiusSphere ha) z =
hyperbolicPoissonIntegral f (realBallMobius a z)`. -/
theorem hyperbolicPoissonIntegral_comp_realBallMobiusSphere (hd : 1 ≤ Module.finrank ℝ E)
    {a z : E} (ha : a ∈ ball (0 : E) 1) (hz : z ∈ ball (0 : E) 1)
    (f : sphere (0 : E) 1 → ℝ) :
    hyperbolicPoissonIntegral (f ∘ realBallMobiusSphere ha) z =
      hyperbolicPoissonIntegral f (realBallMobius a z) := by
  rw [hyperbolicPoissonIntegral_eq_integral, hyperbolicPoissonIntegral_eq_integral,
    integral_comp_realBallMobiusSphere_mul_genPoissonKernel hd ha
      (fun w ↦ hyperbolicPoissonKernel (realBallMobius a z) (w : E) * f w)]
  congr 1; ext y
  simp only [Function.comp_apply, realBallMobiusSphere_apply, ← hyperbolicPoissonKernel_def]
  rw [mul_right_comm, hyperbolicPoissonKernel_realBallMobius_mul ha hz y.property]

end BoundaryMeasure

/-! ### 3. Smoothness, Hyperbolic Harmonicity, Boundary Convergence & Dirichlet Uniqueness -/

section SmoothnessAndDirichlet

section KernelReg

variable {E : Type*} [NormedAddCommGroup E]

private lemma isOpen_ball_prod_ne :
    IsOpen {p : E × E | ‖p.1‖ < 1 ∧ p.1 ≠ p.2} :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_ne_fun continuous_fst continuous_snd)

private lemma mem_ball_prod_ne {x : E} (hx : x ∈ ball (0 : E) 1) (y : sphere (0 : E) 1) :
    (x, (y : E)) ∈ {p : E × E | ‖p.1‖ < 1 ∧ p.1 ≠ p.2} :=
  ⟨mem_ball_zero_iff.mp hx, fun hxy ↦
    (mem_ball_zero_iff.mp hx).ne (by dsimp only at hxy; rw [hxy]; exact norm_eq_of_mem_sphere y)⟩

end KernelReg

section KernelSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiffOn_genPoissonKernel_uncurry (α β : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : E × E ↦ genPoissonKernel α β p.1 p.2)
      {p : E × E | ‖p.1‖ < 1 ∧ p.1 ≠ p.2} := by
  have hfun : (fun p : E × E ↦ genPoissonKernel α β p.1 p.2) =
      fun p : E × E ↦ (1 - ‖p.1‖ ^ 2) ^ α * (‖p.1 - p.2‖ ^ 2) ^ (-β) := by
    ext p
    rw [genPoissonKernel_def, div_eq_mul_inv, Real.rpow_mul (norm_nonneg (p.1 - p.2)),
      Real.rpow_two, Real.rpow_neg (sq_nonneg ‖p.1 - p.2‖)]
  rw [hfun]
  intro p hp
  have hp1 : 1 - ‖p.1‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg p.1, hp.1]
  have hp2 : ‖p.1 - p.2‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.2))
  have hc1 : ContDiffAt ℝ k (fun q : E × E ↦ 1 - ‖q.1‖ ^ 2) p :=
    contDiffAt_const.sub (contDiff_fst.contDiffAt.norm_sq ℝ)
  have hc2 : ContDiffAt ℝ k (fun q : E × E ↦ ‖q.1 - q.2‖ ^ 2) p :=
    (contDiff_fst.sub contDiff_snd).contDiffAt.norm_sq ℝ
  exact ((hc1.rpow_const_of_ne hp1).mul (hc2.rpow_const_of_ne hp2)).contDiffWithinAt

end KernelSmooth

section IntegralReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma genPoissonIntegral_eq_integral_smul (α β : ℝ) (f : sphere (0 : E) 1 → ℝ) :
    genPoissonIntegral α β f =
      fun x : E ↦ ∫ y : sphere (0 : E) 1,
        f y • genPoissonKernel α β x (y : E) ∂TauCeti.Probability.uniformSphereMeasure E := by
  ext x; rw [genPoissonIntegral_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- **Smoothness (`C^∞`) of `genPoissonIntegral α β f` on `ball 0 1`**: for any parameters
`α, β : ℝ` and integrable boundary data `f`, `genPoissonIntegral α β f` is `C^∞` on the open unit
ball. -/
theorem contDiffOn_genPoissonIntegral (α β : ℝ) {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    ContDiffOn ℝ ∞ (genPoissonIntegral α β f) (ball (0 : E) 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  rw [genPoissonIntegral_eq_integral_smul]
  exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := ⊤) hf continuous_subtypeVal
    isOpen_ball_prod_ne (contDiffOn_genPoissonKernel_uncurry α β (k := ∞))
    fun x hx y ↦ mem_ball_prod_ne hx y

/-- **Smoothness (`C^∞`) of `hyperbolicPoissonIntegral f` on `ball 0 1`** for integrable `f`. -/
theorem contDiffOn_hyperbolicPoissonIntegral {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    ContDiffOn ℝ ∞ (hyperbolicPoissonIntegral f) (ball (0 : E) 1) :=
  contDiffOn_genPoissonIntegral _ _ hf

/-- Differentiation under the integral sign for `genPoissonIntegral α β f` at any `x ∈ ball 0 1`. -/
theorem hasFDerivAt_genPoissonIntegral (α β : ℝ) {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E))
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    HasFDerivAt (genPoissonIntegral α β f)
      (∫ y : sphere (0 : E) 1,
        f y • fderiv ℝ (fun z : E ↦ genPoissonKernel α β z (y : E)) x
          ∂TauCeti.Probability.uniformSphereMeasure E) x := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  rw [genPoissonIntegral_eq_integral_smul]
  exact TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hf continuous_subtypeVal
    isOpen_ball_prod_ne (contDiffOn_genPoissonKernel_uncurry α β (k := 1))
    (mem_ball_prod_ne hx)

/-- Euclidean Laplacian of `genPoissonIntegral α β f` at `x ∈ ball 0 1` by differentiating under the
integral sign. -/
theorem laplacian_genPoissonIntegral (α β : ℝ) {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E))
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    Δ (genPoissonIntegral α β f) x =
      ∫ y : sphere (0 : E) 1,
        f y • Δ (fun z : E ↦ genPoissonKernel α β z (y : E)) x
          ∂TauCeti.Probability.uniformSphereMeasure E := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  rw [genPoissonIntegral_eq_integral_smul]
  exact TauCeti.laplacian_integral_smul_of_contDiffOn hf continuous_subtypeVal
    isOpen_ball_prod_ne (contDiffOn_genPoissonKernel_uncurry α β (k := 2))
    (mem_ball_prod_ne hx)

/-- Hyperbolic Laplacian of `genPoissonIntegral α β f` at `x ∈ ball 0 1` by differentiating under
the integral sign. -/
theorem hyperbolicLaplacian_genPoissonIntegral (α β : ℝ) {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E))
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    hyperbolicLaplacian (genPoissonIntegral α β f) x =
      ∫ y : sphere (0 : E) 1,
        f y • hyperbolicLaplacian (fun z : E ↦ genPoissonKernel α β z (y : E)) x
          ∂TauCeti.Probability.uniformSphereMeasure E := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  set μ := TauCeti.Probability.uniformSphereMeasure E
  set W : Set (E × E) := {p : E × E | ‖p.1‖ < 1 ∧ p.1 ≠ p.2}
  have hF2 : ContDiffOn ℝ 2 (fun p : E × E ↦ genPoissonKernel α β p.1 p.2) W :=
    contDiffOn_genPoissonKernel_uncurry α β (k := 2)
  have hD1 : ContDiffOn ℝ 1
      (fun p : E × E ↦ fderiv ℝ (fun z : E ↦ genPoissonKernel α β z p.2) p.1) W :=
    ContDiffOn.fderiv_partial_of_isOpen (m := 1) hF2 isOpen_ball_prod_ne
  have hD2 : ContDiffOn ℝ 0
      (fun p : E × E ↦ fderiv ℝ (fderiv ℝ (fun z : E ↦ genPoissonKernel α β z p.2)) p.1) W :=
    ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hD1) isOpen_ball_prod_ne
  have hint_fd : Integrable
      (fun y : sphere (0 : E) 1 ↦
        f y • fderiv ℝ (fun z : E ↦ genPoissonKernel α β z (y : E)) x) μ :=
    TauCeti.integrable_smul_of_continuousOn hf continuous_subtypeVal hD1.continuousOn
      (mem_ball_prod_ne hx)
  have hint_fd_x : Integrable
      (fun y : sphere (0 : E) 1 ↦
        f y • fderiv ℝ (fun z : E ↦ genPoissonKernel α β z (y : E)) x x) μ := by
    simpa only [ContinuousLinearMap.apply_apply, smul_apply] using
      (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp hint_fd
  have hint_d2 : Integrable
      (fun y : sphere (0 : E) 1 ↦
        f y • fderiv ℝ (fderiv ℝ (fun z : E ↦ genPoissonKernel α β z (y : E))) x) μ :=
    TauCeti.integrable_smul_of_continuousOn hf continuous_subtypeVal hD2.continuousOn
      (mem_ball_prod_ne hx)
  have hint_lap : Integrable
      (fun y : sphere (0 : E) 1 ↦
        f y • Δ (fun z : E ↦ genPoissonKernel α β z (y : E)) x) μ := by
    simpa only [map_smul, TauCeti.laplacian_eq_traceL] using
      (TauCeti.traceL (E := E) (F := ℝ)).integrable_comp hint_d2
  have hfd_eq : fderiv ℝ (genPoissonIntegral α β f) x x =
      ∫ y : sphere (0 : E) 1,
        f y • fderiv ℝ (fun z : E ↦ genPoissonKernel α β z (y : E)) x x ∂μ := by
    rw [(hasFDerivAt_genPoissonIntegral α β hf hx).fderiv,
      ContinuousLinearMap.integral_apply hint_fd]
    rfl
  rw [hyperbolicLaplacian_def, laplacian_genPoissonIntegral α β hf hx, hfd_eq,
    ← integral_smul (𝕜 := ℝ) ((1 - ‖x‖ ^ 2) ^ 2),
    ← integral_smul (𝕜 := ℝ) (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2))]
  have hadd := integral_add (hint_lap.smul ((1 - ‖x‖ ^ 2) ^ 2))
    (hint_fd_x.smul (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)))
  change ∫ y : sphere (0 : E) 1,
      ((1 - ‖x‖ ^ 2) ^ 2 • (f y • Δ (fun z : E ↦ genPoissonKernel α β z (y : E)) x) +
        (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)) •
          (f y • fderiv ℝ (fun z : E ↦ genPoissonKernel α β z (y : E)) x x)) ∂μ =
    (∫ y : sphere (0 : E) 1,
        (1 - ‖x‖ ^ 2) ^ 2 • (f y • Δ (fun z : E ↦ genPoissonKernel α β z (y : E)) x) ∂μ) +
      ∫ y : sphere (0 : E) 1,
        (2 * ((Module.finrank ℝ E : ℝ) - 2) * (1 - ‖x‖ ^ 2)) •
          (f y • fderiv ℝ (fun z : E ↦ genPoissonKernel α β z (y : E)) x x) ∂μ at hadd
  rw [← hadd]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [hyperbolicLaplacian_def, smul_add, smul_comm _ (f y), smul_comm _ (f y)]

/-- **Hyperbolic harmonicity of `hyperbolicPoissonIntegral f`**: in positive dimension
`1 ≤ Module.finrank ℝ E`, for every `f` integrable against `uniformSphereMeasure E`,
`hyperbolicPoissonIntegral f` is hyperbolic harmonic on `ball (0 : E) 1`. -/
theorem isHyperbolicHarmonic_hyperbolicPoissonIntegral (hd : 1 ≤ Module.finrank ℝ E)
    {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    IsHyperbolicHarmonic (hyperbolicPoissonIntegral f) := by
  refine ⟨(contDiffOn_hyperbolicPoissonIntegral hf).of_le (by simp), fun z hz ↦ ?_⟩
  rw [show hyperbolicPoissonIntegral f =
    genPoissonIntegral ((Module.finrank ℝ E : ℝ) - 1) ((Module.finrank ℝ E : ℝ) - 1) f from rfl,
    hyperbolicLaplacian_genPoissonIntegral _ _ hf hz]
  have h0 : ∀ y : sphere (0 : E) 1,
      hyperbolicLaplacian
        (fun x : E ↦ genPoissonKernel ((Module.finrank ℝ E : ℝ) - 1)
          ((Module.finrank ℝ E : ℝ) - 1) x (y : E)) z = 0 :=
    fun y ↦ hyperbolicLaplacian_genPoissonKernel_hyperbolic hd y.property hz
  simp [h0]

private lemma abs_hyperbolicPoissonIntegral_sub_le (hd : 2 ≤ Module.finrank ℝ E)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) {M ε δ : ℝ}
    (hM_nn : 0 ≤ M) (hM : ∀ y : sphere (0 : E) 1, |f y| ≤ M)
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hnear_f : ∀ y ζ : sphere (0 : E) 1, dist y ζ < δ → |f y - f ζ| < ε)
    {x : E} (hx : x ∈ ball (0 : E) 1) {ζ : sphere (0 : E) 1}
    (hxζ : ‖x - (ζ : E)‖ ≤ δ / 2) :
    |hyperbolicPoissonIntegral f x - f ζ| ≤
      ε + 2 * M * (8 * ‖x - (ζ : E)‖ / δ ^ 2) ^ (Module.finrank ℝ E - 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set σ := TauCeti.Probability.uniformSphereMeasure E
  set k : ℕ := Module.finrank ℝ E - 1
  have hd1 : 1 ≤ Module.finrank ℝ E := by omega
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hf_int : Integrable f σ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP_int : Integrable (fun y : sphere (0 : E) 1 ↦ hyperbolicPoissonKernel x (y : E)) σ :=
    (continuous_hyperbolicPoissonKernel_on_sphere hx).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hdiff : hyperbolicPoissonIntegral f x - f ζ =
      ∫ y : sphere (0 : E) 1, hyperbolicPoissonKernel x (y : E) * (f y - f ζ) ∂σ := by
    conv_lhs => rw [← hyperbolicPoissonIntegral_const hd1 (f ζ) hx]
    rw [← hyperbolicPoissonIntegral_sub hx hf_int (integrable_const _),
      hyperbolicPoissonIntegral_eq_integral]
    rfl
  have hsub_int : Integrable
      (fun y : sphere (0 : E) 1 ↦ hyperbolicPoissonKernel x (y : E) * (f y - f ζ)) σ :=
    integrable_hyperbolicPoissonKernel_mul hx (hf_int.sub (integrable_const _))
  set B : ℝ := 2 * M * (8 * ‖x - (ζ : E)‖ / δ ^ 2) ^ k
  have hB_nn : 0 ≤ B := by positivity
  have hpw : ∀ y : sphere (0 : E) 1,
      ‖hyperbolicPoissonKernel x (y : E) * (f y - f ζ)‖ ≤
        ε * hyperbolicPoissonKernel x (y : E) + B := fun y ↦ by
    have hK_nn := hyperbolicPoissonKernel_nonneg hx y.property
    rw [norm_mul, Real.norm_of_nonneg hK_nn, Real.norm_eq_abs]
    by_cases hyζ : dist y ζ < δ
    · have hlt := (hnear_f y ζ hyζ).le
      have h1 := mul_le_mul_of_nonneg_left hlt hK_nn
      linarith
    · have hyζ_ge : δ ≤ ‖(y : E) - (ζ : E)‖ := by
        simpa [Subtype.dist_eq, dist_eq_norm] using not_lt.mp hyζ
      have hxy_ge : δ / 2 ≤ ‖x - (y : E)‖ := by
        have htri : ‖(y : E) - (ζ : E)‖ ≤ ‖(y : E) - x‖ + ‖x - (ζ : E)‖ :=
          norm_sub_le_norm_sub_add_norm_sub (y : E) x (ζ : E)
        rw [norm_sub_rev (y : E) x] at htri
        linarith
      have h1x2_le : 1 - ‖x‖ ^ 2 ≤ 2 * ‖x - (ζ : E)‖ := by
        have hζ1 : ‖(ζ : E)‖ = 1 := norm_eq_of_mem_sphere ζ
        have h1x : 1 - ‖x‖ ≤ ‖x - (ζ : E)‖ := by
          simpa only [hζ1, norm_sub_rev] using norm_sub_norm_le (ζ : E) x
        nlinarith [norm_nonneg x]
      have hK_le : hyperbolicPoissonKernel x (y : E) ≤ (8 * ‖x - (ζ : E)‖ / δ ^ 2) ^ k := by
        rw [hyperbolicPoissonKernel_eq_pow hd1]
        refine pow_le_pow_left₀ (div_nonneg (by nlinarith [norm_nonneg x]) (sq_nonneg _)) ?_ k
        calc (1 - ‖x‖ ^ 2) / ‖x - (y : E)‖ ^ 2
            ≤ (2 * ‖x - (ζ : E)‖) / (δ / 2) ^ 2 := by
              refine div_le_div₀ (by positivity) h1x2_le (by positivity) ?_
              exact pow_le_pow_left₀ (by positivity) hxy_ge 2
          _ = 8 * ‖x - (ζ : E)‖ / δ ^ 2 := by ring
      have hf_le : |f y - f ζ| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hM y, hM ζ])
      have hmul : hyperbolicPoissonKernel x (y : E) * |f y - f ζ| ≤ B := by
        dsimp only [B]
        calc hyperbolicPoissonKernel x (y : E) * |f y - f ζ|
            ≤ (8 * ‖x - (ζ : E)‖ / δ ^ 2) ^ k * (2 * M) :=
              mul_le_mul hK_le hf_le (abs_nonneg _) (by positivity)
          _ = 2 * M * (8 * ‖x - (ζ : E)‖ / δ ^ 2) ^ k := by ring
      linarith [mul_nonneg hε hK_nn]
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hsub_int.norm
    ((hP_int.const_mul ε).add (integrable_const B)) hpw).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hP_int.const_mul ε) (integrable_const B), integral_const_mul,
    integral_hyperbolicPoissonKernel hd1 hx, mul_one, integral_const, probReal_univ, one_smul]

/-- **Uniform radial boundary convergence of `hyperbolicPoissonIntegral`**: in dimension
`2 ≤ Module.finrank ℝ E`, for every continuous `f : sphere (0 : E) 1 → ℝ`,
`r ↦ (ζ ↦ hyperbolicPoissonIntegral f (r • ζ))` converges uniformly to `f` as `r → 1⁻`. -/
theorem tendsto_uniformly_hyperbolicPoissonIntegral_smul (hd : 2 ≤ Module.finrank ℝ E)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    TendstoUniformly
      (fun (r : ℝ) (ζ : sphere (0 : E) 1) ↦ hyperbolicPoissonIntegral f (r • (ζ : E)))
      f (𝓝[<] 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ζ₀, hζ₀⟩ := (NormedSpace.sphere_nonempty (E := E)).mpr (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hM' : ∀ y : sphere (0 : E) 1, |f y| ≤ M :=
    fun y ↦ by simpa [Real.norm_eq_abs] using hM y (mem_univ y)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM' ⟨ζ₀, hζ₀⟩)
  set k : ℕ := Module.finrank ℝ E - 1
  have hk_ne : k ≠ 0 := by omega
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  have hlim0 : Tendsto (fun r : ℝ ↦ 2 * M * (8 * (1 - r) / δ ^ 2) ^ k) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ 2 * M * (8 * (1 - r) / δ ^ 2) ^ k) := by fun_prop
    simpa [zero_pow hk_ne] using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (max_lt (zero_lt_one : (0 : ℝ) < 1)
      (sub_lt_self 1 (half_pos hδ_pos))),
    hlim0.eventually (Iio_mem_nhds (half_pos hε))] with r hr hr_small ζ
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_left 0 _) hr.1
  have hr1 : r < 1 := hr.2
  have hr_ball : r • (ζ : E) ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ζ, mul_one]
    exact hr1
  have hnorm_sub : ‖r • (ζ : E) - (ζ : E)‖ = 1 - r := by
    rw [show r • (ζ : E) - (ζ : E) = (r - 1) • (ζ : E) by rw [sub_smul, one_smul],
      norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr1), neg_sub]
  have hxζ : ‖r • (ζ : E) - (ζ : E)‖ ≤ δ / 2 := by
    rw [hnorm_sub]; linarith [le_of_max_le_right hr.1.le]
  have hbd := abs_hyperbolicPoissonIntegral_sub_le hd hf hM_nn hM' (half_pos hε).le hδ_pos
    (fun y z hyz ↦ by simpa [Real.dist_eq] using hδ hyz) hr_ball hxζ
  rw [hnorm_sub] at hbd
  rw [Real.dist_eq, abs_sub_comm]
  exact hbd.trans_lt (by linarith [mem_Iio.mp hr_small])

/-- **Boundary attainment of `hyperbolicPoissonIntegral` on `ball (0 : E) 1`**: in dimension
`2 ≤ Module.finrank ℝ E`, for continuous `f : sphere (0 : E) 1 → ℝ` and every boundary point
`ζ : sphere (0 : E) 1`, `hyperbolicPoissonIntegral f x → f ζ` as `x → ζ` within `ball 0 1`. -/
theorem tendsto_hyperbolicPoissonIntegral_nhdsWithin_ball (hd : 2 ≤ Module.finrank ℝ E)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) (ζ : sphere (0 : E) 1) :
    Tendsto (hyperbolicPoissonIntegral f) (𝓝[ball (0 : E) 1] (ζ : E)) (𝓝 (f ζ)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hM' : ∀ y : sphere (0 : E) 1, |f y| ≤ M :=
    fun y ↦ by simpa [Real.norm_eq_abs] using hM y (mem_univ y)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM' ζ)
  set k : ℕ := Module.finrank ℝ E - 1
  have hk_ne : k ≠ 0 := by omega
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  have hlim0 : Tendsto (fun x : E ↦ 2 * M * (8 * ‖x - (ζ : E)‖ / δ ^ 2) ^ k)
      (𝓝[ball (0 : E) 1] (ζ : E)) (𝓝 0) := by
    have hc : Continuous (fun x : E ↦ 2 * M * (8 * ‖x - (ζ : E)‖ / δ ^ 2) ^ k) := by fun_prop
    simpa [zero_pow hk_ne] using (hc.tendsto (ζ : E)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds (ζ : E) (half_pos hδ_pos)),
    hlim0.eventually (Iio_mem_nhds (half_pos hε))] with x hx hx_near hx_small
  have hxζ : ‖x - (ζ : E)‖ ≤ δ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx_near
  have hbd := abs_hyperbolicPoissonIntegral_sub_le hd hf hM_nn hM' (half_pos hε).le hδ_pos
    (fun y z hyz ↦ by simpa [Real.dist_eq] using hδ hyz) hx hxζ
  rw [Real.dist_eq]
  exact hbd.trans_lt (by linarith [mem_Iio.mp hx_small])

/-- **Continuous Dirichlet existence for `Δ_h` on the unit ball**: in dimension
`2 ≤ Module.finrank ℝ E`, for every continuous `f : sphere (0 : E) 1 → ℝ`, extending
`hyperbolicPoissonIntegral f` by `f` on `sphere (0 : E) 1` yields a function continuous on
`closedBall (0 : E) 1`, hyperbolic harmonic on `ball (0 : E) 1`, and equal to `f` on
`sphere (0 : E) 1`. -/
theorem exists_isHyperbolicHarmonic_continuousOn_closedBall_eq (hd : 2 ≤ Module.finrank ℝ E)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∃ u : E → ℝ, IsHyperbolicHarmonic u ∧ ContinuousOn u (closedBall (0 : E) 1) ∧
      (∀ ζ : sphere (0 : E) 1, u ζ = f ζ) ∧
        EqOn u (hyperbolicPoissonIntegral f) (ball (0 : E) 1) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hf_int : Integrable f (TauCeti.Probability.uniformSphereMeasure E) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  let u : E → ℝ := fun x ↦
    if hx : x ∈ sphere (0 : E) 1 then f ⟨x, hx⟩ else hyperbolicPoissonIntegral f x
  have hball : ∀ x ∈ ball (0 : E) 1, x ∉ sphere (0 : E) 1 := fun x hx hs ↦
    (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hs)
  have hu : EqOn u (hyperbolicPoissonIntegral f) (ball (0 : E) 1) :=
    fun x hx ↦ dite_eq_right (hball x hx)
  have hP : IsHyperbolicHarmonic (hyperbolicPoissonIntegral f) :=
    isHyperbolicHarmonic_hyperbolicPoissonIntegral (by omega) hf_int
  have hu_hh : IsHyperbolicHarmonic u := (isHyperbolicHarmonic_congr hu.symm).mp hP
  refine ⟨u, hu_hh, ?_, fun ζ ↦ dite_eq_left ζ.property, hu⟩
  rw [← ball_union_sphere]
  intro x hx
  rcases hx with hx | hx
  · exact (hu_hh.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).continuousWithinAt
  · have hux : u x = f ⟨x, hx⟩ := dite_eq_left hx
    refine continuousWithinAt_union.mpr ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, hux]
      exact (tendsto_hyperbolicPoissonIntegral_nhdsWithin_ball hd hf ⟨x, hx⟩).congr'
        (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hu hy).symm)
    · have hres : (sphere (0 : E) 1).domRestrict u = f := funext fun ζ ↦ dite_eq_left ζ.property
      exact (continuousOn_iff_continuous_domRestrict.mpr (hres ▸ hf)) x hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Continuous Dirichlet uniqueness for `Δ_h` on the closed unit ball**: in dimension
`1 ≤ Module.finrank ℝ E`, two functions continuous on `closedBall (0 : E) 1`, hyperbolic harmonic on
`ball (0 : E) 1`, and agreeing on `sphere (0 : E) 1` agree throughout `closedBall (0 : E) 1`. -/
theorem eqOn_closedBall_of_isHyperbolicHarmonic_continuousOn (hd : 1 ≤ Module.finrank ℝ E)
    {u₁ u₂ : E → ℝ}
    (hcont₁ : ContinuousOn u₁ (closedBall (0 : E) 1))
    (hcont₂ : ContinuousOn u₂ (closedBall (0 : E) 1))
    (hu₁ : IsHyperbolicHarmonic u₁) (hu₂ : IsHyperbolicHarmonic u₂)
    (hbd : EqOn u₁ u₂ (sphere (0 : E) 1)) :
    EqOn u₁ u₂ (closedBall (0 : E) 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set v : E → ℝ := u₁ - u₂
  have hv_cont : ContinuousOn v (closedBall (0 : E) 1) := hcont₁.sub hcont₂
  have hv_hh : IsHyperbolicHarmonic v := hu₁.sub hu₂
  have hv_sph : ∀ ζ ∈ sphere (0 : E) 1, v ζ = 0 := fun ζ hζ ↦ sub_eq_zero.mpr (hbd hζ)
  have hball_eq : EqOn u₁ u₂ (ball (0 : E) 1) := by
    intro x hx
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0 : E) 1).uniformContinuousOn_of_continuous hv_cont) ε hε
    set R : ℝ := max ((1 + ‖x‖) / 2) (1 - δ / 2)
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hR0 : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hR1 : R < 1 := max_lt (by linarith) (by linarith)
    have hxR : x ∈ closedBall (0 : E) R :=
      mem_closedBall_zero_iff.mpr ((by linarith : ‖x‖ ≤ (1 + ‖x‖) / 2).trans (le_max_left _ _))
    have hbd_R : ∀ w ∈ sphere (0 : E) R, |v w| ≤ ε := fun w hw ↦ by
      have hwR : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
      set ζ : E := R⁻¹ • w
      have hζ_sph : ζ ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, hwR,
          inv_mul_cancel₀ hR0.ne']
      have hdist : dist w ζ < δ := by
        have hsub : w - ζ = (R - 1) • ζ := by
          dsimp only [ζ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
        rw [dist_eq_norm, hsub, norm_smul, mem_sphere_zero_iff_norm.mp hζ_sph, mul_one,
          Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hR1)]
        linarith [le_max_right ((1 + ‖x‖) / 2) (1 - δ / 2)]
      have hc := hδ w (closedBall_subset_closedBall hR1.le (sphere_subset_closedBall hw))
        ζ (sphere_subset_closedBall hζ_sph) hdist
      rw [hv_sph ζ hζ_sph, Real.dist_eq, sub_zero] at hc
      exact hc.le
    have hv_le : v x ≤ ε :=
      le_of_hyperbolicLaplacian_nonneg_on_closedBall hd hR0 hR1
        (hv_cont.mono (closedBall_subset_closedBall hR1.le))
        (hv_hh.1.mono (ball_subset_ball hR1.le))
        (fun z hz ↦ (hv_hh.2 z (ball_subset_ball hR1.le hz)).ge)
        (fun w hw ↦ (le_abs_self _).trans (hbd_R w hw)) x hxR
    have hv_ge : -ε ≤ v x :=
      ge_of_hyperbolicLaplacian_nonpos_on_closedBall hd hR0 hR1
        (hv_cont.mono (closedBall_subset_closedBall hR1.le))
        (hv_hh.1.mono (ball_subset_ball hR1.le))
        (fun z hz ↦ (hv_hh.2 z (ball_subset_ball hR1.le hz)).le)
        (fun w hw ↦ by linarith [abs_le.mp (hbd_R w hw)])
        x hxR
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨hv_ge, hv_le⟩
  rw [← ball_union_sphere]
  intro x hx
  rcases hx with hx | hx
  · exact hball_eq hx
  · exact hbd hx

/-- **Continuous Dirichlet representation for hyperbolic harmonic functions**: in dimension
`2 ≤ Module.finrank ℝ E`, every function `u` continuous on `closedBall (0 : E) 1` and hyperbolic
harmonic on `ball (0 : E) 1` coincides on `ball (0 : E) 1` with the hyperbolic Poisson integral of
its boundary trace. -/
theorem eqOn_hyperbolicPoissonIntegral_of_isHyperbolicHarmonic_continuousOn
    (hd : 2 ≤ Module.finrank ℝ E) {u : E → ℝ}
    (hu : IsHyperbolicHarmonic u) (hcont : ContinuousOn u (closedBall (0 : E) 1)) :
    EqOn u (hyperbolicPoissonIntegral (fun ζ : sphere (0 : E) 1 ↦ u ζ)) (ball (0 : E) 1) := by
  obtain ⟨v, hv_hh, hv_cont, hv_sph, hv_eq⟩ :=
    exists_isHyperbolicHarmonic_continuousOn_closedBall_eq hd
      (hcont.comp_continuous continuous_subtypeVal fun ζ ↦ sphere_subset_closedBall ζ.property)
  have heq := eqOn_closedBall_of_isHyperbolicHarmonic_continuousOn (by omega) hcont hv_cont hu hv_hh
    fun ζ hζ ↦ (hv_sph ⟨ζ, hζ⟩).symm
  exact fun x hx ↦ (heq (ball_subset_closedBall hx)).trans (hv_eq hx)

end IntegralReg

end SmoothnessAndDirichlet

end InnerProductSpace

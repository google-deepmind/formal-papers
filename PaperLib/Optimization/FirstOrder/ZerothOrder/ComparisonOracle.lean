/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Spherical Comparison-Oracle Gradient Estimation and Parametric Expectation Smoothness

This module develops coordinate-free reusable theory for zeroth-order optimization via pairwise
function comparisons along uniformly distributed unit-sphere directions, together with $C^2$
Hessian-norm bridges to `TauCeti.HasLipschitzGrad` and differentiation under stochastic
expectations:

1. **All-dimension spherical first absolute moment
   (`PaperLib.Optimization.sphericalAbsMomentConst`)**: exact evaluation
   `sphericalAbsMomentConst 0 = 0` and `sphericalAbsMomentConst 1 = 1`, range sandwich
   `(d : ℝ)⁻¹ ≤ sphericalAbsMomentConst d ≤ 1` and strict positivity for `0 < d`, and the
   coordinate-free rotational identity
   `∫ u, |⟪v, u⟫_ℝ| ∂uniformSphereMeasure E = sphericalAbsMomentConst (finrank ℝ E) * ‖v‖`
   valid uniformly across all positive dimensions `1 ≤ finrank ℝ E`.
2. **$C^2$ Hessian bounds and parametric expectation smoothness**:
   `PaperLib.Optimization.hasLipschitzGrad_of_contDiff_two_norm_fderiv_le` deriving
   `TauCeti.HasLipschitzGrad L φ (gradient φ)` from `ContDiff ℝ 2 φ` and
   `∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ L`, measurability of parametric gradients
   (`PaperLib.Optimization.measurable_gradient_of_measurable_apply`), global integrability
   propagation from a single anchor point (`PaperLib.Optimization.integrable_of_hessian_le`,
   `PaperLib.Optimization.integrable_gradient_of_hessian_le`), differentiation under the integral
   sign (`PaperLib.Optimization.hasGradientAt_integral_of_hessian_le`,
   `PaperLib.Optimization.gradient_integral_eq_of_hessian_le`), and preservation of `L`-Lipschitz
   gradients under probability expectations
   (`PaperLib.Optimization.hasLipschitzGrad_integral_of_hessian_le`).
3. **Two-point spherical comparison-oracle gradient estimator
   (`PaperLib.Optimization.comparisonGradEst`)**: closed-form norm and squared-norm identities on
   the unit sphere, deterministic inner-product lower bound isolating gradient-mismatch,
   first-order directional alignment, quadratic Taylor remainder, and comparison noise
   (`PaperLib.Optimization.inner_comparisonGradEst_ge`), and spherical expectation lower bound
   (`PaperLib.Optimization.integral_inner_comparisonGradEst_ge`).
4. **Sharpness and private non-vacuity witness**: Hessian-bound sharpness counterexample
   (`PaperLib.Optimization.exists_norm_fderiv_fderiv_half_norm_sq_gt_of_lt_one`) and a private
   `Fin 2` Euclidean quadratic non-vacuity witness.

## Main declarations

All public declarations below live in `namespace PaperLib.Optimization`:

* `sphericalAbsMomentConst`, `sphericalAbsMomentConst_def`, `sphericalAbsMomentConst_zero`,
  `sphericalAbsMomentConst_one`, `sphericalAbsMomentConst_nonneg`,
  `sphericalAbsMomentConst_le_one`, `inv_le_sphericalAbsMomentConst`,
  `sphericalAbsMomentConst_pos`, `integral_abs_inner_uniformSphereMeasure`,
  `integral_abs_inner_uniformSphereMeasure_ge`.
* `hasLipschitzGrad_of_contDiff_two_norm_fderiv_le`, `measurable_gradient_of_measurable_apply`,
  `integrable_of_hessian_le`, `integrable_gradient_of_hessian_le`,
  `hasGradientAt_integral_of_hessian_le`, `gradient_integral_eq_of_hessian_le`,
  `hasLipschitzGrad_integral_of_hessian_le`.
* `comparisonGradEst`, `comparisonGradEst_def`, `comparisonGradEst_zero_radius`,
  `norm_comparisonGradEst_of_mem_sphere`, `norm_sq_comparisonGradEst_of_mem_sphere`,
  `inner_comparisonGradEst_eq`, `inner_comparisonGradEst_ge`,
  `integral_inner_comparisonGradEst_ge`.
* `exists_norm_fderiv_fderiv_half_norm_sq_gt_of_lt_one`.

## References

* Siyi Wang, Zifan Wang, Karl Henrik Johanssson, *Preference-based optimization from noisy
  pairwise comparisons*, arXiv:2512.18511 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. All-dimension spherical first absolute moment -/

section SphericalAbsMoment

/-- Dimension-dependent first absolute moment constant $\kappa_d$ of a single coordinate of a
uniform random vector on the unit sphere in $\mathbb{R}^d$, equal to $0$ when $d = 0$. -/
def sphericalAbsMomentConst (d : ℕ) : ℝ :=
  if h : 0 < d then
    ∫ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |⟪EuclideanSpace.single ⟨0, h⟩ (1 : ℝ), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  else 0

/-- Defining formula for `PaperLib.Optimization.sphericalAbsMomentConst`. -/
theorem sphericalAbsMomentConst_def (d : ℕ) :
    sphericalAbsMomentConst d =
      if h : 0 < d then
        ∫ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          |⟪EuclideanSpace.single ⟨0, h⟩ (1 : ℝ), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ|
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      else 0 := by rfl

/-- At dimension `d = 0`, `sphericalAbsMomentConst 0 = 0`. -/
@[simp, grind =]
theorem sphericalAbsMomentConst_zero : sphericalAbsMomentConst 0 = 0 := by
  simp [sphericalAbsMomentConst_def]

/-- In dimension `d = 1`, the unit sphere consists of two antipodal unit points with equal mass
`1 / 2`, so `sphericalAbsMomentConst 1 = 1`. -/
@[simp, grind =]
theorem sphericalAbsMomentConst_one : sphericalAbsMomentConst 1 = 1 := by
  rw [sphericalAbsMomentConst_def, dite_eq_left Nat.one_pos]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single ⟨0, Nat.one_pos⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let s0 : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨e0, mem_sphere_zero_iff_norm.2 he0_norm⟩
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  rw [TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one hdim s0,
    integral_add_measure
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hs0_inner : ⟪e0, (s0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ = 1 := by
    change ⟪e0, e0⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have hneg_inner : ⟪e0, ((-s0 : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
      EuclideanSpace ℝ (Fin 1))⟫_ℝ = -1 := by
    change ⟪e0, -e0⟫_ℝ = -1
    rw [inner_neg_right, hs0_inner]
  change ((1 / 2 : ℝ≥0∞).toReal * |⟪e0, (s0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ|) +
      ((1 / 2 : ℝ≥0∞).toReal *
        |⟪e0, ((-s0 : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
          EuclideanSpace ℝ (Fin 1))⟫_ℝ|) = 1
  rw [hs0_inner, hneg_inner]
  norm_num

/-- Nonnegativity of `sphericalAbsMomentConst d` for every `d : ℕ`. -/
theorem sphericalAbsMomentConst_nonneg (d : ℕ) : 0 ≤ sphericalAbsMomentConst d := by
  rw [sphericalAbsMomentConst_def]
  split_ifs with hd
  · exact integral_nonneg fun _ ↦ abs_nonneg _
  · exact le_rfl

/-- Upper bound `sphericalAbsMomentConst d ≤ 1` for every `d : ℕ`. -/
theorem sphericalAbsMomentConst_le_one (d : ℕ) : sphericalAbsMomentConst d ≤ 1 := by
  rw [sphericalAbsMomentConst_def]
  split_ifs with hd
  · have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hcont : Continuous fun w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        |⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ| := by fun_prop
    have hint : Integrable (fun w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        |⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ|)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ| ≤ 1 := fun w ↦ by
      calc |⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ|
          ≤ ‖e0‖ * ‖(w : EuclideanSpace ℝ (Fin d))‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [he0_norm, norm_eq_of_mem_sphere w, mul_one]
    calc ∫ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          |⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ|
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        ≤ ∫ _w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
          integral_mono hint (integrable_const 1) hpt
      _ = 1 := by simp
  · exact zero_le_one

/-- Lower bound `(d : ℝ)⁻¹ ≤ sphericalAbsMomentConst d` in every positive dimension `0 < d`,
proved by comparing the first absolute moment against the isotropic second moment `1 / d`. -/
theorem inv_le_sphericalAbsMomentConst {d : ℕ} (hd : 0 < d) :
    (d : ℝ)⁻¹ ≤ sphericalAbsMomentConst d := by
  rw [sphericalAbsMomentConst_def, dite_eq_left hd]
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let m := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hint_sq : Integrable (fun w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ * ⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ) m :=
    ( Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _) )
  have hint_abs : Integrable (fun w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      |⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ|) m :=
    ( Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _) )
  have hpt : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ * ⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤
        |⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ| := fun w ↦ by
    set t : ℝ := |⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ|
    have ht_le : t ≤ 1 := by
      calc t ≤ ‖e0‖ * ‖(w : EuclideanSpace ℝ (Fin d))‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [he0_norm, norm_eq_of_mem_sphere w, mul_one]
    have ht_nn : 0 ≤ t := abs_nonneg _
    have hsq : ⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ * ⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        t * t := (abs_mul_abs_self _).symm
    rw [hsq]
    exact mul_le_of_le_one_right ht_nn ht_le
  have hsec := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin d)) e0 e0
  have he0_inner : ⟪e0, e0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
  rw [he0_inner, hfin, one_div] at hsec
  rw [← hsec]
  exact integral_mono hint_sq hint_abs hpt

/-- Strict positivity `0 < sphericalAbsMomentConst d` for every positive dimension `0 < d`. -/
theorem sphericalAbsMomentConst_pos {d : ℕ} (hd : 0 < d) : 0 < sphericalAbsMomentConst d :=
  (inv_pos.2 (Nat.cast_pos.2 hd)).trans_le (inv_le_sphericalAbsMomentConst hd)

end SphericalAbsMoment

section SphericalAbsMomentSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Rotational identity for the spherical first absolute moment:** on any nontrivial
finite-dimensional real inner product space `E` and for any vector `v : E`,
`∫ u, |⟪v, u⟫_ℝ| ∂uniformSphereMeasure E = sphericalAbsMomentConst (finrank ℝ E) * ‖v‖`. -/
theorem integral_abs_inner_uniformSphereMeasure [Nontrivial E] (v : E) :
    ∫ u : sphere (0 : E) 1, |⟪v, (u : E)⟫_ℝ| ∂TauCeti.Probability.uniformSphereMeasure E =
      sphericalAbsMomentConst (finrank ℝ E) * ‖v‖ := by
  set d := finrank ℝ E
  have hd : 0 < d := finrank_pos
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨f, hcoord⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval v i0
  let fs : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hfs : Measurable fs := f.continuous.measurable.subtype_map _
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 (1 : ℝ)
  have hmap := f.map_uniformSphereMeasure
  have hcont : Continuous fun w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      |⟪e0, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ| * ‖v‖ := by fun_prop
  have htrans := integral_map hfs.aemeasurable hcont.aestronglyMeasurable
    (μ := TauCeti.Probability.uniformSphereMeasure E)
  rw [hmap] at htrans
  have hfun : (fun u : sphere (0 : E) 1 ↦ |⟪v, (u : E)⟫_ℝ|) =
      fun u : sphere (0 : E) 1 ↦ |⟪e0, (fs u : EuclideanSpace ℝ (Fin d))⟫_ℝ| * ‖v‖ := by
    ext u
    have h1 : ⟪v, (u : E)⟫_ℝ = ‖v‖ * (f (u : E)) i0 := hcoord (u : E)
    have h2 : ⟪e0, (fs u : EuclideanSpace ℝ (Fin d))⟫_ℝ = (f (u : E)) i0 := by
      change ⟪EuclideanSpace.single i0 (1 : ℝ), f (u : E)⟫_ℝ = (f (u : E)) i0
      simp [EuclideanSpace.inner_single_left]
    rw [h1, h2, abs_mul, abs_of_nonneg (norm_nonneg v), mul_comm]
  rw [hfun, ← htrans, integral_mul_const, sphericalAbsMomentConst_def, dite_eq_left hd]

/-- Explicit dimension-inverse lower bound on the spherical first absolute moment of any linear
observable: `(finrank ℝ E : ℝ)⁻¹ * ‖v‖ ≤ ∫ u, |⟪v, u⟫_ℝ| ∂uniformSphereMeasure E`. -/
theorem integral_abs_inner_uniformSphereMeasure_ge [Nontrivial E] (v : E) :
    (finrank ℝ E : ℝ)⁻¹ * ‖v‖ ≤
      ∫ u : sphere (0 : E) 1, |⟪v, (u : E)⟫_ℝ| ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [integral_abs_inner_uniformSphereMeasure]
  exact mul_le_mul_of_nonneg_right (inv_le_sphericalAbsMomentConst finrank_pos) (norm_nonneg v)

end SphericalAbsMomentSpace

/-! ### 2. `C^2` Hessian-bound smoothness and parametric stochastic expectations -/

section HessianSmoothness

/-- On a real Hilbert space `E`, any `C^2` scalar function `φ : E → ℝ` whose second Fréchet
derivative satisfies `∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ L` (with `0 ≤ L`) has `L`-Lipschitz
gradient `gradient φ`. -/
theorem hasLipschitzGrad_of_contDiff_two_norm_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {φ : E → ℝ} (hL : 0 ≤ L)
    (hφ : ContDiff ℝ 2 φ) (hH : ∀ x : E, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ L) :
    TauCeti.HasLipschitzGrad L φ (gradient φ) := by
  have hdiff1 : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hdiff2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hg := (hdiff1 x).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    exact hg
  · have hfy : HasFDerivAt (fun z ↦ φ (z + (y - x))) (fderiv ℝ φ y) x := by
      have hf1 : HasFDerivAt φ (fderiv ℝ φ y) (x + (y - x)) := by
        simpa only [add_sub_cancel] using (hdiff1 y).hasFDerivAt
      simpa [Function.comp_def] using hf1.comp x ((hasFDerivAt_id x).add_const (y - x))
    have hgy : gradient φ y = gradient (fun z ↦ φ (z + (y - x))) x := by
      have hg1 : HasGradientAt (fun z ↦ φ (z + (y - x))) (gradient φ y) x := by
        rw [hasGradientAt_iff_hasFDerivAt, toDual_gradient]
        exact hfy
      exact hg1.gradient.symm
    rw [hgy, TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub, hfy.fderiv]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff2 z)
      (fun z _ ↦ hH z) (mem_univ y) (mem_univ x)

end HessianSmoothness

section ParametricSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- If `x ↦ f x ξ` is differentiable on a finite-dimensional real inner product space `E` for each
parameter `ξ : Ξ` and `ξ ↦ f x ξ` is measurable for each fixed `x : E`, then the gradient map
`ξ ↦ gradient (fun y ↦ f y ξ) x` is measurable for each `x : E`. -/
theorem measurable_gradient_of_measurable_apply [MeasurableSpace E] [BorelSpace E] {f : E → Ξ → ℝ}
    (hdiff : ∀ ξ : Ξ, Differentiable ℝ (fun x ↦ f x ξ))
    (hmeas : ∀ x : E, Measurable (f x)) (x : E) :
    Measurable (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x) := by
  let b := stdOrthonormalBasis ℝ E
  have hcoord_meas : ∀ i : Fin (finrank ℝ E),
      Measurable (fun ξ : Ξ ↦ ⟪gradient (fun y ↦ f y ξ) x, b i⟫_ℝ) := fun i ↦ by
    let dq : ℕ → Ξ → ℝ := fun n ξ ↦
      ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • b i) ξ - f x ξ)
    have hdq_meas : ∀ n : ℕ, Measurable (dq n) := fun n ↦
      measurable_const.mul ((hmeas (x + ((n : ℝ) + 1)⁻¹ • b i)).sub (hmeas x))
    refine measurable_of_tendsto_metrizable hdq_meas (tendsto_pi_nhds.2 fun ξ ↦ ?_)
    have hgrad : HasGradientAt (fun y ↦ f y ξ) (gradient (fun y ↦ f y ξ) x) x :=
      (hdiff ξ x).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hgrad
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • b i) (b i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add x
    have hdir : HasDerivAt (fun t : ℝ ↦ f (x + t • b i) ξ)
        ⟪gradient (fun y ↦ f y ξ) x, b i⟫_ℝ 0 := by
      have hf0 : HasFDerivAt (fun y ↦ f y ξ)
          (toDual ℝ E (gradient (fun y ↦ f y ξ) x)) (x + (0 : ℝ) • b i) := by
        simpa only [zero_smul, add_zero] using hgrad
      simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hline
    rw [hasDerivAt_iff_tendsto_slope_zero] at hdir
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div],
        Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
    have hcomp := hdir.comp hinv_tendsto
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, dq]
    rw [inv_inv]
  have hexp : (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x) =
      fun ξ : Ξ ↦ ∑ i : Fin (finrank ℝ E), ⟪gradient (fun y ↦ f y ξ) x, b i⟫_ℝ • b i := by
    ext ξ
    simpa [real_inner_comm] using (b.sum_repr' (gradient (fun y ↦ f y ξ) x)).symm
  rw [hexp]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hcoord_meas i).smul_const (b i)

section ProbabilityExpectation

variable {D : Measure Ξ} [IsProbabilityMeasure D]

/-- Under a uniform Hessian bound `‖fderiv ℝ (fderiv ℝ (f · ξ)) x‖ ≤ L` on a probability space
`(Ξ, D)`, integrability of `f x₀` and `ξ ↦ gradient (f · ξ) x₀` at a single anchor point `x₀`
propagates to `Integrable (f x) D` at every `x : E`. -/
theorem integrable_of_hessian_le {L : ℝ} {f : E → Ξ → ℝ} {x₀ : E} (hL : 0 ≤ L)
    (hf : ∀ ξ : Ξ, ContDiff ℝ 2 (fun x ↦ f x ξ))
    (hH : ∀ (x : E) (ξ : Ξ), ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y ξ)) x‖ ≤ L)
    (hmeas : ∀ x : E, Measurable (f x))
    (hint₀ : Integrable (f x₀) D)
    (hgrad₀ : Integrable (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x₀) D) (x : E) :
    Integrable (f x) D := by
  have hsm : ∀ ξ : Ξ, TauCeti.HasLipschitzGrad L (fun y ↦ f y ξ)
      (gradient (fun y ↦ f y ξ)) :=
    fun ξ ↦ hasLipschitzGrad_of_contDiff_two_norm_fderiv_le hL (hf ξ) (fun z ↦ hH z ξ)
  let bound : Ξ → ℝ := fun ξ ↦
    |f x₀ ξ| + ‖gradient (fun y ↦ f y ξ) x₀‖ * ‖x - x₀‖ + L / 2 * ‖x - x₀‖ ^ 2
  have hbound_int : Integrable bound D :=
    ((hint₀.norm.add (hgrad₀.norm.mul_const ‖x - x₀‖)).add (integrable_const _))
  refine hbound_int.mono' (hmeas x).aestronglyMeasurable (ae_of_all D fun ξ ↦ ?_)
  have hquad := (hsm ξ).abs_sub_sub_inner_le x₀ x
  have htri : |f x ξ| ≤ |f x₀ ξ| + |⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ| +
      |f x ξ - f x₀ ξ - ⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ| := by
    have hsplit : f x ξ = f x₀ ξ + ⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ +
        (f x ξ - f x₀ ξ - ⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ) := by ring
    calc |f x ξ|
        = |(f x₀ ξ + ⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ) +
            (f x ξ - f x₀ ξ - ⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ)| := by rw [← hsplit]
      _ ≤ |f x₀ ξ + ⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ| +
            |f x ξ - f x₀ ξ - ⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ| := abs_add_le _ _
      _ ≤ |f x₀ ξ| + |⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ| +
            |f x ξ - f x₀ ξ - ⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ| :=
          add_le_add_left (abs_add_le _ _) _
  have hcs : |⟪gradient (fun y ↦ f y ξ) x₀, x - x₀⟫_ℝ| ≤
      ‖gradient (fun y ↦ f y ξ) x₀‖ * ‖x - x₀‖ := abs_real_inner_le_norm _ _
  rw [Real.norm_eq_abs]
  dsimp only [bound]
  linarith

/-- Under a uniform Hessian bound `‖fderiv ℝ (fderiv ℝ (f · ξ)) x‖ ≤ L` on a probability space
`(Ξ, D)`, integrability of `ξ ↦ gradient (f · ξ) x₀` at one anchor point `x₀` propagates to
`Integrable (fun ξ ↦ gradient (f · ξ) x) D` at every `x : E`. -/
theorem integrable_gradient_of_hessian_le {L : ℝ} {f : E → Ξ → ℝ} {x₀ : E} (hL : 0 ≤ L)
    (hf : ∀ ξ : Ξ, ContDiff ℝ 2 (fun x ↦ f x ξ))
    (hH : ∀ (x : E) (ξ : Ξ), ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y ξ)) x‖ ≤ L)
    (hmeas : ∀ x : E, Measurable (f x))
    (hgrad₀ : Integrable (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x₀) D) (x : E) :
    Integrable (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x) D := by
  have hsm : ∀ ξ : Ξ, TauCeti.HasLipschitzGrad L (fun y ↦ f y ξ)
      (gradient (fun y ↦ f y ξ)) :=
    fun ξ ↦ hasLipschitzGrad_of_contDiff_two_norm_fderiv_le hL (hf ξ) (fun z ↦ hH z ξ)
  let mE : MeasurableSpace E := borel E
  have hBE : @BorelSpace E _ mE := ⟨rfl⟩
  have hg_meas : @Measurable Ξ E _ mE (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x) :=
    @measurable_gradient_of_measurable_apply E _ _ _ Ξ _ mE hBE f
      (fun ξ ↦ (hf ξ).differentiable (by decide)) hmeas x
  refine (hgrad₀.norm.add (integrable_const (L * ‖x - x₀‖))).mono'
    hg_meas.aestronglyMeasurable (ae_of_all D fun ξ ↦ ?_)
  calc ‖gradient (fun y ↦ f y ξ) x‖
      ≤ ‖gradient (fun y ↦ f y ξ) x₀‖ +
          ‖gradient (fun y ↦ f y ξ) x - gradient (fun y ↦ f y ξ) x₀‖ := norm_le_insert' _ _
    _ ≤ ‖gradient (fun y ↦ f y ξ) x₀‖ + L * ‖x - x₀‖ :=
        add_le_add_right ((hsm ξ).lipschitz x x₀) _

/-- Differentiation under a probability expectation under a uniform `C^2` Hessian bound:
`HasGradientAt (fun y ↦ ∫ ξ, f y ξ ∂D) (∫ ξ, gradient (fun y ↦ f y ξ) x ∂D) x`. -/
theorem hasGradientAt_integral_of_hessian_le {L : ℝ} {f : E → Ξ → ℝ} {x₀ : E} (hL : 0 ≤ L)
    (hf : ∀ ξ : Ξ, ContDiff ℝ 2 (fun x ↦ f x ξ))
    (hH : ∀ (x : E) (ξ : Ξ), ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y ξ)) x‖ ≤ L)
    (hmeas : ∀ x : E, Measurable (f x))
    (hint₀ : Integrable (f x₀) D)
    (hgrad₀ : Integrable (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x₀) D) (x : E) :
    HasGradientAt (fun y : E ↦ ∫ ξ : Ξ, f y ξ ∂D)
      (∫ ξ : Ξ, gradient (fun y ↦ f y ξ) x ∂D) x := by
  have hsm : ∀ ξ : Ξ, TauCeti.HasLipschitzGrad L (fun y ↦ f y ξ)
      (gradient (fun y ↦ f y ξ)) :=
    fun ξ ↦ hasLipschitzGrad_of_contDiff_two_norm_fderiv_le hL (hf ξ) (fun z ↦ hH z ξ)
  let F' : E → Ξ → E →L[ℝ] ℝ := fun z ξ ↦ innerSL ℝ (gradient (fun y ↦ f y ξ) z)
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (f z) D :=
    Eventually.of_forall fun z ↦ (hmeas z).aestronglyMeasurable
  have hF_int : Integrable (f x) D :=
    integrable_of_hessian_le hL hf hH hmeas hint₀ hgrad₀ x
  have hg_int : Integrable (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x) D :=
    integrable_gradient_of_hessian_le hL hf hH hmeas hgrad₀ x
  have hF'_meas : AEStronglyMeasurable (F' x) D :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hg_int.aestronglyMeasurable
  let bound : Ξ → ℝ := fun ξ ↦ ‖gradient (fun y ↦ f y ξ) x‖ + L
  have hbound_int : Integrable bound D := hg_int.norm.add (integrable_const L)
  have h_bound : ∀ᵐ ξ ∂D, ∀ z ∈ ball x 1, ‖F' z ξ‖ ≤ bound ξ :=
    ae_of_all D fun ξ z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      have hnorm : ‖F' z ξ‖ = ‖gradient (fun y ↦ f y ξ) z‖ := innerSL_apply_norm ℝ _
      rw [hnorm]
      calc ‖gradient (fun y ↦ f y ξ) z‖
          ≤ ‖gradient (fun y ↦ f y ξ) x‖ +
              ‖gradient (fun y ↦ f y ξ) z - gradient (fun y ↦ f y ξ) x‖ := norm_le_insert' _ _
        _ ≤ ‖gradient (fun y ↦ f y ξ) x‖ + L * ‖z - x‖ :=
            add_le_add_right ((hsm ξ).lipschitz z x) _
        _ ≤ ‖gradient (fun y ↦ f y ξ) x‖ + L * 1 :=
            add_le_add_right (mul_le_mul_of_nonneg_left hz.le hL) _
        _ = bound ξ := by simp [bound]
  have h_diff : ∀ᵐ ξ ∂D, ∀ z ∈ ball x 1, HasFDerivAt (fun y ↦ f y ξ) (F' z ξ) z :=
    ae_of_all D fun ξ z _ ↦ (hsm ξ).hasFDerivAt z
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hcomm : toDual ℝ E (∫ ξ : Ξ, gradient (fun y ↦ f y ξ) x ∂D) = ∫ ξ : Ξ, F' x ξ ∂D := by
    have heq : (toDual ℝ E : E ≃ₗᵢ[ℝ] StrongDual ℝ E).toContinuousLinearMap =
        (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
      ext v w
      exact (innerSL_apply_apply ℝ v w).symm
    calc toDual ℝ E (∫ ξ : Ξ, gradient (fun y ↦ f y ξ) x ∂D)
        = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (∫ ξ : Ξ, gradient (fun y ↦ f y ξ) x ∂D) := by
            rw [← heq]; rfl
      _ = ∫ ξ : Ξ, F' x ξ ∂D :=
            ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hg_int).symm
  rw [hasGradientAt_iff_hasFDerivAt, hcomm]
  exact hfderiv

/-- Gradient-expectation interchange under a uniform `C^2` Hessian bound:
`gradient (fun y ↦ ∫ ξ, f y ξ ∂D) x = ∫ ξ, gradient (fun y ↦ f y ξ) x ∂D`. -/
theorem gradient_integral_eq_of_hessian_le {L : ℝ} {f : E → Ξ → ℝ} {x₀ : E} (hL : 0 ≤ L)
    (hf : ∀ ξ : Ξ, ContDiff ℝ 2 (fun x ↦ f x ξ))
    (hH : ∀ (x : E) (ξ : Ξ), ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y ξ)) x‖ ≤ L)
    (hmeas : ∀ x : E, Measurable (f x))
    (hint₀ : Integrable (f x₀) D)
    (hgrad₀ : Integrable (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x₀) D) (x : E) :
    gradient (fun y : E ↦ ∫ ξ : Ξ, f y ξ ∂D) x =
      ∫ ξ : Ξ, gradient (fun y ↦ f y ξ) x ∂D :=
  (hasGradientAt_integral_of_hessian_le hL hf hH hmeas hint₀ hgrad₀ x).gradient

/-- A probability expectation of `C^2` functions with uniformly `L`-bounded Hessians has
`L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_integral_of_hessian_le {L : ℝ} {f : E → Ξ → ℝ} {x₀ : E} (hL : 0 ≤ L)
    (hf : ∀ ξ : Ξ, ContDiff ℝ 2 (fun x ↦ f x ξ))
    (hH : ∀ (x : E) (ξ : Ξ), ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y ξ)) x‖ ≤ L)
    (hmeas : ∀ x : E, Measurable (f x))
    (hint₀ : Integrable (f x₀) D)
    (hgrad₀ : Integrable (fun ξ : Ξ ↦ gradient (fun y ↦ f y ξ) x₀) D) :
    TauCeti.HasLipschitzGrad L (fun y : E ↦ ∫ ξ : Ξ, f y ξ ∂D)
      (gradient (fun y : E ↦ ∫ ξ : Ξ, f y ξ ∂D)) := by
  have hsm : ∀ ξ : Ξ, TauCeti.HasLipschitzGrad L (fun y ↦ f y ξ)
      (gradient (fun y ↦ f y ξ)) :=
    fun ξ ↦ hasLipschitzGrad_of_contDiff_two_norm_fderiv_le hL (hf ξ) (fun z ↦ hH z ξ)
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hg := (hasGradientAt_integral_of_hessian_le hL hf hH hmeas hint₀ hgrad₀ x
      ).differentiableAt.hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    exact hg
  · rw [gradient_integral_eq_of_hessian_le hL hf hH hmeas hint₀ hgrad₀ x,
      gradient_integral_eq_of_hessian_le hL hf hH hmeas hint₀ hgrad₀ y]
    have hgx := integrable_gradient_of_hessian_le hL hf hH hmeas hgrad₀ x
    have hgy := integrable_gradient_of_hessian_le hL hf hH hmeas hgrad₀ y
    rw [← integral_sub hgx hgy]
    calc ‖∫ ξ : Ξ, (gradient (fun z ↦ f z ξ) x - gradient (fun z ↦ f z ξ) y) ∂D‖
        ≤ ∫ ξ : Ξ, ‖gradient (fun z ↦ f z ξ) x - gradient (fun z ↦ f z ξ) y‖ ∂D :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ξ : Ξ, L * ‖x - y‖ ∂D :=
          integral_mono (hgx.sub hgy).norm (integrable_const _) fun ξ ↦ (hsm ξ).lipschitz x y
      _ = L * ‖x - y‖ := by simp

end ProbabilityExpectation

end ParametricSmoothness

/-! ### 3. Two-point spherical comparison-oracle gradient estimator -/

section ComparisonOracleDef

/-- Two-point spherical comparison-oracle gradient estimator: given smoothing radius `δ`, two
possibly noisy evaluation profiles `f₁ f₂ : E → ℝ`, query point `x : E`, and direction `u : E`,
returns `(finrank ℝ E / δ) • (Real.signOne (f₁ (x + δ • u) - f₂ x) • u)`. -/
def comparisonGradEst {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (δ : ℝ) (f₁ f₂ : E → ℝ) (x u : E) : E :=
  ((finrank ℝ E : ℝ) / δ) • (Real.signOne (f₁ (x + δ • u) - f₂ x) • u)

/-- Defining formula for `PaperLib.Optimization.comparisonGradEst`. -/
theorem comparisonGradEst_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (δ : ℝ) (f₁ f₂ : E → ℝ) (x u : E) :
    comparisonGradEst δ f₁ f₂ x u =
      ((finrank ℝ E : ℝ) / δ) • (Real.signOne (f₁ (x + δ • u) - f₂ x) • u) := by rfl

end ComparisonOracleDef

section ComparisonOracleNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When the smoothing radius is `0`, `comparisonGradEst 0 f₁ f₂ x u = 0`. -/
@[simp, grind =]
theorem comparisonGradEst_zero_radius (f₁ f₂ : E → ℝ) (x u : E) :
    comparisonGradEst 0 f₁ f₂ x u = 0 := by
  simp [comparisonGradEst_def]

/-- On the unit sphere `u ∈ sphere 0 1`, `comparisonGradEst` has exact norm
`(finrank ℝ E : ℝ) / |δ|`. -/
theorem norm_comparisonGradEst_of_mem_sphere (δ : ℝ) (f₁ f₂ : E → ℝ) (x : E) {u : E}
    (hu : u ∈ sphere (0 : E) 1) :
    ‖comparisonGradEst δ f₁ f₂ x u‖ = (finrank ℝ E : ℝ) / |δ| := by
  rw [mem_sphere_zero_iff_norm] at hu
  rw [comparisonGradEst_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.abs_signOne, hu, mul_one, mul_one, abs_div, abs_of_nonneg (Nat.cast_nonneg _)]

/-- On the unit sphere `u ∈ sphere 0 1` and for `δ ≠ 0`, `comparisonGradEst` has constant squared
norm `(finrank ℝ E : ℝ) ^ 2 / δ ^ 2`. -/
theorem norm_sq_comparisonGradEst_of_mem_sphere {δ : ℝ} (hδ : δ ≠ 0) (f₁ f₂ : E → ℝ) (x : E)
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    ‖comparisonGradEst δ f₁ f₂ x u‖ ^ 2 = (finrank ℝ E : ℝ) ^ 2 / δ ^ 2 := by
  have habs_ne : |δ| ≠ 0 := abs_ne_zero.2 hδ
  rw [norm_comparisonGradEst_of_mem_sphere δ f₁ f₂ x hu]
  field_simp [habs_ne, hδ]
  rw [sq_abs]

end ComparisonOracleNorm

section ComparisonOracleInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner product of a reference vector `gF` with `comparisonGradEst δ f₁ f₂ x u`. -/
theorem inner_comparisonGradEst_eq (δ : ℝ) (f₁ f₂ : E → ℝ) (x u gF : E) :
    ⟪gF, comparisonGradEst δ f₁ f₂ x u⟫_ℝ =
      ((finrank ℝ E : ℝ) / δ) * Real.signOne (f₁ (x + δ • u) - f₂ x) * ⟪gF, u⟫_ℝ := by
  rw [comparisonGradEst_def, real_inner_smul_right, real_inner_smul_right, mul_assoc]

private lemma signOne_add_mul_ge (a b : ℝ) : |a| - 2 * |b| ≤ Real.signOne (a + b) * a := by
  have hs_abs : |Real.signOne (a + b)| = 1 := Real.abs_signOne (a + b)
  have h1 : |a + b| = Real.signOne (a + b) * a + Real.signOne (a + b) * b := by
    calc |a + b| = Real.signOne (a + b) * (a + b) := (Real.signOne_mul_self_eq_abs _).symm
      _ = Real.signOne (a + b) * a + Real.signOne (a + b) * b := mul_add _ _ _
  have h2 : |a| - |b| ≤ |a + b| := by
    have htri := abs_add_le (a + b) (-b)
    simpa using htri
  have h3 : Real.signOne (a + b) * b ≤ |b| := by
    calc Real.signOne (a + b) * b
        ≤ |Real.signOne (a + b) * b| := le_abs_self _
      _ = |Real.signOne (a + b)| * |b| := abs_mul _ _
      _ = |b| := by rw [hs_abs, one_mul]
  linarith

/-- Pointwise inner-product lower bound for `comparisonGradEst`: for `0 < δ`, decomposing
`f₁ (x + δ • u) - f₂ x = ⟪g₁, δ • u⟫ + ((f₁ (x + δ • u) - f₁ x - ⟪g₁, δ • u⟫) + (f₁ x - f₂ x))`
isolates the gradient mismatch `gF - g₁`, the directional magnitude `|⟪g₁, δ • u⟫|`, and the
Taylor-plus-noise perturbation. -/
theorem inner_comparisonGradEst_ge {δ : ℝ} (hδ : 0 < δ) (f₁ f₂ : E → ℝ) (x u gF g₁ : E) :
    ((finrank ℝ E : ℝ) / δ ^ 2) *
        (⟪gF - g₁, δ • u⟫_ℝ * Real.signOne (f₁ (x + δ • u) - f₂ x) +
          |⟪g₁, δ • u⟫_ℝ| -
          2 * |(f₁ (x + δ • u) - f₁ x - ⟪g₁, δ • u⟫_ℝ) + (f₁ x - f₂ x)|) ≤
      ⟪gF, comparisonGradEst δ f₁ f₂ x u⟫_ℝ := by
  set s : ℝ := Real.signOne (f₁ (x + δ • u) - f₂ x)
  set a : ℝ := ⟪g₁, δ • u⟫_ℝ
  set b : ℝ := (f₁ (x + δ • u) - f₁ x - ⟪g₁, δ • u⟫_ℝ) + (f₁ x - f₂ x)
  have hab : f₁ (x + δ • u) - f₂ x = a + b := by dsimp only [a, b]; ring
  have hsign : |a| - 2 * |b| ≤ s * a := by
    dsimp only [s]
    rw [hab]
    exact signOne_add_mul_ge a b
  have hident : ⟪gF, comparisonGradEst δ f₁ f₂ x u⟫_ℝ =
      ((finrank ℝ E : ℝ) / δ ^ 2) * (⟪gF - g₁, δ • u⟫_ℝ * s + s * a) := by
    rw [inner_comparisonGradEst_eq]
    have hsplit : ⟪gF - g₁, δ • u⟫_ℝ = δ * ⟪gF, u⟫_ℝ - δ * ⟪g₁, u⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right]
    have ha_eq : a = δ * ⟪g₁, u⟫_ℝ := real_inner_smul_right _ _ _
    rw [hsplit, ha_eq]
    have hδ_ne : δ ≠ 0 := hδ.ne'
    field_simp [s]
    ring
  rw [hident]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (sq_nonneg δ))
  linarith

end ComparisonOracleInner

section ComparisonOracleIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Expected descent alignment of the spherical comparison-oracle estimator:** on any nontrivial
finite-dimensional real inner product space `E`, if `f₁` has `L`-Lipschitz gradient `g₁` and
`0 < δ`, then for any `f₂ : E → ℝ` and any reference vector `gF : E`,
`∫ u, ⟪gF, comparisonGradEst δ f₁ f₂ x u⟫ ∂uniformSphereMeasure E` is bounded below by
`(d / δ²) * (-δ ‖gF - g₁ x‖ + κ_d δ ‖g₁ x‖ - L δ² - 2 |f₁ x - f₂ x|)`. -/
theorem integral_inner_comparisonGradEst_ge [Nontrivial E] {L δ : ℝ} (hδ : 0 < δ)
    {f₁ : E → ℝ} {g₁ : E → E} (hf₁ : TauCeti.HasLipschitzGrad L f₁ g₁) (f₂ : E → ℝ)
    (x gF : E) :
    ((finrank ℝ E : ℝ) / δ ^ 2) *
        (-δ * ‖gF - g₁ x‖ +
          sphericalAbsMomentConst (finrank ℝ E) * δ * ‖g₁ x‖ -
          L * δ ^ 2 - 2 * |f₁ x - f₂ x|) ≤
      ∫ u : sphere (0 : E) 1, ⟪gF, comparisonGradEst δ f₁ f₂ x (u : E)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  let m := TauCeti.Probability.uniformSphereMeasure E
  set d := finrank ℝ E
  have hmeas_sign : Measurable fun u : sphere (0 : E) 1 ↦
      Real.signOne (f₁ (x + δ • (u : E)) - f₂ x) := by
    have hdiff_m : Measurable fun u : sphere (0 : E) 1 ↦ f₁ (x + δ • (u : E)) - f₂ x :=
      (hf₁.continuous.comp
        (continuous_const.add (continuous_const.smul continuous_subtypeVal))).measurable.sub
        measurable_const
    have hsign_m : Measurable Real.signOne := by
      have heq : Real.signOne = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else 1 :=
        funext Real.signOne_def
      rw [heq]
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact hsign_m.comp hdiff_m
  have hmeas_rhs : Measurable fun u : sphere (0 : E) 1 ↦
      ⟪gF, comparisonGradEst δ f₁ f₂ x (u : E)⟫_ℝ := by
    have heq : (fun u : sphere (0 : E) 1 ↦ ⟪gF, comparisonGradEst δ f₁ f₂ x (u : E)⟫_ℝ) =
        fun u : sphere (0 : E) 1 ↦
          ((d : ℝ) / δ) * Real.signOne (f₁ (x + δ • (u : E)) - f₂ x) * ⟪gF, (u : E)⟫_ℝ :=
      funext fun u ↦ inner_comparisonGradEst_eq δ f₁ f₂ x (u : E) gF
    rw [heq]
    exact (measurable_const.mul hmeas_sign).mul
      (continuous_const.inner continuous_subtypeVal).measurable
  have hint_rhs : Integrable (fun u : sphere (0 : E) 1 ↦
      ⟪gF, comparisonGradEst δ f₁ f₂ x (u : E)⟫_ℝ) m := by
    refine Integrable.of_bound hmeas_rhs.aestronglyMeasurable (((d : ℝ) / δ) * ‖gF‖)
      (ae_of_all m fun u ↦ ?_)
    rw [Real.norm_eq_abs, inner_comparisonGradEst_eq, abs_mul, abs_mul,
      abs_div, abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos hδ, Real.abs_signOne, mul_one]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm gF (u : E)).trans_eq (by rw [norm_eq_of_mem_sphere u, mul_one]))
      (div_nonneg (Nat.cast_nonneg d) hδ.le)
  let low : sphere (0 : E) 1 → ℝ := fun u ↦
    ((d : ℝ) / δ ^ 2) *
      (-δ * ‖gF - g₁ x‖ + δ * |⟪g₁ x, (u : E)⟫_ℝ| - L * δ ^ 2 - 2 * |f₁ x - f₂ x|)
  have hint_abs : Integrable (fun u : sphere (0 : E) 1 ↦ |⟪g₁ x, (u : E)⟫_ℝ|) m :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))
  have hint_low : Integrable low m := by
    dsimp only [low]
    exact (((integrable_const _).add (hint_abs.const_mul δ)).sub
      (integrable_const _)).sub (integrable_const _) |>.const_mul _
  have hpt : ∀ u : sphere (0 : E) 1,
      low u ≤ ⟪gF, comparisonGradEst δ f₁ f₂ x (u : E)⟫_ℝ := fun u ↦ by
    have hbase := inner_comparisonGradEst_ge hδ f₁ f₂ x (u : E) gF (g₁ x)
    refine le_trans ?_ hbase
    dsimp only [low]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg d) (sq_nonneg δ))
    have hu_norm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    have hmismatch : -δ * ‖gF - g₁ x‖ ≤
        ⟪gF - g₁ x, δ • (u : E)⟫_ℝ * Real.signOne (f₁ (x + δ • (u : E)) - f₂ x) := by
      have habs : |⟪gF - g₁ x, δ • (u : E)⟫_ℝ * Real.signOne (f₁ (x + δ • (u : E)) - f₂ x)| ≤
          δ * ‖gF - g₁ x‖ := by
        rw [abs_mul, Real.abs_signOne, mul_one, real_inner_smul_right, abs_mul, abs_of_pos hδ]
        calc δ * |⟪gF - g₁ x, (u : E)⟫_ℝ|
            ≤ δ * (‖gF - g₁ x‖ * ‖(u : E)‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hδ.le
          _ = δ * ‖gF - g₁ x‖ := by rw [hu_norm, mul_one]
      linarith [(abs_le.1 habs).1]
    have hdir : |⟪g₁ x, δ • (u : E)⟫_ℝ| = δ * |⟪g₁ x, (u : E)⟫_ℝ| := by
      rw [real_inner_smul_right, abs_mul, abs_of_pos hδ]
    have hrem : |(f₁ (x + δ • (u : E)) - f₁ x - ⟪g₁ x, δ • (u : E)⟫_ℝ) + (f₁ x - f₂ x)| ≤
        L / 2 * δ ^ 2 + |f₁ x - f₂ x| := by
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      have hquad := hf₁.abs_sub_sub_inner_le x (x + δ • (u : E))
      rwa [add_sub_cancel_left, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hδ.le] at hquad
    linarith
  have hint_eval : ∫ u : sphere (0 : E) 1, low u ∂m =
      ((d : ℝ) / δ ^ 2) *
        (-δ * ‖gF - g₁ x‖ +
          sphericalAbsMomentConst d * δ * ‖g₁ x‖ -
          L * δ ^ 2 - 2 * |f₁ x - f₂ x|) := by
    let c : ℝ := -δ * ‖gF - g₁ x‖ - L * δ ^ 2 - 2 * |f₁ x - f₂ x|
    have hlow_eq : low = fun u : sphere (0 : E) 1 ↦
        ((d : ℝ) / δ ^ 2) * (c + δ * |⟪g₁ x, (u : E)⟫_ℝ|) := by
      ext u
      dsimp only [low, c]
      ring
    rw [hlow_eq, integral_const_mul]
    congr 1
    rw [integral_add (integrable_const c) (hint_abs.const_mul δ), integral_const,
      integral_const_mul, integral_abs_inner_uniformSphereMeasure (E := E) (g₁ x)]
    simp only [m, probReal_univ, one_smul, c, d]
    ring
  rw [← hint_eval]
  exact integral_mono hint_low hint_rhs hpt

end ComparisonOracleIntegral

/-! ### 4. Concrete witnesses (`EuclideanSpace ℝ (Fin 2)`) and hypothesis sharpness -/

section Witnesses

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness verifying joint non-vacuity of the spherical
moment constant `sphericalAbsMomentConst 2`, `C^2` Hessian-to-`HasLipschitzGrad` smoothness of
`x ↦ ‖x‖ ^ 2 / 2`, constant unit-sphere squared norm of `comparisonGradEst`, and the expected
descent lower bound `integral_inner_comparisonGradEst_ge`. -/
private theorem exists_fin_two_comparisonGradEst_witness :
    0 < sphericalAbsMomentConst 2 ∧
      (1 / 2 : ℝ) ≤ sphericalAbsMomentConst 2 ∧
      sphericalAbsMomentConst 2 ≤ 1 ∧
      TauCeti.HasLipschitzGrad 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2)
        (gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2)) ∧
      (∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖comparisonGradEst (1 / 2) (fun x ↦ ‖x‖ ^ 2 / 2) (fun x ↦ ‖x‖ ^ 2 / 2)
          (EuclideanSpace.single 0 (1 : ℝ)) u‖ ^ 2 = 16) ∧
      (0 : ℝ) < ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ⟪EuclideanSpace.single 0 (2 : ℝ),
          comparisonGradEst (1 / 4) (fun x ↦ ‖x‖ ^ 2 / 2) (fun x ↦ ‖x‖ ^ 2 / 2)
            (EuclideanSpace.single 0 (2 : ℝ)) (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let φ : E2 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hgrad_eq : gradient φ = id := by
    ext x v
    have hd := TauCeti.hasGradientAt_mul_norm_sq_add (E := E2) 1 0 x
    have hφ_eq : (fun y : E2 ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = φ := by
      ext y; simp [φ, div_eq_inv_mul, mul_comm]
    rw [hφ_eq, one_smul] at hd
    rw [hd.gradient, id_eq]
  have hsm : TauCeti.HasLipschitzGrad 1 φ (gradient φ) := by
    rw [hgrad_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hpos2 : 0 < sphericalAbsMomentConst 2 := sphericalAbsMomentConst_pos (by decide)
  have hge2 : (1 / 2 : ℝ) ≤ sphericalAbsMomentConst 2 := by
    simpa [one_div] using inv_le_sphericalAbsMomentConst (d := 2) (by decide)
  have hle2 : sphericalAbsMomentConst 2 ≤ 1 := sphericalAbsMomentConst_le_one 2
  refine ⟨hpos2, hge2, hle2, hsm, ?_, ?_⟩
  · intro u hu
    rw [norm_sq_comparisonGradEst_of_mem_sphere (by norm_num : (1 / 2 : ℝ) ≠ 0) φ φ _ hu]
    have hfin : (finrank ℝ E2 : ℝ) = 2 := by simp [E2]
    rw [hfin]
    norm_num
  · let x0 : E2 := EuclideanSpace.single 0 (2 : ℝ)
    have hlow := integral_inner_comparisonGradEst_ge (E := E2) (L := 1) (δ := 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 4) hsm φ x0 x0
    have hgx0 : gradient φ x0 = x0 := by rw [hgrad_eq, id_eq]
    have hx0_norm : ‖x0‖ = 2 := by
      change ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ = 2
      rw [PiLp.norm_single, Real.norm_eq_abs]
      norm_num
    have hfin : finrank ℝ E2 = 2 := by simp [E2]
    rw [hgx0, sub_self, norm_zero, mul_zero, sub_self, abs_zero, mul_zero, sub_zero,
      hx0_norm, hfin] at hlow
    refine lt_of_lt_of_le ?_ hlow
    nlinarith [hge2]

/-- Sharpness counterexample for `hasLipschitzGrad_of_contDiff_two_norm_fderiv_le`: on any
nontrivial real Hilbert space `E`, the quadratic `φ x = ‖x‖ ^ 2 / 2` is `C^2`, yet for every
`L < 1` its second Fréchet derivative cannot satisfy `∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ L`. -/
theorem exists_norm_fderiv_fderiv_half_norm_sq_gt_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {L : ℝ} (hL : L < 1) :
    ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2 / 2) ∧
      ∃ x : E, L < ‖fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2 / 2)) x‖ := by
  let φ : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hcd : ContDiff ℝ 2 φ := (contDiff_norm_sq ℝ).div_const 2
  refine ⟨hcd, ?_⟩
  by_contra! hall
  by_cases hL0 : 0 ≤ L
  · have hsm := hasLipschitzGrad_of_contDiff_two_norm_fderiv_le hL0 hcd hall
    have hgrad_eq : gradient φ = id := by
      funext x
      have hd := TauCeti.hasGradientAt_mul_norm_sq_add (E := E) 1 0 x
      have hφ_eq : (fun y : E ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = φ := by
        funext y; simp [φ, div_eq_inv_mul, mul_comm]
      rw [hφ_eq, one_smul] at hd
      exact hd.gradient
    rw [hgrad_eq] at hsm
    exact TauCeti.not_hasLipschitzGrad_half_norm_sq_of_lt hL hsm
  · have h0 := hall 0
    linarith [norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)]

end Witnesses

end PaperLib.Optimization

end

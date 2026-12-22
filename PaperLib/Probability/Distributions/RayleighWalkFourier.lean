module

public import PaperLib.Probability.Distributions.RayleighWalk
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import PaperLib.Analysis.Fourier.SphereFourier.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.Fourier.Continuous
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Fourier Representation and Lebesgue Density of the Rayleigh Sphere Walk

This module computes the characteristic function `(Real.sinc ‖t‖) ^ n` of the three-dimensional
`n`-step uniform unit-sphere walk `ProbabilityTheory.uniformSphereSumMeasure n`, proves the
spherical-shell convolution identity for `ProbabilityTheory.rayleighWalkDensity`, establishes the
three-dimensional Lebesgue `withDensity` representation of `uniformSphereSumMeasure n` for `n = 2`
and every `n ≥ 3`, and proves that the closed-form piecewise polynomial density
`rayleighWalkDensity n r` coincides identically with Rayleigh's oscillatory `sinc`-integral
density `rayleighWalkIntegralDensity n r` for all `n : ℕ` and `r : ℝ`.

## Main declarations

* `ProbabilityTheory.integral_exp_inner_uniformSphereMeasure_three`,
  `ProbabilityTheory.charFun_uniformSphereSumMeasure`: Fourier integral of the uniform measure on
  `S² ⊂ ℝ³` and characteristic function `(Real.sinc ‖t‖ : ℂ) ^ n` of the `n`-step walk.
* `ProbabilityTheory.integral_rayleighWalkDensity_sub_uniformSphereMeasure`: spherical-shell
  convolution identity `∫ x : S², p_n(‖y - x‖) dσ(x) = p_{n + 1}(‖y‖)` for `3 ≤ n` and all
  `y : EuclideanSpace ℝ (Fin 3)`.
* `ProbabilityTheory.uniformSphereSumMeasure_two_eq_withDensity`: singular radial Lebesgue density
  `(8 π ‖z‖)⁻¹` on `{z ∈ ℝ³ | 0 < ‖z‖ < 2}` of the two-step walk `uniformSphereSumMeasure 2`.
* `ProbabilityTheory.uniformSphereSumMeasure_eq_withDensity`: for `3 ≤ n`,
  `uniformSphereSumMeasure n` has radial Lebesgue density `y ↦ rayleighWalkDensity n ‖y‖`.
* `ProbabilityTheory.rayleighWalkIntegralDensity_neg`,
  `ProbabilityTheory.rayleighWalkDensity_eq_rayleighWalkIntegralDensity`,
  `ProbabilityTheory.uniformSphereSumMeasure_eq_withDensity_rayleighWalkIntegralDensity`:
  evenness of `rayleighWalkIntegralDensity`, pointwise equality
  `rayleighWalkDensity n r = rayleighWalkIntegralDensity n r` for all `n : ℕ` and `r : ℝ`, and
  resulting Lebesgue `withDensity` representation in terms of `rayleighWalkIntegralDensity`.

## References

* Jason Cantarella, Tetsuo Deguchi, Clayton Shonkwiler, Erica Uehara, *Random graph embeddings
  with general edge potentials*, arXiv:2205.09049 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Real Topology

namespace ProbabilityTheory

/-! ### Section 1: Characteristic function and coordinate projection on `S²` -/

private lemma finrank_euclideanSpace_three :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
  simp

private lemma toSphere_volume_univ_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_three]
  congr 1
  push_cast
  have hG : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hG, hpow]
  field_simp [hsq]
  ring

private lemma toSphere_volume_eq_smul_uniformSphereMeasure_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ENNReal.ofReal (4 * Real.pi) •
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, toSphere_volume_univ_three,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_smul]

private lemma map_inner_uniformSphereMeasure_eq_uniformMeasure
    {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ⟪e, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ) =
      TauCeti.Probability.uniformMeasure (-1) 1 := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_three]; decide
  rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd e, finrank_euclideanSpace_three,
    he]
  push_cast
  rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num, TauCeti.Probability.betaMeasure_one_one]
  have hfun : (fun x : ℝ ↦ 1 * (-1 + 2 * x)) = fun x : ℝ ↦ -1 + (1 - -1) * x := by
    ext x; ring
  rw [hfun, TauCeti.Probability.map_uniformMeasure_affine (by norm_num)]

/-- Fourier integral of a single step on `S² ⊂ ℝ³`: for every `t : EuclideanSpace ℝ (Fin 3)`,
`∫ u : S², exp(⟪u, t⟫ * I) dσ(u) = Real.sinc ‖t‖`. -/
theorem integral_exp_inner_uniformSphereMeasure_three (t : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Complex.exp (⟪(u : EuclideanSpace ℝ (Fin 3)), t⟫_ℝ * Complex.I)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
    (Real.sinc ‖t‖ : ℂ) := by
  let ξ : EuclideanSpace ℝ (Fin 3) := (-(2 * Real.pi)⁻¹) • t
  have h_eq :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (⟪(u : EuclideanSpace ℝ (Fin 3)), t⟫_ℝ * Complex.I)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      MeasureTheory.sphereMeasureFourier 3 ξ := by
    rw [MeasureTheory.sphereMeasureFourier_def]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    congr 1
    have hinner : ⟪ξ, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        -(2 * Real.pi)⁻¹ * ⟪(u : EuclideanSpace ℝ (Fin 3)), t⟫_ℝ := by
      simp [ξ, inner_smul_left, real_inner_comm]
    rw [hinner]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [h_eq]
  by_cases ht : t = 0
  · subst ht
    simp [ξ, MeasureTheory.sphereMeasureFourier_zero (by decide : 0 < 3)]
  · have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hξ : ξ ≠ 0 := smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero h2pi_pos.ne')) ht
    have hnorm : 2 * Real.pi * ‖ξ‖ = ‖t‖ := by
      simp only [ξ, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos h2pi_pos]
      field_simp [h2pi_pos.ne']
    rw [MeasureTheory.sphereMeasureFourier_three hξ, hnorm,
      ← Real.sinc_of_ne_zero (norm_ne_zero_iff.mpr ht)]

private lemma charFun_map_val_uniformSphereMeasure (t : EuclideanSpace ℝ (Fin 3)) :
    charFun
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map Subtype.val)
        t =
      (Real.sinc ‖t‖ : ℂ) := by
  rw [MeasureTheory.charFun_apply,
    integral_map continuous_subtypeVal.aemeasurable (by fun_prop),
    integral_exp_inner_uniformSphereMeasure_three]

/-- Characteristic function of the `n`-step uniform unit-sphere random walk on `ℝ³`: for all
`n : ℕ` and `t : EuclideanSpace ℝ (Fin 3)`,
`charFun (uniformSphereSumMeasure n) t = (Real.sinc ‖t‖ : ℂ) ^ n`. -/
theorem charFun_uniformSphereSumMeasure (n : ℕ) (t : EuclideanSpace ℝ (Fin 3)) :
    charFun (uniformSphereSumMeasure n) t = (Real.sinc ‖t‖ : ℂ) ^ n := by
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map Subtype.val
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := inferInstance
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtypeVal.aemeasurable).mpr inferInstance
  have hsum : uniformSphereSumMeasure n =
      (Measure.pi fun _ : Fin n ↦ ν).map (fun p : Fin n → EuclideanSpace ℝ (Fin 3) ↦ ∑ i, p i) := by
    rw [uniformSphereSumMeasure_def]
    have hpi : (Measure.pi fun _ : Fin n ↦ ν) =
        (Measure.pi fun _ : Fin n ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
          (fun x (i : Fin n) ↦ (x i : EuclideanSpace ℝ (Fin 3))) := by
      simpa [ν] using (Measure.pi_map_pi (fun _ : Fin n ↦ continuous_subtypeVal.aemeasurable)).symm
    rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hsum, ProbabilityTheory.charFun_map_sum_pi_eq_prod]
  simp [Finset.prod_apply, ν, charFun_map_val_uniformSphereMeasure]

/-! ### Section 2: Spherical-shell convolution identity -/

private lemma integral_rayleighWalkDensity_sub_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      rayleighWalkDensity n ‖y - (x : EuclideanSpace ℝ (Fin 3))‖
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
    rayleighWalkDensity (n + 1) ‖y‖ := by
  set r : ℝ := ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr hy
  let e : EuclideanSpace ℝ (Fin 3) := r⁻¹ • y
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hye : y = r • e := by simp [e, smul_smul, mul_inv_cancel₀ hr.ne']
  let F : ℝ → ℝ := fun u ↦ rayleighWalkDensity n (Real.sqrt (r ^ 2 + 1 - 2 * r * u))
  have hF_cont : Continuous F := (continuous_rayleighWalkDensity hn).comp (by fun_prop)
  have hnorm_sub : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖y - (x : EuclideanSpace ℝ (Fin 3))‖ =
        Real.sqrt (r ^ 2 + 1 - 2 * r * ⟪e, (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ) := by
    intro x
    have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    have hsq : ‖y - (x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
        r ^ 2 + 1 - 2 * r * ⟪e, (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
      rw [norm_sub_sq_real, show ‖y‖ = r from rfl, hx, hye, inner_smul_left]
      simp
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hmap_int :
      (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        rayleighWalkDensity n ‖y - (x : EuclideanSpace ℝ (Fin 3))‖
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      (1 / 2) * ∫ u in (-1 : ℝ)..1, F u := by
    have hcongr :
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          rayleighWalkDensity n ‖y - (x : EuclideanSpace ℝ (Fin 3))‖) =
        fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          F ⟪e, (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
      ext x; simp [F, hnorm_sub x]
    rw [hcongr, ← integral_map (by fun_prop) hF_cont.aestronglyMeasurable,
      map_inner_uniformSphereMeasure_eq_uniformMeasure he,
      TauCeti.Probability.integral_uniformMeasure (by norm_num)]
    norm_num [smul_eq_mul]
  rw [hmap_int, rayleighWalkDensity_succ_eq_intervalIntegral hn hr]
  let φ : ℝ → ℝ := fun s ↦ (r ^ 2 + 1 - s ^ 2) / (2 * r)
  have hφ_deriv : ∀ s ∈ Set.uIcc |r - 1| (r + 1), HasDerivAt φ (-s / r) s := by
    intro s _
    have hd : HasDerivAt (fun t : ℝ ↦ r ^ 2 + 1 - t ^ 2) (0 - (2 : ℝ) * s ^ (2 - 1) * 1) s :=
      (hasDerivAt_const s (r ^ 2 + 1)).sub ((hasDerivAt_id s).fun_pow 2)
    exact (hd.div_const (2 * r)).congr_deriv (by field_simp [hr.ne']; ring)
  have hcomp := intervalIntegral.integral_comp_mul_deriv hφ_deriv
    (continuous_neg.div_const r).continuousOn hF_cont
  have hφ_lo : φ |r - 1| = 1 := by
    dsimp only [φ]; rw [sq_abs]; field_simp [hr.ne']; ring
  have hφ_hi : φ (r + 1) = -1 := by
    dsimp only [φ]; field_simp [hr.ne']; ring
  rw [hφ_lo, hφ_hi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hcomp
  have hlhs :
      (∫ x in |r - 1|..(r + 1), (F ∘ φ) x * (-x / r)) =
        -(1 / r) * ∫ s in |r - 1|..(r + 1), s * rayleighWalkDensity n s := by
    have hle : |r - 1| ≤ r + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hle] at hs
    have hs0 : 0 ≤ s := (abs_nonneg _).trans hs.1
    have harg : r ^ 2 + 1 - 2 * r * φ s = s ^ 2 := by
      dsimp only [φ]; field_simp [hr.ne']; ring
    dsimp only [Function.comp_apply, F]
    rw [harg, Real.sqrt_sq hs0]
    field_simp [hr.ne']
  rw [hlhs] at hcomp
  have hi : ∫ u in (-1 : ℝ)..1, F u =
      (1 / r) * ∫ s in |r - 1|..(r + 1), s * rayleighWalkDensity n s := by
    linarith
  rw [hi]
  ring

/-- Spherical-shell convolution identity: for `3 ≤ n` and every `y : EuclideanSpace ℝ (Fin 3)`
(including `y = 0`), averaging `rayleighWalkDensity n ‖y - x‖` over `x` uniform on the unit
two-sphere yields `rayleighWalkDensity (n + 1) ‖y‖`. -/
theorem integral_rayleighWalkDensity_sub_uniformSphereMeasure {n : ℕ} (hn : 3 ≤ n)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      rayleighWalkDensity n ‖y - (x : EuclideanSpace ℝ (Fin 3))‖
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
    rayleighWalkDensity (n + 1) ‖y‖ := by
  by_cases hy : y = 0
  · subst hy
    let yseq : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦
      ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single 0 (1 : ℝ)
    have hyseq_ne : ∀ k : ℕ, yseq k ≠ 0 := by
      intro k hk
      have hnorm : ‖yseq k‖ = ((k : ℝ) + 1)⁻¹ := by
        rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (by positivity)]
      rw [hk, norm_zero] at hnorm
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hyseq_lim : Tendsto yseq atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [yseq] using hinv.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ r : ℝ, ‖rayleighWalkDensity n r‖ ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(n : ℝ)) (b := (n : ℝ))).exists_bound_of_continuousOn
        (continuous_rayleighWalkDensity hn).continuousOn
      refine ⟨max C 0, fun r ↦ ?_⟩
      by_cases hr : |r| ≤ n
      · exact (hC r (abs_le.mp hr)).trans (le_max_left _ _)
      · push Not at hr
        rw [rayleighWalkDensity_eq_zero_of_natCast_le hn hr.le, norm_zero]
        exact le_max_right _ _
    have hL_lim :
        Tendsto
          (fun k : ℕ ↦ ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            rayleighWalkDensity n ‖yseq k - (x : EuclideanSpace ℝ (Fin 3))‖
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
          atTop
          (𝓝 (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            rayleighWalkDensity n ‖(0 : EuclideanSpace ℝ (Fin 3)) - (x : EuclideanSpace ℝ (Fin 3))‖
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun k ↦ ((continuous_rayleighWalkDensity hn).comp (by fun_prop)).aestronglyMeasurable)
        (integrable_const C)
        (fun k ↦ Eventually.of_forall fun x ↦ hC _)
        (Eventually.of_forall fun x ↦ ?_)
      exact (((continuous_rayleighWalkDensity hn).comp
        ((continuous_id.sub continuous_const).norm)).tendsto 0).comp hyseq_lim
    have hR_lim :
        Tendsto (fun k : ℕ ↦ rayleighWalkDensity (n + 1) ‖yseq k‖) atTop
          (𝓝 (rayleighWalkDensity (n + 1) ‖(0 : EuclideanSpace ℝ (Fin 3))‖)) :=
      (((continuous_rayleighWalkDensity (by omega)).comp continuous_norm).tendsto 0).comp hyseq_lim
    have heq :
        (fun k : ℕ ↦ ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          rayleighWalkDensity n ‖yseq k - (x : EuclideanSpace ℝ (Fin 3))‖
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
        fun k : ℕ ↦ rayleighWalkDensity (n + 1) ‖yseq k‖ :=
      funext fun k ↦ integral_rayleighWalkDensity_sub_ne_zero hn (hyseq_ne k)
    rw [heq] at hL_lim
    exact tendsto_nhds_unique hL_lim hR_lim
  · exact integral_rayleighWalkDensity_sub_ne_zero hn hy

/-! ### Section 3: Polar Fourier transforms and Lebesgue `withDensity` representations -/

private lemma charFun_withDensity_radial {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ ρ r)
    (hρ_supp : ∀ r : ℝ, R ≤ r → ρ r = 0)
    (hρ_int : IntegrableOn (fun r : ℝ ↦ r ^ 2 * ρ r) (Set.Ioc 0 R)) :
    IsFiniteMeasure
      (volume.withDensity fun y : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (ρ ‖y‖)) ∧
    ∀ t : EuclideanSpace ℝ (Fin 3),
      charFun (volume.withDensity fun y : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (ρ ‖y‖)) t =
        (((4 * Real.pi) * ∫ r in (0 : ℝ)..R, r ^ 2 * ρ r * Real.sinc (r * ‖t‖) : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hmeas_norm : Measurable fun y : E ↦ ENNReal.ofReal (ρ ‖y‖) :=
    (hρ_meas.comp measurable_norm).ennreal_ofReal
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) R) (Set.Ioi R) := Set.Ioc_disjoint_Ioi le_rfl
  have hlint : ∫⁻ y : E, ENNReal.ofReal (ρ ‖y‖) ∂volume < ⊤ := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_norm,
      finrank_euclideanSpace_three, Nat.add_one_sub_one]
    have hinner : ∀ u : Metric.sphere (0 : E) 1,
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (ρ ‖r • (u : E)‖) =
          ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ 2 * ρ r) := by
      intro u
      have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have hcongr :
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (ρ ‖r • (u : E)‖) =
            ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * ρ r) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
        rw [norm_smul, Real.norm_of_nonneg hr0, hu, mul_one,
          ← ENNReal.ofReal_mul (sq_nonneg r)]
      rw [hcongr]
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R :=
        (Set.Ioc_union_Ioi_eq_Ioi hR).symm
      rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
      have hzero : ∫⁻ r in Set.Ioi R, ENNReal.ofReal (r ^ 2 * ρ r) = 0 := by
        refine (setLIntegral_congr_fun measurableSet_Ioi (g := 0) fun r hr ↦ ?_).trans
          lintegral_zero
        rw [Pi.zero_apply, hρ_supp r (mem_Ioi.mp hr).le, mul_zero, ENNReal.ofReal_zero]
      rw [hzero, add_zero]
    simp_rw [hinner]
    rw [lintegral_const, toSphere_volume_univ_three]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact hρ_int.hasFiniteIntegral.trans_eq' (setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg r) (hρ_nonneg r hr.1.le))])
  have hfin : IsFiniteMeasure (volume.withDensity fun y : E ↦ ENNReal.ofReal (ρ ‖y‖)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hlint⟩
  refine ⟨hfin, fun t ↦ ?_⟩
  rw [MeasureTheory.charFun_apply,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (ρ := fun y : E ↦ ρ ‖y‖)
      (hρ_meas.comp measurable_norm).aemeasurable
      (Eventually.of_forall fun y ↦ hρ_nonneg ‖y‖ (norm_nonneg y))]
  have hf_int : Integrable (fun y : E ↦ ρ ‖y‖ • Complex.exp (⟪y, t⟫_ℝ * Complex.I)) volume := by
    have hρ_vol : Integrable (fun y : E ↦ ρ ‖y‖) volume :=
      TauCeti.MeasureTheory.integrable_of_eq_withDensity rfl
        (hρ_meas.comp measurable_norm).aemeasurable
        (Eventually.of_forall fun y ↦ hρ_nonneg ‖y‖ (norm_nonneg y))
    refine hρ_vol.mono'
      (((hρ_meas.comp measurable_norm).aestronglyMeasurable).smul (by fun_prop))
      (Eventually.of_forall fun y ↦ ?_)
    have hre : (↑⟪y, t⟫_ℝ * Complex.I).re = 0 := by simp
    simp [Complex.norm_exp, hre,
      Real.norm_of_nonneg (hρ_nonneg ‖y‖ (norm_nonneg y))]
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hf_int,
    finrank_euclideanSpace_three, Nat.add_one_sub_one,
    toSphere_volume_eq_smul_uniformSphereMeasure_three]
  have hsphere : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ 2 • (∫ u : Metric.sphere (0 : E) 1,
        ρ ‖r • (u : E)‖ • Complex.exp (⟪r • (u : E), t⟫_ℝ * Complex.I)
        ∂(ENNReal.ofReal (4 * Real.pi) • TauCeti.Probability.uniformSphereMeasure E)) =
      (((4 * Real.pi) * (r ^ 2 * ρ r * Real.sinc (r * ‖t‖)) : ℝ) : ℂ) := by
    intro r hr
    have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    have hcongr :
        (∫ u : Metric.sphere (0 : E) 1,
          ρ ‖r • (u : E)‖ • Complex.exp (⟪r • (u : E), t⟫_ℝ * Complex.I)
          ∂TauCeti.Probability.uniformSphereMeasure E) =
        (ρ r : ℂ) * ∫ u : Metric.sphere (0 : E) 1,
          Complex.exp (⟪(u : E), r • t⟫_ℝ * Complex.I)
          ∂TauCeti.Probability.uniformSphereMeasure E := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have hin : ⟪r • (u : E), t⟫_ℝ = ⟪(u : E), r • t⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg hr0, hu, mul_one, hin, Complex.real_smul]
    rw [hcongr, integral_exp_inner_uniformSphereMeasure_three (r • t), norm_smul,
      Real.norm_of_nonneg hr0]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsphere]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R :=
    (Set.Ioc_union_Ioi_eq_Ioi hR).symm
  have hint_Ioc :
      IntegrableOn
        (fun r : ℝ ↦ (((4 * Real.pi) * (r ^ 2 * ρ r * Real.sinc (r * ‖t‖)) : ℝ) : ℂ))
        (Set.Ioc 0 R) := by
    refine (hρ_int.const_mul (4 * Real.pi)).mono'
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((measurable_id.pow_const 2).mul hρ_meas |>.mul
          (Real.continuous_sinc.measurable.comp (measurable_id.mul_const ‖t‖))
          |>.const_mul (4 * Real.pi)).aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul (4 * Real.pi),
      abs_of_pos (by positivity : 0 < 4 * Real.pi), abs_mul,
      abs_of_nonneg (mul_nonneg (sq_nonneg r) (hρ_nonneg r hr.1.le))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (mul_nonneg (sq_nonneg r) (hρ_nonneg r hr.1.le))
        (Real.abs_sinc_le_one _))
      (by positivity)
  have hint_Ioi :
      IntegrableOn
        (fun r : ℝ ↦ (((4 * Real.pi) * (r ^ 2 * ρ r * Real.sinc (r * ‖t‖)) : ℝ) : ℂ))
        (Set.Ioi R) := by
    refine integrableOn_zero.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    simp [hρ_supp r (mem_Ioi.mp hr).le]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi]
  have hzero :
      ∫ r in Set.Ioi R,
        (((4 * Real.pi) * (r ^ 2 * ρ r * Real.sinc (r * ‖t‖)) : ℝ) : ℂ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    simp [hρ_supp r (mem_Ioi.mp hr).le]
  rw [hzero, add_zero, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]

/-- The two-step uniform unit-sphere walk on `ℝ³` has radial Lebesgue density
`(8 * π * ‖z‖)⁻¹` on the punctured ball `{z ∈ ℝ³ | 0 < ‖z‖ < 2}` and vanishes outside. -/
theorem uniformSphereSumMeasure_two_eq_withDensity :
    uniformSphereSumMeasure 2 =
      volume.withDensity fun z : EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal (if 0 < ‖z‖ ∧ ‖z‖ < 2 then (8 * Real.pi * ‖z‖)⁻¹ else 0) := by
  let ρ : ℝ → ℝ := fun r ↦ if 0 < r ∧ r < 2 then (8 * Real.pi * r)⁻¹ else 0
  have hρ_meas : Measurable ρ :=
    Measurable.ite measurableSet_Ioo (measurable_const.mul measurable_id).inv measurable_const
  have hρ_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ ρ r := fun r _ ↦ by
    dsimp only [ρ]
    split_ifs with h
    · exact inv_nonneg.mpr (by have := h.1; positivity)
    · exact le_rfl
  have hρ_supp : ∀ r : ℝ, 2 ≤ r → ρ r = 0 := fun r hr ↦ by
    dsimp only [ρ]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_ge hr)
  have hρ_int : IntegrableOn (fun r : ℝ ↦ r ^ 2 * ρ r) (Set.Ioc 0 2) := by
    refine ((continuous_id'.const_mul (8 * Real.pi)⁻¹).integrableOn_Ioc).congr_fun_ae ?_
    have hne2 : ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioc 0 2), r ≠ 2 :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne2] with r hr hr2
    have hlt2 : r < 2 := lt_of_le_of_ne hr.2 hr2
    have hρr : ρ r = (8 * Real.pi * r)⁻¹ := ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr.1, hlt2⟩ h
    rw [hρr]
    field_simp [Real.pi_ne_zero, hr.1.ne']
  obtain ⟨hfin, hchar⟩ := charFun_withDensity_radial (by norm_num : (0 : ℝ) ≤ 2)
    hρ_meas hρ_nonneg hρ_supp hρ_int
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_uniformSphereSumMeasure, hchar t]
  have hae_eq : ∀ g : ℝ → ℝ,
      ∫ r in (0 : ℝ)..2, r ^ 2 * ρ r * g r =
        (8 * Real.pi)⁻¹ * ∫ r in (0 : ℝ)..2, r * g r := by
    intro g
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have h0 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
    have h2 : ∀ᵐ r : ℝ, r ≠ 2 := by simp [ae_iff]
    filter_upwards [h0, h2] with r hr0 hr2 hr_mem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hr_mem
    have hlt2 : r < 2 := lt_of_le_of_ne hr_mem.2 hr2
    have hρr : ρ r = (8 * Real.pi * r)⁻¹ := ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr_mem.1, hlt2⟩ h
    rw [hρr]
    field_simp [Real.pi_ne_zero, hr0]
  rw [hae_eq (fun r ↦ Real.sinc (r * ‖t‖))]
  by_cases ht : t = 0
  · subst ht
    simp only [norm_zero, mul_zero, Real.sinc_zero, mul_one]
    have hint_r : ∫ r in (0 : ℝ)..2, r = 2 := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) r r := fun r _ ↦
        (((hasDerivAt_id r).fun_pow 2).div_const 2).congr_deriv (by dsimp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 2)]
      norm_num
    rw [hint_r]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  · set a : ℝ := ‖t‖
    have ha : 0 < a := norm_pos_iff.mpr ht
    have hcongr :
        ∫ r in (0 : ℝ)..2, r * Real.sinc (r * a) =
          ∫ r in (0 : ℝ)..2, Real.sin (a * r) / a := by
      refine intervalIntegral.integral_congr_ae ?_
      have h0 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
      filter_upwards [h0] with r hr0 _
      rw [mul_comm r a, Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hr0)]
      field_simp [ha.ne', hr0]
    have hint_sin :
        ∫ r in (0 : ℝ)..2, Real.sin (a * r) / a = (1 - Real.cos (2 * a)) / a ^ 2 := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 2,
          HasDerivAt (fun s : ℝ ↦ -(Real.cos (a * s) / a ^ 2)) (Real.sin (a * r) / a) r := by
        intro r _
        have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a r := by
          simpa using (hasDerivAt_id r).const_mul a
        exact ((((Real.hasDerivAt_cos (a * r)).comp r h1).div_const (a ^ 2)).fun_neg).congr_deriv
          (by field_simp [ha.ne'])
      have hci : IntervalIntegrable (fun s : ℝ ↦ Real.sin (a * s) / a) volume 0 2 :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const
          a).intervalIntegrable 0 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
      simp only [mul_zero, Real.cos_zero]
      ring
    have hcos : 1 - Real.cos (2 * a) = 2 * Real.sin a ^ 2 := by
      linarith [Real.cos_two_mul' a, Real.sin_sq_add_cos_sq a]
    rw [hcongr, hint_sin, hcos, Real.sinc_of_ne_zero ha.ne']
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr ha.ne']
    ring

private lemma rayleighWalkDensity_three_of_mem_Icc {r : ℝ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    rayleighWalkDensity 3 r = (3 - r) / (16 * Real.pi * r) := by
  have hr0 : r ≠ 0 := by linarith
  rw [rayleighWalkDensity_of_ne_zero (by decide) hr0]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, pow_one]
  norm_num
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ 3 + r - 2),
    max_eq_left (by linarith : (0 : ℝ) ≤ 3 + r),
    max_eq_left (by linarith : (0 : ℝ) ≤ 3 + r - 2 - 2),
    max_eq_right (by linarith : 3 + r - 4 - 2 ≤ 0),
    max_eq_left (by linarith : (0 : ℝ) ≤ 3 + r - 4)]
  field_simp [Real.pi_ne_zero, hr0]
  ring

private lemma uniformSphereSumMeasure_three_eq_withDensity :
    uniformSphereSumMeasure 3 =
      volume.withDensity fun y : EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal (rayleighWalkDensity 3 ‖y‖) := by
  have hcont : Continuous (rayleighWalkDensity 3) := continuous_rayleighWalkDensity (by decide)
  have hsupp : ∀ r : ℝ, 3 ≤ r → rayleighWalkDensity 3 r = 0 := fun r hr ↦
    rayleighWalkDensity_eq_zero_of_natCast_le (by decide) (by rwa [abs_of_nonneg (by linarith)])
  obtain ⟨hfin, hchar⟩ := charFun_withDensity_radial (by norm_num : (0 : ℝ) ≤ 3)
    hcont.measurable (fun r hr ↦ rayleighWalkDensity_nonneg (by decide) hr) hsupp
    ((continuous_id.pow 2 |>.mul hcont).integrableOn_Ioc)
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_uniformSphereSumMeasure, hchar t]
  have hci : ∀ a b : ℝ, IntervalIntegrable
      (fun r : ℝ ↦ r ^ 2 * rayleighWalkDensity 3 r * Real.sinc (r * ‖t‖)) volume a b := fun a b ↦
    (continuous_id.pow 2 |>.mul hcont |>.mul
      (Real.continuous_sinc.comp (continuous_id.mul continuous_const))).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hci 0 1) (hci 1 3)]
  have hI1_eq :
      ∫ r in (0 : ℝ)..1, r ^ 2 * rayleighWalkDensity 3 r * Real.sinc (r * ‖t‖) =
        (8 * Real.pi)⁻¹ * ∫ r in (0 : ℝ)..1, r ^ 2 * Real.sinc (r * ‖t‖) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    rw [rayleighWalkDensity_three_of_abs_le_one (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)]
    ring
  have hI2_eq :
      ∫ r in (1 : ℝ)..3, r ^ 2 * rayleighWalkDensity 3 r * Real.sinc (r * ‖t‖) =
        (16 * Real.pi)⁻¹ * ∫ r in (1 : ℝ)..3, r * (3 - r) * Real.sinc (r * ‖t‖) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hr
    have hr0 : r ≠ 0 := by linarith [hr.1]
    rw [rayleighWalkDensity_three_of_mem_Icc hr.1 hr.2]
    field_simp [Real.pi_ne_zero, hr0]
  rw [hI1_eq, hI2_eq]
  by_cases ht : t = 0
  · subst ht
    simp only [norm_zero, mul_zero, Real.sinc_zero, mul_one]
    have hv1 : ∫ r in (0 : ℝ)..1, r ^ 2 = 1 / 3 := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (r ^ 2) r :=
        fun r _ ↦ (((hasDerivAt_id r).fun_pow 3).div_const 3).congr_deriv (by dsimp [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.pow 2).intervalIntegrable 0 1)]
      norm_num
    have hv2 : ∫ r in (1 : ℝ)..3, r * (3 - r) = 10 / 3 := by
      have hd : ∀ r ∈ Set.uIcc (1 : ℝ) 3,
          HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 / 2 - s ^ 3 / 3) (r * (3 - r)) r := fun r _ ↦
        (((((hasDerivAt_id r).fun_pow 2).const_mul 3).div_const 2).sub
          (((hasDerivAt_id r).fun_pow 3).div_const 3)).congr_deriv (by dsimp [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable 1 3)]
      norm_num
    rw [hv1, hv2]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  · set a : ℝ := ‖t‖
    have ha : 0 < a := norm_pos_iff.mpr ht
    have h1 :
        ∫ r in (0 : ℝ)..1, r ^ 2 * Real.sinc (r * a) =
          (Real.sin a - a * Real.cos a) / a ^ 3 := by
      have hc : ∫ r in (0 : ℝ)..1, r ^ 2 * Real.sinc (r * a) =
          ∫ r in (0 : ℝ)..1, r * Real.sin (a * r) / a := by
        refine intervalIntegral.integral_congr_ae ?_
        have h0 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
        filter_upwards [h0] with r hr0 _
        rw [mul_comm r a, Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hr0)]
        field_simp [ha.ne', hr0]
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (Real.sin (a * s) - (a * s) * Real.cos (a * s)) / a ^ 3)
            (r * Real.sin (a * r) / a) r := by
        intro r _
        have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a r := by
          simpa using (hasDerivAt_id r).const_mul a
        have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (Real.cos (a * r) * a) r :=
          (Real.hasDerivAt_sin (a * r)).comp r hlin
        have hc' : HasDerivAt (fun s : ℝ ↦ (a * s) * Real.cos (a * s))
            (a * Real.cos (a * r) + (a * r) * (-Real.sin (a * r) * a)) r :=
          hlin.mul ((Real.hasDerivAt_cos (a * r)).comp r hlin)
        exact ((hs.sub hc').div_const (a ^ 3)).congr_deriv (by field_simp [ha.ne']; ring)
      have hci1 : IntervalIntegrable (fun s : ℝ ↦ s * Real.sin (a * s) / a) volume 0 1 :=
        ((continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
          |>.div_const a).intervalIntegrable 0 1
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci1]
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one]
      ring
    have h2 :
        ∫ r in (1 : ℝ)..3, r * (3 - r) * Real.sinc (r * a) =
          (2 * a * Real.cos a + Real.sin a - Real.sin (3 * a)) / a ^ 3 := by
      have hc : ∫ r in (1 : ℝ)..3, r * (3 - r) * Real.sinc (r * a) =
          ∫ r in (1 : ℝ)..3, (3 - r) * Real.sin (a * r) / a := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hr
        have hr0 : r ≠ 0 := by linarith [hr.1]
        rw [mul_comm r a, Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hr0)]
        field_simp [ha.ne', hr0]
      have hd : ∀ r ∈ Set.uIcc (1 : ℝ) 3,
          HasDerivAt
            (fun s : ℝ ↦ ((-(3 - s) * a) * Real.cos (a * s) - Real.sin (a * s)) / a ^ 3)
            ((3 - r) * Real.sin (a * r) / a) r := by
        intro r _
        have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a r := by
          simpa using (hasDerivAt_id r).const_mul a
        have hp : HasDerivAt (fun s : ℝ ↦ -(3 - s) * a) a r :=
          ((((hasDerivAt_const r (3 : ℝ)).sub (hasDerivAt_id r)).fun_neg).mul_const a).congr_deriv
            (by ring)
        have h1' : HasDerivAt (fun s : ℝ ↦ (-(3 - s) * a) * Real.cos (a * s))
            (a * Real.cos (a * r) + (-(3 - r) * a) * (-Real.sin (a * r) * a)) r :=
          hp.mul ((Real.hasDerivAt_cos (a * r)).comp r hlin)
        have h2' : HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (Real.cos (a * r) * a) r :=
          (Real.hasDerivAt_sin (a * r)).comp r hlin
        exact ((h1'.sub h2').div_const (a ^ 3)).congr_deriv (by field_simp [ha.ne']; ring)
      have hci2 : IntervalIntegrable (fun s : ℝ ↦ (3 - s) * Real.sin (a * s) / a) volume 1 3 :=
        (((continuous_const.sub continuous_id).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
          |>.div_const a).intervalIntegrable 1 3
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci2]
      have h3a : a * 3 = 3 * a := by ring
      rw [h3a]
      simp only [sub_self, neg_zero, zero_mul, mul_one]
      ring
    have hsin3 : 3 * Real.sin a - Real.sin (3 * a) = 4 * Real.sin a ^ 3 := by
      linarith [Real.sin_three_mul a]
    rw [h1, h2, Real.sinc_of_ne_zero ha.ne']
    have hreal :
        (4 * Real.pi) * ((8 * Real.pi)⁻¹ * ((Real.sin a - a * Real.cos a) / a ^ 3) +
          (16 * Real.pi)⁻¹ * ((2 * a * Real.cos a + Real.sin a - Real.sin (3 * a)) / a ^ 3)) =
        (Real.sin a / a) ^ 3 := by
      calc (4 * Real.pi) * ((8 * Real.pi)⁻¹ * ((Real.sin a - a * Real.cos a) / a ^ 3) +
            (16 * Real.pi)⁻¹ * ((2 * a * Real.cos a + Real.sin a - Real.sin (3 * a)) / a ^ 3))
          = (3 * Real.sin a - Real.sin (3 * a)) / (4 * a ^ 3) := by
              field_simp [Real.pi_ne_zero, ha.ne']; ring
        _ = (Real.sin a / a) ^ 3 := by
              rw [hsin3]; field_simp [ha.ne']
    rw [hreal]
    push_cast
    rfl

private lemma uniformSphereSumMeasure_succ (n : ℕ) :
    uniformSphereSumMeasure (n + 1) =
      ((uniformSphereSumMeasure n).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))).map
        (fun p ↦ p.1 + (p.2 : EuclideanSpace ℝ (Fin 3))) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ σ) (Fin.last n)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ S) (Fin.last n)
  have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ σ) =
      (σ.prod (Measure.pi fun _ : Fin n ↦ σ)).map e.symm := by
    rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp
  rw [uniformSphereSumMeasure_def, uniformSphereSumMeasure_def, hpi,
    Measure.map_map (by fun_prop) e.symm.measurable]
  have hprod :
      ((Measure.pi fun _ : Fin n ↦ σ).map (fun x ↦ ∑ i, (x i : EuclideanSpace ℝ (Fin 3)))).prod σ =
      ((Measure.pi fun _ : Fin n ↦ σ).prod σ).map
        (Prod.map (fun x ↦ ∑ i, (x i : EuclideanSpace ℝ (Fin 3))) id) := by
    simpa [Measure.map_id] using
      Measure.map_prod_map (Measure.pi fun _ : Fin n ↦ σ) σ
        (f := fun x : Fin n → S ↦ ∑ i, (x i : EuclideanSpace ℝ (Fin 3))) (g := id)
        (by fun_prop) measurable_id
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.prod_swap, Measure.map_map (by fun_prop) measurable_swap]
  congr 1
  ext ⟨ω, u⟩
  simp only [Function.comp_apply, Prod.swap_prod_mk, Prod.map_apply, id_eq]
  rw [Fin.sum_univ_castSucc]
  have hlast : e.symm (u, ω) (Fin.last n) = u := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hcast : ∀ i : Fin n, e.symm (u, ω) i.castSucc = ω i := fun i ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hlast]
  simp_rw [hcast]

/-- Lebesgue `withDensity` theorem for the three-dimensional unit-sphere walk: for every `n ≥ 3`,
`uniformSphereSumMeasure n` is absolutely continuous with respect to Lebesgue measure on `ℝ³` with
radial density `y ↦ rayleighWalkDensity n ‖y‖`. -/
theorem uniformSphereSumMeasure_eq_withDensity {n : ℕ} (hn : 3 ≤ n) :
    uniformSphereSumMeasure n =
      volume.withDensity fun y : EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal (rayleighWalkDensity n ‖y‖) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  clear hn
  induction k with
  | zero => exact uniformSphereSumMeasure_three_eq_withDensity
  | succ k ih =>
    set m := k + 3
    have hm : 3 ≤ m := by omega
    rw [show k + 1 + 3 = m + 1 by omega, uniformSphereSumMeasure_succ m, ih]
    ext A hA
    rw [Measure.map_apply (by fun_prop) hA, withDensity_apply _ hA,
      Measure.prod_apply_symm ((by fun_prop : Measurable _) hA)]
    have htrans : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (volume.withDensity fun z : EuclideanSpace ℝ (Fin 3) ↦
          ENNReal.ofReal (rayleighWalkDensity m ‖z‖))
          ((fun z : EuclideanSpace ℝ (Fin 3) ↦ (z, x)) ⁻¹'
            ((fun p : EuclideanSpace ℝ (Fin 3) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              p.1 + (p.2 : EuclideanSpace ℝ (Fin 3))) ⁻¹' A)) =
        ∫⁻ y in A, ENNReal.ofReal
          (rayleighWalkDensity m ‖y - (x : EuclideanSpace ℝ (Fin 3))‖) ∂volume := by
      intro x
      have hpre :
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z, x)) ⁻¹'
            ((fun p : EuclideanSpace ℝ (Fin 3) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              p.1 + (p.2 : EuclideanSpace ℝ (Fin 3))) ⁻¹' A) =
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ z + (x : EuclideanSpace ℝ (Fin 3))) ⁻¹' A := rfl
      rw [hpre]
      have hmeas_pre :
          MeasurableSet
            ((fun z : EuclideanSpace ℝ (Fin 3) ↦ z + (x : EuclideanSpace ℝ (Fin 3))) ⁻¹' A) :=
        hA.preimage (measurable_id.add_const _)
      rw [withDensity_apply _ hmeas_pre, ← lintegral_indicator hmeas_pre, ← lintegral_indicator hA]
      have hmp : MeasurePreserving
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ z + (x : EuclideanSpace ℝ (Fin 3))) volume volume :=
        measurePreserving_add_right volume (x : EuclideanSpace ℝ (Fin 3))
      let φA : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
        A.indicator fun y ↦
          ENNReal.ofReal (rayleighWalkDensity m ‖y - (x : EuclideanSpace ℝ (Fin 3))‖)
      have hφA_meas : Measurable φA :=
        (((continuous_rayleighWalkDensity hm).comp
          ((continuous_id.sub continuous_const).norm)).measurable.ennreal_ofReal).indicator hA
      change _ = ∫⁻ y, φA y ∂volume
      rw [← hmp.lintegral_comp hφA_meas]
      refine lintegral_congr fun z ↦ ?_
      dsimp only [φA, Function.comp_apply]
      by_cases hz : z + (x : EuclideanSpace ℝ (Fin 3)) ∈ A
      · have hz' : z ∈ (fun w ↦ w + (x : EuclideanSpace ℝ (Fin 3))) ⁻¹' A := hz
        rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz, add_sub_cancel_right]
      · have hz' : z ∉ (fun w ↦ w + (x : EuclideanSpace ℝ (Fin 3))) ⁻¹' A := hz
        rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
    refine (lintegral_congr htrans).trans ?_
    rw [lintegral_lintegral_swap
      (((continuous_rayleighWalkDensity hm).comp
        ((continuous_snd.sub (continuous_subtypeVal.comp continuous_fst)).norm)).measurable
        |>.ennreal_ofReal.aemeasurable)]
    refine setLIntegral_congr_fun hA fun y _ ↦ ?_
    have hint : Integrable
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          rayleighWalkDensity m ‖y - (x : EuclideanSpace ℝ (Fin 3))‖)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
      ((continuous_rayleighWalkDensity hm).comp (by fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ rayleighWalkDensity_nonneg hm (norm_nonneg _)),
      integral_rayleighWalkDensity_sub_uniformSphereMeasure hm y]

/-! ### Section 4: Equivalence with Rayleigh's oscillatory `sinc`-integral density -/

/-- `rayleighWalkIntegralDensity n` is an even function on `ℝ` for every `n : ℕ`. -/
@[simp]
theorem rayleighWalkIntegralDensity_neg (n : ℕ) (r : ℝ) :
    rayleighWalkIntegralDensity n (-r) = rayleighWalkIntegralDensity n r := by
  by_cases hn : n < 3
  · simp [hn]
  push Not at hn
  by_cases hr : r = 0
  · simp [hr]
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  rw [rayleighWalkIntegralDensity_of_ne_zero hn hnr, rayleighWalkIntegralDensity_of_ne_zero hn hr]
  have hint :
      (∫ s in Set.Ioi (0 : ℝ), s * Real.sin ((-r) * s) * Real.sinc s ^ n) =
        -∫ s in Set.Ioi (0 : ℝ), s * Real.sin (r * s) * Real.sinc s ^ n := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [neg_mul, Real.sin_neg]
    ring
  rw [hint]
  field_simp [Real.pi_ne_zero, hr]

private lemma integrableOn_sq_mul_sinc_pow_Ioi {n : ℕ} (hn : 4 ≤ n) :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.sinc s ^ n) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  refine ⟨((continuous_id.pow 2).mul (Real.continuous_sinc.pow n)).integrableOn_Ioc, ?_⟩
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
    (((continuous_id.pow 2).mul (Real.continuous_sinc.pow n)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
  have hs1 : 1 < s := mem_Ioi.mp hs
  have hs0 : 0 < s := zero_lt_one.trans hs1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hs0 2), abs_pow,
    Real.sinc_of_ne_zero hs0.ne', abs_div, abs_of_pos hs0]
  have hsin_le : |Real.sin s| / s ≤ 1 / s :=
    div_le_div_of_nonneg_right (Real.abs_sin_le_one s) hs0.le
  have hinv_le_one : 1 / s ≤ 1 := div_le_one_of_le₀ hs1.le hs0.le
  have hpow_le : (|Real.sin s| / s) ^ n ≤ (1 / s) ^ 4 :=
    (pow_le_pow_left₀ (by positivity) hsin_le n).trans
      (pow_le_pow_of_le_one (by positivity) hinv_le_one hn)
  calc s ^ 2 * (|Real.sin s| / s) ^ n
      ≤ s ^ 2 * (1 / s) ^ 4 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = s ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hs0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hs0.ne']

private lemma rayleighWalkDensity_eq_rayleighWalkIntegralDensity_of_four_le {n : ℕ} (hn : 4 ≤ n)
    (r : ℝ) :
    rayleighWalkDensity n r = rayleighWalkIntegralDensity n r := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hchar_cont : Continuous (charFun (uniformSphereSumMeasure n)) := by
    rw [funext (charFun_uniformSphereSumMeasure n)]
    exact (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp continuous_norm)).pow n
  have hchar_int : Integrable (charFun (uniformSphereSumMeasure n)) volume := by
    refine ⟨hchar_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    let φn : E → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (|Real.sinc ‖t‖| ^ n)
    have hφn_meas : Measurable φn :=
      ((Real.continuous_sinc.abs.pow n).comp continuous_norm).measurable.ennreal_ofReal
    have heq : (∫⁻ t : E, ‖charFun (uniformSphereSumMeasure n) t‖ₑ ∂volume) =
        ∫⁻ t : E, φn t ∂volume := by
      refine lintegral_congr fun t ↦ ?_
      dsimp only [φn]
      rw [← ofReal_norm, charFun_uniformSphereSumMeasure, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
    rw [heq, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hφn_meas,
      finrank_euclideanSpace_three, Nat.add_one_sub_one]
    have hinner : ∀ u : Metric.sphere (0 : E) 1,
        ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ 2) * φn (s • (u : E)) =
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * |Real.sinc s| ^ n) := by
      intro u
      have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
      dsimp only [φn]
      rw [norm_smul, Real.norm_of_nonneg hs0, hu, mul_one, ← ENNReal.ofReal_mul (sq_nonneg s)]
    simp_rw [hinner]
    rw [lintegral_const, toSphere_volume_univ_three]
    have hsinc_abs : Integrable (fun s : ℝ ↦ s ^ 2 * |Real.sinc s| ^ n)
        (volume.restrict (Set.Ioi 0)) := by
      refine (integrableOn_sq_mul_sinc_pow_Ioi hn).norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      simp [Real.norm_eq_abs]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact hsinc_abs.hasFiniteIntegral.trans_eq' (setLIntegral_congr_fun measurableSet_Ioi
      fun s _ ↦ Real.eNorm_eq_ofReal (by positivity))
  let F : E → ℂ := fun v ↦ charFun (uniformSphereSumMeasure n) ((-2 * Real.pi) • v)
  have hF_int : Integrable F volume := hchar_int.comp_smul TauCeti.neg_two_pi_ne_zero
  have hF_cont : Continuous F := hchar_cont.comp (continuous_const_smul _)
  have hinv_cont : Continuous fun y : E ↦ (𝓕⁻ F y).re :=
    Complex.continuous_re.comp (MeasureTheory.Integrable.continuous_fourierInv hF_int)
  have hinv_nonneg : ∀ y : E, 0 ≤ (𝓕⁻ F y).re :=
    TauCeti.fourierInv_re_nonneg_of_posSemidef F TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
      hF_cont
  have hinv_eval : ∀ y : E, (𝓕⁻ F y).re = rayleighWalkIntegralDensity n ‖y‖ := by
    intro y
    rw [Real.fourierInv_eq']
    have hexp_cont : Continuous fun v : E ↦ Complex.exp (↑(2 * Real.pi * ⟪v, y⟫_ℝ) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
    have hg_int : Integrable (fun v : E ↦ Complex.exp (↑(2 * Real.pi * ⟪v, y⟫_ℝ) * Complex.I) • F v)
        volume := by
      refine hF_int.mono (hexp_cont.aestronglyMeasurable.smul hF_int.aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ ?_)
      simp [Complex.norm_exp]
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg_int,
      finrank_euclideanSpace_three, Nat.add_one_sub_one,
      toSphere_volume_eq_smul_uniformSphereMeasure_three]
    have hsphere : ∀ ρ ∈ Set.Ioi (0 : ℝ),
        ρ ^ 2 • (∫ u : Metric.sphere (0 : E) 1,
          Complex.exp (↑(2 * Real.pi * ⟪ρ • (u : E), y⟫_ℝ) * Complex.I) • F (ρ • (u : E))
          ∂(ENNReal.ofReal (4 * Real.pi) • TauCeti.Probability.uniformSphereMeasure E)) =
        (((4 * Real.pi) *
          (ρ ^ 2 * Real.sinc (2 * Real.pi * ρ * ‖y‖) * Real.sinc (2 * Real.pi * ρ) ^ n) : ℝ) :
          ℂ) := by
      intro ρ hρ
      have hρ0 : 0 ≤ ρ := (mem_Ioi.mp hρ).le
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hu_F : ∀ u : Metric.sphere (0 : E) 1,
          F (ρ • (u : E)) = ((Real.sinc (2 * Real.pi * ρ) ^ n : ℝ) : ℂ) := by
        intro u
        have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
        simp only [F, charFun_uniformSphereSumMeasure, norm_smul, Real.norm_eq_abs, hu, mul_one]
        have habs : |-2 * Real.pi| * |ρ| = 2 * Real.pi * ρ := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos Real.pi_pos,
            abs_of_nonneg hρ0]
        rw [habs]
        push_cast
        rfl
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
      have hc :
          (∫ u : Metric.sphere (0 : E) 1,
            Complex.exp (↑(2 * Real.pi * ⟪ρ • (u : E), y⟫_ℝ) * Complex.I) • F (ρ • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E) =
          ((Real.sinc (2 * Real.pi * ρ) ^ n : ℝ) : ℂ) *
            ∫ u : Metric.sphere (0 : E) 1,
              Complex.exp (⟪(u : E), (2 * Real.pi * ρ) • y⟫_ℝ * Complex.I)
              ∂TauCeti.Probability.uniformSphereMeasure E := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [hu_F u, smul_eq_mul, mul_comm]
        congr 2
        have hin : 2 * Real.pi * ⟪ρ • (u : E), y⟫_ℝ = ⟪(u : E), (2 * Real.pi * ρ) • y⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_smul_right]; ring
        rw [hin]
      rw [hc, integral_exp_inner_uniformSphereMeasure_three, norm_smul,
        Real.norm_of_nonneg (mul_nonneg h2pi_pos.le hρ0)]
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsphere]
    have hre_pull :
        (∫ ρ in Set.Ioi (0 : ℝ),
          (((4 * Real.pi) *
            (ρ ^ 2 * Real.sinc (2 * Real.pi * ρ * ‖y‖) *
              Real.sinc (2 * Real.pi * ρ) ^ n) : ℝ) : ℂ)).re =
        (4 * Real.pi) * ∫ ρ in Set.Ioi (0 : ℝ),
          ρ ^ 2 * Real.sinc (2 * Real.pi * ρ * ‖y‖) * Real.sinc (2 * Real.pi * ρ) ^ n := by
      have hcast :
          (∫ ρ in Set.Ioi (0 : ℝ),
            (((4 * Real.pi) *
              (ρ ^ 2 * Real.sinc (2 * Real.pi * ρ * ‖y‖) *
                Real.sinc (2 * Real.pi * ρ) ^ n) : ℝ) : ℂ)) =
          ((∫ ρ in Set.Ioi (0 : ℝ),
            (4 * Real.pi) *
              (ρ ^ 2 * Real.sinc (2 * Real.pi * ρ * ‖y‖) *
                Real.sinc (2 * Real.pi * ρ) ^ n) : ℝ) : ℂ) := integral_ofReal
      rw [hcast, Complex.ofReal_re, integral_const_mul]
    rw [hre_pull]
    let G : ℝ → ℝ := fun s ↦
      (2 * Real.pi)⁻¹ ^ 2 * s ^ 2 * Real.sinc (‖y‖ * s) * Real.sinc s ^ n
    have hG_eq :
        (∫ ρ in Set.Ioi (0 : ℝ),
          ρ ^ 2 * Real.sinc (2 * Real.pi * ρ * ‖y‖) * Real.sinc (2 * Real.pi * ρ) ^ n) =
        ∫ ρ in Set.Ioi (0 : ℝ), G (2 * Real.pi * ρ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
      dsimp only [G]
      rw [show 2 * Real.pi * ρ * ‖y‖ = ‖y‖ * (2 * Real.pi * ρ) by ring]
      field_simp [Real.pi_ne_zero]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [hG_eq, MeasureTheory.integral_comp_mul_left_Ioi G 0 h2pi_pos, mul_zero, smul_eq_mul]
    have hconst_pull :
        (4 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), G s) =
          (1 / (2 * Real.pi ^ 2)) *
            ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.sinc (‖y‖ * s) * Real.sinc s ^ n := by
      set J : ℝ := ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.sinc (‖y‖ * s) * Real.sinc s ^ n
      have hg2 : (∫ s in Set.Ioi (0 : ℝ), G s) = (2 * Real.pi)⁻¹ ^ 2 * J := by
        dsimp only [J]
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        dsimp only [G]
        ring
      rw [hg2]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hconst_pull]
    by_cases hy0 : y = 0
    · subst hy0
      rw [norm_zero, rayleighWalkIntegralDensity_apply]
      simp only [zero_mul, Real.sinc_zero, mul_one, show ¬ n < 3 by omega, ↓reduceIte]
      have hlim := (intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_sq_mul_sinc_pow_Ioi hn) tendsto_id).const_mul (1 / (2 * Real.pi ^ 2))
      exact hlim.limUnder_eq.symm
    · have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [rayleighWalkIntegralDensity_of_ne_zero (by omega) hr_pos.ne']
      have hsin_eq :
          (∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.sinc (‖y‖ * s) * Real.sinc s ^ n) =
            ‖y‖⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s * Real.sin (‖y‖ * s) * Real.sinc s ^ n := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hs_pos : 0 < s := mem_Ioi.mp hs
        rw [Real.sinc_of_ne_zero (mul_ne_zero hr_pos.ne' hs_pos.ne')]
        field_simp [hr_pos.ne', hs_pos.ne']
      rw [hsin_eq]
      field_simp [Real.pi_ne_zero, hr_pos.ne']
  have hwd1 := uniformSphereSumMeasure_eq_withDensity (by omega : 3 ≤ n)
  have hwd2 := MeasureTheory.Measure.eq_withDensity_re_fourierInv_charFun (μ :=
    uniformSphereSumMeasure n) hchar_int
  have hwd_eq :
      (volume.withDensity fun y : E ↦ ENNReal.ofReal (rayleighWalkDensity n ‖y‖)) =
      (volume.withDensity fun y : E ↦ ENNReal.ofReal (𝓕⁻ F y).re) :=
    hwd1.symm.trans hwd2
  have hae :
      (fun y : E ↦ ENNReal.ofReal (rayleighWalkDensity n ‖y‖)) =ᵐ[volume]
      (fun y : E ↦ ENNReal.ofReal (𝓕⁻ F y).re) :=
    (withDensity_eq_iff_of_sigmaFinite
      (((continuous_rayleighWalkDensity (by omega : 3 ≤ n)).comp
        continuous_norm).measurable.ennreal_ofReal.aemeasurable)
      (hinv_cont.measurable.ennreal_ofReal.aemeasurable)).mp hwd_eq
  have heq_enn :
      (fun y : E ↦ ENNReal.ofReal (rayleighWalkDensity n ‖y‖)) =
      (fun y : E ↦ ENNReal.ofReal (𝓕⁻ F y).re) :=
    (Continuous.ae_eq_iff_eq volume
      (ENNReal.continuous_ofReal.comp
        ((continuous_rayleighWalkDensity (by omega : 3 ≤ n)).comp continuous_norm))
      (ENNReal.continuous_ofReal.comp hinv_cont)).mp hae
  have hnonneg_eq : ∀ s : ℝ, 0 ≤ s → rayleighWalkDensity n s = rayleighWalkIntegralDensity n s := by
    intro s hs
    let y : E := EuclideanSpace.single 0 s
    have hy_norm : ‖y‖ = s := by
      dsimp only [y]
      rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hs]
    have hpt : ENNReal.ofReal (rayleighWalkDensity n ‖y‖) = ENNReal.ofReal (𝓕⁻ F y).re :=
      congr_fun heq_enn y
    have hto := congr_arg ENNReal.toReal hpt
    rw [hy_norm, ENNReal.toReal_ofReal (rayleighWalkDensity_nonneg (by omega) hs),
      ENNReal.toReal_ofReal (hinv_nonneg y), hinv_eval y, hy_norm] at hto
    exact hto
  rcases le_or_gt 0 r with hr0 | hr0
  · exact hnonneg_eq r hr0
  · rw [← rayleighWalkDensity_neg, ← rayleighWalkIntegralDensity_neg]
    exact hnonneg_eq (-r) (by linarith)

private lemma tendsto_integral_sq_mul_sinc_mul_atTop (a : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, a ^ 2 * Real.sinc (a * s)) atTop
      (𝓝 ((Real.pi / 2) * |a|)) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hpos : 0 < -a := neg_pos.mpr ha
    have heq : (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, a ^ 2 * Real.sinc (a * s)) =
        fun R : ℝ ↦ (-a) * ∫ s in (0 : ℝ)..R, Real.sin ((-a) * s) / s := by
      ext R
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
      filter_upwards [h0] with s hs0 _
      have heven : Real.sinc (a * s) = Real.sinc ((-a) * s) := by
        rw [neg_mul, Real.sinc_neg]
      rw [heven, Real.sinc_of_ne_zero (mul_ne_zero hpos.ne' hs0)]
      field_simp [hpos.ne', hs0]
    rw [heq, abs_of_neg ha, mul_comm (Real.pi / 2) (-a)]
    exact (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hpos).const_mul (-a)
  · simp
  · have heq : (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, a ^ 2 * Real.sinc (a * s)) =
        fun R : ℝ ↦ a * ∫ s in (0 : ℝ)..R, Real.sin (a * s) / s := by
      ext R
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
      filter_upwards [h0] with s hs0 _
      rw [Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hs0)]
      field_simp [ha.ne', hs0]
    rw [heq, abs_of_pos ha, mul_comm (Real.pi / 2) a]
    exact (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha).const_mul a

private lemma rayleighWalkDensity_three_eq_rayleighWalkIntegralDensity (r : ℝ) :
    rayleighWalkDensity 3 r = rayleighWalkIntegralDensity 3 r := by
  have hpos_case : ∀ u : ℝ, 0 < u →
      rayleighWalkDensity 3 u = rayleighWalkIntegralDensity 3 u := by
    intro u hu
    rw [rayleighWalkIntegralDensity_of_ne_zero (by decide) hu.ne']
    let g : ℝ → ℝ := fun s ↦ s * Real.sin (u * s) * Real.sinc s ^ 3
    have hg_int : IntegrableOn g (Set.Ioi 0) := by
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit, integrableOn_union]
      refine ⟨(by fun_prop : Continuous g).integrableOn_Ioc, ?_⟩
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
        (by fun_prop : Continuous g).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
      have hs1 : 1 < s := mem_Ioi.mp hs
      have hs0 : 0 < s := zero_lt_one.trans hs1
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs0, abs_pow,
        Real.sinc_of_ne_zero hs0.ne', abs_div, abs_of_pos hs0]
      have h1 : |Real.sin (u * s)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : (|Real.sin s| / s) ^ 3 ≤ (1 / s) ^ 3 :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (Real.abs_sin_le_one s) hs0.le) 3
      calc s * |Real.sin (u * s)| * (|Real.sin s| / s) ^ 3
          ≤ s * 1 * (1 / s) ^ 3 := by gcongr
        _ = s ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hs0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hs0.ne']
    let Φ : ℝ → ℝ := fun s ↦ -Real.sin (u * s) * Real.sin s ^ 2 * Real.sinc s
    let ψ : ℝ → ℝ := fun s ↦ (1 / 8) *
      ((-3 * ((u - 1) ^ 2 * Real.sinc ((u - 1) * s)) +
          3 * ((u + 1) ^ 2 * Real.sinc ((u + 1) * s))) +
        (u - 3) ^ 2 * Real.sinc ((u - 3) * s) -
        (u + 3) ^ 2 * Real.sinc ((u + 3) * s))
    have hH_trig : ∀ s : ℝ,
        8 * Real.sin (u * s) * Real.sin s ^ 3 =
          3 * Real.cos ((u - 1) * s) - 3 * Real.cos ((u + 1) * s) -
            Real.cos ((u - 3) * s) + Real.cos ((u + 3) * s) := by
      intro s
      have hc1 : 2 * Real.sin (u * s) * Real.sin s =
          Real.cos ((u - 1) * s) - Real.cos ((u + 1) * s) := by
        have hsub := Real.cos_sub (u * s) s
        have hadd := Real.cos_add (u * s) s
        rw [show (u - 1) * s = u * s - s by ring, show (u + 1) * s = u * s + s by ring]
        linarith
      have hc3 : 2 * Real.sin (u * s) * Real.sin (3 * s) =
          Real.cos ((u - 3) * s) - Real.cos ((u + 3) * s) := by
        have hsub := Real.cos_sub (u * s) (3 * s)
        have hadd := Real.cos_add (u * s) (3 * s)
        rw [show (u - 3) * s = u * s - 3 * s by ring, show (u + 3) * s = u * s + 3 * s by ring]
        linarith
      have hs3 := congr_arg (2 * Real.sin (u * s) * ·) (Real.sin_three_mul s)
      change 2 * Real.sin (u * s) * Real.sin (3 * s) =
        2 * Real.sin (u * s) * (3 * Real.sin s - 4 * Real.sin s ^ 3) at hs3
      linarith
    have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (g s - ψ s) s := by
      intro s
      by_cases hs0 : s = 0
      · subst hs0
        have hgψ0 : g 0 - ψ 0 = 0 := by
          simp only [g, ψ, mul_zero, Real.sin_zero, zero_mul, Real.sinc_zero, mul_one]
          ring
        rw [hgψ0, hasDerivAt_iff_tendsto_slope_zero]
        have hΦ0 : Φ 0 = 0 := by simp [Φ]
        simp only [zero_add, hΦ0, sub_zero, smul_eq_mul]
        have habs_lim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
          have hc : Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 |(0 : ℝ)|) :=
            continuous_abs.continuousAt.tendsto
          rw [abs_zero] at hc
          exact tendsto_nhdsWithin_of_tendsto_nhds hc
        refine squeeze_zero_norm (fun t ↦ ?_) habs_lim
        dsimp only [Φ]
        rw [Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases ht0 : t = 0
        · simp [ht0]
        · have hsin_t : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
          have h1 : |Real.sin (u * t)| ≤ 1 := Real.abs_sin_le_one _
          have h2 : |Real.sinc t| ≤ 1 := Real.abs_sinc_le_one _
          rw [abs_mul, abs_mul, abs_neg, abs_pow]
          calc |t|⁻¹ * (|Real.sin (u * t)| * |Real.sin t| ^ 2 * |Real.sinc t|)
              ≤ |t|⁻¹ * (1 * |t| ^ 2 * 1) := by gcongr
            _ = |t| := by
                have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht0
                field_simp [ht_abs]
      · let H : ℝ → ℝ := fun t ↦
          3 * Real.cos ((u - 1) * t) - 3 * Real.cos ((u + 1) * t) -
            Real.cos ((u - 3) * t) + Real.cos ((u + 3) * t)
        have hΦ_eq : Φ =ᶠ[𝓝 s] fun t ↦ -H t / (8 * t) := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hs0] with t ht
          dsimp only [Φ, H]
          rw [Real.sinc_of_ne_zero ht, ← hH_trig t]
          field_simp [ht]
        have hd_cos : ∀ c : ℝ,
            HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-c * Real.sin (c * s)) s := fun c ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
            simpa using (hasDerivAt_id s).const_mul c
          exact ((Real.hasDerivAt_cos (c * s)).comp s hlin).congr_deriv (by ring)
        have hH_deriv : HasDerivAt H
            (-3 * (u - 1) * Real.sin ((u - 1) * s) +
              3 * (u + 1) * Real.sin ((u + 1) * s) +
              (u - 3) * Real.sin ((u - 3) * s) -
              (u + 3) * Real.sin ((u + 3) * s)) s :=
          ((((hd_cos (u - 1)).const_mul 3).sub ((hd_cos (u + 1)).const_mul 3)
            |>.sub (hd_cos (u - 3)) |>.add (hd_cos (u + 3)))).congr_deriv (by ring)
        have hq : HasDerivAt (fun t : ℝ ↦ -H t / (8 * t)) (g s - ψ s) s := by
          refine ((hH_deriv.fun_neg).div ((hasDerivAt_id s).const_mul 8)
            (mul_ne_zero (by norm_num) hs0)).congr_deriv ?_
          have hsc : ∀ a : ℝ, a ^ 2 * Real.sinc (a * s) = a * Real.sin (a * s) / s := fun a ↦ by
            by_cases ha : a = 0
            · simp [ha]
            · rw [Real.sinc_of_ne_zero (mul_ne_zero ha hs0)]
              field_simp [ha, hs0]
          dsimp only [g, ψ, id_eq]
          rw [hsc (u - 1), hsc (u + 1), hsc (u - 3), hsc (u + 3), Real.sinc_of_ne_zero hs0]
          have hHs : H s = 8 * Real.sin (u * s) * Real.sin s ^ 3 := (hH_trig s).symm
          rw [hHs]
          field_simp [hs0]
          ring
        exact hq.congr_of_eventuallyEq hΦ_eq
    have hint_ibp : ∀ R : ℝ, ∫ s in (0 : ℝ)..R, g s = Φ R + ∫ s in (0 : ℝ)..R, ψ s := by
      intro R
      have hg_ci : IntervalIntegrable g volume 0 R :=
        (by fun_prop : Continuous g).intervalIntegrable 0 R
      have hψ_ci : IntervalIntegrable ψ volume 0 R :=
        (by fun_prop : Continuous ψ).intervalIntegrable 0 R
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hΦ_deriv s) (hg_ci.sub hψ_ci)
      rw [intervalIntegral.integral_sub hg_ci hψ_ci, show Φ 0 = 0 by simp [Φ], sub_zero] at hsub
      linarith
    have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      dsimp only [Φ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_pow, Real.sinc_of_ne_zero hR.ne',
        abs_div, abs_of_pos hR]
      have h1 : |Real.sin (u * R)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : |Real.sin R| ≤ 1 := Real.abs_sin_le_one _
      calc |Real.sin (u * R)| * |Real.sin R| ^ 2 * (|Real.sin R| / R)
          ≤ 1 * 1 ^ 2 * (1 / R) := by gcongr
        _ = R⁻¹ := by ring
    have hψ_lim : Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, ψ s) atTop
        (𝓝 ((Real.pi / 16) * (-3 * |u - 1| + 3 * |u + 1| + |u - 3| - |u + 3|))) := by
      have hψ_split : (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, ψ s) = fun R : ℝ ↦
          (1 / 8) * ((-3 * (∫ s in (0 : ℝ)..R, (u - 1) ^ 2 * Real.sinc ((u - 1) * s)) +
            3 * (∫ s in (0 : ℝ)..R, (u + 1) ^ 2 * Real.sinc ((u + 1) * s))) +
            (∫ s in (0 : ℝ)..R, (u - 3) ^ 2 * Real.sinc ((u - 3) * s)) -
            (∫ s in (0 : ℝ)..R, (u + 3) ^ 2 * Real.sinc ((u + 3) * s))) := by
        ext R
        have ci : ∀ a : ℝ,
            IntervalIntegrable (fun s : ℝ ↦ a ^ 2 * Real.sinc (a * s)) volume 0 R :=
          fun a ↦ (by fun_prop : Continuous _).intervalIntegrable 0 R
        dsimp only [ψ]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub
            ((((ci (u - 1)).const_mul (-3)).add ((ci (u + 1)).const_mul 3)).add (ci (u - 3)))
            (ci (u + 3)),
          intervalIntegral.integral_add
            (((ci (u - 1)).const_mul (-3)).add ((ci (u + 1)).const_mul 3)) (ci (u - 3)),
          intervalIntegral.integral_add ((ci (u - 1)).const_mul (-3)) ((ci (u + 1)).const_mul 3),
          intervalIntegral.integral_const_mul (-3), intervalIntegral.integral_const_mul 3]
      rw [hψ_split]
      have hl := (((tendsto_integral_sq_mul_sinc_mul_atTop (u - 1)).const_mul (-3)).add
        ((tendsto_integral_sq_mul_sinc_mul_atTop (u + 1)).const_mul 3)
        |>.add (tendsto_integral_sq_mul_sinc_mul_atTop (u - 3))
        |>.sub (tendsto_integral_sq_mul_sinc_mul_atTop (u + 3))).const_mul (1 / 8 : ℝ)
      convert hl using 2
      ring
    have hg_lim1 := intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id
    have hg_lim2 : Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, g s) atTop
        (𝓝 ((Real.pi / 16) * (-3 * |u - 1| + 3 * |u + 1| + |u - 3| - |u + 3|))) := by
      rw [funext hint_ibp]
      simpa using hΦ_lim.add hψ_lim
    have hg_val := tendsto_nhds_unique hg_lim1 hg_lim2
    change rayleighWalkDensity 3 u = (1 / (2 * Real.pi ^ 2 * u)) * ∫ s in Set.Ioi (0 : ℝ), g s
    rw [hg_val, abs_of_pos (by linarith : 0 < u + 1), abs_of_pos (by linarith : 0 < u + 3)]
    rcases le_or_gt u 1 with hu1 | hu1
    · rw [rayleighWalkDensity_three_of_abs_le_one (abs_le.mpr ⟨by linarith, hu1⟩),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      field_simp [Real.pi_ne_zero, hu.ne']
      ring
    · rcases le_or_gt u 3 with hu3 | hu3
      · rw [rayleighWalkDensity_three_of_mem_Icc hu1.le hu3,
          abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
        field_simp [Real.pi_ne_zero, hu.ne']
        ring
      · rw [rayleighWalkDensity_eq_zero_of_natCast_le (by decide)
            (by rw [abs_of_pos hu]; exact hu3.le),
          abs_of_pos (by linarith), abs_of_pos (by linarith)]
        ring
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [← rayleighWalkDensity_neg, ← rayleighWalkIntegralDensity_neg]
    exact hpos_case (-r) (neg_pos.mpr hr)
  · rw [rayleighWalkDensity_three_zero, rayleighWalkIntegralDensity_apply]
    simp only [show ¬ (3 : ℕ) < 3 by decide, ↓reduceIte]
    have hlim :
        Tendsto (fun R : ℝ ↦ (1 / (2 * Real.pi ^ 2)) * ∫ s in (0 : ℝ)..R, s ^ 2 * Real.sinc s ^ 3)
          atTop (𝓝 (1 / (8 * Real.pi))) := by
      have heq : ∀ R : ℝ, (∫ s in (0 : ℝ)..R, s ^ 2 * Real.sinc s ^ 3) =
          (3 / 4) * (∫ s in (0 : ℝ)..R, Real.sin s / s) -
            (1 / 4) * ∫ s in (0 : ℝ)..R, Real.sin (3 * s) / s := by
        intro R
        have h0_ae : ∀ᵐ s : ℝ ∂volume.restrict (Set.uIoc 0 R), s ≠ 0 :=
          ae_restrict_of_ae (by simp [ae_iff])
        have hc1 : IntervalIntegrable (fun s : ℝ ↦ Real.sin s / s) volume 0 R := by
          refine (Real.continuous_sinc.intervalIntegrable 0 R).congr_ae ?_
          filter_upwards [h0_ae] with s hs0
          exact Real.sinc_of_ne_zero hs0
        have hc3 : IntervalIntegrable (fun s : ℝ ↦ Real.sin (3 * s) / s) volume 0 R := by
          refine ((by fun_prop : Continuous fun s : ℝ ↦ 3 * Real.sinc (3 * s)).intervalIntegrable
            0 R).congr_ae ?_
          filter_upwards [h0_ae] with s hs0
          rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) hs0)]
          field_simp [hs0]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hc1.const_mul _) (hc3.const_mul _)]
        refine intervalIntegral.integral_congr_ae ?_
        have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
        filter_upwards [h0] with s hs0 _
        rw [Real.sinc_of_ne_zero hs0]
        have hs3 := Real.sin_three_mul s
        field_simp [hs0]
        rw [show s * 3 = 3 * s by ring]
        linarith
      simp_rw [heq]
      have hl := (((TauCeti.Contour.tendsto_integral_sin_div_atTop).const_mul (3 / 4 : ℝ)).sub
        ((TauCeti.Contour.tendsto_integral_sin_mul_div_atTop (by norm_num : (0 : ℝ) < 3)).const_mul
          (1 / 4 : ℝ))).const_mul (1 / (2 * Real.pi ^ 2))
      convert hl using 2
      field_simp [Real.pi_ne_zero]
      ring
    exact hlim.limUnder_eq.symm
  · exact hpos_case r hr

/-- Pointwise equivalence of the Rayleigh–Treloar spline density and Rayleigh's oscillatory
`sinc`-integral density: for every `n : ℕ` and `r : ℝ`,
`rayleighWalkDensity n r = rayleighWalkIntegralDensity n r`. -/
theorem rayleighWalkDensity_eq_rayleighWalkIntegralDensity (n : ℕ) (r : ℝ) :
    rayleighWalkDensity n r = rayleighWalkIntegralDensity n r := by
  by_cases hn : n < 3
  · simp [hn]
  push Not at hn
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact rayleighWalkDensity_three_eq_rayleighWalkIntegralDensity r
  · exact rayleighWalkDensity_eq_rayleighWalkIntegralDensity_of_four_le hn4 r

/-- Lebesgue `withDensity` representation of the `n`-step uniform unit-sphere walk (`3 ≤ n`) in
terms of Rayleigh's oscillatory `sinc`-integral density `rayleighWalkIntegralDensity n ‖y‖`. -/
theorem uniformSphereSumMeasure_eq_withDensity_rayleighWalkIntegralDensity {n : ℕ} (hn : 3 ≤ n) :
    uniformSphereSumMeasure n =
      volume.withDensity fun y : EuclideanSpace ℝ (Fin 3) ↦
        ENNReal.ofReal (rayleighWalkIntegralDensity n ‖y‖) := by
  simp_rw [← rayleighWalkDensity_eq_rayleighWalkIntegralDensity]
  exact uniformSphereSumMeasure_eq_withDensity hn

end ProbabilityTheory

end

module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Analytic Gaussian Heat Flow and Quantile Calculus for the Ehrhard–Borell Inequality

This module develops the 1D standard normal quantile calculus, Mills' ratio asymptotic tail
comparisons, and isotropic Euclidean Gaussian heat-flow PDE estimates underlying Borell's
heat-flow proof of the Ehrhard–Borell inequality:

1. **Standard normal CDF and quantile second-order calculus**: derivative of `gaussianPDFReal 0 1`,
   interior continuity and first/second derivatives of `ProbabilityTheory.stdNormalQuantile` and
   `q ↦ (gaussianPDFReal 0 1 (stdNormalQuantile q))⁻¹`, and endpoint limits at `0⁺` and `1⁻`.
2. **Mills' ratio asymptotic comparisons**: super-exponential decay of `gaussianQ (γ * x)` relative
   to `gaussianQ x` for `γ > 1` and asymptotic linear coercivity of
   `stdNormalQuantile (p * gaussianQ x)` for `p ∈ (0, 1)`.
3. **Isotropic Gaussian heat flow**: `PaperLib.ProbabilityTheory.gaussianHeatFlow`, endpoint
   evaluations, joint continuity on `[0, 1] × ℝᵈ`, strict `(0, 1)`-valuedness, density-integral
   formula for `t < 1`, partial derivatives (`gaussianHeatFlowTimeDeriv`,
   `gaussianHeatFlowCoordDeriv`, `gaussianHeatFlowCoordSecondDeriv`), differentiation under the
   integral, joint continuity on `[0, 1) × ℝᵈ`, and the backward heat equation
   `∂_t u + (1 / 2) Δ_x u = 0`.

## Main declarations

- `PaperLib.ProbabilityTheory.hasDerivAt_gaussianPDFReal_zero_one`,
  `PaperLib.ProbabilityTheory.continuousOn_stdNormalQuantile_Ioo`,
  `PaperLib.ProbabilityTheory.hasDerivAt_stdNormalQuantile`,
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussianPDFReal_stdNormalQuantile`,
  `PaperLib.ProbabilityTheory.hasDerivAt_inv_gaussianPDFReal_stdNormalQuantile`,
  `PaperLib.ProbabilityTheory.tendsto_stdNormalQuantile_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.tendsto_stdNormalQuantile_nhdsLT_one`,
  `PaperLib.ProbabilityTheory.stdNormalQuantile_gaussianQ`.
- `PaperLib.ProbabilityTheory.eventually_gaussianQ_mul_le_of_one_lt`,
  `PaperLib.ProbabilityTheory.eventually_stdNormalQuantile_mul_gaussianQ_ge`.
- `PaperLib.ProbabilityTheory.gaussianHeatFlow`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlow_def`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlow_one`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlow_zero`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlow_const`,
  `PaperLib.ProbabilityTheory.continuous_gaussianHeatFlow`,
  `PaperLib.ProbabilityTheory.continuousOn_gaussianHeatFlow`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlow_pos`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlow_lt_one`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlow_eq_integral_density`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlowTimeDeriv`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlowTimeDeriv_def`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordDeriv`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordDeriv_def`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordSecondDeriv`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordSecondDeriv_def`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlowTimeDeriv_eq_integral_density`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordDeriv_eq_integral_density`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordSecondDeriv_eq_integral_density`,
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussianHeatFlow_time`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_gaussianHeatFlow`,
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussianHeatFlow_coord`,
  `PaperLib.ProbabilityTheory.hasDerivAt_coord_deriv_gaussianHeatFlow`,
  `PaperLib.ProbabilityTheory.continuousOn_gaussianHeatFlowTimeDeriv`,
  `PaperLib.ProbabilityTheory.continuousOn_gaussianHeatFlowCoordDeriv`,
  `PaperLib.ProbabilityTheory.continuousOn_gaussianHeatFlowCoordSecondDeriv`,
  `PaperLib.ProbabilityTheory.gaussianHeatFlow_heat_eq`.

## References

* Colin B. Fogarty, *Gaussian comparison above the median*, arXiv:2607.06874 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Standard normal CDF and quantile second-order calculus -/

section QuantileCalculus

/-- The standard normal probability density `gaussianPDFReal 0 1` has derivative `-x * φ(x)` at
every `x : ℝ`. -/
theorem hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x

/-- `ProbabilityTheory.stdNormalQuantile` is continuous on the open unit interval `Set.Ioo 0 1`. -/
theorem continuousOn_stdNormalQuantile_Ioo : ContinuousOn stdNormalQuantile (Set.Ioo 0 1) := by
  have hcomp : ContinuousOn (fun p : ℝ ↦ √2 * Real.erfInv (2 * p - 1)) (Set.Ioo 0 1) := by
    refine continuousOn_const.mul (Real.continuousOn_erfInv.comp (by fun_prop) fun p hp ↦ ?_)
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  exact hcomp.congr fun p hp ↦ stdNormalQuantile_eq_erfInv hp

/-- At any `p ∈ Set.Ioo 0 1`, `ProbabilityTheory.stdNormalQuantile` has derivative
`(gaussianPDFReal 0 1 (stdNormalQuantile p))⁻¹`. -/
theorem hasDerivAt_stdNormalQuantile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt stdNormalQuantile (gaussianPDFReal 0 1 (stdNormalQuantile p))⁻¹ p := by
  have hcont : ContinuousAt stdNormalQuantile p :=
    continuousOn_stdNormalQuantile_Ioo.continuousAt (Ioo_mem_nhds hp.1 hp.2)
  have hinv : ∀ᶠ q in 𝓝 p, cdf (gaussianReal 0 1) (stdNormalQuantile q) = q := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
    exact cdf_gaussianReal_stdNormalQuantile hq.1 hq.2
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (stdNormalQuantile p)).of_local_left_inverse hcont
    (gaussianPDFReal_pos 0 1 (stdNormalQuantile p) one_ne_zero).ne' hinv

/-- Composition of the standard Gaussian density with `ProbabilityTheory.stdNormalQuantile` has
derivative `-stdNormalQuantile p` at every `p ∈ Set.Ioo 0 1`. -/
theorem hasDerivAt_gaussianPDFReal_stdNormalQuantile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt (fun q ↦ gaussianPDFReal 0 1 (stdNormalQuantile q)) (-stdNormalQuantile p) p := by
  have hφ : gaussianPDFReal 0 1 (stdNormalQuantile p) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 (stdNormalQuantile p) one_ne_zero).ne'
  refine ((hasDerivAt_gaussianPDFReal_zero_one (stdNormalQuantile p)).comp p
    (hasDerivAt_stdNormalQuantile hp)).congr_deriv ?_
  rw [mul_assoc, mul_inv_cancel₀ hφ, mul_one]

/-- At any `p ∈ Set.Ioo 0 1`, the quantile derivative `q ↦ (gaussianPDFReal 0 1 (Φ⁻¹ q))⁻¹` has
derivative `stdNormalQuantile p / gaussianPDFReal 0 1 (stdNormalQuantile p) ^ 2`. -/
theorem hasDerivAt_inv_gaussianPDFReal_stdNormalQuantile {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt (fun q ↦ (gaussianPDFReal 0 1 (stdNormalQuantile q))⁻¹)
      (stdNormalQuantile p / gaussianPDFReal 0 1 (stdNormalQuantile p) ^ 2) p := by
  have hφ : gaussianPDFReal 0 1 (stdNormalQuantile p) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 (stdNormalQuantile p) one_ne_zero).ne'
  refine ((hasDerivAt_gaussianPDFReal_stdNormalQuantile hp).inv hφ).congr_deriv ?_
  rw [neg_neg]

/-- `ProbabilityTheory.stdNormalQuantile` tends to `-∞` as `p → 0⁺`. -/
theorem tendsto_stdNormalQuantile_nhdsGT_zero :
    Tendsto stdNormalQuantile (𝓝[>] 0) atBot := by
  rw [← EReal.tendsto_coe_nhds_bot_iff]
  simpa only [stdNormalQuantile_eq_quantile, one_ne_zero, ↓reduceIte] using
    TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsGT_zero 0 1

/-- `ProbabilityTheory.stdNormalQuantile` tends to `+∞` as `p → 1⁻`. -/
theorem tendsto_stdNormalQuantile_nhdsLT_one :
    Tendsto stdNormalQuantile (𝓝[<] 1) atTop := by
  rw [← EReal.tendsto_coe_nhds_top_iff]
  simpa only [stdNormalQuantile_eq_quantile, one_ne_zero, ↓reduceIte] using
    TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsLT_one 0 1

/-- Applying `ProbabilityTheory.stdNormalQuantile` to `ProbabilityTheory.gaussianQ x` yields `-x`.
-/
@[grind =]
theorem stdNormalQuantile_gaussianQ (x : ℝ) : stdNormalQuantile (gaussianQ x) = -x := by
  rw [gaussianQ_eq_cdf_neg, stdNormalQuantile_cdf_gaussianReal]

end QuantileCalculus

/-! ### Mills' ratio asymptotic comparison lemmas -/

section MillsRatioAsymptotics

/-- For every `γ > 1` and `c > 0`, eventually `gaussianQ (γ * x) ≤ c * gaussianQ x` as
`x → +∞`. -/
theorem eventually_gaussianQ_mul_le_of_one_lt {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c) :
    ∀ᶠ x in Filter.atTop, gaussianQ (γ * x) ≤ c * gaussianQ x := by
  set a : ℝ := (γ ^ 2 - 1) / 2
  have ha : 0 < a := by dsimp [a]; nlinarith
  refine eventually_atTop.2 ⟨max 1 (Real.sqrt (2 / (c * a))), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsq : 2 / (c * a) ≤ x ^ 2 := by
    have hsqrt : Real.sqrt (2 / (c * a)) ≤ x := (le_max_right _ _).trans hx
    calc 2 / (c * a) = (Real.sqrt (2 / (c * a))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ x ^ 2 := by gcongr
  have hax2_pos : 0 < a * x ^ 2 := mul_pos ha (sq_pos_of_pos hx_pos)
  have hexp_le : Real.exp (-(a * x ^ 2)) ≤ c / 2 := by
    have hexp_inv : Real.exp (-(a * x ^ 2)) ≤ (a * x ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hax2_pos (by linarith [Real.add_one_le_exp (a * x ^ 2)])
    have ha_inv : (a * x ^ 2)⁻¹ ≤ c / 2 := by
      rw [inv_le_iff_one_le_mul₀ hax2_pos]
      linarith [(div_le_iff₀ (mul_pos hc ha)).mp hsq]
    exact hexp_inv.trans ha_inv
  have hratio : (γ * x)⁻¹ * Real.exp (-(a * x ^ 2)) ≤ c * (x / (x ^ 2 + 1)) := by
    have h1 : (γ * x)⁻¹ * Real.exp (-(a * x ^ 2)) ≤ x⁻¹ * (c / 2) :=
      mul_le_mul (inv_anti₀ hx_pos (by nlinarith)) hexp_le (Real.exp_nonneg _)
        (inv_nonneg.mpr hx_pos.le)
    have h2 : 1 / (2 * x) ≤ x / (x ^ 2 + 1) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    calc (γ * x)⁻¹ * Real.exp (-(a * x ^ 2)) ≤ c * (1 / (2 * x)) := by
          linarith [show x⁻¹ * (c / 2) = c * (1 / (2 * x)) by ring]
      _ ≤ c * (x / (x ^ 2 + 1)) := mul_le_mul_of_nonneg_left h2 hc.le
  have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hφ_ratio : gaussianPDFReal 0 1 (γ * x) =
      Real.exp (-(a * x ^ 2)) * gaussianPDFReal 0 1 x := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -((γ * x) ^ 2 / 2) = -(a * x ^ 2) + -(x ^ 2 / 2) by dsimp [a]; ring, Real.exp_add]
    ring
  calc gaussianQ (γ * x)
      ≤ (γ * x)⁻¹ * gaussianPDFReal 0 1 (γ * x) := by
        rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
        exact mul_le_mul_of_nonneg_right
          (millsRatio_lt_inv (mul_pos (zero_lt_one.trans hγ) hx_pos)).le
          (gaussianPDFReal_nonneg 0 1 (γ * x))
    _ = ((γ * x)⁻¹ * Real.exp (-(a * x ^ 2))) * gaussianPDFReal 0 1 x := by rw [hφ_ratio]; ring
    _ ≤ (c * (x / (x ^ 2 + 1))) * gaussianPDFReal 0 1 x :=
        mul_le_mul_of_nonneg_right hratio hφ_pos.le
    _ ≤ c * gaussianQ x := by
        rw [mul_assoc, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (div_add_one_lt_millsRatio x).le hφ_pos.le) hc.le

/-- For every `p ∈ Set.Ioo 0 1` and `δ > 0`, eventually
`-(1 + δ) * x ≤ stdNormalQuantile (p * gaussianQ x)` as `x → +∞`. -/
theorem eventually_stdNormalQuantile_mul_gaussianQ_ge {p δ : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hδ : 0 < δ) :
    ∀ᶠ x in Filter.atTop, -(1 + δ) * x ≤ stdNormalQuantile (p * gaussianQ x) := by
  filter_upwards [eventually_gaussianQ_mul_le_of_one_lt (by linarith : 1 < 1 + δ) hp.1] with x hx
  have hq1 : gaussianQ ((1 + δ) * x) ∈ Set.Ioo 0 1 :=
    ⟨gaussianQ_pos _, gaussianQ_lt_one _⟩
  have hq2 : p * gaussianQ x ∈ Set.Ioo 0 1 :=
    ⟨mul_pos hp.1 (gaussianQ_pos _), by nlinarith [hp.2, gaussianQ_pos x, gaussianQ_lt_one x]⟩
  have hle := strictMonoOn_stdNormalQuantile.monotoneOn hq1 hq2 hx
  simpa only [stdNormalQuantile_gaussianQ, neg_mul] using hle

end MillsRatioAsymptotics

/-! ### Isotropic Gaussian heat flow and backward heat equation -/

section GaussianHeatFlow

/-- Isotropic Gaussian heat flow `(P_{1-t} f)(x) = 𝔼[f(x + √(1 - t) • Z)]` for
`Z ∼ stdGaussian (EuclideanSpace ℝ (Fin d))`. The intended time domain is `t ∈ [0, 1]`. -/
def gaussianHeatFlow {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, f (x + Real.sqrt (1 - t) • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Defining expectation formula for `PaperLib.ProbabilityTheory.gaussianHeatFlow`. -/
theorem gaussianHeatFlow_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlow f t x =
      ∫ z, f (x + Real.sqrt (1 - t) • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- At terminal time `t = 1`, `PaperLib.ProbabilityTheory.gaussianHeatFlow` reduces to `f x`. -/
@[simp, grind =]
theorem gaussianHeatFlow_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gaussianHeatFlow f 1 x = f x := by
  simp [gaussianHeatFlow_def]

/-- At initial time `t = 0`, `PaperLib.ProbabilityTheory.gaussianHeatFlow` equals the unit-variance
Gaussian convolution `∫ z, f (x + z) ∂(stdGaussian _)`. -/
@[simp, grind =]
theorem gaussianHeatFlow_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlow f 0 x = ∫ z, f (x + z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simp [gaussianHeatFlow_def]

/-- `PaperLib.ProbabilityTheory.gaussianHeatFlow` preserves constant functions. -/
@[simp]
theorem gaussianHeatFlow_const {d : ℕ} (c t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlow (fun _ ↦ c) t x = c := by
  simp [gaussianHeatFlow_def]

private lemma norm_le_one_of_mem_Ioo {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) (y : EuclideanSpace ℝ (Fin d)) : ‖f y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (hf_rng y).1]
  exact (hf_rng y).2.le

private lemma integrable_gaussianHeatFlow_integrand {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ f (x + Real.sqrt (1 - t) • z))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  Integrable.of_bound (hf_cont.comp (by fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ norm_le_one_of_mem_Ioo hf_rng _)

/-- Joint continuity of `PaperLib.ProbabilityTheory.gaussianHeatFlow` on
`ℝ × EuclideanSpace ℝ (Fin d)` when `f` is continuous and `(0, 1)`-valued. -/
theorem continuous_gaussianHeatFlow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gaussianHeatFlow f p.1 p.2) := by
  simp_rw [funext (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gaussianHeatFlow_def f p.1 p.2)]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) (fun p ↦ ?_)
    (fun p ↦ ae_of_all _ fun z ↦ norm_le_one_of_mem_Ioo hf_rng _) (integrable_const 1)
    (ae_of_all _ fun z ↦ hf_cont.comp ?_)
  · exact (hf_cont.comp (by fun_prop)).aestronglyMeasurable
  · exact continuous_snd.add
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).smul continuous_const)

/-- Joint continuity of `PaperLib.ProbabilityTheory.gaussianHeatFlow` on
`Set.Icc 0 1 ×ˢ Set.univ`. -/
theorem continuousOn_gaussianHeatFlow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gaussianHeatFlow f p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.univ) :=
  (continuous_gaussianHeatFlow hf_cont hf_rng).continuousOn

private lemma integral_pos_of_continuous_pos_stdGaussian {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_pos : ∀ z, 0 < g z)
    (hg_int : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    0 < ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hsupp : Function.support g = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (hg_pos z).ne'
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hg_pos z).le) hg_int, hsupp]
  have h0_mem :
      (0 : EuclideanSpace ℝ (Fin d)) ∈ (stdGaussian (EuclideanSpace ℝ (Fin d))).support := by
    rw [TauCeti.Probability.support_stdGaussian]
    trivial
  exact (Measure.mem_support_iff_forall _).mp h0_mem Set.univ Filter.univ_mem

/-- Strict positivity of `PaperLib.ProbabilityTheory.gaussianHeatFlow` for continuous
`(0, 1)`-valued `f`. -/
theorem gaussianHeatFlow_pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gaussianHeatFlow f t x := by
  rw [gaussianHeatFlow_def]
  exact integral_pos_of_continuous_pos_stdGaussian (fun z ↦ (hf_rng _).1)
    (integrable_gaussianHeatFlow_integrand hf_cont hf_rng t x)

/-- Strict upper bound `gaussianHeatFlow f t x < 1` for continuous `(0, 1)`-valued `f`. -/
theorem gaussianHeatFlow_lt_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gaussianHeatFlow f t x < 1 := by
  have hpos : 0 < ∫ z, (1 - f (x + Real.sqrt (1 - t) • z))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integral_pos_of_continuous_pos_stdGaussian (fun z ↦ sub_pos.mpr (hf_rng _).2)
      ((integrable_const 1).sub (integrable_gaussianHeatFlow_integrand hf_cont hf_rng t x))
  rw [integral_sub (integrable_const 1) (integrable_gaussianHeatFlow_integrand hf_cont hf_rng t x),
    integral_const, probReal_univ, one_smul, ← gaussianHeatFlow_def] at hpos
  linarith

private lemma posDef_smul_one {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [Matrix.smul_one_eq_diagonal]
  exact Matrix.PosDef.diagonal fun _ ↦ hσ

private lemma integral_stdGaussian_add_sqrt_eq_integral_density {d : ℕ} {t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    ∫ z, g (x + Real.sqrt (1 - t) • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ y, g y * TauCeti.Probability.multivariateGaussianPDFReal x ((1 - t) • 1) y := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun z ↦ x + Real.sqrt (1 - t) • z) =
      multivariateGaussian x ((1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [← multivariateGaussian_zero_one,
      TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one x
        (Real.sqrt (1 - t)),
      smul_zero, add_zero, Real.sq_sqrt h1mt.le]
  rw [← integral_map (by fun_prop) (by rw [hmap]; exact hg.aestronglyMeasurable), hmap,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one h1mt) x,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF x ((1 - t) • 1))
      (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]

/-- Density-integral representation of `PaperLib.ProbabilityTheory.gaussianHeatFlow` for `t < 1`. -/
theorem gaussianHeatFlow_eq_integral_density {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlow f t x =
      ∫ y, f y * TauCeti.Probability.multivariateGaussianPDFReal x ((1 - t) • 1) y := by
  rw [gaussianHeatFlow_def]
  exact integral_stdGaussian_add_sqrt_eq_integral_density ht x hf_cont

/-- Time partial derivative `∂_t (gaussianHeatFlow f t x)` for `t < 1`. -/
def gaussianHeatFlowTimeDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, f (x + Real.sqrt (1 - t) • z) * (((d : ℝ) - ‖z‖ ^ 2) / (2 * (1 - t)))
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Defining Gaussian expectation formula for
`PaperLib.ProbabilityTheory.gaussianHeatFlowTimeDeriv`. -/
theorem gaussianHeatFlowTimeDeriv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlowTimeDeriv f t x =
      ∫ z, f (x + Real.sqrt (1 - t) • z) * (((d : ℝ) - ‖z‖ ^ 2) / (2 * (1 - t)))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- `i`-th spatial partial derivative `∂_{x_i} (gaussianHeatFlow f t x)` for `t < 1`. -/
def gaussianHeatFlowCoordDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, f (x + Real.sqrt (1 - t) • z) * (z i / Real.sqrt (1 - t))
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Defining Gaussian expectation formula for
`PaperLib.ProbabilityTheory.gaussianHeatFlowCoordDeriv`. -/
theorem gaussianHeatFlowCoordDeriv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlowCoordDeriv f i t x =
      ∫ z, f (x + Real.sqrt (1 - t) • z) * (z i / Real.sqrt (1 - t))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- `i`-th pure second spatial partial derivative `∂_{x_i x_i} (gaussianHeatFlow f t x)` for
`t < 1`. -/
def gaussianHeatFlowCoordSecondDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, f (x + Real.sqrt (1 - t) • z) * ((z i ^ 2 - 1) / (1 - t))
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Defining Gaussian expectation formula for
`PaperLib.ProbabilityTheory.gaussianHeatFlowCoordSecondDeriv`. -/
theorem gaussianHeatFlowCoordSecondDeriv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlowCoordSecondDeriv f i t x =
      ∫ z, f (x + Real.sqrt (1 - t) • z) * ((z i ^ 2 - 1) / (1 - t))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rfl

private lemma integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simpa only [id_eq] using
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).integrable_norm_pow
      (by norm_num)

private lemma integrable_norm_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm

private lemma integrable_coord_sq_stdGaussian {d : ℕ} (i : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (integrable_norm_sq_stdGaussian d).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : |z i| ^ 2 ≤ ‖z‖ ^ 2 :=
    sq_le_sq₀ (abs_nonneg _) (norm_nonneg z) |>.mpr (by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i)
  simpa only [sq_abs] using h1

private lemma integrable_abs_sub_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ |(d : ℝ) - ‖z‖ ^ 2|)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine ((integrable_const (d : ℝ)).add (integrable_norm_sq_stdGaussian d)).mono'
    (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  change ‖|(d : ℝ) - ‖z‖ ^ 2|‖ ≤ (d : ℝ) + ‖z‖ ^ 2
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (sq_nonneg _)])

private lemma integrable_abs_coord_sq_sub_one_stdGaussian {d : ℕ} (i : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ |z i ^ 2 - 1|)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine ((integrable_coord_sq_stdGaussian i).add (integrable_const 1)).mono'
    (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  change ‖|z i ^ 2 - 1|‖ ≤ z i ^ 2 + 1
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_one])

private lemma abs_coord_sub_le_one_add_norm_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : |y i - x i| ≤ 1 + ‖y - x‖ ^ 2 := by
  have h1 : |y i - x i| ≤ ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
  nlinarith [sq_nonneg (‖y - x‖ - 1 / 2)]

private lemma integrable_mul_of_mem_Ioo {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_int : Integrable g volume) :
    Integrable (fun y ↦ f y * g y) volume :=
  hg_int.norm.mono' (hf_cont.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (norm_le_one_of_mem_Ioo hf_rng y))

/-- Density-integral formula for `PaperLib.ProbabilityTheory.gaussianHeatFlowTimeDeriv` at
`t < 1`. -/
theorem gaussianHeatFlowTimeDeriv_eq_integral_density {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlowTimeDeriv f t x =
      ∫ y, f y * (((d : ℝ) / (2 * (1 - t)) - ‖y - x‖ ^ 2 / (2 * (1 - t) ^ 2)) *
        TauCeti.Probability.multivariateGaussianPDFReal x ((1 - t) • 1) y) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ f y * ((d : ℝ) / (2 * (1 - t)) - ‖y - x‖ ^ 2 / (2 * (1 - t) ^ 2))
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hbridge := integral_stdGaussian_add_sqrt_eq_integral_density ht x hg_cont
  have hlhs : gaussianHeatFlowTimeDeriv f t x =
      ∫ z, g (x + Real.sqrt (1 - t) • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [gaussianHeatFlowTimeDeriv_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [g]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt h1mt.le]
    congr 1
    field_simp [h1mt.ne']
  rw [hlhs, hbridge]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [g]
  ring

/-- Density-integral formula for `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordDeriv` at
`t < 1`. -/
theorem gaussianHeatFlowCoordDeriv_eq_integral_density {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (i : Fin d) {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlowCoordDeriv f i t x =
      ∫ y, f y * (((y i - x i) / (1 - t)) *
        TauCeti.Probability.multivariateGaussianPDFReal x ((1 - t) • 1) y) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht
  have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y * ((y i - x i) / (1 - t))
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hbridge := integral_stdGaussian_add_sqrt_eq_integral_density ht x hg_cont
  have hlhs : gaussianHeatFlowCoordDeriv f i t x =
      ∫ z, g (x + Real.sqrt (1 - t) • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [gaussianHeatFlowCoordDeriv_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [g]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    congr 1
    rw [div_eq_div_iff hsq_pos.ne' h1mt.ne', mul_comm (Real.sqrt (1 - t)), mul_assoc, ← sq,
      Real.sq_sqrt h1mt.le]
  rw [hlhs, hbridge]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [g]
  ring

/-- Density-integral formula for `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordSecondDeriv` at
`t < 1`. -/
theorem gaussianHeatFlowCoordSecondDeriv_eq_integral_density {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (i : Fin d) {t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlowCoordSecondDeriv f i t x =
      ∫ y, f y * (((y i - x i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t)) *
        TauCeti.Probability.multivariateGaussianPDFReal x ((1 - t) • 1) y) := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ f y * ((y i - x i) ^ 2 / (1 - t) ^ 2 - 1 / (1 - t))
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hbridge := integral_stdGaussian_add_sqrt_eq_integral_density ht x hg_cont
  have hlhs : gaussianHeatFlowCoordSecondDeriv f i t x =
      ∫ z, g (x + Real.sqrt (1 - t) • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [gaussianHeatFlowCoordSecondDeriv_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [g]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_pow,
      Real.sq_sqrt h1mt.le]
    congr 1
    field_simp [h1mt.ne']
  rw [hlhs, hbridge]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [g]
  ring

private lemma multivariateGaussianPDFReal_smul_one {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal x (σ • 1) y =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * σ ^ (-(d : ℝ) / 2) *
        Real.exp (-‖y - x‖ ^ 2 / (2 * σ)) := by
  have hinv : (σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = σ⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    by_cases hij : i = j <;> simp [Matrix.mul_apply, Matrix.one_apply, hij, hσ.ne']
  have hlin : (σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (y - x) = σ⁻¹ • (y - x) := by
    ext j
    simp
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Real.rpow_natCast σ d,
    ← Real.rpow_mul hσ.le, show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring, hinv, hlin,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  congr 2
  field_simp [hσ.ne']

private lemma integrable_quad_mul_multivariateGaussianPDFReal {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    Integrable (fun y ↦ (A + B * ‖y - x‖ ^ 2) *
      TauCeti.Probability.multivariateGaussianPDFReal x (σ • 1) y) volume := by
  have hmem : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) 2
      (multivariateGaussian x (σ • 1)) :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian x (σ • 1))).sub (memLp_const x)
  have hsq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖ ^ 2)
      (multivariateGaussian x (σ • 1)) := by
    simpa using hmem.integrable_norm_pow (by norm_num)
  have hg : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ A + B * ‖y - x‖ ^ 2)
      (multivariateGaussian x (σ • 1)) :=
    (integrable_const A).add (hsq.const_mul B)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one hσ) x,
    integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_multivariateGaussianPDF x (σ • 1))
      (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)] at hg
  refine hg.congr (ae_of_all _ fun y ↦ ?_)
  simp only [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]

private lemma integrable_const_mul_multivariateGaussianPDFReal {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal x (σ • 1) y) volume := by
  simpa using integrable_quad_mul_multivariateGaussianPDFReal hσ x 1 0

private lemma multivariateGaussianPDFReal_time_le {d : ℕ} {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀)
    (h1 : τ₀ / 2 ≤ τ) (h2 : τ ≤ 2 * τ₀) (x y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y ≤
      ((τ₀ / 2) ^ (-(d : ℝ) / 2) / (2 * τ₀) ^ (-(d : ℝ) / 2)) *
        TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ₀) • 1) y := by
  have hτ : 0 < τ := lt_of_lt_of_le (half_pos hτ₀) h1
  have h2τ₀ : 0 < 2 * τ₀ := by positivity
  rw [multivariateGaussianPDFReal_smul_one hτ, multivariateGaussianPDFReal_smul_one h2τ₀]
  have hpow_le : τ ^ (-(d : ℝ) / 2) ≤ (τ₀ / 2) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (half_pos hτ₀) h1
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hexp_le : Real.exp (-‖y - x‖ ^ 2 / (2 * τ)) ≤ Real.exp (-‖y - x‖ ^ 2 / (2 * (2 * τ₀))) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hπ_nn : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  have h2pow_pos : (0 : ℝ) < (2 * τ₀) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos h2τ₀ _
  calc
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) * Real.exp (-‖y - x‖ ^ 2 / (2 * τ))
        ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * (τ₀ / 2) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖y - x‖ ^ 2 / (2 * (2 * τ₀))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hπ_nn) hexp_le (Real.exp_nonneg _)
            (by positivity)
    _ = ((τ₀ / 2) ^ (-(d : ℝ) / 2) / (2 * τ₀) ^ (-(d : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * τ₀) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖y - x‖ ^ 2 / (2 * (2 * τ₀)))) := by
          field_simp [h2pow_pos.ne']

private lemma multivariateGaussianPDFReal_space_le {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {x x' : EuclideanSpace ℝ (Fin d)} (hx' : x' ∈ Metric.ball x 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal x' (τ • 1) y ≤
      ((τ ^ (-(d : ℝ) / 2) / (2 * τ) ^ (-(d : ℝ) / 2)) * Real.exp (1 / (2 * τ))) *
        TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ) • 1) y := by
  have h2τ : 0 < 2 * τ := by positivity
  have hball : ‖x' - x‖ ≤ 1 := by
    have h1 := Metric.mem_ball.1 hx'
    rw [dist_eq_norm] at h1
    exact h1.le
  have hnorm_sq : ‖y - x‖ ^ 2 ≤ 2 * ‖y - x'‖ ^ 2 + 2 := by
    have htri : ‖y - x‖ ≤ ‖y - x'‖ + ‖x' - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x') (x' - x)
    have h1 : ‖y - x‖ ≤ ‖y - x'‖ + 1 := calc
      ‖y - x‖ ≤ ‖y - x'‖ + ‖x' - x‖ := htri
      _ ≤ ‖y - x'‖ + 1 := by gcongr
    nlinarith [h1, norm_nonneg (y - x), norm_nonneg (y - x'), sq_nonneg (‖y - x'‖ - 1)]
  have hexp_le : Real.exp (-‖y - x'‖ ^ 2 / (2 * τ)) ≤
      Real.exp (1 / (2 * τ)) * Real.exp (-‖y - x‖ ^ 2 / (2 * (2 * τ))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [← sub_nonneg]
    field_simp [hτ.ne']
    linarith [hnorm_sq]
  have h2pow_pos : (0 : ℝ) < (2 * τ) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos h2τ _
  rw [multivariateGaussianPDFReal_smul_one hτ, multivariateGaussianPDFReal_smul_one h2τ]
  calc
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) * Real.exp (-‖y - x'‖ ^ 2 / (2 * τ))
        ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) *
            (Real.exp (1 / (2 * τ)) * Real.exp (-‖y - x‖ ^ 2 / (2 * (2 * τ)))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ((τ ^ (-(d : ℝ) / 2) / (2 * τ) ^ (-(d : ℝ) / 2)) * Real.exp (1 / (2 * τ))) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * τ) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖y - x‖ ^ 2 / (2 * (2 * τ)))) := by
          field_simp [h2pow_pos.ne']

private lemma hasDerivAt_multivariateGaussianPDFReal_time {d : ℕ} {t : ℝ} (ht : t < 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ TauCeti.Probability.multivariateGaussianPDFReal x ((1 - s) • 1) y)
      (((d : ℝ) / (2 * (1 - t)) - ‖y - x‖ ^ 2 / (2 * (1 - t) ^ 2)) *
        TauCeti.Probability.multivariateGaussianPDFReal x ((1 - t) • 1) y) t := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht
  let k : ℝ → ℝ := fun s ↦
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 - s) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * (1 - s)))
  have heq : (fun s : ℝ ↦ TauCeti.Probability.multivariateGaussianPDFReal x ((1 - s) • 1) y) =ᶠ[𝓝 t]
      k := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact multivariateGaussianPDFReal_smul_one (sub_pos.mpr hs) x y
  have hs_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (-(d : ℝ) / 2))
      ((-1) * (-(d : ℝ) / 2) * (1 - t) ^ (-(d : ℝ) / 2 - 1)) t :=
    hs_sub.rpow_const (Or.inl h1mt.ne')
  have hinv : HasDerivAt (fun s : ℝ ↦ (2 * (1 - s))⁻¹)
      (-(2 * (-1)) / (2 * (1 - t)) ^ 2) t :=
    (hs_sub.const_mul 2).inv (by positivity : 2 * (1 - t) ≠ 0)
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ -‖y - x‖ ^ 2 / (2 * (1 - s)))
      (-‖y - x‖ ^ 2 * (-(2 * (-1)) / (2 * (1 - t)) ^ 2)) t := by
    simpa only [div_eq_mul_inv] using hinv.const_mul (-‖y - x‖ ^ 2)
  refine ((hrpow.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).mul
    hexp_arg.exp |>.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [multivariateGaussianPDFReal_smul_one h1mt, Real.rpow_sub_one h1mt.ne']
  field_simp [h1mt.ne']
  ring

/-- Time differentiation under the integral sign for
`PaperLib.ProbabilityTheory.gaussianHeatFlow` at `t < 1`. -/
theorem hasDerivAt_gaussianHeatFlow_time {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) {t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ gaussianHeatFlow f s x) (gaussianHeatFlowTimeDeriv f t x) t := by
  let τ₀ : ℝ := 1 - t
  have hτ₀ : 0 < τ₀ := sub_pos.mpr ht
  let s_set : Set ℝ := Set.Ioo (1 - 2 * τ₀) (1 - τ₀ / 2)
  have hs_nhds : s_set ∈ 𝓝 t := Ioo_mem_nhds (by dsimp [τ₀]; linarith) (by dsimp [τ₀]; linarith)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s y ↦ f y * TauCeti.Probability.multivariateGaussianPDFReal x ((1 - s) • 1) y
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦
    f y * (((d : ℝ) / (2 * (1 - s)) - ‖y - x‖ ^ 2 / (2 * (1 - s) ^ 2)) *
      TauCeti.Probability.multivariateGaussianPDFReal x ((1 - s) • 1) y)
  let C : ℝ := (τ₀ / 2) ^ (-(d : ℝ) / 2) / (2 * τ₀) ^ (-(d : ℝ) / 2)
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (C * ((d : ℝ) / τ₀) + C * (2 / τ₀ ^ 2) * ‖y - x‖ ^ 2) *
      TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ₀) • 1) y
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦
      (hf_cont.aestronglyMeasurable).mul
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal x
          ((1 - s) • 1)).aestronglyMeasurable
  have hF_int : Integrable (F t) volume :=
    integrable_mul_of_mem_Ioo hf_cont hf_rng
      (integrable_const_mul_multivariateGaussianPDFReal hτ₀ x)
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (hf_cont.aestronglyMeasurable).mul (Measurable.aestronglyMeasurable (by fun_prop))
  have h_bound : ∀ᵐ y ∂volume, ∀ s ∈ s_set, ‖F' s y‖ ≤ bound y := by
    refine ae_of_all _ fun y s hs ↦ ?_
    have hs1 : τ₀ / 2 ≤ 1 - s := by linarith [hs.2]
    have hs2 : 1 - s ≤ 2 * τ₀ := by linarith [hs.1]
    have h1ms : 0 < 1 - s := lt_of_lt_of_le (half_pos hτ₀) hs1
    have hpdf_le := multivariateGaussianPDFReal_time_le hτ₀ hs1 hs2 x y
    have hpoly : |(d : ℝ) / (2 * (1 - s)) - ‖y - x‖ ^ 2 / (2 * (1 - s) ^ 2)| ≤
        (d : ℝ) / τ₀ + 2 / τ₀ ^ 2 * ‖y - x‖ ^ 2 := by
      have htri : |(d : ℝ) / (2 * (1 - s)) - ‖y - x‖ ^ 2 / (2 * (1 - s) ^ 2)| ≤
          (d : ℝ) / (2 * (1 - s)) + ‖y - x‖ ^ 2 / (2 * (1 - s) ^ 2) := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have h1 : (d : ℝ) / (2 * (1 - s)) ≤ (d : ℝ) / τ₀ :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg d) hτ₀ (by linarith)
      have h2 : ‖y - x‖ ^ 2 / (2 * (1 - s) ^ 2) ≤ 2 / τ₀ ^ 2 * ‖y - x‖ ^ 2 := by
        calc
          ‖y - x‖ ^ 2 / (2 * (1 - s) ^ 2) ≤ ‖y - x‖ ^ 2 / (2 * (τ₀ / 2) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
          _ = 2 / τ₀ ^ 2 * ‖y - x‖ ^ 2 := by field_simp [hτ₀.ne']
      linarith
    have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg x ((1 - s) • 1) y
    have hf_le : |f y| ≤ 1 := by simpa [Real.norm_eq_abs] using norm_le_one_of_mem_Ioo hf_rng y
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpdf_nn]
    have hprod := mul_le_mul hpoly hpdf_le hpdf_nn (by positivity)
    calc
      |f y| * (|(d : ℝ) / (2 * (1 - s)) - ‖y - x‖ ^ 2 / (2 * (1 - s) ^ 2)| *
          TauCeti.Probability.multivariateGaussianPDFReal x ((1 - s) • 1) y)
          ≤ 1 * (|(d : ℝ) / (2 * (1 - s)) - ‖y - x‖ ^ 2 / (2 * (1 - s) ^ 2)| *
            TauCeti.Probability.multivariateGaussianPDFReal x ((1 - s) • 1) y) :=
            mul_le_mul_of_nonneg_right hf_le (by positivity)
      _ ≤ 1 * (((d : ℝ) / τ₀ + 2 / τ₀ ^ 2 * ‖y - x‖ ^ 2) *
            (C * TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ₀) • 1) y)) :=
            mul_le_mul_of_nonneg_left hprod zero_le_one
      _ = (C * ((d : ℝ) / τ₀) + C * (2 / τ₀ ^ 2) * ‖y - x‖ ^ 2) *
            TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ₀) • 1) y := by
            ring
  have h_diff : ∀ᵐ y ∂volume, ∀ s ∈ s_set, HasDerivAt (F · y) (F' s y) s :=
    ae_of_all _ fun y s hs ↦
      (hasDerivAt_multivariateGaussianPDFReal_time (by linarith [hs.2] : s < 1) x y).const_mul (f y)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound (integrable_quad_mul_multivariateGaussianPDFReal (by positivity) x _ _) h_diff
  rw [← gaussianHeatFlowTimeDeriv_eq_integral_density hf_cont ht x] at hres
  refine hres.2.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact gaussianHeatFlow_eq_integral_density hf_cont hs x

private lemma hasFDerivAt_multivariateGaussianPDFReal_space {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.Probability.multivariateGaussianPDFReal x' (τ • 1) y)
      ((τ⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y) •
        innerSL ℝ (y - x)) x := by
  have hfun : (fun x' : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.Probability.multivariateGaussianPDFReal x' (τ • 1) y) =
      fun x' ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) *
        Real.exp (-‖y - x'‖ ^ 2 / (2 * τ)) :=
    funext fun x' ↦ multivariateGaussianPDFReal_smul_one hτ x' y
  rw [hfun]
  have hsub : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ y - x')
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    simpa using (hasFDerivAt_id x).const_sub y
  have hnsq := hsub.norm_sq
  have harg : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ -‖y - x'‖ ^ 2 / (2 * τ))
      ((-(2 * τ)⁻¹) • (2 • (innerSL ℝ (y - x)).comp
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x := by
    convert hnsq.const_smul (-(2 * τ)⁻¹) using 1
    ext x'
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hexp := (harg.exp.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2)))
  refine hexp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_neg_right, smul_eq_mul]
  rw [multivariateGaussianPDFReal_smul_one hτ]
  field_simp [hτ.ne']
  ring

/-- Spatial Fréchet differentiation under the integral sign for
`PaperLib.ProbabilityTheory.gaussianHeatFlow` at `t < 1`. -/
theorem hasFDerivAt_gaussianHeatFlow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) {t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussianHeatFlow f t)
      (∑ i : Fin d, gaussianHeatFlowCoordDeriv f i t x • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  let τ : ℝ := 1 - t
  have hτ : 0 < τ := sub_pos.mpr ht
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x' y ↦ f y * TauCeti.Probability.multivariateGaussianPDFReal x' (τ • 1) y
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun x' y ↦
    (f y * (τ⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal x' (τ • 1) y)) •
      innerSL ℝ (y - x')
  let C : ℝ := (τ ^ (-(d : ℝ) / 2) / (2 * τ) ^ (-(d : ℝ) / 2)) * Real.exp (1 / (2 * τ))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ((2 * C / τ) + (C / τ) * ‖y - x‖ ^ 2) *
      TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ) • 1) y
  have hF_meas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable (F x') volume :=
    Eventually.of_forall fun x' ↦
      (hf_cont.aestronglyMeasurable).mul
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal x'
          (τ • 1)).aestronglyMeasurable
  have hF_int : Integrable (F x) volume :=
    integrable_mul_of_mem_Ioo hf_cont hf_rng (integrable_const_mul_multivariateGaussianPDFReal hτ x)
  have hF'_cont : Continuous (fun y ↦ F' x y) := by
    have hpdf :
        Continuous (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y) := by
      rw [show (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y) =
          fun y ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) *
            Real.exp (-‖y - x‖ ^ 2 / (2 * τ)) from
          funext fun y ↦ multivariateGaussianPDFReal_smul_one hτ x y]
      fun_prop
    refine Continuous.smul (hf_cont.mul (continuous_const.mul hpdf)) ?_
    exact (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp
      (continuous_id.sub continuous_const)
  have h_bound : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1, ‖F' x' y‖ ≤ bound y := by
    refine ae_of_all _ fun y x' hx' ↦ ?_
    have hpdf_le := multivariateGaussianPDFReal_space_le hτ hx' y
    have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg x' (τ • 1) y
    have hball : ‖x - x'‖ ≤ 1 := by
      have h1 := Metric.mem_ball.1 hx'
      rw [dist_comm, dist_eq_norm] at h1
      exact h1.le
    have hnorm_y : ‖y - x'‖ ≤ ‖y - x‖ + 1 := calc
      ‖y - x'‖ ≤ ‖y - x‖ + ‖x - x'‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - x')
      _ ≤ ‖y - x‖ + 1 := by gcongr
    have hnorm_sq_bound : ‖y - x'‖ ≤ 2 + ‖y - x‖ ^ 2 := by
      have : ‖y - x‖ ≤ 1 + ‖y - x‖ ^ 2 := by nlinarith [sq_nonneg (‖y - x‖ - 1 / 2)]
      linarith
    have hf_le : |f y| ≤ 1 := by simpa [Real.norm_eq_abs] using norm_le_one_of_mem_Ioo hf_rng y
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    dsimp only [F', bound]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hτ.le),
      abs_of_nonneg hpdf_nn, innerSL_apply_norm]
    have h1 : |f y| * (τ⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal x' (τ • 1) y) *
        ‖y - x'‖ ≤
        1 * (τ⁻¹ * (C * TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ) • 1) y)) *
          (2 + ‖y - x‖ ^ 2) :=
      mul_le_mul (mul_le_mul hf_le (mul_le_mul_of_nonneg_left hpdf_le (inv_nonneg.mpr hτ.le))
        (by positivity) zero_le_one) hnorm_sq_bound (norm_nonneg _)
        (mul_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr hτ.le)
          (mul_nonneg hC_nn (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _))))
    exact h1.trans_eq (by ring)
  have h_diff : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1, HasFDerivAt (F · y) (F' x' y) x' :=
    ae_of_all _ fun y x' _ ↦
      ((hasFDerivAt_multivariateGaussianPDFReal_space hτ x' y).const_smul (f y)).congr_fderiv
        (by ext v; simp [F', smul_smul, mul_assoc])
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
    hF_meas hF_int hF'_cont.aestronglyMeasurable h_bound
    (integrable_quad_mul_multivariateGaussianPDFReal (by positivity) x _ _) h_diff
  have hF'_int : Integrable (F' x) volume :=
    (integrable_quad_mul_multivariateGaussianPDFReal (by positivity) x _ _).mono'
      hF'_cont.aestronglyMeasurable
      (h_bound.mono fun y hy ↦ hy x (Metric.mem_ball_self zero_lt_one))
  have hfg : (fun x' ↦ ∫ y, F x' y) = gaussianHeatFlow f t := by
    ext x'
    exact (gaussianHeatFlow_eq_integral_density hf_cont ht x').symm
  rw [hfg] at hres
  refine hres.congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.integral_apply hF'_int v, FunLike.coe_sum, Finset.sum_apply]
  have hsum_v : (∑ i : Fin d, (gaussianHeatFlowCoordDeriv f i t x •
      EuclideanSpace.proj (𝕜 := ℝ) i) v) =
      ∑ i : Fin d, gaussianHeatFlowCoordDeriv f i t x * v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hsum_v]
  simp_rw [gaussianHeatFlowCoordDeriv_eq_integral_density hf_cont _ ht x]
  have hint_i (i : Fin d) : Integrable (fun y ↦ v i * (f y * (((y i - x i) / τ) *
      TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y))) volume := by
    refine ((integrable_quad_mul_multivariateGaussianPDFReal hτ x 1 1).const_mul (|v i| / τ)).mono'
      (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg x (τ • 1) y
    have hf_le : |f y| ≤ 1 := by simpa [Real.norm_eq_abs] using norm_le_one_of_mem_Ioo hf_rng y
    have hcoord_le := abs_coord_sub_le_one_add_norm_sq x y i
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hτ,
      abs_of_nonneg hpdf_nn]
    calc
      |v i| * (|f y| * (|y i - x i| / τ *
            TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y))
          ≤ |v i| * (1 * ((1 + ‖y - x‖ ^ 2) / τ *
            TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y)) := by gcongr
      _ = |v i| / τ * ((1 + 1 * ‖y - x‖ ^ 2) *
            TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y) := by ring
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum Finset.univ
    fun i _ ↦ (hint_i i).congr (ae_of_all _ fun y ↦ mul_comm _ _)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [F']
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [PiLp.inner_apply]
  have hsum : (∑ i : Fin d, f y * ((y i - x i) / τ *
      TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y) * v i) =
      f y * (τ⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y) *
        ∑ i : Fin d, v i * (y i - x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  congr 2 with i

/-- First spatial coordinate derivative of `PaperLib.ProbabilityTheory.gaussianHeatFlow` along
`s ↦ x + s • EuclideanSpace.single i 1` at `s = 0` for `t < 1`. -/
theorem hasDerivAt_gaussianHeatFlow_coord {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) {t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ gaussianHeatFlow f t (x + s • EuclideanSpace.single i 1))
      (gaussianHeatFlowCoordDeriv f i t x) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hcomp := (hasFDerivAt_gaussianHeatFlow hf_cont hf_rng ht x).comp_hasDerivAt_of_eq 0 hline
    (by simp)
  refine hcomp.congr_deriv ?_
  simp [PiLp.single_apply]

private lemma hasDerivAt_coord_density_integrand {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ ((y i - (x + r • EuclideanSpace.single i (1 : ℝ)) i) / τ) *
        TauCeti.Probability.multivariateGaussianPDFReal (x + r • EuclideanSpace.single i 1)
          (τ • 1) y)
      (((y i - (x + s • EuclideanSpace.single i (1 : ℝ)) i) ^ 2 / τ ^ 2 - 1 / τ) *
        TauCeti.Probability.multivariateGaussianPDFReal (x + s • EuclideanSpace.single i 1)
          (τ • 1) y) s := by
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) s := by
    simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hcoord : HasDerivAt
      (fun r : ℝ ↦ (y i - (x + r • EuclideanSpace.single i (1 : ℝ)) i) / τ) (-1 / τ) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ y i - (x i + r)) (-1) s := by
      simpa using ((hasDerivAt_id s).const_add (x i)).const_sub (y i)
    refine (h1.div_const τ).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    simp [PiLp.add_apply, PiLp.smul_apply]
  have hpdf := (hasFDerivAt_multivariateGaussianPDFReal_space hτ
    (x + s • EuclideanSpace.single i 1) y).comp_hasDerivAt s hline
  have hpdf' : HasDerivAt
      (fun r : ℝ ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (x + r • EuclideanSpace.single i 1) (τ • 1) y)
      (((y i - (x + s • EuclideanSpace.single i (1 : ℝ)) i) / τ) *
        TauCeti.Probability.multivariateGaussianPDFReal (x + s • EuclideanSpace.single i 1)
          (τ • 1) y) s := by
    refine hpdf.congr_deriv ?_
    simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, smul_eq_mul, PiLp.sub_apply]
    ring
  refine (hcoord.mul hpdf').congr_deriv ?_
  ring

/-- Second pure coordinate derivative of `PaperLib.ProbabilityTheory.gaussianHeatFlow` along
`s ↦ x + s • EuclideanSpace.single i 1` at `s = 0` for `t < 1`. -/
theorem hasDerivAt_coord_deriv_gaussianHeatFlow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) {t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt
      (fun s : ℝ ↦ gaussianHeatFlowCoordDeriv f i t (x + s • EuclideanSpace.single i 1))
      (gaussianHeatFlowCoordSecondDeriv f i t x) 0 := by
  let τ : ℝ := 1 - t
  have hτ : 0 < τ := sub_pos.mpr ht
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦
    f y * (((y i - (x + s • e) i) / τ) *
      TauCeti.Probability.multivariateGaussianPDFReal (x + s • e) (τ • 1) y)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦
    f y * (((y i - (x + s • e) i) ^ 2 / τ ^ 2 - 1 / τ) *
      TauCeti.Probability.multivariateGaussianPDFReal (x + s • e) (τ • 1) y)
  let C : ℝ := (τ ^ (-(d : ℝ) / 2) / (2 * τ) ^ (-(d : ℝ) / 2)) * Real.exp (1 / (2 * τ))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (C * (2 / τ ^ 2 + 1 / τ) + C * (2 / τ ^ 2) * ‖y - x‖ ^ 2) *
      TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ) • 1) y
  have he_norm : ‖e‖ ≤ 1 := by
    have hsq : ‖e‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e, PiLp.single_apply]
    nlinarith [norm_nonneg e]
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦
      (hf_cont.aestronglyMeasurable).mul (Measurable.aestronglyMeasurable (by fun_prop))
  have hF_int : Integrable (F 0) volume := by
    refine (integrable_quad_mul_multivariateGaussianPDFReal hτ x (1 / τ) (1 / τ)).mono'
      ((hf_cont.aestronglyMeasurable).mul (Measurable.aestronglyMeasurable (by fun_prop)))
      (ae_of_all _ fun y ↦ ?_)
    have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg x (τ • 1) y
    have hf_le : |f y| ≤ 1 := by simpa [Real.norm_eq_abs] using norm_le_one_of_mem_Ioo hf_rng y
    have hc := abs_coord_sub_le_one_add_norm_sq x y i
    dsimp only [F]
    simp only [zero_smul, add_zero, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hτ,
      abs_of_nonneg hpdf_nn]
    calc
      |f y| * (|y i - x i| / τ * TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y)
          ≤ 1 * ((1 + ‖y - x‖ ^ 2) / τ *
            TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y) := by gcongr
      _ = (1 / τ + 1 / τ * ‖y - x‖ ^ 2) *
            TauCeti.Probability.multivariateGaussianPDFReal x (τ • 1) y := by ring
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    (hf_cont.aestronglyMeasurable).mul (Measurable.aestronglyMeasurable (by fun_prop))
  have h_bound : ∀ᵐ y ∂volume, ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ‖F' s y‖ ≤ bound y := by
    refine ae_of_all _ fun y s hs ↦ ?_
    have hxs : x + s • e ∈ Metric.ball x 1 := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg s) he_norm).trans_lt (abs_lt.2 hs)
    have hpdf_le := multivariateGaussianPDFReal_space_le hτ hxs y
    have hpdf_nn :=
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg (x + s • e) (τ • 1) y
    have hf_le : |f y| ≤ 1 := by simpa [Real.norm_eq_abs] using norm_le_one_of_mem_Ioo hf_rng y
    have hsq_le : (y i - (x + s • e) i) ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 2 := by
      have h1 : |y i - x i| ≤ ‖y - x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
      have h2 : |(s • e) i| ≤ 1 := by
        have := PiLp.norm_apply_le (s • e) i
        rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs] at this
        exact this.trans ((mul_le_of_le_one_right (abs_nonneg s) he_norm).trans (abs_lt.2 hs).le)
      have hdiff : y i - (x + s • e) i = (y i - x i) - (s • e) i := by
        simp [PiLp.add_apply]
        ring
      rw [hdiff]
      nlinarith [sq_abs (y i - x i), sq_abs ((s • e) i),
        sq_nonneg (|y i - x i| - |(s • e) i|), abs_sub (y i - x i) ((s • e) i),
        norm_nonneg (y - x), le_abs_self (y i - x i), neg_le_abs (y i - x i),
        le_abs_self ((s • e) i), neg_le_abs ((s • e) i)]
    have hpoly : |(y i - (x + s • e) i) ^ 2 / τ ^ 2 - 1 / τ| ≤
        (2 * ‖y - x‖ ^ 2 + 2) / τ ^ 2 + 1 / τ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      gcongr
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpdf_nn]
    have hprod := mul_le_mul hpoly hpdf_le hpdf_nn (by positivity)
    calc
      |f y| * (|(y i - (x + s • e) i) ^ 2 / τ ^ 2 - 1 / τ| *
          TauCeti.Probability.multivariateGaussianPDFReal (x + s • e) (τ • 1) y)
          ≤ 1 * (((2 * ‖y - x‖ ^ 2 + 2) / τ ^ 2 + 1 / τ) *
            (C * TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ) • 1) y)) :=
            mul_le_mul hf_le hprod (by positivity) zero_le_one
      _ = (C * (2 / τ ^ 2 + 1 / τ) + C * (2 / τ ^ 2) * ‖y - x‖ ^ 2) *
            TauCeti.Probability.multivariateGaussianPDFReal x ((2 * τ) • 1) y := by ring
  have h_diff : ∀ᵐ y ∂volume, ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (F · y) (F' s y) s :=
    ae_of_all _ fun y s _ ↦ (hasDerivAt_coord_density_integrand hτ x y i s).const_mul (f y)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by norm_num) one_pos)
    hF_meas hF_int hF'_meas h_bound
    (integrable_quad_mul_multivariateGaussianPDFReal (by positivity) x _ _) h_diff
  have hfg : (fun s ↦ ∫ y, F s y) =
      fun s ↦ gaussianHeatFlowCoordDeriv f i t (x + s • e) := by
    ext s
    exact (gaussianHeatFlowCoordDeriv_eq_integral_density hf_cont i ht (x + s • e)).symm
  rw [hfg] at hres
  refine hres.2.congr_deriv ?_
  rw [gaussianHeatFlowCoordSecondDeriv_eq_integral_density hf_cont i ht x]
  simp only [F', zero_smul, add_zero, τ, one_div]

private lemma continuousOn_Ico_stdGaussian_div {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1)
    {a : EuclideanSpace ℝ (Fin d) → ℝ} (ha_cont : Continuous a)
    (ha_int : Integrable (fun z ↦ |a z|) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    {b : ℝ → ℝ} (hb_cont : Continuous b) (hb_pos : ∀ t < 1, 0 < b t)
    (hb_anti : ∀ s t, s ≤ t → b t ≤ b s) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ z, f (p.2 + Real.sqrt (1 - p.1) • z) * (a z / b p.1)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) (Set.Ico 0 1 ×ˢ Set.univ) := by
  intro p₀ hp₀
  have ht₀ : p₀.1 < 1 := hp₀.1.2
  let t₁ : ℝ := (1 + p₀.1) / 2
  have ht₁ : p₀.1 < t₁ := by dsimp [t₁]; linarith
  have ht₁_lt : t₁ < 1 := by dsimp [t₁]; linarith
  have hb₁ : 0 < b t₁ := hb_pos t₁ ht₁_lt
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := fun z ↦ |a z| / b t₁) ?_ ?_ ?_ ?_
  · filter_upwards [IsOpen.mem_nhds (isOpen_Iio.prod isOpen_univ) ⟨ht₁, Set.mem_univ _⟩] with p _
    exact ((hf_cont.comp (by fun_prop)).mul (ha_cont.div_const _)).aestronglyMeasurable
  · filter_upwards [IsOpen.mem_nhds (isOpen_Iio.prod isOpen_univ) ⟨ht₁, Set.mem_univ _⟩] with p hp
    refine ae_of_all _ fun z ↦ ?_
    have hbp : 0 < b p.1 := hb_pos p.1 (hp.1.trans ht₁_lt)
    have hbp_ge : b t₁ ≤ b p.1 := hb_anti p.1 t₁ hp.1.le
    have hf_le : |f (p.2 + Real.sqrt (1 - p.1) • z)| ≤ 1 := by
      simpa [Real.norm_eq_abs] using norm_le_one_of_mem_Ioo hf_rng _
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hbp]
    calc
      |f (p.2 + Real.sqrt (1 - p.1) • z)| * (|a z| / b p.1)
          ≤ 1 * (|a z| / b t₁) :=
            mul_le_mul hf_le (div_le_div_of_nonneg_left (abs_nonneg _) hb₁ hbp_ge)
              (by positivity) zero_le_one
      _ = |a z| / b t₁ := one_mul _
  · exact ha_int.div_const (b t₁)
  · refine ae_of_all _ fun z ↦ ?_
    have h1 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        f (p.2 + Real.sqrt (1 - p.1) • z)) p₀ :=
      (hf_cont.comp (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.2 + Real.sqrt (1 - p.1) • z)).continuousAt
    have h2 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ a z / b p.1) p₀ :=
      continuousAt_const.div (hb_cont.comp continuous_fst).continuousAt
        (hb_pos p₀.1 ht₀).ne'
    exact h1.mul h2

/-- Joint continuity of `PaperLib.ProbabilityTheory.gaussianHeatFlowTimeDeriv` on
`Set.Ico 0 1 ×ˢ Set.univ`. -/
theorem continuousOn_gaussianHeatFlowTimeDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gaussianHeatFlowTimeDeriv f p.1 p.2)
      (Set.Ico 0 1 ×ˢ Set.univ) := by
  simp_rw [funext (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    gaussianHeatFlowTimeDeriv_def f p.1 p.2)]
  exact continuousOn_Ico_stdGaussian_div hf_cont hf_rng (by fun_prop)
    (integrable_abs_sub_norm_sq_stdGaussian d) (by fun_prop)
    (fun t ht ↦ mul_pos two_pos (sub_pos.mpr ht)) fun s t hst ↦ by linarith

/-- Joint continuity of `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordDeriv` on
`Set.Ico 0 1 ×ˢ Set.univ`. -/
theorem continuousOn_gaussianHeatFlowCoordDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) (i : Fin d) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gaussianHeatFlowCoordDeriv f i p.1 p.2)
      (Set.Ico 0 1 ×ˢ Set.univ) := by
  have ha_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ |z i|)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_norm_stdGaussian d).mono' (by fun_prop)
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs, abs_abs] using PiLp.norm_apply_le z i)
  simp_rw [funext (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    gaussianHeatFlowCoordDeriv_def f i p.1 p.2)]
  exact continuousOn_Ico_stdGaussian_div hf_cont hf_rng (by fun_prop) ha_int
    (by fun_prop) (fun t ht ↦ Real.sqrt_pos.mpr (sub_pos.mpr ht))
    fun s t hst ↦ Real.sqrt_le_sqrt (by linarith)

/-- Joint continuity of `PaperLib.ProbabilityTheory.gaussianHeatFlowCoordSecondDeriv` on
`Set.Ico 0 1 ×ˢ Set.univ`. -/
theorem continuousOn_gaussianHeatFlowCoordSecondDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) (i : Fin d) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gaussianHeatFlowCoordSecondDeriv f i p.1 p.2)
      (Set.Ico 0 1 ×ˢ Set.univ) := by
  simp_rw [funext (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    gaussianHeatFlowCoordSecondDeriv_def f i p.1 p.2)]
  exact continuousOn_Ico_stdGaussian_div hf_cont hf_rng (by fun_prop)
    (integrable_abs_coord_sq_sub_one_stdGaussian i) (by fun_prop)
    (fun t ht ↦ sub_pos.mpr ht) fun s t hst ↦ by linarith

private lemma integrable_stdGaussian_mul_div {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {a : EuclideanSpace ℝ (Fin d) → ℝ} (ha_cont : Continuous a)
    (ha_int : Integrable (fun z ↦ |a z|) (stdGaussian (EuclideanSpace ℝ (Fin d)))) (c : ℝ) :
    Integrable (fun z ↦ f (x + Real.sqrt (1 - t) • z) * (a z / c))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (ha_int.div_const |c|).mono' ((hf_cont.comp (by fun_prop)).mul
    (ha_cont.div_const c)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hf_le : |f (x + Real.sqrt (1 - t) • z)| ≤ 1 := by
    simpa [Real.norm_eq_abs] using norm_le_one_of_mem_Ioo hf_rng _
  rw [Real.norm_eq_abs, abs_mul, abs_div]
  exact (mul_le_mul_of_nonneg_right hf_le (by positivity)).trans_eq (one_mul _)

/-- Backward heat equation for `PaperLib.ProbabilityTheory.gaussianHeatFlow`: for
`t ∈ Set.Ico 0 1` and `x : EuclideanSpace ℝ (Fin d)`, `∂_t u + (1 / 2) Δ_x u = 0`. -/
theorem gaussianHeatFlow_heat_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianHeatFlowTimeDeriv f t x +
      (1 / 2 : ℝ) * ∑ i : Fin d, gaussianHeatFlowCoordSecondDeriv f i t x = 0 := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
  have hint_t := integrable_stdGaussian_mul_div hf_cont hf_rng t x (by fun_prop)
    (integrable_abs_sub_norm_sq_stdGaussian d) (2 * (1 - t))
  have hint_i (i : Fin d) := integrable_stdGaussian_mul_div hf_cont hf_rng t x (by fun_prop)
    (integrable_abs_coord_sq_sub_one_stdGaussian i) (1 - t)
  rw [gaussianHeatFlowTimeDeriv_def]
  simp_rw [gaussianHeatFlowCoordSecondDeriv_def]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i, ← integral_const_mul,
    ← integral_add hint_t ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _)]
  refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans (integral_zero _ _)
  have hsum : (∑ i : Fin d, f (x + Real.sqrt (1 - t) • z) * ((z i ^ 2 - 1) / (1 - t))) =
      f (x + Real.sqrt (1 - t) • z) * ((‖z‖ ^ 2 - (d : ℝ)) / (1 - t)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← EuclideanSpace.real_norm_sq_eq]
  rw [hsum]
  field_simp [h1mt.ne']
  ring

end GaussianHeatFlow

end PaperLib.ProbabilityTheory

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.HasLaw

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Univariate Rectified Normal Distribution and Exact Moments

This module defines the univariate rectified normal distribution
`ProbabilityTheory.rectifiedGaussian` (pushforward of `gaussianReal μ v` under `x ↦ max x 0`) and
the symmetric Heaviside step function `ProbabilityTheory.symmHeaviside`, and establishes exact
closed-form formulas for the first two moments and variance of `max W 0` for `W ~ N(μ, σ²)`:

1. **Positive variance (`σ > 0`)**:
   - `𝔼[max(W, 0)] = σ * φ(μ / σ) + μ * Φ(μ / σ)`,
   - `𝔼[max(W, 0)²] = μ * σ * φ(μ / σ) + (μ² + σ²) * Φ(μ / σ)`,
   - `Var[max(W, 0)] = 𝔼[max(W, 0)²] - (𝔼[max(W, 0)])²`.
2. **Zero variance (`σ = 0`) and `σ → 0⁺` limit**:
   - `𝔼[max(W, 0)] = max μ 0` and `𝔼[max(W, 0)²] = (max μ 0)²`,
   - convergence of the positive-variance formulas as `σ → 0⁺`.
3. **Multivariate Gaussian coordinates**: integrability and moment formulas for `max (W i) 0` when
   `HasLaw W (multivariateGaussian μ S) P`.

## Main declarations

* `ProbabilityTheory.rectifiedGaussian`: pushforward of `gaussianReal μ v` under `x ↦ max x 0`.
* `ProbabilityTheory.symmHeaviside`: symmetric Heaviside step function with
  `symmHeaviside 0 = 1 / 2`.
* `ProbabilityTheory.integral_max_zero_gaussianReal`: first moment for `σ > 0`.
* `ProbabilityTheory.integral_sq_max_zero_gaussianReal`: second moment for `σ > 0`.
* `ProbabilityTheory.variance_max_zero_gaussianReal`: variance for `σ > 0`.
* `ProbabilityTheory.integral_max_zero_gaussianReal_zero_var`,
  `ProbabilityTheory.integral_sq_max_zero_gaussianReal_zero_var`: moments at `σ = 0`.
* `ProbabilityTheory.tendsto_rectifiedGaussian_mean_zero_var`,
  `ProbabilityTheory.tendsto_rectifiedGaussian_secondMoment_zero_var`: zero-variance limits.

## References

* Andrew Thompson, Miles McCrory, *Uncertainty propagation through trained multi-layer
  perceptrons: Exact analytical results*, arXiv:2601.16830 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Univariate Rectified Normal Law and Symmetric Heaviside Function -/

section Definitions

/-- The univariate rectified normal distribution `N^rect(μ, v)` with location `μ` and squared
scale `v`, defined as the pushforward of `gaussianReal μ v` under `x ↦ max x 0`. -/
def rectifiedGaussian (μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  (gaussianReal μ v).map (fun x : ℝ ↦ max x 0)

/-- Definitional unfolding of `rectifiedGaussian`. -/
theorem rectifiedGaussian_def (μ : ℝ) (v : ℝ≥0) :
    rectifiedGaussian μ v = (gaussianReal μ v).map (fun x : ℝ ↦ max x 0) := rfl

/-- `rectifiedGaussian μ v` is a probability measure. -/
instance instIsProbabilityMeasureRectifiedGaussian (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (rectifiedGaussian μ v) := by
  rw [rectifiedGaussian_def]
  infer_instance

/-- Integration against `rectifiedGaussian μ v` reduces to integration against
`gaussianReal μ v`. -/
theorem integral_rectifiedGaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ) (v : ℝ≥0) {f : ℝ → E} (hf : AEStronglyMeasurable f (rectifiedGaussian μ v)) :
    ∫ y, f y ∂rectifiedGaussian μ v = ∫ x, f (max x 0) ∂gaussianReal μ v := by
  rw [rectifiedGaussian_def] at hf ⊢
  exact integral_map (by fun_prop : Measurable fun x : ℝ ↦ max x 0).aemeasurable hf

/-- The symmetric Heaviside step function `H : ℝ → ℝ`, taking `1` on `(0, ∞)`, `1 / 2` at `0`,
and `0` on `(-∞, 0)`. -/
def symmHeaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then 1 / 2 else 0

/-- Definitional unfolding of `symmHeaviside`. -/
theorem symmHeaviside_def (x : ℝ) :
    symmHeaviside x = if 0 < x then 1 else if x = 0 then 1 / 2 else 0 := rfl

/-- `symmHeaviside` evaluates to `1` on strictly positive inputs. -/
@[simp, grind =]
theorem symmHeaviside_pos {x : ℝ} (hx : 0 < x) : symmHeaviside x = 1 :=
  ite_eq_left hx

/-- `symmHeaviside` evaluates to `1 / 2` at `0`. -/
@[simp, grind =]
theorem symmHeaviside_zero : symmHeaviside 0 = 1 / 2 := by
  simp [symmHeaviside_def]

/-- `symmHeaviside` evaluates to `0` on strictly negative inputs. -/
@[simp, grind =]
theorem symmHeaviside_neg {x : ℝ} (hx : x < 0) : symmHeaviside x = 0 := by
  rw [symmHeaviside_def, ite_eq_right (not_lt.mpr hx.le)]
  exact ite_eq_right hx.ne

/-- Reflection identity `1 - H(x) = H(-x)`. -/
theorem one_sub_symmHeaviside (x : ℝ) : 1 - symmHeaviside x = symmHeaviside (-x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [symmHeaviside_neg hx, symmHeaviside_pos (neg_pos.mpr hx)]
    norm_num
  · simp only [symmHeaviside_zero, neg_zero]
    norm_num
  · rw [symmHeaviside_pos hx, symmHeaviside_neg (neg_neg_of_pos hx)]
    norm_num

/-- `symmHeaviside` takes values in `[0, 1]`. -/
theorem symmHeaviside_nonneg (x : ℝ) : 0 ≤ symmHeaviside x := by
  unfold symmHeaviside
  split_ifs <;> norm_num

/-- `symmHeaviside` is bounded above by `1`. -/
theorem symmHeaviside_le_one (x : ℝ) : symmHeaviside x ≤ 1 := by
  unfold symmHeaviside
  split_ifs <;> norm_num

end Definitions

/-! ### 2. Tail Integrals of the Standard Normal Density -/

section TailIntegrals

/-- `x * gaussianPDFReal 0 1 x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := by
  have hmem : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at hmem
  refine hmem.congr (ae_of_all _ fun x ↦ ?_)
  simp [mul_comm]

/-- `x ^ 2 * gaussianPDFReal 0 1 x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sq_mul_gaussianPDFReal_zero_one :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) := by
  have hmem : Integrable (fun x : ℝ ↦ id x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at hmem
  refine hmem.congr (ae_of_all _ fun x ↦ ?_)
  simp [mul_comm]

/-- The standard normal density `φ(x)` vanishes as `x → +∞`. -/
theorem tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ ↦ by simpa using hasDerivAt_gaussianPDFReal 0 1 x)
    (integrable_mul_gaussianPDFReal_zero_one.neg.integrableOn)
    (integrable_gaussianPDFReal 0 1).integrableOn

/-- The standard normal density `φ(x)` vanishes as `x → -∞`. -/
theorem tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) :=
  (tendsto_gaussianPDFReal_zero_one_atTop.comp tendsto_neg_atBot_atTop).congr
    (fun x ↦ gaussianPDFReal_zero_neg 1 x)

/-- Upper tail integral of the standard normal density: `∫ x in Ioi c, φ(x) = Φ(-c)`. -/
theorem integral_Ioi_gaussianPDFReal_zero_one (c : ℝ) :
    ∫ x in Ioi c, gaussianPDFReal 0 1 x = cdf (gaussianReal 0 1) (-c) := by
  have hsplit := integral_add_compl (s := Iic c) measurableSet_Iic (integrable_gaussianPDFReal 0 1)
  rw [compl_Iic, integral_Iic_gaussianPDFReal 0 one_ne_zero c,
    ← cdf_gaussianReal_eq 0 one_ne_zero c, integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hsplit
  rw [cdf_gaussianReal_zero_one_neg c]
  linarith

/-- Lower tail first-moment integral: `∫ x in Iic c, x * φ(x) = -φ(c)`. -/
theorem integral_Iic_mul_gaussianPDFReal_zero_one (c : ℝ) :
    ∫ x in Iic c, x * gaussianPDFReal 0 1 x = -gaussianPDFReal 0 1 c := by
  have hderiv : ∀ x ∈ Iic c,
      HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t) (x * gaussianPDFReal 0 1 x) x := by
    intro x _
    convert (hasDerivAt_gaussianPDFReal 0 1 x).neg using 1
    simp
  have hbot : Tendsto (fun t ↦ -gaussianPDFReal 0 1 t) atBot (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal_zero_one_atBot.neg
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    integrable_mul_gaussianPDFReal_zero_one.integrableOn hbot, sub_zero]

/-- Upper tail first-moment integral: `∫ x in Ioi c, x * φ(x) = φ(c)`. -/
theorem integral_Ioi_mul_gaussianPDFReal_zero_one (c : ℝ) :
    ∫ x in Ioi c, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 c := by
  have hderiv : ∀ x ∈ Ici c,
      HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t) (x * gaussianPDFReal 0 1 x) x := by
    intro x _
    convert (hasDerivAt_gaussianPDFReal 0 1 x).neg using 1
    simp
  have htop : Tendsto (fun t ↦ -gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal_zero_one_atTop.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    integrable_mul_gaussianPDFReal_zero_one.integrableOn htop, zero_sub, neg_neg]

/-- Lower tail second-moment integral: `∫ x in Iic c, x ^ 2 * φ(x) = -c * φ(c) + Φ(c)`. -/
theorem integral_Iic_sq_mul_gaussianPDFReal_zero_one (c : ℝ) :
    ∫ x in Iic c, x ^ 2 * gaussianPDFReal 0 1 x =
      -c * gaussianPDFReal 0 1 c + cdf (gaussianReal 0 1) c := by
  have hderiv : ∀ x ∈ Iic c,
      HasDerivAt (fun t ↦ -(t * gaussianPDFReal 0 1 t))
        (x ^ 2 * gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x) x := by
    intro x _
    have hp := ((hasDerivAt_id x).mul (hasDerivAt_gaussianPDFReal 0 1 x)).neg
    have hcoe : (↑(1 : ℝ≥0) : ℝ) = 1 := rfl
    rw [hcoe] at hp
    refine hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp only [id_eq, sub_zero, div_one]
    ring
  have hbot : Tendsto (fun t ↦ -(t * gaussianPDFReal 0 1 t)) atBot (𝓝 0) := by
    simpa using ((tendsto_mul_gaussianPDFReal_cocompact 0 1).mono_left atBot_le_cocompact).neg
  have hint : IntegrableOn (fun x ↦ x ^ 2 * gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x)
      (Iic c) :=
    (integrable_sq_mul_gaussianPDFReal_zero_one.sub (integrable_gaussianPDFReal 0 1)).integrableOn
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hbot
  rw [integral_sub integrable_sq_mul_gaussianPDFReal_zero_one.integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn, sub_zero,
    integral_Iic_gaussianPDFReal 0 one_ne_zero c, ← cdf_gaussianReal_eq 0 one_ne_zero c] at hftc
  linarith

/-- Upper tail second-moment integral: `∫ x in Ioi c, x ^ 2 * φ(x) = c * φ(c) + Φ(-c)`. -/
theorem integral_Ioi_sq_mul_gaussianPDFReal_zero_one (c : ℝ) :
    ∫ x in Ioi c, x ^ 2 * gaussianPDFReal 0 1 x =
      c * gaussianPDFReal 0 1 c + cdf (gaussianReal 0 1) (-c) := by
  have hderiv : ∀ x ∈ Ici c,
      HasDerivAt (fun t ↦ -(t * gaussianPDFReal 0 1 t))
        (x ^ 2 * gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x) x := by
    intro x _
    have hp := ((hasDerivAt_id x).mul (hasDerivAt_gaussianPDFReal 0 1 x)).neg
    have hcoe : (↑(1 : ℝ≥0) : ℝ) = 1 := rfl
    rw [hcoe] at hp
    refine hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp only [id_eq, sub_zero, div_one]
    ring
  have htop : Tendsto (fun t ↦ -(t * gaussianPDFReal 0 1 t)) atTop (𝓝 0) := by
    simpa using ((tendsto_mul_gaussianPDFReal_cocompact 0 1).mono_left atTop_le_cocompact).neg
  have hint : IntegrableOn (fun x ↦ x ^ 2 * gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x)
      (Ioi c) :=
    (integrable_sq_mul_gaussianPDFReal_zero_one.sub (integrable_gaussianPDFReal 0 1)).integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [integral_sub integrable_sq_mul_gaussianPDFReal_zero_one.integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn, zero_sub,
    integral_Ioi_gaussianPDFReal_zero_one c] at hftc
  linarith

end TailIntegrals

/-! ### 3. Univariate Rectified Normal Moments and Zero-Variance Limit -/

section UnivariateMoments

/-- `max x 0` is integrable under every real Gaussian distribution `gaussianReal μ v`. -/
theorem integrable_max_zero_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ max x 0) (gaussianReal μ v) := by
  refine (integrable_abs_gaussianReal μ v).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right x 0)]
  exact max_le (le_abs_self x) (abs_nonneg x)

/-- `(max x 0) ^ 2` is integrable under every real Gaussian distribution `gaussianReal μ v`. -/
theorem integrable_sq_max_zero_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ (max x 0) ^ 2) (gaussianReal μ v) := by
  have hmem : Integrable (fun x : ℝ ↦ id x ^ 2) (gaussianReal μ v) :=
    (memLp_id_gaussianReal' (μ := μ) (v := v) 2 (by simp)).integrable_sq
  refine hmem.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg (max x 0))]
  dsimp only [id_eq]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    simpa using sq_nonneg x
  · rw [max_eq_left hx]

/-- `max x 0` has finite second moment (`MemLp 2`) under `gaussianReal μ v`. -/
theorem memLp_two_max_zero_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    MemLp (fun x : ℝ ↦ max x 0) 2 (gaussianReal μ v) := by
  have hmem := memLp_id_gaussianReal' (μ := μ) (v := v) 2 (by simp)
  refine hmem.mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right x 0), id_eq, Real.norm_eq_abs]
  exact max_le (le_abs_self x) (abs_nonneg x)

private lemma gaussianReal_eq_map_affine (μ σ : ℝ) :
    gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      (gaussianReal 0 1).map (fun z : ℝ ↦ μ + σ * z) := by
  rw [gaussianReal_map_const_add_const_mul]
  simp only [mul_zero, add_zero, mul_one]
  rfl

/-- Exact first moment of a rectified normal random variable with positive standard deviation
`σ > 0`: `𝔼[max(W, 0)] = σ * φ(μ / σ) + μ * Φ(μ / σ)`. -/
theorem integral_max_zero_gaussianReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, max x 0 ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      σ * gaussianPDFReal 0 1 (μ / σ) + μ * cdf (gaussianReal 0 1) (μ / σ) := by
  rw [gaussianReal_eq_map_affine μ σ,
    integral_map (by fun_prop) (by fun_prop : Continuous fun x : ℝ ↦ max x 0).aestronglyMeasurable,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  let a : ℝ := μ / σ
  have hind : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * max (μ + σ * z) 0) =
      (Ioi (-a)).indicator (fun z : ℝ ↦ μ * gaussianPDFReal 0 1 z +
        σ * (z * gaussianPDFReal 0 1 z)) := by
    ext z
    by_cases hz : -a < z
    · have hpos : 0 ≤ μ + σ * z := by
        have h1 : -μ < σ * z := by
          have := (mul_lt_mul_iff_of_pos_left hσ).mpr hz
          simpa [a, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hσ.ne'] using this
        linarith
      rw [indicator_of_mem hz, max_eq_left hpos]
      ring
    · have hle : μ + σ * z ≤ 0 := by
        have h1 : σ * z ≤ -μ := by
          have := (mul_le_mul_iff_of_pos_left hσ).mpr (not_lt.mp hz)
          simpa [a, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hσ.ne'] using this
        linarith
      rw [indicator_of_notMem hz, max_eq_right hle, mul_zero]
  rw [hind, integral_indicator measurableSet_Ioi,
    integral_add ((integrable_gaussianPDFReal 0 1).const_mul μ).integrableOn
      (integrable_mul_gaussianPDFReal_zero_one.const_mul σ).integrableOn,
    integral_const_mul, integral_const_mul,
    integral_Ioi_gaussianPDFReal_zero_one (-a),
    integral_Ioi_mul_gaussianPDFReal_zero_one (-a),
    neg_neg, gaussianPDFReal_zero_neg 1 a]
  ring

/-- Exact second moment of a rectified normal random variable with positive standard deviation
`σ > 0`: `𝔼[max(W, 0)²] = μ * σ * φ(μ / σ) + (μ² + σ²) * Φ(μ / σ)`. -/
theorem integral_sq_max_zero_gaussianReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, (max x 0) ^ 2 ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      μ * σ * gaussianPDFReal 0 1 (μ / σ) +
        (μ ^ 2 + σ ^ 2) * cdf (gaussianReal 0 1) (μ / σ) := by
  rw [gaussianReal_eq_map_affine μ σ,
    integral_map (by fun_prop)
      (by fun_prop : Continuous fun x : ℝ ↦ (max x 0) ^ 2).aestronglyMeasurable,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  let a : ℝ := μ / σ
  have hind : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (max (μ + σ * z) 0) ^ 2) =
      (Ioi (-a)).indicator (fun z : ℝ ↦
        (μ ^ 2 * gaussianPDFReal 0 1 z + 2 * μ * σ * (z * gaussianPDFReal 0 1 z)) +
          σ ^ 2 * (z ^ 2 * gaussianPDFReal 0 1 z)) := by
    ext z
    by_cases hz : -a < z
    · have hpos : 0 ≤ μ + σ * z := by
        have h1 : -μ < σ * z := by
          have := (mul_lt_mul_iff_of_pos_left hσ).mpr hz
          simpa [a, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hσ.ne'] using this
        linarith
      rw [indicator_of_mem hz, max_eq_left hpos]
      ring
    · have hle : μ + σ * z ≤ 0 := by
        have h1 : σ * z ≤ -μ := by
          have := (mul_le_mul_iff_of_pos_left hσ).mpr (not_lt.mp hz)
          simpa [a, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hσ.ne'] using this
        linarith
      rw [indicator_of_notMem hz, max_eq_right hle]
      ring
  have h12 : IntegrableOn
      (fun z : ℝ ↦ μ ^ 2 * gaussianPDFReal 0 1 z + 2 * μ * σ * (z * gaussianPDFReal 0 1 z))
      (Ioi (-a)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul (μ ^ 2)).add
      (integrable_mul_gaussianPDFReal_zero_one.const_mul (2 * μ * σ)) |>.integrableOn
  rw [hind, integral_indicator measurableSet_Ioi,
    integral_add h12 (integrable_sq_mul_gaussianPDFReal_zero_one.const_mul (σ ^ 2)).integrableOn,
    integral_add ((integrable_gaussianPDFReal 0 1).const_mul (μ ^ 2)).integrableOn
      (integrable_mul_gaussianPDFReal_zero_one.const_mul (2 * μ * σ)).integrableOn,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_gaussianPDFReal_zero_one (-a),
    integral_Ioi_mul_gaussianPDFReal_zero_one (-a),
    integral_Ioi_sq_mul_gaussianPDFReal_zero_one (-a),
    neg_neg, gaussianPDFReal_zero_neg 1 a]
  have hσa : σ * a = μ := mul_div_cancel₀ μ hσ.ne'
  calc
    μ ^ 2 * cdf (gaussianReal 0 1) a + 2 * μ * σ * gaussianPDFReal 0 1 a +
        σ ^ 2 * (-a * gaussianPDFReal 0 1 a + cdf (gaussianReal 0 1) a)
        = (2 * μ * σ - σ * (σ * a)) * gaussianPDFReal 0 1 a +
            (μ ^ 2 + σ ^ 2) * cdf (gaussianReal 0 1) a := by ring
    _ = μ * σ * gaussianPDFReal 0 1 a + (μ ^ 2 + σ ^ 2) * cdf (gaussianReal 0 1) a := by
        rw [hσa]
        ring

/-- Exact variance of a rectified normal random variable with positive standard deviation
`σ > 0`. -/
theorem variance_max_zero_gaussianReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Var[fun x : ℝ ↦ max x 0; gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩] =
      μ * σ * gaussianPDFReal 0 1 (μ / σ) +
        (μ ^ 2 + σ ^ 2) * cdf (gaussianReal 0 1) (μ / σ) -
        (σ * gaussianPDFReal 0 1 (μ / σ) + μ * cdf (gaussianReal 0 1) (μ / σ)) ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change Var[fun x : ℝ ↦ max x 0; gaussianReal μ v] = _
  rw [variance_eq_sub (memLp_two_max_zero_gaussianReal μ v)]
  simp only [Pi.pow_apply, v, integral_max_zero_gaussianReal μ hσ,
    integral_sq_max_zero_gaussianReal μ hσ]

/-- At zero variance (`σ = 0`), `𝔼[max(W, 0)] = max μ 0`. -/
theorem integral_max_zero_gaussianReal_zero_var (μ : ℝ) :
    ∫ x, max x 0 ∂(gaussianReal μ 0) = max μ 0 := by
  rw [gaussianReal_zero_var, integral_dirac]

/-- At zero variance (`σ = 0`), `𝔼[max(W, 0)²] = (max μ 0)²`. -/
theorem integral_sq_max_zero_gaussianReal_zero_var (μ : ℝ) :
    ∫ x, (max x 0) ^ 2 ∂(gaussianReal μ 0) = (max μ 0) ^ 2 := by
  rw [gaussianReal_zero_var, integral_dirac]

private lemma tendsto_mul_gaussianPDFReal_div_nhdsGT_zero (μ : ℝ) :
    Tendsto (fun σ : ℝ ↦ σ * gaussianPDFReal 0 1 (μ / σ)) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ‖σ * gaussianPDFReal 0 1 (μ / σ)‖ ≤ σ * (√(2 * π))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hnonneg : 0 ≤ σ * gaussianPDFReal 0 1 (μ / σ) :=
      mul_nonneg hσ.le (gaussianPDFReal_nonneg 0 1 _)
    rw [Real.norm_of_nonneg hnonneg, gaussianPDFReal_zero_one]
    gcongr
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hlim : Tendsto (fun σ : ℝ ↦ σ * (√(2 * π))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const
      (√(2 * π))⁻¹
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)

private lemma tendsto_mul_cdf_div_nhdsGT_zero (μ : ℝ) :
    Tendsto (fun σ : ℝ ↦ μ * cdf (gaussianReal 0 1) (μ / σ)) (𝓝[>] 0) (𝓝 (max μ 0)) := by
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hbot : Tendsto (fun σ : ℝ ↦ μ / σ) (𝓝[>] 0) atBot := by
      have hpos : Tendsto (fun σ : ℝ ↦ (-μ) * σ⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop (neg_pos.mpr hμ)
      refine tendsto_atBot.mpr fun B ↦ ?_
      filter_upwards [tendsto_atTop.mp hpos (-B)] with σ hσ
      linarith [show μ / σ = -((-μ) * σ⁻¹) by ring]
    have hcdf : Tendsto (fun σ : ℝ ↦ μ * cdf (gaussianReal 0 1) (μ / σ)) (𝓝[>] 0) (𝓝 (μ * 0)) :=
      ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hbot).const_mul μ
    simpa [max_eq_right hμ.le] using hcdf
  · simp [max_self]
  · have htop : Tendsto (fun σ : ℝ ↦ μ / σ) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hμ
    have hcdf : Tendsto (fun σ : ℝ ↦ μ * cdf (gaussianReal 0 1) (μ / σ)) (𝓝[>] 0) (𝓝 (μ * 1)) :=
      ((tendsto_cdf_atTop (gaussianReal 0 1)).comp htop).const_mul μ
    simpa [max_eq_left hμ.le] using hcdf

/-- Zero-variance limit of the rectified normal mean as `σ → 0⁺`. -/
theorem tendsto_rectifiedGaussian_mean_zero_var (μ : ℝ) :
    Tendsto (fun σ : ℝ ↦ σ * gaussianPDFReal 0 1 (μ / σ) + μ * cdf (gaussianReal 0 1) (μ / σ))
      (𝓝[>] 0) (𝓝 (max μ 0)) := by
  simpa using (tendsto_mul_gaussianPDFReal_div_nhdsGT_zero μ).add
    (tendsto_mul_cdf_div_nhdsGT_zero μ)

/-- Zero-variance limit of the rectified normal second moment as `σ → 0⁺`. -/
theorem tendsto_rectifiedGaussian_secondMoment_zero_var (μ : ℝ) :
    Tendsto
      (fun σ : ℝ ↦ μ * σ * gaussianPDFReal 0 1 (μ / σ) +
        (μ ^ 2 + σ ^ 2) * cdf (gaussianReal 0 1) (μ / σ))
      (𝓝[>] 0) (𝓝 ((max μ 0) ^ 2)) := by
  have h1 : Tendsto (fun σ : ℝ ↦ μ * (σ * gaussianPDFReal 0 1 (μ / σ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_gaussianPDFReal_div_nhdsGT_zero μ).const_mul μ
  have h2 : Tendsto (fun σ : ℝ ↦ μ * (μ * cdf (gaussianReal 0 1) (μ / σ)))
      (𝓝[>] 0) (𝓝 (μ * max μ 0)) :=
    (tendsto_mul_cdf_div_nhdsGT_zero μ).const_mul μ
  have h3 : Tendsto (fun σ : ℝ ↦ σ ^ 2 * cdf (gaussianReal 0 1) (μ / σ)) (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∀ᶠ σ : ℝ in 𝓝[>] 0,
        ‖σ ^ 2 * cdf (gaussianReal 0 1) (μ / σ)‖ ≤ σ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with σ _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg σ) (cdf_nonneg _ _))]
      exact mul_le_of_le_one_right (sq_nonneg σ) (cdf_le_one _ _)
    have hlim : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
  have hsum : Tendsto (fun σ : ℝ ↦
      μ * (σ * gaussianPDFReal 0 1 (μ / σ)) +
        (μ * (μ * cdf (gaussianReal 0 1) (μ / σ)) +
          σ ^ 2 * cdf (gaussianReal 0 1) (μ / σ)))
      (𝓝[>] 0) (𝓝 (0 + (μ * max μ 0 + 0))) :=
    h1.add (h2.add h3)
  have hcongr : (fun σ : ℝ ↦
      μ * (σ * gaussianPDFReal 0 1 (μ / σ)) +
        (μ * (μ * cdf (gaussianReal 0 1) (μ / σ)) +
          σ ^ 2 * cdf (gaussianReal 0 1) (μ / σ))) =
      fun σ : ℝ ↦ μ * σ * gaussianPDFReal 0 1 (μ / σ) +
        (μ ^ 2 + σ ^ 2) * cdf (gaussianReal 0 1) (μ / σ) := by
    ext σ
    ring
  have htarget : 0 + (μ * max μ 0 + 0) = (max μ 0) ^ 2 := by
    rcases le_total μ 0 with hμ | hμ
    · simp [max_eq_right hμ]
    · simp [max_eq_left hμ, sq]
  rw [hcongr, htarget] at hsum
  exact hsum

end UnivariateMoments

/-! ### 4. Coordinate Projections of Multivariate Gaussian Vectors -/

section MultivariateCoordinates

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- Any coordinate `W i` of a multivariate Gaussian vector `W ~ N(μ, S)` (`S.PosSemidef`) has
univariate Gaussian law `gaussianReal (μ i) ⟨S i i, hS.diag_nonneg⟩`. -/
theorem hasLaw_coord_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i : ι) :
    HasLaw (fun ω ↦ W ω i) (gaussianReal (μ i) ⟨S i i, hS.diag_nonneg⟩) P := by
  have hmp := (measurePreserving_eval_multivariateGaussian hS (i := i)).hasLaw.comp hW
  have hnn : (S i i).toNNReal = ⟨S i i, hS.diag_nonneg⟩ := Real.toNNReal_of_nonneg hS.diag_nonneg
  rwa [hnn] at hmp

/-- For `W ~ N(μ, S)` (`S.PosSemidef`), `max (W i) 0` is `P`-integrable and has finite second
moment (`MemLp 2`). -/
theorem memLp_two_max_zero_coord_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i : ι) :
    MemLp (fun ω ↦ max (W ω i) 0) 2 P := by
  have hcoord := hasLaw_coord_of_hasLaw_multivariateGaussian hW hS i
  have heq : eLpNorm (fun ω ↦ max (W ω i) 0) 2 P =
      eLpNorm (fun x : ℝ ↦ max x 0) 2 (gaussianReal (μ i) ⟨S i i, hS.diag_nonneg⟩) := by
    rw [← hcoord.map_eq,
      eLpNorm_map_measure (by fun_prop : Measurable fun x : ℝ ↦ max x 0).aestronglyMeasurable
        hcoord.aemeasurable]
    rfl
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), heq]
  exact (memLp_two_max_zero_gaussianReal (μ i) ⟨S i i, hS.diag_nonneg⟩).eLpNorm_lt_top

/-- For `W ~ N(μ, S)` (`S.PosSemidef`), `max (W i) 0` is `P`-integrable. -/
theorem integrable_max_zero_coord_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) (i : ι) :
    Integrable (fun ω ↦ max (W ω i) 0) P := by
  have : IsFiniteMeasure P := hW.isFiniteMeasure
  exact (memLp_two_max_zero_coord_of_hasLaw_multivariateGaussian hW hS i).integrable one_le_two

/-- For `W ~ N(μ, S)` (`S.PosSemidef`) and `0 < S i i`, the first moment of `max (W i) 0` is
`√(S i i) * φ(μ i / √(S i i)) + μ i * Φ(μ i / √(S i i))`. -/
theorem integral_max_zero_coord_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i : ι} (hi : 0 < S i i) :
    ∫ ω, max (W ω i) 0 ∂P =
      √(S i i) * gaussianPDFReal 0 1 (μ i / √(S i i)) +
        μ i * cdf (gaussianReal 0 1) (μ i / √(S i i)) := by
  have hcoord := hasLaw_coord_of_hasLaw_multivariateGaussian hW hS i
  have hv : (⟨S i i, hS.diag_nonneg⟩ : ℝ≥0) = ⟨(√(S i i)) ^ 2, sq_nonneg _⟩ :=
    Nonneg.ext (Real.sq_sqrt hi.le).symm
  have hcoord' : HasLaw (fun ω ↦ W ω i)
      (gaussianReal (μ i) ⟨(√(S i i)) ^ 2, sq_nonneg _⟩) P := hv ▸ hcoord
  rw [← integral_map (f := fun x : ℝ ↦ max x 0) hcoord'.aemeasurable (by fun_prop),
    hcoord'.map_eq]
  exact integral_max_zero_gaussianReal (μ i) (Real.sqrt_pos.mpr hi)

/-- For `W ~ N(μ, S)` (`S.PosSemidef`) and `0 < S i i`, the second moment of `max (W i) 0` is
`μ i * √(S i i) * φ(μ i / √(S i i)) + (μ i ^ 2 + S i i) * Φ(μ i / √(S i i))`. -/
theorem integral_sq_max_zero_coord_of_hasLaw_multivariateGaussian
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i : ι} (hi : 0 < S i i) :
    ∫ ω, (max (W ω i) 0) ^ 2 ∂P =
      μ i * √(S i i) * gaussianPDFReal 0 1 (μ i / √(S i i)) +
        (μ i ^ 2 + S i i) * cdf (gaussianReal 0 1) (μ i / √(S i i)) := by
  have hcoord := hasLaw_coord_of_hasLaw_multivariateGaussian hW hS i
  have hv : (⟨S i i, hS.diag_nonneg⟩ : ℝ≥0) = ⟨(√(S i i)) ^ 2, sq_nonneg _⟩ :=
    Nonneg.ext (Real.sq_sqrt hi.le).symm
  have hcoord' : HasLaw (fun ω ↦ W ω i)
      (gaussianReal (μ i) ⟨(√(S i i)) ^ 2, sq_nonneg _⟩) P := hv ▸ hcoord
  have hsq_sq : (√(S i i)) ^ 2 = S i i := Real.sq_sqrt hi.le
  rw [← integral_map (f := fun x : ℝ ↦ (max x 0) ^ 2) hcoord'.aemeasurable (by fun_prop),
    hcoord'.map_eq, integral_sq_max_zero_gaussianReal (μ i) (Real.sqrt_pos.mpr hi), hsq_sq]

/-- For `W ~ N(μ, S)` (`S.PosSemidef`) and `S i i = 0`, `𝔼[max (W i) 0] = max (μ i) 0` and
`𝔼[max (W i) 0 ^ 2] = (max (μ i) 0) ^ 2`. -/
theorem integral_max_zero_coord_of_var_zero
    {W : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hW : HasLaw W (multivariateGaussian μ S) P) (hS : S.PosSemidef) {i : ι} (hi : S i i = 0) :
    ∫ ω, max (W ω i) 0 ∂P = max (μ i) 0 ∧
      ∫ ω, (max (W ω i) 0) ^ 2 ∂P = (max (μ i) 0) ^ 2 := by
  have hcoord := hasLaw_coord_of_hasLaw_multivariateGaussian hW hS i
  have hv : (⟨S i i, hS.diag_nonneg⟩ : ℝ≥0) = 0 := Nonneg.ext hi
  have hcoord0 : HasLaw (fun ω ↦ W ω i) (gaussianReal (μ i) 0) P := hv ▸ hcoord
  refine ⟨?_, ?_⟩
  · rw [← integral_map (f := fun x : ℝ ↦ max x 0) hcoord0.aemeasurable (by fun_prop),
      hcoord0.map_eq, integral_max_zero_gaussianReal_zero_var]
  · rw [← integral_map (f := fun x : ℝ ↦ (max x 0) ^ 2) hcoord0.aemeasurable (by fun_prop),
      hcoord0.map_eq, integral_sq_max_zero_gaussianReal_zero_var]

end MultivariateCoordinates

end ProbabilityTheory

module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Reflection

/-!
# Relative Entropy of Beta Distributions and Trigamma Bregman Bounds

This module develops the Kullback–Leibler divergence theory of univariate standard
(`ProbabilityTheory.betaMeasure`) and affine-rescaled
(`(betaMeasure α β).map (fun x ↦ a + (b - a) * x)`) Beta probability distributions on `ℝ`,
together with rational enclosures for the trigamma function `Real.polygamma 1` and quadratic
Bregman upper bounds on relative entropy:

1. **Trigamma monotonicity and two-sided rational bounds**: strict positivity, strict antotonicity
   on `(0, ∞)`, and the telescoping Hurwitz-series bounds
   `1 / x < Real.polygamma 1 x ≤ 1 / x + 1 / x ^ 2` for `x > 0`.
2. **Mutual absolute continuity, log-likelihood ratio, and logarithmic moments**: absolute
   continuity of Beta laws, the almost-everywhere log-likelihood ratio formula on `(0, 1)`, and
   exact logarithmic moments
   `∫ x, Real.log x ∂betaMeasure α β = Real.digamma α - Real.digamma (α + β)` and
   `∫ x, Real.log (1 - x) ∂betaMeasure α β = Real.digamma β - Real.digamma (α + β)` obtained by
   differentiating fractional moments under the integral sign.
3. **Closed-form KL divergence, identifiability, and exponential-family projection**: closed-form
   Bregman expressions for `klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)` and its symmetric
   Jeffreys sum, shape identifiability `klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) = 0 ↔
   α₁ = α₂ ∧ β₁ = β₂`, and Csiszár's Pythagorean identity under prescribed logarithmic moments.
4. **Affine pushforward Beta invariance**: exact equality
   `klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))`
   `((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x)) =`
   `klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)` for `a < b` (and more generally `a ≠ b`).
5. **Quadratic Fisher-information / trigamma upper bounds**: coordinatewise and uniform trigamma
   quadratic bounds `(klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal ≤
   (1 / 2) * ((α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2) * Real.polygamma 1 c` (and hence
   `≤ (1 / 2) * ((α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2) * (1 / c + 1 / c ^ 2)`) whenever
   `α₁, β₁, α₂, β₂ ≥ c > 0`, together with affine-rescaled counterparts and explicit evaluations
   between `betaMeasure 1 1` and `betaMeasure 2 1`.

## Main declarations

* `InformationTheory.polygamma_one_pos`, `InformationTheory.strictAntiOn_polygamma_one_Ioi`,
  `InformationTheory.antitoneOn_polygamma_one_Ioi`, `InformationTheory.one_div_lt_polygamma_one`,
  `InformationTheory.polygamma_one_le_one_div_add_one_div_sq`: positivity, monotonicity, and
  two-sided rational bounds for the trigamma function on `(0, ∞)`.
* `InformationTheory.betaMeasure_absolutelyContinuous_betaMeasure`,
  `InformationTheory.llr_betaMeasure_ae_restrict_Ioo`, `InformationTheory.llr_betaMeasure_ae`,
  `InformationTheory.integrable_log_betaMeasure`, `InformationTheory.integral_log_betaMeasure`,
  `InformationTheory.integrable_log_one_sub_betaMeasure`,
  `InformationTheory.integral_log_one_sub_betaMeasure`: absolute continuity,
  log-likelihood ratio, and logarithmic moments of `betaMeasure`.
* `InformationTheory.integrable_llr_betaMeasure`, `InformationTheory.klDiv_betaMeasure_ne_top`,
  `InformationTheory.toReal_klDiv_betaMeasure`, `InformationTheory.klDiv_betaMeasure`,
  `InformationTheory.toReal_klDiv_betaMeasure_add_symm`, `InformationTheory.betaMeasure_eq_iff`,
  `InformationTheory.klDiv_betaMeasure_eq_zero_iff`,
  `InformationTheory.klDiv_eq_klDiv_betaMeasure_add`,
  `InformationTheory.klDiv_betaMeasure_le_klDiv`: closed-form relative entropy, identifiability,
  and exponential-family Pythagorean projection for `betaMeasure`.
* `InformationTheory.klDiv_map_affine_betaMeasure_of_ne`,
  `InformationTheory.klDiv_map_affine_betaMeasure`,
  `InformationTheory.klDiv_map_affine_betaMeasure_ne_top`,
  `InformationTheory.toReal_klDiv_map_affine_betaMeasure`: affine-pushforward invariance of `klDiv`
  for `(betaMeasure α β).map (fun x ↦ a + (b - a) * x)`.
* `InformationTheory.toReal_klDiv_betaMeasure_le_half_add_mul_polygamma_min`,
  `InformationTheory.toReal_klDiv_betaMeasure_le_mul_polygamma_one`,
  `InformationTheory.toReal_klDiv_betaMeasure_le_mul_one_div_add_sq`,
  `InformationTheory.toReal_klDiv_map_affine_betaMeasure_le_mul_polygamma_one`,
  `InformationTheory.toReal_klDiv_map_affine_betaMeasure_le_mul_one_div_add_sq`: quadratic trigamma
  and rational upper bounds on Beta relative entropy.
* `InformationTheory.toReal_klDiv_betaMeasure_one_one_two_one`,
  `InformationTheory.klDiv_betaMeasure_one_one_two_one`,
  `InformationTheory.toReal_klDiv_betaMeasure_two_one_one_one`,
  `InformationTheory.klDiv_betaMeasure_two_one_one_one`,
  `InformationTheory.klDiv_betaMeasure_one_one_two_one_pos`,
  `InformationTheory.exists_map_affine_betaMeasure_klDiv_witness`: explicit evaluations and
  non-vacuity witnesses.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Trigamma positivity, monotonicity, and rational bounds -/

section TrigammaBounds

private lemma hasSum_one_div_add_sq_polygamma_one {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ 1 / (x + k) ^ 2) (Real.polygamma 1 x) :=
  (Real.hasSum_polygamma_of_pos (le_refl 1) hx).congr_fun fun k ↦ by norm_num

/-- Strict positivity of the trigamma function on `(0, ∞)`: `0 < Real.polygamma 1 x` for `0 < x`.
-/
theorem polygamma_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.polygamma 1 x := by
  have h := Real.neg_one_pow_mul_polygamma_pos (le_refl 1) hx
  linarith [show (-1 : ℝ) ^ (1 + 1) * Real.polygamma 1 x = Real.polygamma 1 x by ring]

/-- The trigamma function `Real.polygamma 1` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_polygamma_one_Ioi : StrictAntiOn (Real.polygamma 1) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (Real.contDiffOn_polygamma_Ioi 1).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [← Real.polygamma_succ 1 x]
  have hpos := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hx
  linarith [show (-1 : ℝ) ^ (2 + 1) * Real.polygamma 2 x = -Real.polygamma 2 x by ring]

/-- The trigamma function `Real.polygamma 1` is antitone on `(0, ∞)`. -/
theorem antitoneOn_polygamma_one_Ioi : AntitoneOn (Real.polygamma 1) (Ioi 0) :=
  strictAntiOn_polygamma_one_Ioi.antitoneOn

/-- Strict lower rational bound on the trigamma function: `1 / x < Real.polygamma 1 x` for `x > 0`.
-/
theorem one_div_lt_polygamma_one {x : ℝ} (hx : 0 < x) : 1 / x < Real.polygamma 1 x := by
  have hlim : Tendsto (fun N : ℕ ↦ 1 / x - 1 / (x + N)) atTop (𝓝 (1 / x)) := by
    have h0 : Tendsto (fun N : ℕ ↦ (x + (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    simpa [one_div] using tendsto_const_nhds.sub h0
  have htel : HasSum (fun k : ℕ ↦ 1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ))) (1 / x) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) (1 / x)).mpr ?_
    · have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hxk (by push_cast; linarith))
    · refine hlim.congr fun N ↦ ?_
      simpa using (Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (x + k)) N).symm
  refine hasSum_lt (i := 0) (fun k ↦ ?_) ?_ htel (hasSum_one_div_add_sq_polygamma_one hx)
  · have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxk1 : 0 < x + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_sub_div _ _ hxk.ne' hxk1.ne', show (1 : ℝ) * (x + ↑(k + 1)) - (x + k) * 1 = 1 by
      push_cast; ring]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hxk) (by push_cast; nlinarith)
  · have hx1 : 0 < x + 1 := by linarith
    simp only [Nat.cast_zero, add_zero, Nat.zero_add, Nat.cast_one]
    rw [div_sub_div _ _ hx.ne' hx1.ne', show (1 : ℝ) * (x + 1) - x * 1 = 1 by ring]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos hx) (by nlinarith)

/-- Uniform rational upper bound on the trigamma function: for every `x > 0`,
`Real.polygamma 1 x ≤ 1 / x + 1 / x ^ 2`. -/
theorem polygamma_one_le_one_div_add_one_div_sq {x : ℝ} (hx : 0 < x) :
    Real.polygamma 1 x ≤ 1 / x + 1 / x ^ 2 := by
  have htail := (hasSum_nat_add_iff' 1).mpr (hasSum_one_div_add_sq_polygamma_one hx)
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero] at htail
  have hsub : Real.polygamma 1 x - 1 / x ^ 2 ≤ 1 / x := by
    refine le_of_tendsto' htail.tendsto_sum_nat fun N ↦ ?_
    calc
      ∑ m ∈ Finset.range N, 1 / (x + ((m + 1 : ℕ) : ℝ)) ^ 2
        ≤ ∑ m ∈ Finset.range N, (1 / (x + m) - 1 / (x + ((m + 1 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hxm : 0 < x + m := by linarith [Nat.cast_nonneg (α := ℝ) m]
          have hxm1 : 0 < x + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          rw [div_sub_div _ _ hxm.ne' hxm1.ne',
            show (1 : ℝ) * (x + ↑(m + 1)) - (x + m) * 1 = 1 by push_cast; ring]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
      _ = 1 / x - 1 / (x + N) := by
          simpa using Finset.sum_range_sub' (fun m : ℕ ↦ 1 / (x + m)) N
      _ ≤ 1 / x := sub_le_self _ (by
          have : 0 < x + N := by linarith [Nat.cast_nonneg (α := ℝ) N]
          positivity)
  linarith

end TrigammaBounds

/-! ### Mutual absolute continuity, log-likelihood ratio, and logarithmic moments -/

section BetaAbsoluteContinuityAndLogMoments

private lemma ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma add_natCast_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : x + k ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma betaMeasure_ac_restrict_Ioo (α β : ℝ) :
    betaMeasure α β ≪ volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
  exact withDensity_absolutelyContinuous _ _

private lemma restrict_Ioo_ac_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    volume.restrict (Ioo (0 : ℝ) 1) ≪ betaMeasure α β := by
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
  refine MeasureTheory.absolutelyContinuous_withDensity_ofReal
    (measurable_betaPDFReal α β).aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact betaPDFReal_pos hx.1 hx.2 hα hβ

/-- Every Beta measure `betaMeasure α₁ β₁` is absolutely continuous with respect to any
positive-shape Beta measure `betaMeasure α₂ β₂`; in particular, any two positive-shape Beta
measures on `ℝ` are mutually absolutely continuous. -/
theorem betaMeasure_absolutelyContinuous_betaMeasure (α₁ β₁ : ℝ) {α₂ β₂ : ℝ}
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    betaMeasure α₁ β₁ ≪ betaMeasure α₂ β₂ :=
  (betaMeasure_ac_restrict_Ioo α₁ β₁).trans (restrict_Ioo_ac_betaMeasure hα₂ hβ₂)

private lemma rnDeriv_betaMeasure_restrict_Ioo (α β : ℝ) :
    (betaMeasure α β).rnDeriv (volume.restrict (Ioo (0 : ℝ) 1)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      betaPDF α β := by
  have hm : Measurable (betaPDF α β) := (measurable_betaPDFReal α β).ennreal_ofReal
  simpa only [← TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo] using
    Measure.rnDeriv_withDensity (volume.restrict (Ioo (0 : ℝ) 1)) hm

/-- For positive shape parameters, the log-likelihood ratio between `betaMeasure α₁ β₁` and
`betaMeasure α₂ β₂` agrees almost everywhere on `(0, 1)` (with respect to Lebesgue measure) with
`x ↦ log (beta α₂ β₂ / beta α₁ β₁) + (α₁ - α₂) * log x + (β₁ - β₂) * log (1 - x)`. -/
theorem llr_betaMeasure_ae_restrict_Ioo {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    llr (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ Real.log (beta α₂ β₂ / beta α₁ β₁) +
        (α₁ - α₂) * Real.log x + (β₁ - β₂) * Real.log (1 - x) := by
  have _ : IsProbabilityMeasure (betaMeasure α₁ β₁) := isProbabilityMeasureBeta hα₁ hβ₁
  have _ : IsProbabilityMeasure (betaMeasure α₂ β₂) := isProbabilityMeasureBeta hα₂ hβ₂
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  have hac₂ : μ₀ ≪ betaMeasure α₂ β₂ := restrict_Ioo_ac_betaMeasure hα₂ hβ₂
  have hdiv : (betaMeasure α₁ β₁).rnDeriv (betaMeasure α₂ β₂) =ᵐ[μ₀]
      fun x ↦ (betaMeasure α₁ β₁).rnDeriv μ₀ x / (betaMeasure α₂ β₂).rnDeriv μ₀ x :=
    hac₂.ae_le (Measure.rnDeriv_eq_div (betaMeasure_ac_restrict_Ioo α₁ β₁)
      (betaMeasure_ac_restrict_Ioo α₂ β₂))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hdiv,
    rnDeriv_betaMeasure_restrict_Ioo α₁ β₁, rnDeriv_betaMeasure_restrict_Ioo α₂ β₂]
    with x hx hdx h₁ h₂
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hb₁ : 0 < beta α₁ β₁ := beta_pos hα₁ hβ₁
  have hb₂ : 0 < beta α₂ β₂ := beta_pos hα₂ hβ₂
  have hp₁ : 0 < betaPDFReal α₁ β₁ x := betaPDFReal_pos hx.1 hx.2 hα₁ hβ₁
  have hp₂ : 0 < betaPDFReal α₂ β₂ x := betaPDFReal_pos hx.1 hx.2 hα₂ hβ₂
  rw [llr, hdx, h₁, h₂, betaPDF, betaPDF, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hp₁.le, ENNReal.toReal_ofReal hp₂.le,
    Real.log_div hp₁.ne' hp₂.ne', betaPDFReal, betaPDFReal,
    ite_eq_left ⟨hx.1, hx.2⟩, ite_eq_left ⟨hx.1, hx.2⟩,
    Real.log_mul (mul_pos (one_div_pos.mpr hb₁) (Real.rpow_pos_of_pos hx0 _)).ne'
      (Real.rpow_pos_of_pos hx1 _).ne',
    Real.log_mul (one_div_pos.mpr hb₁).ne' (Real.rpow_pos_of_pos hx0 _).ne',
    Real.log_mul (mul_pos (one_div_pos.mpr hb₂) (Real.rpow_pos_of_pos hx0 _)).ne'
      (Real.rpow_pos_of_pos hx1 _).ne',
    Real.log_mul (one_div_pos.mpr hb₂).ne' (Real.rpow_pos_of_pos hx0 _).ne',
    one_div, one_div, Real.log_inv, Real.log_inv,
    Real.log_rpow hx0, Real.log_rpow hx1, Real.log_rpow hx0, Real.log_rpow hx1,
    Real.log_div hb₂.ne' hb₁.ne']
  ring

/-- For positive shape parameters, the log-likelihood ratio between `betaMeasure α₁ β₁` and
`betaMeasure α₂ β₂` agrees `betaMeasure α₁ β₁`-almost everywhere with
`x ↦ log (beta α₂ β₂ / beta α₁ β₁) + (α₁ - α₂) * log x + (β₁ - β₂) * log (1 - x)`. -/
theorem llr_betaMeasure_ae {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    llr (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) =ᵐ[betaMeasure α₁ β₁]
      fun x ↦ Real.log (beta α₂ β₂ / beta α₁ β₁) +
        (α₁ - α₂) * Real.log x + (β₁ - β₂) * Real.log (1 - x) :=
  (betaMeasure_ac_restrict_Ioo α₁ β₁).ae_le (llr_betaMeasure_ae_restrict_Ioo hα₁ hβ₁ hα₂ hβ₂)

private lemma log_beta_eq_log_Gamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Real.log (beta α β) =
      Real.log (Real.Gamma α) + Real.log (Real.Gamma β) - Real.log (Real.Gamma (α + β)) := by
  rw [ProbabilityTheory.beta,
    Real.log_div (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ)).ne'
      (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne',
    Real.log_mul (Real.Gamma_pos_of_pos hα).ne' (Real.Gamma_pos_of_pos hβ).ne']

private lemma hasDerivAt_log_beta_line {α₀ β₀ u v t : ℝ}
    (hαt : 0 < α₀ + t * u) (hβt : 0 < β₀ + t * v) :
    HasDerivAt (fun s ↦ Real.log (beta (α₀ + s * u) (β₀ + s * v)))
      (u * Real.digamma (α₀ + t * u) + v * Real.digamma (β₀ + t * v) -
        (u + v) * Real.digamma (α₀ + t * u + (β₀ + t * v))) t := by
  have hopen : IsOpen {s : ℝ | 0 < α₀ + s * u ∧ 0 < β₀ + s * v} :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).inter
      (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const)))
  have hev : (fun s ↦ (Real.log ∘ Real.Gamma) (α₀ + s * u) +
        (Real.log ∘ Real.Gamma) (β₀ + s * v) -
        (Real.log ∘ Real.Gamma) ((α₀ + β₀) + s * (u + v))) =ᶠ[𝓝 t]
      fun s ↦ Real.log (beta (α₀ + s * u) (β₀ + s * v)) := by
    filter_upwards [hopen.mem_nhds ⟨hαt, hβt⟩] with s ⟨hαs, hβs⟩
    simp only [Function.comp_apply,
      show (α₀ + β₀) + s * (u + v) = (α₀ + s * u) + (β₀ + s * v) by ring]
    exact (log_beta_eq_log_Gamma hαs hβs).symm
  have hd₁ : HasDerivAt (fun s ↦ (Real.log ∘ Real.Gamma) (α₀ + s * u))
      (u * Real.digamma (α₀ + t * u)) t :=
    ((Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos hαt)).comp t
      (((hasDerivAt_id t).mul_const u).const_add α₀)).congr_deriv (by ring)
  have hd₂ : HasDerivAt (fun s ↦ (Real.log ∘ Real.Gamma) (β₀ + s * v))
      (v * Real.digamma (β₀ + t * v)) t :=
    ((Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos hβt)).comp t
      (((hasDerivAt_id t).mul_const v).const_add β₀)).congr_deriv (by ring)
  have hd₃ : HasDerivAt (fun s ↦ (Real.log ∘ Real.Gamma) ((α₀ + β₀) + s * (u + v)))
      ((u + v) * Real.digamma (α₀ + t * u + (β₀ + t * v))) t := by
    have hsum : 0 < (α₀ + β₀) + t * (u + v) := by linarith
    refine ((Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos hsum)).comp t
      (((hasDerivAt_id t).mul_const (u + v)).const_add (α₀ + β₀))).congr_deriv ?_
    rw [show (α₀ + β₀) + t * (u + v) = α₀ + t * u + (β₀ + t * v) by ring]; ring
  exact ((hd₁.add hd₂).sub hd₃).congr_of_eventuallyEq hev.symm

private lemma integrable_and_hasDerivAt_rpow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable Real.log (betaMeasure α β) ∧
      HasDerivAt (fun s : ℝ ↦ ∫ x, x ^ s ∂betaMeasure α β)
        (∫ x, Real.log x ∂betaMeasure α β) 0 := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  let B : ℝ → ℝ := fun x ↦ (4 / α) * (x ^ (-3 * α / 4) * (1 - x) ^ (0 : ℝ))
  have hB_int : Integrable B (betaMeasure α β) :=
    ((TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hα hβ).mpr
      ⟨by linarith, by linarith⟩).const_mul (4 / α)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := betaMeasure α β) (F := fun s x ↦ x ^ s) (F' := fun s x ↦ x ^ s * Real.log x)
    (bound := B) (s := Metric.ball (0 : ℝ) (α / 2)) (x₀ := 0)
    (Metric.ball_mem_nhds 0 (half_pos hα))
    (Eventually.of_forall fun s ↦ (by fun_prop : Measurable fun x : ℝ ↦ x ^ s).aestronglyMeasurable)
    (by simp [Real.rpow_zero])
    (by fun_prop) ?_ hB_int ?_
  · simpa only [Real.rpow_zero, one_mul] using hdom
  · filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hs_lo : -α / 2 ≤ s := by linarith [(abs_lt.mp hs).1]
    have hx_pow : x ^ s ≤ x ^ (-α / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hs_lo
    have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
    have hy_pos : 0 < x ^ (-α / 4) := Real.rpow_pos_of_pos hx.1 _
    have hlog_bound : -Real.log x ≤ (4 / α) * x ^ (-α / 4) := by
      have h1 := Real.log_le_sub_one_of_pos hy_pos
      rw [Real.log_rpow hx.1] at h1
      have h2 : (-α / 4) * Real.log x ≤ x ^ (-α / 4) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 / α)
      have hcancel : (4 / α) * ((-α / 4) * Real.log x) = -Real.log x := by
        field_simp [hα.ne']
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 s),
      abs_of_nonpos hlog_nonpos]
    calc
      x ^ s * -Real.log x ≤ x ^ (-α / 2) * ((4 / α) * x ^ (-α / 4)) :=
        mul_le_mul hx_pow hlog_bound (neg_nonneg.mpr hlog_nonpos)
          (Real.rpow_pos_of_pos hx.1 _).le
      _ = B x := by
        dsimp only [B]
        rw [Real.rpow_zero, mul_one, mul_left_comm, ← Real.rpow_add hx.1]
        congr 2; ring
  · filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx s _
    exact ((hasDerivAt_id s).const_rpow hx.1).congr_deriv (by simp [mul_comm])

/-- `Real.log` is integrable under `betaMeasure α β` for all `0 < α` and `0 < β`. -/
theorem integrable_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable Real.log (betaMeasure α β) :=
  (integrable_and_hasDerivAt_rpow_betaMeasure hα hβ).1

/-- Exact logarithmic moment of the standard Beta distribution: for `0 < α` and `0 < β`,
`∫ x, Real.log x ∂betaMeasure α β = Real.digamma α - Real.digamma (α + β)`. -/
theorem integral_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, Real.log x ∂betaMeasure α β = Real.digamma α - Real.digamma (α + β) := by
  have hd_int := (integrable_and_hasDerivAt_rpow_betaMeasure hα hβ).2
  have hd_log := hasDerivAt_log_beta_line (α₀ := α) (β₀ := β) (u := 1) (v := 0) (t := 0)
    (by simpa using hα) (by simpa using hβ)
  simp only [mul_one, mul_zero, add_zero, one_mul, zero_mul] at hd_log
  have hd_beta : HasDerivAt (fun s : ℝ ↦ beta (α + s) β / beta α β)
      (Real.digamma α - Real.digamma (α + β)) 0 := by
    have hexp := (hd_log.exp.div_const (beta α β)).congr_deriv (by
      rw [add_zero, Real.exp_log (beta_pos hα hβ), mul_div_cancel_left₀ _ (beta_pos hα hβ).ne'])
    refine hexp.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hα)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hαs : 0 < α + s := by linarith [(abs_lt.mp hs).1]
    simp only [Real.exp_log (beta_pos hαs hβ)]
  have hev : (fun s : ℝ ↦ ∫ x, x ^ s ∂betaMeasure α β) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ beta (α + s) β / beta α β := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hα)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hαs : 0 < α + s := by linarith [(abs_lt.mp hs).1]
    have h := TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
      (q := s) (s := 0) hα hβ hαs (by linarith)
    simpa only [Real.rpow_zero, mul_one, add_zero] using h
  exact (hd_int.congr_of_eventuallyEq hev.symm).unique hd_beta

/-- `x ↦ Real.log (1 - x)` is integrable under `betaMeasure α β` for all `0 < α` and `0 < β`. -/
theorem integrable_log_one_sub_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x ↦ Real.log (1 - x)) (betaMeasure α β) := by
  have h := integrable_log_betaMeasure hβ hα
  rw [← TauCeti.Probability.betaMeasure_map_one_sub α β] at h
  exact (integrable_map_measure Real.measurable_log.aestronglyMeasurable
    (by fun_prop : Measurable fun x : ℝ ↦ 1 - x).aemeasurable).mp h

/-- Exact complementary logarithmic moment of the standard Beta distribution: for `0 < α` and
`0 < β`, `∫ x, Real.log (1 - x) ∂betaMeasure α β = Real.digamma β - Real.digamma (α + β)`. -/
theorem integral_log_one_sub_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, Real.log (1 - x) ∂betaMeasure α β = Real.digamma β - Real.digamma (α + β) := by
  have hm : AEMeasurable (fun x : ℝ ↦ 1 - x) (betaMeasure α β) :=
    (by fun_prop : Measurable fun x : ℝ ↦ 1 - x).aemeasurable
  calc
    ∫ x, Real.log (1 - x) ∂betaMeasure α β
      = ∫ y, Real.log y ∂((betaMeasure α β).map (fun x ↦ 1 - x)) :=
        (integral_map hm Real.measurable_log.aestronglyMeasurable).symm
    _ = ∫ y, Real.log y ∂betaMeasure β α := by rw [TauCeti.Probability.betaMeasure_map_one_sub]
    _ = Real.digamma β - Real.digamma (α + β) := by
        rw [integral_log_betaMeasure hβ hα, add_comm β α]

end BetaAbsoluteContinuityAndLogMoments

/-! ### Closed-form relative entropy, identifiability, and exponential-family projection -/

section ClosedFormAndPythagorean

private lemma integrable_linear_log_of_integrable {P : Measure ℝ} [IsFiniteMeasure P]
    (hlog : Integrable Real.log P) (hlog1 : Integrable (fun x ↦ Real.log (1 - x)) P)
    (c a b : ℝ) :
    Integrable (fun x ↦ c + a * Real.log x + b * Real.log (1 - x)) P :=
  ((integrable_const c).add (hlog.const_mul a)).add (hlog1.const_mul b)

private lemma integral_linear_log_of_integrable {P : Measure ℝ} [IsProbabilityMeasure P]
    (hlog : Integrable Real.log P) (hlog1 : Integrable (fun x ↦ Real.log (1 - x)) P)
    (c a b : ℝ) :
    ∫ x, (c + a * Real.log x + b * Real.log (1 - x)) ∂P =
      c + a * (∫ x, Real.log x ∂P) + b * (∫ x, Real.log (1 - x) ∂P) := by
  rw [integral_add (f := fun x ↦ c + a * Real.log x) (g := fun x ↦ b * Real.log (1 - x))
      ((integrable_const c).add (hlog.const_mul a)) (hlog1.const_mul b),
    integral_add (f := fun _ ↦ c) (g := fun x ↦ a * Real.log x)
      (integrable_const c) (hlog.const_mul a),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul]

/-- For positive shape parameters, `llr (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)` is integrable
under `betaMeasure α₁ β₁`. -/
theorem integrable_llr_betaMeasure {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    Integrable (llr (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)) (betaMeasure α₁ β₁) := by
  have _ : IsProbabilityMeasure (betaMeasure α₁ β₁) := isProbabilityMeasureBeta hα₁ hβ₁
  exact (integrable_congr (llr_betaMeasure_ae hα₁ hβ₁ hα₂ hβ₂)).mpr
    (integrable_linear_log_of_integrable (integrable_log_betaMeasure hα₁ hβ₁)
      (integrable_log_one_sub_betaMeasure hα₁ hβ₁) _ _ _)

/-- Relative entropy between any two positive-shape standard Beta distributions on `ℝ` is finite.
-/
theorem klDiv_betaMeasure_ne_top {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) ≠ ∞ :=
  klDiv_ne_top (betaMeasure_absolutelyContinuous_betaMeasure α₁ β₁ hα₂ hβ₂)
    (integrable_llr_betaMeasure hα₁ hβ₁ hα₂ hβ₂)

/-- Real-valued closed-form Kullback–Leibler divergence between two positive-shape standard Beta
distributions on `ℝ`, expressed as the Bregman divergence of `log ∘ beta`:
`(klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal =
  log (beta α₂ β₂ / beta α₁ β₁) + (α₁ - α₂) * (digamma α₁ - digamma (α₁ + β₁)) +
    (β₁ - β₂) * (digamma β₁ - digamma (α₁ + β₁))`. -/
theorem toReal_klDiv_betaMeasure {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    (klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal =
      Real.log (beta α₂ β₂ / beta α₁ β₁) +
        (α₁ - α₂) * (Real.digamma α₁ - Real.digamma (α₁ + β₁)) +
        (β₁ - β₂) * (Real.digamma β₁ - Real.digamma (α₁ + β₁)) := by
  have _ : IsProbabilityMeasure (betaMeasure α₁ β₁) := isProbabilityMeasureBeta hα₁ hβ₁
  have _ : IsProbabilityMeasure (betaMeasure α₂ β₂) := isProbabilityMeasureBeta hα₂ hβ₂
  rw [toReal_klDiv_of_measure_eq (betaMeasure_absolutelyContinuous_betaMeasure α₁ β₁ hα₂ hβ₂)
      (by simp),
    integral_congr_ae (llr_betaMeasure_ae hα₁ hβ₁ hα₂ hβ₂),
    integral_linear_log_of_integrable (integrable_log_betaMeasure hα₁ hβ₁)
      (integrable_log_one_sub_betaMeasure hα₁ hβ₁),
    integral_log_betaMeasure hα₁ hβ₁, integral_log_one_sub_betaMeasure hα₁ hβ₁]

/-- Extended-nonnegative closed-form Kullback–Leibler divergence between two positive-shape
standard Beta distributions on `ℝ`. -/
theorem klDiv_betaMeasure {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) =
      ENNReal.ofReal (Real.log (beta α₂ β₂ / beta α₁ β₁) +
        (α₁ - α₂) * (Real.digamma α₁ - Real.digamma (α₁ + β₁)) +
        (β₁ - β₂) * (Real.digamma β₁ - Real.digamma (α₁ + β₁))) := by
  rw [← ENNReal.ofReal_toReal (klDiv_betaMeasure_ne_top hα₁ hβ₁ hα₂ hβ₂),
    toReal_klDiv_betaMeasure hα₁ hβ₁ hα₂ hβ₂]

/-- Real-valued closed form for the symmetric (Jeffreys) divergence sum of two positive-shape
standard Beta distributions on `ℝ`. -/
theorem toReal_klDiv_betaMeasure_add_symm {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    (klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) +
        klDiv (betaMeasure α₂ β₂) (betaMeasure α₁ β₁)).toReal =
      (α₁ - α₂) * (Real.digamma α₁ - Real.digamma α₂) +
        (β₁ - β₂) * (Real.digamma β₁ - Real.digamma β₂) -
        (α₁ + β₁ - (α₂ + β₂)) * (Real.digamma (α₁ + β₁) - Real.digamma (α₂ + β₂)) := by
  have hb₁ : (beta α₁ β₁) ≠ 0 := (beta_pos hα₁ hβ₁).ne'
  have hb₂ : (beta α₂ β₂) ≠ 0 := (beta_pos hα₂ hβ₂).ne'
  rw [ENNReal.toReal_add (klDiv_betaMeasure_ne_top hα₁ hβ₁ hα₂ hβ₂)
      (klDiv_betaMeasure_ne_top hα₂ hβ₂ hα₁ hβ₁),
    toReal_klDiv_betaMeasure hα₁ hβ₁ hα₂ hβ₂,
    toReal_klDiv_betaMeasure hα₂ hβ₂ hα₁ hβ₁,
    Real.log_div hb₂ hb₁, Real.log_div hb₁ hb₂]
  ring

/-- Shape-parameter identifiability for `betaMeasure`: two positive-shape Beta distributions on `ℝ`
coincide if and only if their shape parameters coincide. -/
theorem betaMeasure_eq_iff {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    betaMeasure α₁ β₁ = betaMeasure α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hm : ∫ x, x ∂betaMeasure α₁ β₁ = ∫ x, x ∂betaMeasure α₂ β₂ := by rw [heq]
  have hv : variance id (betaMeasure α₁ β₁) = variance id (betaMeasure α₂ β₂) := by rw [heq]
  rw [TauCeti.Probability.integral_id_betaMeasure hα₁ hβ₁,
    TauCeti.Probability.integral_id_betaMeasure hα₂ hβ₂] at hm
  rw [TauCeti.Probability.variance_id_betaMeasure hα₁ hβ₁,
    TauCeti.Probability.variance_id_betaMeasure hα₂ hβ₂] at hv
  have hs₁ : 0 < α₁ + β₁ := add_pos hα₁ hβ₁
  have hs₂ : 0 < α₂ + β₂ := add_pos hα₂ hβ₂
  have hm' : β₁ / (α₁ + β₁) = β₂ / (α₂ + β₂) := by
    have h1 : 1 - α₁ / (α₁ + β₁) = β₁ / (α₁ + β₁) := by field_simp [hs₁.ne']; ring
    have h2 : 1 - α₂ / (α₂ + β₂) = β₂ / (α₂ + β₂) := by field_simp [hs₂.ne']; ring
    linarith
  have hv_rw₁ : α₁ * β₁ / ((α₁ + β₁) ^ 2 * (α₁ + β₁ + 1)) =
      (α₁ / (α₁ + β₁)) * (β₁ / (α₁ + β₁)) * (1 / (α₁ + β₁ + 1)) := by
    field_simp [hs₁.ne', show α₁ + β₁ + 1 ≠ 0 by linarith]
  have hv_rw₂ : α₂ * β₂ / ((α₂ + β₂) ^ 2 * (α₂ + β₂ + 1)) =
      (α₂ / (α₂ + β₂)) * (β₂ / (α₂ + β₂)) * (1 / (α₂ + β₂ + 1)) := by
    field_simp [hs₂.ne', show α₂ + β₂ + 1 ≠ 0 by linarith]
  rw [hv_rw₁, hv_rw₂, hm, hm'] at hv
  have hprod_pos : 0 < (α₂ / (α₂ + β₂)) * (β₂ / (α₂ + β₂)) := by positivity
  have hinv_eq : 1 / (α₁ + β₁ + 1) = 1 / (α₂ + β₂ + 1) :=
    mul_left_cancel₀ hprod_pos.ne' hv
  have hsum_eq : α₁ + β₁ = α₂ + β₂ := by
    have h1 : 0 < α₁ + β₁ + 1 := by linarith
    have h2 : 0 < α₂ + β₂ + 1 := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hinv_eq
    linarith
  have hα_eq : α₁ = α₂ := by
    rw [hsum_eq, div_left_inj₀ hs₂.ne'] at hm
    exact hm
  exact ⟨hα_eq, by linarith⟩

/-- Relative entropy between two positive-shape standard Beta distributions vanishes if and only if
both shape parameters coincide. -/
theorem klDiv_betaMeasure_eq_zero_iff {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) = 0 ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  have _ : IsProbabilityMeasure (betaMeasure α₁ β₁) := isProbabilityMeasureBeta hα₁ hβ₁
  have _ : IsProbabilityMeasure (betaMeasure α₂ β₂) := isProbabilityMeasureBeta hα₂ hβ₂
  rw [klDiv_eq_zero_iff, betaMeasure_eq_iff hα₁ hβ₁ hα₂ hβ₂]

/-- **Beta exponential-family Pythagorean identity**: for any Borel probability measure `P` on `ℝ`
under which `Real.log` and `x ↦ Real.log (1 - x)` are integrable with the logarithmic moments of
`betaMeasure α β` (`0 < α`, `0 < β`), and every reference Beta law `betaMeasure α₀ β₀`
(`0 < α₀`, `0 < β₀`),
`klDiv P (betaMeasure α₀ β₀) =
  klDiv P (betaMeasure α β) + klDiv (betaMeasure α β) (betaMeasure α₀ β₀)`. -/
theorem klDiv_eq_klDiv_betaMeasure_add {P : Measure ℝ} [IsProbabilityMeasure P]
    (hlog : Integrable Real.log P) (hlog1 : Integrable (fun x ↦ Real.log (1 - x)) P)
    {α β α₀ β₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hm₁ : ∫ x, Real.log x ∂P = Real.digamma α - Real.digamma (α + β))
    (hm₂ : ∫ x, Real.log (1 - x) ∂P = Real.digamma β - Real.digamma (α + β)) :
    klDiv P (betaMeasure α₀ β₀) =
      klDiv P (betaMeasure α β) + klDiv (betaMeasure α β) (betaMeasure α₀ β₀) := by
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have _ : IsProbabilityMeasure (betaMeasure α₀ β₀) := isProbabilityMeasureBeta hα₀ hβ₀
  by_cases hac : P ≪ betaMeasure α β
  · have hac₀ := betaMeasure_absolutelyContinuous_betaMeasure α β hα₀ hβ₀
    have hllr_ae := llr_betaMeasure_ae hα hβ hα₀ hβ₀
    have hllr_P := hac.ae_le hllr_ae
    have hint_P : Integrable (llr (betaMeasure α β) (betaMeasure α₀ β₀)) P :=
      (integrable_congr hllr_P).mpr (integrable_linear_log_of_integrable hlog hlog1 _ _ _)
    have hint_B := integrable_llr_betaMeasure hα hβ hα₀ hβ₀
    refine TauCeti.klDiv_eq_klDiv_add_klDiv hac hac₀ hint_P hint_B ?_
    rw [integral_congr_ae hllr_P, integral_congr_ae hllr_ae,
      integral_linear_log_of_integrable hlog hlog1,
      integral_linear_log_of_integrable (integrable_log_betaMeasure hα hβ)
        (integrable_log_one_sub_betaMeasure hα hβ),
      hm₁, hm₂, integral_log_betaMeasure hα hβ, integral_log_one_sub_betaMeasure hα hβ]
  · have hac' : ¬ P ≪ betaMeasure α₀ β₀ := fun h ↦
      hac (h.trans (betaMeasure_absolutelyContinuous_betaMeasure α₀ β₀ hα hβ))
    rw [klDiv_of_not_ac hac', klDiv_of_not_ac hac, top_add]

/-- **Minimum-relative-entropy optimality of Beta laws**: among all Borel probability measures `P`
on `ℝ` matching the logarithmic moments of `betaMeasure α β` (`0 < α`, `0 < β`), `betaMeasure α β`
minimizes `klDiv · (betaMeasure α₀ β₀)` against every reference Beta law `betaMeasure α₀ β₀`
(`0 < α₀`, `0 < β₀`). -/
theorem klDiv_betaMeasure_le_klDiv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hlog : Integrable Real.log P) (hlog1 : Integrable (fun x ↦ Real.log (1 - x)) P)
    {α β α₀ β₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hm₁ : ∫ x, Real.log x ∂P = Real.digamma α - Real.digamma (α + β))
    (hm₂ : ∫ x, Real.log (1 - x) ∂P = Real.digamma β - Real.digamma (α + β)) :
    klDiv (betaMeasure α β) (betaMeasure α₀ β₀) ≤ klDiv P (betaMeasure α₀ β₀) := by
  rw [klDiv_eq_klDiv_betaMeasure_add hlog hlog1 hα hβ hα₀ hβ₀ hm₁ hm₂]
  exact le_add_self

end ClosedFormAndPythagorean

/-! ### Measurable-equivalence and affine pushforward invariance -/

section AffineInvariance

/-- Invariance of Kullback–Leibler divergence under pushforward along a measurable equivalence
between finite-measure spaces. -/
private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  apply le_antisymm (klDiv_map_le μ ν e.measurable)
  have hμ : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have hν : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have _ : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have _ : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  calc
    klDiv μ ν = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [hμ, hν]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le _ _ e.symm.measurable

/-- Affine pushforward invariance of relative entropy for Beta laws pushed forward along
`x ↦ a + (b - a) * x` with distinct endpoints `a ≠ b`. -/
theorem klDiv_map_affine_betaMeasure_of_ne {α₁ β₁ α₂ β₂ a b : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hab : a ≠ b) :
    klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x)) =
      klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) := by
  have _ : IsProbabilityMeasure (betaMeasure α₁ β₁) := isProbabilityMeasureBeta hα₁ hβ₁
  have _ : IsProbabilityMeasure (betaMeasure α₂ β₂) := isProbabilityMeasureBeta hα₂ hβ₂
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let h : ℝ ≃ₜ ℝ :=
    { toFun := fun x ↦ a + (b - a) * x
      invFun := fun y ↦ (y - a) / (b - a)
      left_inv := fun x ↦ by field_simp [hne]; ring
      right_inv := fun y ↦ by field_simp [hne]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact klDiv_map_measurableEquiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) h.toMeasurableEquiv

/-- Affine pushforward invariance of relative entropy for Beta laws pushed forward to `[a, b]`
(`a < b`): `klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))`
`((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x))` equals
`klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)`. -/
theorem klDiv_map_affine_betaMeasure {α₁ β₁ α₂ β₂ a b : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hab : a < b) :
    klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x)) =
      klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) :=
  klDiv_map_affine_betaMeasure_of_ne hα₁ hβ₁ hα₂ hβ₂ hab.ne

/-- Finiteness of relative entropy between two positive-shape Beta laws pushed forward along the
same affine map `x ↦ a + (b - a) * x` (`a < b`). -/
theorem klDiv_map_affine_betaMeasure_ne_top {α₁ β₁ α₂ β₂ a b : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hab : a < b) :
    klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
      ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x)) ≠ ∞ := by
  rw [klDiv_map_affine_betaMeasure hα₁ hβ₁ hα₂ hβ₂ hab]
  exact klDiv_betaMeasure_ne_top hα₁ hβ₁ hα₂ hβ₂

/-- Real-valued closed-form Kullback–Leibler divergence between two positive-shape Beta laws pushed
forward along the same affine map `x ↦ a + (b - a) * x` (`a < b`). -/
theorem toReal_klDiv_map_affine_betaMeasure {α₁ β₁ α₂ β₂ a b : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hab : a < b) :
    (klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x))).toReal =
      Real.log (beta α₂ β₂ / beta α₁ β₁) +
        (α₁ - α₂) * (Real.digamma α₁ - Real.digamma (α₁ + β₁)) +
        (β₁ - β₂) * (Real.digamma β₁ - Real.digamma (α₁ + β₁)) := by
  rw [klDiv_map_affine_betaMeasure hα₁ hβ₁ hα₂ hβ₂ hab,
    toReal_klDiv_betaMeasure hα₁ hβ₁ hα₂ hβ₂]

end AffineInvariance

/-! ### Quadratic Fisher-information / trigamma upper bounds -/

section QuadraticTrigammaBounds

private lemma hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.digamma (Real.polygamma 1 x) x := by
  have hd : DifferentiableAt ℝ Real.digamma x := by
    simpa [funext Real.polygamma_zero] using
      Real.differentiableAt_polygamma 0 (add_natCast_ne_zero_of_pos hx)
  simpa only [← Real.polygamma_one x] using hd.hasDerivAt

/-- Coordinatewise quadratic trigamma upper bound on the relative entropy of standard Beta
distributions: for all `0 < α₁, β₁, α₂, β₂`,
`(klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal ≤
  (1 / 2) * ((α₁ - α₂) ^ 2 * polygamma 1 (min α₁ α₂) +
    (β₁ - β₂) ^ 2 * polygamma 1 (min β₁ β₂))`. -/
theorem toReal_klDiv_betaMeasure_le_half_add_mul_polygamma_min
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    (klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal ≤
      (1 / 2) * ((α₁ - α₂) ^ 2 * Real.polygamma 1 (min α₁ α₂) +
        (β₁ - β₂) ^ 2 * Real.polygamma 1 (min β₁ β₂)) := by
  let u := α₂ - α₁
  let v := β₂ - β₁
  let M := u ^ 2 * Real.polygamma 1 (min α₁ α₂) + v ^ 2 * Real.polygamma 1 (min β₁ β₂)
  let g : ℝ → ℝ := fun t ↦ Real.log (beta (α₁ + t * u) (β₁ + t * v))
  let g' : ℝ → ℝ := fun t ↦
    u * Real.digamma (α₁ + t * u) + v * Real.digamma (β₁ + t * v) -
      (u + v) * Real.digamma (α₁ + t * u + (β₁ + t * v))
  let φ : ℝ → ℝ := fun t ↦ g t - g 0 - t * g' 0 - (1 / 2) * M * t ^ 2
  let φ' : ℝ → ℝ := fun t ↦ g' t - g' 0 - M * t
  have hmin_α : 0 < min α₁ α₂ := lt_min hα₁ hα₂
  have hmin_β : 0 < min β₁ β₂ := lt_min hβ₁ hβ₂
  have hseg_α : ∀ t ∈ Icc (0 : ℝ) 1, min α₁ α₂ ≤ α₁ + t * u := fun t ⟨ht0, ht1⟩ ↦ by
    have h1 : min α₁ α₂ ≤ α₁ := min_le_left _ _
    have h2 : min α₁ α₂ ≤ α₂ := min_le_right _ _
    have hid : α₁ + t * u = (1 - t) * α₁ + t * α₂ := by dsimp [u]; ring
    rw [hid]
    calc
      min α₁ α₂ = (1 - t) * min α₁ α₂ + t * min α₁ α₂ := by ring
      _ ≤ (1 - t) * α₁ + t * α₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left h2 ht0)
  have hseg_β : ∀ t ∈ Icc (0 : ℝ) 1, min β₁ β₂ ≤ β₁ + t * v := fun t ⟨ht0, ht1⟩ ↦ by
    have h1 : min β₁ β₂ ≤ β₁ := min_le_left _ _
    have h2 : min β₁ β₂ ≤ β₂ := min_le_right _ _
    have hid : β₁ + t * v = (1 - t) * β₁ + t * β₂ := by dsimp [v]; ring
    rw [hid]
    calc
      min β₁ β₂ = (1 - t) * min β₁ β₂ + t * min β₁ β₂ := by ring
      _ ≤ (1 - t) * β₁ + t * β₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left h2 ht0)
  have hd_φ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hαt : 0 < α₁ + t * u := hmin_α.trans_le (hseg_α t ht)
    have hβt : 0 < β₁ + t * v := hmin_β.trans_le (hseg_β t ht)
    have hdg : HasDerivAt g (g' t) t := hasDerivAt_log_beta_line hαt hβt
    have hd_lin : HasDerivAt (fun s ↦ s * g' 0) (g' 0) t := by
      simpa using (hasDerivAt_id t).mul_const (g' 0)
    have hd_quad : HasDerivAt (fun s ↦ (1 / 2) * M * s ^ 2) (M * t) t :=
      ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * M)).congr_deriv (by ring)
    exact (((hdg.sub_const (g 0)).sub hd_lin).sub hd_quad).congr_deriv (by dsimp [φ'])
  have hd_φ' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ' (u ^ 2 * Real.polygamma 1 (α₁ + t * u) +
        v ^ 2 * Real.polygamma 1 (β₁ + t * v) -
        (u + v) ^ 2 * Real.polygamma 1 (α₁ + t * u + (β₁ + t * v)) - M) t := fun t ht ↦ by
    have hαt : 0 < α₁ + t * u := hmin_α.trans_le (hseg_α t ht)
    have hβt : 0 < β₁ + t * v := hmin_β.trans_le (hseg_β t ht)
    have hd₁ : HasDerivAt (fun s ↦ u * Real.digamma (α₁ + s * u))
        (u ^ 2 * Real.polygamma 1 (α₁ + t * u)) t :=
      (((hasDerivAt_digamma_of_pos hαt).comp t
        (((hasDerivAt_id t).mul_const u).const_add α₁)).const_mul u).congr_deriv (by ring)
    have hd₂ : HasDerivAt (fun s ↦ v * Real.digamma (β₁ + s * v))
        (v ^ 2 * Real.polygamma 1 (β₁ + t * v)) t :=
      (((hasDerivAt_digamma_of_pos hβt).comp t
        (((hasDerivAt_id t).mul_const v).const_add β₁)).const_mul v).congr_deriv (by ring)
    have hd₃ : HasDerivAt (fun s ↦ (u + v) * Real.digamma (α₁ + s * u + (β₁ + s * v)))
        ((u + v) ^ 2 * Real.polygamma 1 (α₁ + t * u + (β₁ + t * v))) t := by
      have haff : HasDerivAt (fun s ↦ (α₁ + β₁) + s * (u + v)) (u + v) t := by
        simpa using ((hasDerivAt_id t).mul_const (u + v)).const_add (α₁ + β₁)
      have hsum : 0 < (α₁ + β₁) + t * (u + v) := by linarith
      have hdcomp := ((hasDerivAt_digamma_of_pos hsum).comp t haff).const_mul (u + v)
      refine (hdcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp; congr 2; ring)).congr_deriv ?_
      rw [show (α₁ + β₁) + t * (u + v) = α₁ + t * u + (β₁ + t * v) by ring]; ring
    have hdM : HasDerivAt (fun s ↦ M * s) M t := by
      simpa using (hasDerivAt_id t).const_mul M
    exact (((hd₁.add hd₂).sub hd₃).sub_const (g' 0) |>.sub hdM).congr_deriv (by ring)
  have hanti_φ' : AntitoneOn φ' (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hd_φ' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_φ' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hd_φ' t ht').deriv]
    have hα_le : Real.polygamma 1 (α₁ + t * u) ≤ Real.polygamma 1 (min α₁ α₂) :=
      antitoneOn_polygamma_one_Ioi hmin_α (hmin_α.trans_le (hseg_α t ht')) (hseg_α t ht')
    have hβ_le : Real.polygamma 1 (β₁ + t * v) ≤ Real.polygamma 1 (min β₁ β₂) :=
      antitoneOn_polygamma_one_Ioi hmin_β (hmin_β.trans_le (hseg_β t ht')) (hseg_β t ht')
    have hsum_pos : 0 < Real.polygamma 1 (α₁ + t * u + (β₁ + t * v)) :=
      polygamma_one_pos (add_pos (hmin_α.trans_le (hseg_α t ht'))
        (hmin_β.trans_le (hseg_β t ht')))
    have hdrop : 0 ≤ (u + v) ^ 2 * Real.polygamma 1 (α₁ + t * u + (β₁ + t * v)) := by positivity
    dsimp only [M]
    nlinarith [mul_le_mul_of_nonneg_left hα_le (sq_nonneg u),
      mul_le_mul_of_nonneg_left hβ_le (sq_nonneg v)]
  have hanti_φ : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hd_φ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_φ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hd_φ t ht').deriv]
    have h0 : φ' 0 = 0 := by simp [φ']
    exact (hanti_φ' ⟨le_rfl, zero_le_one⟩ ht' ht'.1).trans_eq h0
  have hφ1 : φ 1 ≤ φ 0 := hanti_φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hkl : (klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal = g 1 - g 0 - g' 0 := by
    rw [toReal_klDiv_betaMeasure hα₁ hβ₁ hα₂ hβ₂]
    dsimp only [g, g', u, v]
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel]
    rw [Real.log_div (beta_pos hα₂ hβ₂).ne' (beta_pos hα₁ hβ₁).ne']
    ring
  have hM_eq : (1 / 2) * M =
      (1 / 2) * ((α₁ - α₂) ^ 2 * Real.polygamma 1 (min α₁ α₂) +
        (β₁ - β₂) ^ 2 * Real.polygamma 1 (min β₁ β₂)) := by
    dsimp only [M, u, v]; ring
  have hφ1_eq : φ 1 = g 1 - g 0 - g' 0 - (1 / 2) * M := by dsimp [φ]; ring
  linarith

/-- **Quadratic Fisher-information / trigamma upper bound on Beta relative entropy**: whenever
`0 < c` and `c ≤ α₁, β₁, α₂, β₂`,
`(klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal ≤
  (1 / 2) * ((α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2) * Real.polygamma 1 c`. -/
theorem toReal_klDiv_betaMeasure_le_mul_polygamma_one
    {α₁ β₁ α₂ β₂ c : ℝ} (hc : 0 < c) (hα₁ : c ≤ α₁) (hβ₁ : c ≤ β₁)
    (hα₂ : c ≤ α₂) (hβ₂ : c ≤ β₂) :
    (klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal ≤
      (1 / 2) * ((α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2) * Real.polygamma 1 c := by
  have h1 := toReal_klDiv_betaMeasure_le_half_add_mul_polygamma_min
    (hc.trans_le hα₁) (hc.trans_le hβ₁) (hc.trans_le hα₂) (hc.trans_le hβ₂)
  have hα_le : Real.polygamma 1 (min α₁ α₂) ≤ Real.polygamma 1 c :=
    antitoneOn_polygamma_one_Ioi hc (hc.trans_le (le_min hα₁ hα₂)) (le_min hα₁ hα₂)
  have hβ_le : Real.polygamma 1 (min β₁ β₂) ≤ Real.polygamma 1 c :=
    antitoneOn_polygamma_one_Ioi hc (hc.trans_le (le_min hβ₁ hβ₂)) (le_min hβ₁ hβ₂)
  nlinarith [mul_le_mul_of_nonneg_left hα_le (sq_nonneg (α₁ - α₂)),
    mul_le_mul_of_nonneg_left hβ_le (sq_nonneg (β₁ - β₂))]

/-- **Explicit rational quadratic upper bound on Beta relative entropy**: whenever `0 < c` and
`c ≤ α₁, β₁, α₂, β₂`,
`(klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal ≤
  (1 / 2) * ((α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2) * (1 / c + 1 / c ^ 2)`. -/
theorem toReal_klDiv_betaMeasure_le_mul_one_div_add_sq
    {α₁ β₁ α₂ β₂ c : ℝ} (hc : 0 < c) (hα₁ : c ≤ α₁) (hβ₁ : c ≤ β₁)
    (hα₂ : c ≤ α₂) (hβ₂ : c ≤ β₂) :
    (klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal ≤
      (1 / 2) * ((α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2) * (1 / c + 1 / c ^ 2) := by
  refine (toReal_klDiv_betaMeasure_le_mul_polygamma_one hc hα₁ hβ₁ hα₂ hβ₂).trans ?_
  exact mul_le_mul_of_nonneg_left (polygamma_one_le_one_div_add_one_div_sq hc) (by positivity)

/-- Quadratic trigamma upper bound for Beta laws pushed forward along `x ↦ a + (b - a) * x`
(`a < b`) with shapes bounded below by `c > 0`. -/
theorem toReal_klDiv_map_affine_betaMeasure_le_mul_polygamma_one
    {α₁ β₁ α₂ β₂ a b c : ℝ} (hc : 0 < c) (hα₁ : c ≤ α₁) (hβ₁ : c ≤ β₁)
    (hα₂ : c ≤ α₂) (hβ₂ : c ≤ β₂) (hab : a < b) :
    (klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x))).toReal ≤
      (1 / 2) * ((α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2) * Real.polygamma 1 c := by
  rw [klDiv_map_affine_betaMeasure (hc.trans_le hα₁) (hc.trans_le hβ₁)
    (hc.trans_le hα₂) (hc.trans_le hβ₂) hab]
  exact toReal_klDiv_betaMeasure_le_mul_polygamma_one hc hα₁ hβ₁ hα₂ hβ₂

/-- Explicit rational quadratic upper bound for Beta laws pushed forward along
`x ↦ a + (b - a) * x` (`a < b`) with shapes bounded below by `c > 0`. -/
theorem toReal_klDiv_map_affine_betaMeasure_le_mul_one_div_add_sq
    {α₁ β₁ α₂ β₂ a b c : ℝ} (hc : 0 < c) (hα₁ : c ≤ α₁) (hβ₁ : c ≤ β₁)
    (hα₂ : c ≤ α₂) (hβ₂ : c ≤ β₂) (hab : a < b) :
    (klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x))).toReal ≤
      (1 / 2) * ((α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2) * (1 / c + 1 / c ^ 2) := by
  rw [klDiv_map_affine_betaMeasure (hc.trans_le hα₁) (hc.trans_le hβ₁)
    (hc.trans_le hα₂) (hc.trans_le hβ₂) hab]
  exact toReal_klDiv_betaMeasure_le_mul_one_div_add_sq hc hα₁ hβ₁ hα₂ hβ₂

end QuadraticTrigammaBounds

/-! ### Explicit evaluations and non-vacuity witnesses -/

section Witnesses

private lemma digamma_two_eq : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num,
    Real.digamma_apply_add_one (ne_neg_nat_of_pos zero_lt_one), Real.digamma_one]
  ring

private lemma digamma_three_eq : Real.digamma 3 = 3 / 2 - Real.eulerMascheroniConstant := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num,
    Real.digamma_apply_add_one (ne_neg_nat_of_pos zero_lt_two), digamma_two_eq]
  ring

/-- Explicit evaluation: the real-valued relative entropy from the uniform Beta law
`betaMeasure 1 1` to `betaMeasure 2 1` equals `1 - Real.log 2`. -/
theorem toReal_klDiv_betaMeasure_one_one_two_one :
    (klDiv (betaMeasure 1 1) (betaMeasure 2 1)).toReal = 1 - Real.log 2 := by
  rw [toReal_klDiv_betaMeasure zero_lt_one zero_lt_one zero_lt_two zero_lt_one,
    ProbabilityTheory.beta_one_right zero_le_two, ProbabilityTheory.beta_one_right zero_le_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.digamma_one, digamma_two_eq,
    show (1 / 2 : ℝ) / (1 / 1) = 2⁻¹ by norm_num, Real.log_inv]
  ring

/-- Extended-nonnegative evaluation:
`klDiv (betaMeasure 1 1) (betaMeasure 2 1) = ENNReal.ofReal (1 - Real.log 2)`. -/
theorem klDiv_betaMeasure_one_one_two_one :
    klDiv (betaMeasure 1 1) (betaMeasure 2 1) = ENNReal.ofReal (1 - Real.log 2) := by
  rw [← ENNReal.ofReal_toReal
      (klDiv_betaMeasure_ne_top zero_lt_one zero_lt_one zero_lt_two zero_lt_one),
    toReal_klDiv_betaMeasure_one_one_two_one]

/-- Explicit reverse evaluation: the real-valued relative entropy from `betaMeasure 2 1` to
`betaMeasure 1 1` equals `Real.log 2 - 1 / 2`. -/
theorem toReal_klDiv_betaMeasure_two_one_one_one :
    (klDiv (betaMeasure 2 1) (betaMeasure 1 1)).toReal = Real.log 2 - 1 / 2 := by
  rw [toReal_klDiv_betaMeasure zero_lt_two zero_lt_one zero_lt_one zero_lt_one,
    ProbabilityTheory.beta_one_right zero_le_one, ProbabilityTheory.beta_one_right zero_le_two,
    show (2 : ℝ) + 1 = 3 by norm_num, Real.digamma_one, digamma_two_eq, digamma_three_eq,
    show (1 / 1 : ℝ) / (1 / 2) = 2 by norm_num]
  ring

/-- Extended-nonnegative reverse evaluation:
`klDiv (betaMeasure 2 1) (betaMeasure 1 1) = ENNReal.ofReal (Real.log 2 - 1 / 2)`. -/
theorem klDiv_betaMeasure_two_one_one_one :
    klDiv (betaMeasure 2 1) (betaMeasure 1 1) = ENNReal.ofReal (Real.log 2 - 1 / 2) := by
  rw [← ENNReal.ofReal_toReal
      (klDiv_betaMeasure_ne_top zero_lt_two zero_lt_one zero_lt_one zero_lt_one),
    toReal_klDiv_betaMeasure_two_one_one_one]

/-- Strict positivity of `klDiv (betaMeasure 1 1) (betaMeasure 2 1)`. -/
theorem klDiv_betaMeasure_one_one_two_one_pos :
    0 < klDiv (betaMeasure 1 1) (betaMeasure 2 1) := by
  rw [pos_iff_ne_zero, ne_eq,
    klDiv_betaMeasure_eq_zero_iff zero_lt_one zero_lt_one zero_lt_two zero_lt_one]
  norm_num

/-- Non-vacuity witness on a non-unit interval `[a, b] = [-1, 3]` with `c = 1`: exhibits two
distinct affine-rescaled Beta probability laws with finite, strictly positive relative entropy
explicitly equal to `ENNReal.ofReal (1 - Real.log 2)` and bounded above by the trigamma quadratic
majorant `π ^ 2 / 12` (and rational majorant `1`). -/
theorem exists_map_affine_betaMeasure_klDiv_witness :
    ∃ α₁ β₁ α₂ β₂ a b c : ℝ,
      0 < c ∧ c ≤ α₁ ∧ c ≤ β₁ ∧ c ≤ α₂ ∧ c ≤ β₂ ∧ a < b ∧
      0 < klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x)) ∧
      klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x)) < ∞ ∧
      (klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x))).toReal =
        1 - Real.log 2 ∧
      (klDiv ((betaMeasure α₁ β₁).map (fun x ↦ a + (b - a) * x))
        ((betaMeasure α₂ β₂).map (fun x ↦ a + (b - a) * x))).toReal ≤
        Real.pi ^ 2 / 12 := by
  refine ⟨1, 1, 2, 1, -1, 3, 1, zero_lt_one, le_rfl, le_rfl, one_le_two, le_rfl, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · rw [klDiv_map_affine_betaMeasure zero_lt_one zero_lt_one zero_lt_two zero_lt_one (by norm_num)]
    exact klDiv_betaMeasure_one_one_two_one_pos
  · exact (klDiv_map_affine_betaMeasure_ne_top zero_lt_one zero_lt_one zero_lt_two zero_lt_one
      (by norm_num)).lt_top
  · rw [klDiv_map_affine_betaMeasure zero_lt_one zero_lt_one zero_lt_two zero_lt_one (by norm_num)]
    exact toReal_klDiv_betaMeasure_one_one_two_one
  · have hle := toReal_klDiv_map_affine_betaMeasure_le_mul_polygamma_one (a := -1) (b := 3)
      zero_lt_one le_rfl le_rfl one_le_two le_rfl (by norm_num)
    rw [Real.polygamma_one_one] at hle
    linarith

end Witnesses

end InformationTheory

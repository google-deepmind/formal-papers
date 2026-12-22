module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Absolute Log-Likelihood Ratio Moment Bounds and Quadratic-Root Envelopes

This module develops real-valued total-variation Pinsker inequalities, Giné–Nickl's $L^1$ absolute
log-likelihood ratio bound (Proposition 6.1.7(ii) of Giné–Nickl 2016) together with its
unconditional `ℝ≥0∞` and dominating-measure density formulations, two-regime scalar quadratic-root
envelope inequalities for $x + \sqrt{2x}$, and concrete Bernoulli sharpness witnesses on `Bool`.

## Main declarations

* Real-valued Pinsker bounds:
  `InformationTheory.tvDist_le_sqrt_two_mul_mass_mul_toReal_klDiv`,
  `InformationTheory.tvDist_le_sqrt_two_mul_toReal_klDiv`,
  `InformationTheory.half_mul_tvDist_le_sqrt_toReal_klDiv_div_two`,
  `InformationTheory.abs_measureReal_sub_le_half_tvDist`,
  `InformationTheory.abs_measureReal_sub_le_sqrt_toReal_klDiv_div_two`.
* Absolute log-likelihood ratio integrability and $L^1$ bounds:
  `InformationTheory.integrable_llr_iff_klDiv_ne_top`,
  `InformationTheory.integrable_abs_llr_iff_klDiv_ne_top`,
  `InformationTheory.integrable_max_neg_llr_zero`,
  `InformationTheory.integral_max_neg_llr_zero_le_measureReal_sub`,
  `InformationTheory.integral_max_neg_llr_zero_le_half_tvDist`,
  `InformationTheory.two_mul_integral_max_neg_llr_zero_le_sqrt_two_mul_toReal_klDiv`,
  `InformationTheory.integral_abs_llr_le_toReal_klDiv_add_tvDist`,
  `InformationTheory.integral_abs_llr_le_toReal_klDiv_add_sqrt`,
  `InformationTheory.lintegral_enorm_llr_le_klDiv_add`.
* Dominating-measure density formulation:
  `InformationTheory.integrableOn_abs_log_div_mul_iff_klDiv_ne_top`,
  `InformationTheory.setIntegral_abs_log_div_mul_eq_integral_abs_llr`,
  `InformationTheory.setIntegral_abs_log_div_mul_le_toReal_klDiv_add_sqrt`,
  `InformationTheory.setLIntegral_enorm_log_div_mul_le_klDiv_add`.
* Scalar quadratic-root envelope inequalities:
  `InformationTheory.add_sqrt_two_mul_le_two_mul`,
  `InformationTheory.add_sqrt_two_mul_le_two_mul_sqrt`,
  `InformationTheory.add_sqrt_two_mul_le`,
  `InformationTheory.piecewise_add_sqrt_two_mul_le`,
  `InformationTheory.add_sqrt_two_mul_le_iff`,
  `InformationTheory.eighth_mul_rpow_le_of_le_add_sqrt_two_mul`,
  `InformationTheory.eighth_mul_pow_le_of_le_add_sqrt_two_mul`,
  `InformationTheory.add_sqrt_two_mul_le_two_mul_sqrt_two_mul_rpow`,
  `InformationTheory.eighth_mul_rpow_le_toReal_klDiv`.
* Non-vacuity and sharpness witnesses on `Bool`:
  `InformationTheory.exists_bool_bernoulli_klDiv_lt_integral_abs_llr`,
  `InformationTheory.exists_bool_bernoulli_two_le_klDiv_lt_integral_abs_llr`.

## References

* Nada Cvetković, Han Cheng Lie, *Upper and lower bounds for local Lipschitz stability of
  Bayesian posteriors*, arXiv:2505.23541 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Real-valued Pinsker inequalities -/

section RealPinsker

variable {α : Type*} [MeasurableSpace α]

/-- **Pinsker's inequality** for equal-mass finite measures in real-valued total-variation form:
whenever `μ univ = ν univ` and `klDiv μ ν ≠ ∞`,
`tvDist μ ν ≤ √(2 * μ.real univ * (klDiv μ ν).toReal)`. -/
theorem tvDist_le_sqrt_two_mul_mass_mul_toReal_klDiv {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ univ = ν univ)
    (hfin : klDiv μ ν ≠ ∞) :
    tvDist μ ν ≤ √(2 * μ.real univ * (klDiv μ ν).toReal) := by
  have hne : 2 * μ univ * klDiv μ ν ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top μ univ)) hfin
  have h := ENNReal.toReal_mono hne (TauCeti.etvDist_sq_le_two_mul_mass_mul_klDiv hmass)
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  rw [← Real.sqrt_sq tvDist_nonneg]
  exact Real.sqrt_le_sqrt h

/-- **Pinsker's inequality** for probability measures in real-valued total-variation form:
whenever `klDiv μ ν ≠ ∞`, `tvDist μ ν ≤ √(2 * (klDiv μ ν).toReal)`. -/
theorem tvDist_le_sqrt_two_mul_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    tvDist μ ν ≤ √(2 * (klDiv μ ν).toReal) := by
  simpa only [probReal_univ, mul_one] using
    tvDist_le_sqrt_two_mul_mass_mul_toReal_klDiv (μ := μ) (ν := ν) (by simp) hfin

/-- **Half-`tvDist` Pinsker inequality** for probability measures: in the `[0, 1]`-normalized total
variation distance `(1 / 2) * tvDist μ ν = sup_A |μ(A) - ν(A)|`, whenever `klDiv μ ν ≠ ∞`,
`(1 / 2) * tvDist μ ν ≤ √((klDiv μ ν).toReal / 2)`. -/
theorem half_mul_tvDist_le_sqrt_toReal_klDiv_div_two {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    (1 / 2 : ℝ) * tvDist μ ν ≤ √((klDiv μ ν).toReal / 2) := by
  have htv := tvDist_le_sqrt_two_mul_toReal_klDiv hfin
  have hsq : ((1 / 2 : ℝ) * tvDist μ ν) ^ 2 ≤ (klDiv μ ν).toReal / 2 := by
    have htv_sq : tvDist μ ν ^ 2 ≤ (√(2 * (klDiv μ ν).toReal)) ^ 2 :=
      pow_le_pow_left₀ tvDist_nonneg htv 2
    rw [Real.sq_sqrt (by positivity)] at htv_sq
    linarith
  rw [← Real.sqrt_sq (mul_nonneg (by norm_num) tvDist_nonneg)]
  exact Real.sqrt_le_sqrt hsq

/-- For equal-mass finite measures `μ, ν` (`μ univ = ν univ`), every measurable event `s`
satisfies `|μ.real s - ν.real s| ≤ tvDist μ ν / 2`. -/
theorem abs_measureReal_sub_le_half_tvDist {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ univ = ν univ)
    {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvDist μ ν / 2 := by
  have hle_real (ρ σ : Measure α) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
      (heq : ρ univ = σ univ) : ρ.real s ≤ σ.real s + tvDist ρ σ / 2 := by
    have htv : ρ s ≤ σ s + etvDist ρ σ / 2 := by
      refine (etvDist_le_two_mul_iff heq).mp ?_ s hs
      rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]
    have hdiv_ne : etvDist ρ σ / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top ρ σ) (by norm_num)
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top σ s, hdiv_ne⟩) htv
    rwa [ENNReal.toReal_add (measure_ne_top σ s) hdiv_ne, ENNReal.toReal_div,
      ENNReal.toReal_ofNat] at hr
  have h1 := hle_real μ ν hmass
  have h2 := hle_real ν μ hmass.symm
  rw [tvDist_comm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Real-valued event Pinsker inequality** for probability measures: whenever `klDiv μ ν ≠ ∞`,
every measurable event `s` satisfies `|μ.real s - ν.real s| ≤ √((klDiv μ ν).toReal / 2)`. -/
theorem abs_measureReal_sub_le_sqrt_toReal_klDiv_div_two {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ √((klDiv μ ν).toReal / 2) := by
  have h := ENNReal.toReal_mono hfin
    (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hs)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

end RealPinsker

/-! ### Absolute log-likelihood ratio integrability and $L^1$ bounds -/

section AbsLogRatioBounds

variable {α : Type*} [MeasurableSpace α]

/-- Under `μ ≪ ν`, `llr μ ν` is `μ`-integrable if and only if `klDiv μ ν ≠ ∞`. -/
theorem integrable_llr_iff_klDiv_ne_top {μ ν : Measure α} (hμν : μ ≪ ν) :
    Integrable (llr μ ν) μ ↔ klDiv μ ν ≠ ∞ :=
  (and_iff_right hμν).symm.trans klDiv_ne_top_iff.symm

/-- Under `μ ≪ ν`, `fun x ↦ |llr μ ν x|` is `μ`-integrable if and only if `klDiv μ ν ≠ ∞`. -/
theorem integrable_abs_llr_iff_klDiv_ne_top {μ ν : Measure α} (hμν : μ ≪ ν) :
    Integrable (fun x ↦ |llr μ ν x|) μ ↔ klDiv μ ν ≠ ∞ := by
  rw [← integrable_llr_iff_klDiv_ne_top hμν,
    ← integrable_norm_iff (stronglyMeasurable_llr μ ν).aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

private lemma rnDeriv_mul_max_neg_llr_zero_le {μ ν : Measure α} (x : α) :
    (μ.rnDeriv ν x).toReal * max (-llr μ ν x) 0 ≤
      {y | (μ.rnDeriv ν y).toReal < 1}.indicator (fun y ↦ 1 - (μ.rnDeriv ν y).toReal) x := by
  set r : ℝ := (μ.rnDeriv ν x).toReal
  change r * max (-Real.log r) 0 ≤ _
  by_cases hlt : r < 1
  · rw [Set.indicator_of_mem hlt]
    rcases (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)).eq_or_lt with hr0 | hr_pos
    · rw [show r = 0 from hr0.symm]; simp [← hr0]
    · have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hlt
      rw [max_eq_left (neg_pos.mpr hlog_neg).le]
      have hinv := Real.one_sub_inv_le_log_of_pos hr_pos
      have hmul := mul_le_mul_of_nonneg_left hinv hr_pos.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hr_pos.ne'] at hmul
      linarith
  · rw [Set.indicator_of_notMem hlt]
    have hlog_nonneg : 0 ≤ Real.log r := Real.log_nonneg (not_lt.mp hlt)
    rw [max_eq_right (neg_nonpos.mpr hlog_nonneg), mul_zero]

/-- For finite measures `μ ≪ ν`, the negative part `max (-llr μ ν x) 0` of the log-likelihood
ratio is unconditionally `μ`-integrable, even when `klDiv μ ν = ∞`. -/
theorem integrable_max_neg_llr_zero {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    Integrable (fun x ↦ max (-llr μ ν x) 0) μ := by
  rw [← integrable_toReal_rnDeriv_mul_iff hμν]
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.mul
      ((measurable_llr μ ν).neg.max measurable_const)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))]
    refine (rnDeriv_mul_max_neg_llr_zero_le x).trans ?_
    by_cases hlt : (μ.rnDeriv ν x).toReal < 1
    · rw [Set.indicator_of_mem hlt]
      linarith [ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)]
    · rw [Set.indicator_of_notMem hlt]
      norm_num

/-- Exact negative-part bound for finite measures `μ ≪ ν`:
`∫ x, max (-llr μ ν x) 0 ∂μ ≤ ν.real A - μ.real A` where `A = {x | (μ.rnDeriv ν x).toReal < 1}`. -/
theorem integral_max_neg_llr_zero_le_measureReal_sub {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∫ x, max (-llr μ ν x) 0 ∂μ ≤
      ν.real {x | (μ.rnDeriv ν x).toReal < 1} -
        μ.real {x | (μ.rnDeriv ν x).toReal < 1} := by
  let A : Set α := {x | (μ.rnDeriv ν x).toReal < 1}
  have hA : MeasurableSet A :=
    measurableSet_lt (Measure.measurable_rnDeriv μ ν).ennreal_toReal measurable_const
  have hint_mul : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * max (-llr μ ν x) 0) ν :=
    (integrable_toReal_rnDeriv_mul_iff hμν).mpr (integrable_max_neg_llr_zero hμν)
  have hint_rhs : Integrable (A.indicator (fun x ↦ 1 - (μ.rnDeriv ν x).toReal)) ν :=
    ((integrable_const 1).sub Measure.integrable_toReal_rnDeriv).indicator hA
  have hmono : ∫ x, (μ.rnDeriv ν x).toReal * max (-llr μ ν x) 0 ∂ν ≤
      ∫ x, A.indicator (fun x ↦ 1 - (μ.rnDeriv ν x).toReal) x ∂ν :=
    integral_mono hint_mul hint_rhs (fun x ↦ rnDeriv_mul_max_neg_llr_zero_le x)
  rw [integral_toReal_rnDeriv_mul hμν] at hmono
  rw [integral_indicator hA,
    integral_sub (integrable_const (1 : ℝ)).integrableOn
      Measure.integrable_toReal_rnDeriv.integrableOn,
    setIntegral_one_eq_measureReal, Measure.setIntegral_toReal_rnDeriv hμν A] at hmono
  exact hmono

/-- For probability measures `μ ≪ ν`, the `μ`-integral of the negative part `max (-llr μ ν) 0`
is at most half the total variation distance `tvDist μ ν / 2` (unconditionally in `klDiv`). -/
theorem integral_max_neg_llr_zero_le_half_tvDist {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    ∫ x, max (-llr μ ν x) 0 ∂μ ≤ tvDist μ ν / 2 := by
  have hA : MeasurableSet {x | (μ.rnDeriv ν x).toReal < 1} :=
    measurableSet_lt (Measure.measurable_rnDeriv μ ν).ennreal_toReal measurable_const
  have htv := abs_measureReal_sub_le_half_tvDist (μ := μ) (ν := ν) (by simp) hA
  have hsub : ν.real {x | (μ.rnDeriv ν x).toReal < 1} -
      μ.real {x | (μ.rnDeriv ν x).toReal < 1} ≤ tvDist μ ν / 2 := by
    linarith [(abs_sub_le_iff.mp htv).2]
  exact (integral_max_neg_llr_zero_le_measureReal_sub hμν).trans hsub

/-- Negative-part bound in terms of relative entropy: for probability measures `μ, ν` with
`klDiv μ ν ≠ ∞`, `2 * ∫ x, max (-llr μ ν x) 0 ∂μ ≤ √(2 * (klDiv μ ν).toReal)`. -/
theorem two_mul_integral_max_neg_llr_zero_le_sqrt_two_mul_toReal_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    2 * ∫ x, max (-llr μ ν x) 0 ∂μ ≤ √(2 * (klDiv μ ν).toReal) := by
  have hμν : μ ≪ ν := (klDiv_ne_top_iff.mp hfin).1
  have htv := integral_max_neg_llr_zero_le_half_tvDist hμν
  exact (by linarith : 2 * ∫ x, max (-llr μ ν x) 0 ∂μ ≤ tvDist μ ν).trans
    (tvDist_le_sqrt_two_mul_toReal_klDiv hfin)

/-- For probability measures `μ, ν` with `klDiv μ ν ≠ ∞` (so `μ ≪ ν` and `llr μ ν ∈ L¹(μ)`),
`∫ x, |llr μ ν x| ∂μ ≤ (klDiv μ ν).toReal + tvDist μ ν`. -/
theorem integral_abs_llr_le_toReal_klDiv_add_tvDist {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    ∫ x, |llr μ ν x| ∂μ ≤ (klDiv μ ν).toReal + tvDist μ ν := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hneg := integrable_max_neg_llr_zero hμν
  have hsplit : (fun x ↦ |llr μ ν x|) = fun x ↦ llr μ ν x + 2 * max (-llr μ ν x) 0 := by
    ext x
    rcases le_total 0 (llr μ ν x) with h | h
    · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]; ring
  rw [hsplit, integral_add hllr (hneg.const_mul 2), integral_const_mul,
    ← toReal_klDiv_of_measure_eq hμν (by simp)]
  have htv := integral_max_neg_llr_zero_le_half_tvDist hμν
  linarith

/-- **Giné–Nickl $L^1$ log-likelihood ratio bound** (Proposition 6.1.7(ii)): for probability
measures `μ, ν` with `klDiv μ ν ≠ ∞` (in particular `μ ≪ ν`),
`∫ x, |llr μ ν x| ∂μ ≤ (klDiv μ ν).toReal + √(2 * (klDiv μ ν).toReal)`. -/
theorem integral_abs_llr_le_toReal_klDiv_add_sqrt {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    ∫ x, |llr μ ν x| ∂μ ≤ (klDiv μ ν).toReal + √(2 * (klDiv μ ν).toReal) :=
  (integral_abs_llr_le_toReal_klDiv_add_tvDist hfin).trans
    (add_le_add_right (tvDist_le_sqrt_two_mul_toReal_klDiv hfin) _)

/-- **Extended-nonnegative Giné–Nickl $L^1$ log-likelihood ratio bound**: for arbitrary
probability measures `μ, ν` on `α`, unconditionally (including `¬ μ ≪ ν` and `klDiv μ ν = ∞`),
`∫⁻ x, ‖llr μ ν x‖ₑ ∂μ ≤ klDiv μ ν + (2 * klDiv μ ν) ^ (2⁻¹ : ℝ)`. -/
theorem lintegral_enorm_llr_le_klDiv_add (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫⁻ x, ‖llr μ ν x‖ₑ ∂μ ≤ klDiv μ ν + (2 * klDiv μ ν) ^ (2⁻¹ : ℝ) := by
  by_cases hfin : klDiv μ ν = ∞
  · simp [hfin]
  · obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp hfin
    have habs_int : Integrable (fun x ↦ |llr μ ν x|) μ := hllr.abs
    have heq_lhs : ∫⁻ x, ‖llr μ ν x‖ₑ ∂μ = ENNReal.ofReal (∫ x, |llr μ ν x| ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal habs_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
      congr 1; ext x; exact Real.eNorm_eq_ofReal_abs _
    have heq_rhs : klDiv μ ν + (2 * klDiv μ ν) ^ (2⁻¹ : ℝ) =
        ENNReal.ofReal ((klDiv μ ν).toReal + √(2 * (klDiv μ ν).toReal)) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _),
        ENNReal.ofReal_toReal hfin, Real.sqrt_eq_rpow, one_div,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin]
    rw [heq_lhs, heq_rhs]
    exact ENNReal.ofReal_le_ofReal (integral_abs_llr_le_toReal_klDiv_add_sqrt hfin)

end AbsLogRatioBounds

/-! ### Dominating-measure density formulation (Giné–Nickl Proposition 6.1.7(ii)) -/

section DensityFormulation

variable {α : Type*} [MeasurableSpace α]

private lemma ae_zero_of_withDensity_ac {ξ μ ν : Measure α} {p q : α → ℝ}
    (hp_meas : AEMeasurable p ξ) (hq_meas : AEMeasurable q ξ)
    (hμ : μ = ξ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hν : ν = ξ.withDensity fun x ↦ ENNReal.ofReal (q x))
    (hμν : μ ≪ ν) :
    ∀ᵐ x ∂ξ, ENNReal.ofReal (q x) = 0 → ENNReal.ofReal (p x) = 0 := by
  let q' := hq_meas.mk q
  let Z : Set α := {x | ENNReal.ofReal (q' x) = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_eq_fun hq_meas.measurable_mk.ennreal_ofReal measurable_const
  have hνZ : ν Z = 0 := by
    rw [hν, withDensity_apply_eq_zero' hq_meas.ennreal_ofReal]
    refine measure_mono_null (fun x hx ↦ show q x ≠ q' x from fun hq_eq ↦ ?_)
      (ae_iff.mp hq_meas.ae_eq_mk)
    exact hx.1 (by dsimp only [Z, q', Set.mem_ofPred_eq] at hx; rw [hq_eq]; exact hx.2)
  have hμZ : μ Z = 0 := hμν hνZ
  rw [hμ, withDensity_apply_eq_zero' hp_meas.ennreal_ofReal] at hμZ
  have h_ae : ∀ᵐ x ∂ξ, ¬ (ENNReal.ofReal (p x) ≠ 0 ∧ x ∈ Z) := by
    rw [ae_iff]; simpa only [not_not, Set.inter_def, Set.mem_ofPred_eq] using hμZ
  filter_upwards [h_ae, hq_meas.ae_eq_mk] with x hnx hq_eq hq0
  by_contra hp0
  exact hnx ⟨hp0, by
    dsimp only [Z, q', Set.mem_ofPred_eq]
    rw [← hq_eq, hq0]⟩

private lemma llr_withDensity_ae_eq {ξ μ ν : Measure α} [SigmaFinite ξ] {p q : α → ℝ}
    (hp_meas : AEMeasurable p ξ) (hq_meas : AEMeasurable q ξ)
    (hp_nonneg : 0 ≤ᵐ[ξ] p) (hq_nonneg : 0 ≤ᵐ[ξ] q)
    (hμ : μ = ξ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hν : ν = ξ.withDensity fun x ↦ ENNReal.ofReal (q x))
    (hμν : μ ≪ ν) :
    llr μ ν =ᵐ[μ] fun x ↦ Real.log (p x / q x) := by
  have hσν : SigmaFinite ν := by rw [hν]; infer_instance
  have hg_meas_ξ : AEMeasurable (fun x ↦ ENNReal.ofReal (p x / q x)) ξ :=
    (hp_meas.div hq_meas).ennreal_ofReal
  have hν_ac_ξ : ν ≪ ξ := by rw [hν]; exact withDensity_absolutelyContinuous _ _
  have hμ_ac_ξ : μ ≪ ξ := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have hμ_eq_ν_wd : μ = ν.withDensity fun x ↦ ENNReal.ofReal (p x / q x) := by
    rw [hν, ← withDensity_mul₀ hq_meas.ennreal_ofReal hg_meas_ξ, hμ]
    refine withDensity_congr_ae ?_
    filter_upwards [hp_nonneg, hq_nonneg,
      ae_zero_of_withDensity_ac hp_meas hq_meas hμ hν hμν] with x hp0 hq0 hzero
    dsimp only [Pi.mul_apply]
    rcases (show (0 : ℝ) ≤ q x from hq0).eq_or_lt with hqx | hq_pos
    · have hp_zero : ENNReal.ofReal (p x) = 0 := hzero (by simp [← hqx])
      simp [← hqx, hp_zero]
    · rw [← ENNReal.ofReal_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne']
  have hrn_ν : μ.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (p x / q x) := by
    rw [hμ_eq_ν_wd]
    exact Measure.rnDeriv_withDensity₀ ν (hg_meas_ξ.mono_ac hν_ac_ξ)
  filter_upwards [hμν.ae_le hrn_ν, hμ_ac_ξ.ae_le hp_nonneg, hμ_ac_ξ.ae_le hq_nonneg]
    with x hx hp0 hq0
  rw [llr_def]
  dsimp only
  rw [hx, ENNReal.toReal_ofReal (div_nonneg hp0 hq0)]

private lemma indicator_abs_log_div_mul_ae_eq {ξ μ ν : Measure α} [SigmaFinite ξ] {p q : α → ℝ}
    (hp_meas : AEMeasurable p ξ) (hq_meas : AEMeasurable q ξ)
    (hp_nonneg : 0 ≤ᵐ[ξ] p) (hq_nonneg : 0 ≤ᵐ[ξ] q)
    (hμ : μ = ξ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hν : ν = ξ.withDensity fun x ↦ ENNReal.ofReal (q x))
    (hμν : μ ≪ ν) :
    {x | 0 < p x * q x}.indicator (fun x ↦ |Real.log (p x / q x)| * p x) =ᵐ[ξ]
      fun x ↦ (ENNReal.ofReal (p x)).toReal * |llr μ ν x| := by
  have hllr_ae : ∀ᵐ x ∂ξ, ENNReal.ofReal (p x) ≠ 0 → llr μ ν x = Real.log (p x / q x) := by
    refine (ae_withDensity_iff' hp_meas.ennreal_ofReal).mp ?_
    rw [← hμ]
    exact llr_withDensity_ae_eq hp_meas hq_meas hp_nonneg hq_nonneg hμ hν hμν
  filter_upwards [hp_nonneg, hq_nonneg, ae_zero_of_withDensity_ac hp_meas hq_meas hμ hν hμν,
    hllr_ae] with x hp0 hq0 hzero hllr_imp
  rcases hp0.eq_or_lt with hpx | hp_pos
  · have hpx0 : p x = 0 := hpx.symm
    simp [hpx0]
  · have hp_ne0 : ENNReal.ofReal (p x) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
    have hq_pos : 0 < q x := by
      rcases hq0.eq_or_lt with hqx | hq_pos
      · exact absurd (hzero (by simp [← hqx])) hp_ne0
      · exact hq_pos
    have hmem : x ∈ {y | 0 < p y * q y} := mul_pos hp_pos hq_pos
    rw [Set.indicator_of_mem hmem, ENNReal.toReal_ofReal hp_pos.le, hllr_imp hp_ne0, mul_comm]

private lemma nullMeasurableSet_mul_pos {ξ : Measure α} {p q : α → ℝ}
    (hp_meas : AEMeasurable p ξ) (hq_meas : AEMeasurable q ξ) :
    NullMeasurableSet {x | 0 < p x * q x} ξ := by
  let p' := hp_meas.mk p
  let q' := hq_meas.mk q
  have hS' : MeasurableSet {x | 0 < p' x * q' x} :=
    measurableSet_lt measurable_const (hp_meas.measurable_mk.mul hq_meas.measurable_mk)
  refine hS'.nullMeasurableSet.congr ?_
  filter_upwards [hp_meas.ae_eq_mk, hq_meas.ae_eq_mk] with x hpx hqx
  rw [hpx, hqx]

/-- Under `μ = ξ.withDensity (ENNReal.ofReal ∘ p)`, `ν = ξ.withDensity (ENNReal.ofReal ∘ q)`,
and `μ ≪ ν`, the density integrand `|Real.log (p / q)| * p` is `ξ`-integrable on `{0 < p * q}`
if and only if `klDiv μ ν ≠ ∞`. -/
theorem integrableOn_abs_log_div_mul_iff_klDiv_ne_top {ξ μ ν : Measure α} [SigmaFinite ξ]
    {p q : α → ℝ} (hp_meas : AEMeasurable p ξ) (hq_meas : AEMeasurable q ξ)
    (hp_nonneg : 0 ≤ᵐ[ξ] p) (hq_nonneg : 0 ≤ᵐ[ξ] q)
    (hμ : μ = ξ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hν : ν = ξ.withDensity fun x ↦ ENNReal.ofReal (q x))
    (hμν : μ ≪ ν) :
    IntegrableOn (fun x ↦ |Real.log (p x / q x)| * p x) {x | 0 < p x * q x} ξ ↔
      klDiv μ ν ≠ ∞ := by
  have hS : NullMeasurableSet {x | 0 < p x * q x} ξ := nullMeasurableSet_mul_pos hp_meas hq_meas
  rw [← integrable_indicator_iff₀ hS,
    integrable_congr
      (indicator_abs_log_div_mul_ae_eq hp_meas hq_meas hp_nonneg hq_nonneg hμ hν hμν),
    ← integrable_abs_llr_iff_klDiv_ne_top hμν, hμ]
  exact (integrable_withDensity_iff_integrable_smul₀' hp_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).symm

/-- For densities `p, q ≥ 0` with respect to a `σ`-finite measure `ξ` satisfying
`μ = ξ.withDensity (ENNReal.ofReal ∘ p)`, `ν = ξ.withDensity (ENNReal.ofReal ∘ q)`, and `μ ≪ ν`,
`∫ x in {x | 0 < p x * q x}, |Real.log (p x / q x)| * p x ∂ξ = ∫ x, |llr μ ν x| ∂μ`. -/
theorem setIntegral_abs_log_div_mul_eq_integral_abs_llr {ξ μ ν : Measure α} [SigmaFinite ξ]
    {p q : α → ℝ} (hp_meas : AEMeasurable p ξ) (hq_meas : AEMeasurable q ξ)
    (hp_nonneg : 0 ≤ᵐ[ξ] p) (hq_nonneg : 0 ≤ᵐ[ξ] q)
    (hμ : μ = ξ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hν : ν = ξ.withDensity fun x ↦ ENNReal.ofReal (q x))
    (hμν : μ ≪ ν) :
    ∫ x in {x | 0 < p x * q x}, |Real.log (p x / q x)| * p x ∂ξ = ∫ x, |llr μ ν x| ∂μ := by
  have hS : NullMeasurableSet {x | 0 < p x * q x} ξ := nullMeasurableSet_mul_pos hp_meas hq_meas
  rw [← integral_indicator₀ hS,
    integral_congr_ae
      (indicator_abs_log_div_mul_ae_eq hp_meas hq_meas hp_nonneg hq_nonneg hμ hν hμν),
    hμ, integral_withDensity_eq_integral_toReal_smul₀ hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- **Giné–Nickl Proposition 6.1.7(ii), density formulation**: for probability measures
`μ = ξ.withDensity (ENNReal.ofReal ∘ p)` and `ν = ξ.withDensity (ENNReal.ofReal ∘ q)` with
`klDiv μ ν ≠ ∞` (in particular `μ ≪ ν`),
`∫ x in {x | 0 < p x * q x}, |Real.log (p x / q x)| * p x ∂ξ ≤`
`(klDiv μ ν).toReal + √(2 * (klDiv μ ν).toReal)`. -/
theorem setIntegral_abs_log_div_mul_le_toReal_klDiv_add_sqrt {ξ μ ν : Measure α} [SigmaFinite ξ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p q : α → ℝ}
    (hp_meas : AEMeasurable p ξ) (hq_meas : AEMeasurable q ξ)
    (hp_nonneg : 0 ≤ᵐ[ξ] p) (hq_nonneg : 0 ≤ᵐ[ξ] q)
    (hμ : μ = ξ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hν : ν = ξ.withDensity fun x ↦ ENNReal.ofReal (q x))
    (hfin : klDiv μ ν ≠ ∞) :
    ∫ x in {x | 0 < p x * q x}, |Real.log (p x / q x)| * p x ∂ξ ≤
      (klDiv μ ν).toReal + √(2 * (klDiv μ ν).toReal) := by
  rw [setIntegral_abs_log_div_mul_eq_integral_abs_llr hp_meas hq_meas hp_nonneg hq_nonneg hμ hν
    (klDiv_ne_top_iff.mp hfin).1]
  exact integral_abs_llr_le_toReal_klDiv_add_sqrt hfin

/-- **Extended-nonnegative Giné–Nickl Proposition 6.1.7(ii), density formulation**: without any
finiteness hypothesis on `klDiv μ ν`, for probability measures
`μ = ξ.withDensity (ENNReal.ofReal ∘ p)` and `ν = ξ.withDensity (ENNReal.ofReal ∘ q)`,
`∫⁻ x in {x | 0 < p x * q x}, ENNReal.ofReal (|Real.log (p x / q x)| * p x) ∂ξ ≤`
`klDiv μ ν + (2 * klDiv μ ν) ^ (2⁻¹ : ℝ)`. -/
theorem setLIntegral_enorm_log_div_mul_le_klDiv_add {ξ μ ν : Measure α} [SigmaFinite ξ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p q : α → ℝ}
    (hp_meas : AEMeasurable p ξ) (hq_meas : AEMeasurable q ξ)
    (hp_nonneg : 0 ≤ᵐ[ξ] p) (hq_nonneg : 0 ≤ᵐ[ξ] q)
    (hμ : μ = ξ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hν : ν = ξ.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    ∫⁻ x in {x | 0 < p x * q x}, ENNReal.ofReal (|Real.log (p x / q x)| * p x) ∂ξ ≤
      klDiv μ ν + (2 * klDiv μ ν) ^ (2⁻¹ : ℝ) := by
  by_cases hμν : μ ≪ ν
  swap
  · simp [klDiv_of_not_ac hμν]
  have hS : NullMeasurableSet {x | 0 < p x * q x} ξ := nullMeasurableSet_mul_pos hp_meas hq_meas
  have hae : {x | 0 < p x * q x}.indicator
        (fun x ↦ ENNReal.ofReal (|Real.log (p x / q x)| * p x)) =ᵐ[ξ]
      fun x ↦ ENNReal.ofReal (p x) * ‖llr μ ν x‖ₑ := by
    filter_upwards [indicator_abs_log_div_mul_ae_eq hp_meas hq_meas hp_nonneg hq_nonneg hμ hν hμν,
      hp_nonneg] with x hx hp0
    have hp0' : 0 ≤ p x := hp0
    rw [ENNReal.toReal_ofReal hp0'] at hx
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hp0', ← hx]
    by_cases hmem : x ∈ {y | 0 < p y * q y}
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    · simp [hmem]
  calc ∫⁻ x in {x | 0 < p x * q x}, ENNReal.ofReal (|Real.log (p x / q x)| * p x) ∂ξ
      = ∫⁻ x, {x | 0 < p x * q x}.indicator
          (fun x ↦ ENNReal.ofReal (|Real.log (p x / q x)| * p x)) x ∂ξ :=
        (lintegral_indicator₀ hS _).symm
    _ = ∫⁻ x, ENNReal.ofReal (p x) * ‖llr μ ν x‖ₑ ∂ξ := lintegral_congr_ae hae
    _ = ∫⁻ x, ‖llr μ ν x‖ₑ ∂(ξ.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
        (lintegral_withDensity_eq_lintegral_mul₀' hp_meas.ennreal_ofReal
          (measurable_llr μ ν).eNorm.aemeasurable).symm
    _ = ∫⁻ x, ‖llr μ ν x‖ₑ ∂μ := by rw [← hμ]
    _ ≤ klDiv μ ν + (2 * klDiv μ ν) ^ (2⁻¹ : ℝ) := lintegral_enorm_llr_le_klDiv_add μ ν

end DensityFormulation

/-! ### Scalar quadratic-root envelope inequalities -/

section ScalarEnvelope

/-- For `2 ≤ x`, `x + √(2 * x) ≤ 2 * x`. -/
theorem add_sqrt_two_mul_le_two_mul {x : ℝ} (hx : 2 ≤ x) :
    x + √(2 * x) ≤ 2 * x := by
  have hsq : √(2 * x) ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-- For `0 ≤ x ≤ 2`, `x + √(2 * x) ≤ 2 * √(2 * x)`. -/
theorem add_sqrt_two_mul_le_two_mul_sqrt {x : ℝ} (hx₀ : 0 ≤ x) (hx₂ : x ≤ 2) :
    x + √(2 * x) ≤ 2 * √(2 * x) := by
  have hsq : x ≤ √(2 * x) := by
    rw [Real.le_sqrt hx₀ (by linarith)]
    nlinarith
  linarith

/-- Two-regime upper bound for `x + √(2 * x)` on `[0, ∞)`:
`x + √(2 * x) ≤ if 2 ≤ x then 2 * x else 2 * √(2 * x)`. -/
theorem add_sqrt_two_mul_le {x : ℝ} (hx : 0 ≤ x) :
    x + √(2 * x) ≤ if 2 ≤ x then 2 * x else 2 * √(2 * x) := by
  split_ifs with h
  · exact add_sqrt_two_mul_le_two_mul h
  · exact add_sqrt_two_mul_le_two_mul_sqrt hx (not_le.mp h).le

/-- Two-regime lower bound on `x` in terms of `x + √(2 * x)` for `0 ≤ x`:
`(if 2 ≤ x then (x + √(2 * x)) / 2 else (x + √(2 * x)) ^ 2 / 8) ≤ x`. -/
theorem piecewise_add_sqrt_two_mul_le {x : ℝ} (hx : 0 ≤ x) :
    (if 2 ≤ x then (x + √(2 * x)) / 2 else (x + √(2 * x)) ^ 2 / 8) ≤ x := by
  split_ifs with h
  · linarith [add_sqrt_two_mul_le_two_mul h]
  · have hup := add_sqrt_two_mul_le_two_mul_sqrt hx (not_le.mp h).le
    have hsq : (x + √(2 * x)) ^ 2 ≤ (2 * √(2 * x)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hx (Real.sqrt_nonneg _)) hup 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    linarith

/-- Equivalence between the two-regime upper bound on `x + √(2 * x)` and the corresponding
piecewise lower bound on `x` for `0 ≤ x`. -/
theorem add_sqrt_two_mul_le_iff {x : ℝ} (hx : 0 ≤ x) :
    (x + √(2 * x) ≤ if 2 ≤ x then 2 * x else 2 * √(2 * x)) ↔
      (if 2 ≤ x then (x + √(2 * x)) / 2 else (x + √(2 * x)) ^ 2 / 8) ≤ x := by
  split_ifs with h
  · constructor <;> intro h' <;> linarith
  · constructor
    · intro h'
      have hsq : (x + √(2 * x)) ^ 2 ≤ (2 * √(2 * x)) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hx (Real.sqrt_nonneg _)) h' 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
      linarith
    · intro h'
      have hsq : (x + √(2 * x)) ^ 2 ≤ (2 * √(2 * x)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- If `0 ≤ x` and `0 ≤ B ≤ x + √(2 * x)`, then
`(1 / 8) * B ^ (if x < 2 then (2 : ℝ) else 1) ≤ x`. -/
theorem eighth_mul_rpow_le_of_le_add_sqrt_two_mul {x B : ℝ} (hx : 0 ≤ x) (hB₀ : 0 ≤ B)
    (hB : B ≤ x + √(2 * x)) :
    (1 / 8 : ℝ) * B ^ (if x < 2 then (2 : ℝ) else 1) ≤ x := by
  split_ifs with h
  · have hB_le : B ≤ 2 * √(2 * x) := hB.trans (add_sqrt_two_mul_le_two_mul_sqrt hx h.le)
    have hsq : B ^ 2 ≤ (2 * √(2 * x)) ^ 2 := pow_le_pow_left₀ hB₀ hB_le 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    rw [Real.rpow_two]
    linarith
  · have hB_le : B ≤ 2 * x := hB.trans (add_sqrt_two_mul_le_two_mul (not_lt.mp h))
    rw [Real.rpow_one]
    linarith

/-- Natural-exponent form of `eighth_mul_rpow_le_of_le_add_sqrt_two_mul`: if `0 ≤ x` and
`0 ≤ B ≤ x + √(2 * x)`, then `(1 / 8) * B ^ (if x < 2 then 2 else 1) ≤ x`. -/
theorem eighth_mul_pow_le_of_le_add_sqrt_two_mul {x B : ℝ} (hx : 0 ≤ x) (hB₀ : 0 ≤ B)
    (hB : B ≤ x + √(2 * x)) :
    (1 / 8 : ℝ) * B ^ (if x < 2 then 2 else 1) ≤ x := by
  have hr := eighth_mul_rpow_le_of_le_add_sqrt_two_mul hx hB₀ hB
  split_ifs at hr ⊢
  · simpa only [Real.rpow_two] using hr
  · simpa only [Real.rpow_one, pow_one] using hr

/-- Unified power upper envelope for `x + √(2 * x)` on `[0, ∞)`:
`x + √(2 * x) ≤ 2 * √2 * x ^ (if x < 2 then (2⁻¹ : ℝ) else 1)`. -/
theorem add_sqrt_two_mul_le_two_mul_sqrt_two_mul_rpow {x : ℝ} (hx : 0 ≤ x) :
    x + √(2 * x) ≤ 2 * √2 * x ^ (if x < 2 then (2⁻¹ : ℝ) else 1) := by
  split_ifs with h
  · calc x + √(2 * x)
        ≤ 2 * √(2 * x) := add_sqrt_two_mul_le_two_mul_sqrt hx h.le
      _ = 2 * √2 * x ^ (2⁻¹ : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x, one_div]; ring
  · have h1 := add_sqrt_two_mul_le_two_mul (not_lt.mp h)
    have hsqrt2 : (1 : ℝ) ≤ √2 := by
      rw [Real.le_sqrt zero_le_one (by norm_num)]
      norm_num
    rw [Real.rpow_one]
    calc x + √(2 * x) ≤ 2 * x := h1
      _ = 2 * 1 * x := by ring
      _ ≤ 2 * √2 * x := by gcongr

/-- Direct Giné–Nickl + envelope lower bound on `klDiv`: for probability measures `μ, ν` with
`klDiv μ ν ≠ ∞`, any nonnegative quantity `B ≤ ∫ x, |llr μ ν x| ∂μ` satisfies
`(1 / 8) * B ^ (if (klDiv μ ν).toReal < 2 then (2 : ℝ) else 1) ≤ (klDiv μ ν).toReal`. -/
theorem eighth_mul_rpow_le_toReal_klDiv {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ ∫ x, |llr μ ν x| ∂μ) :
    (1 / 8 : ℝ) * B ^ (if (klDiv μ ν).toReal < 2 then (2 : ℝ) else 1) ≤ (klDiv μ ν).toReal :=
  eighth_mul_rpow_le_of_le_add_sqrt_two_mul ENNReal.toReal_nonneg hB₀
    (hB.trans (integral_abs_llr_le_toReal_klDiv_add_sqrt hfin))

end ScalarEnvelope

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private lemma bernoulliMeasure_true_singleton_ne_zero (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    bernoulliMeasure true false p {true} ≠ 0 := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
    ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
  exact hp0.ne'

private lemma bernoulliMeasure_false_singleton_ne_zero (p : unitInterval) (hp1 : (p : ℝ) < 1) :
    bernoulliMeasure true false p {false} ≠ 0 := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
    ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
  change (1 - (p : ℝ)) ≠ 0
  linarith

private lemma bernoulliMeasure_true_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_false_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma toReal_klDiv_bernoulli (p q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≠ ∞ ∧
      (klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal =
        (p : ℝ) * Real.log ((p : ℝ) / q) +
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
  have hν : ∀ x : Bool, bernoulliMeasure true false q {x} ≠ 0 := by
    rintro (_ | _)
    · exact bernoulliMeasure_false_singleton_ne_zero q hq1
    · exact bernoulliMeasure_true_singleton_ne_zero q hq0
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton
    (μ := bernoulliMeasure true false p) (ν := bernoulliMeasure true false q) hν
  rw [Fintype.sum_bool, bernoulliMeasure_true_real_singleton,
    bernoulliMeasure_false_real_singleton, bernoulliMeasure_true_real_singleton,
    bernoulliMeasure_false_real_singleton, probReal_univ, probReal_univ, add_sub_cancel_right]
    at hkl
  have hfin : klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≠ ∞ := by
    rw [hkl]; exact ENNReal.ofReal_ne_top
  refine ⟨hfin, ?_⟩
  rw [hkl, ENNReal.toReal_ofReal]
  have hnn : 0 ≤ (klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal :=
    ENNReal.toReal_nonneg
  by_contra! hneg
  have hzero : klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) = 0 := by
    rw [hkl, ENNReal.ofReal_eq_zero]; exact hneg.le
  have heq := (klDiv_eq_zero_iff).mp hzero
  have htrue := congrArg (fun m : Measure Bool ↦ m.real {true}) heq
  rw [bernoulliMeasure_true_real_singleton, bernoulliMeasure_true_real_singleton] at htrue
  rw [htrue, div_self hq0.ne', div_self (by linarith : 1 - (q : ℝ) ≠ 0)] at hneg
  simp at hneg

private lemma integral_abs_llr_bernoulli (p q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∫ x, |llr (bernoulliMeasure true false p) (bernoulliMeasure true false q) x|
        ∂(bernoulliMeasure true false p) =
      (p : ℝ) * |Real.log ((p : ℝ) / q)| +
        (1 - (p : ℝ)) * |Real.log ((1 - (p : ℝ)) / (1 - q))| := by
  have hν : ∀ x : Bool, bernoulliMeasure true false q {x} ≠ 0 := by
    rintro (_ | _)
    · exact bernoulliMeasure_false_singleton_ne_zero q hq1
    · exact bernoulliMeasure_true_singleton_ne_zero q hq0
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul,
    Measure.llr_eq_log_real_div_real_singleton _ _ _ (hν _) (measure_ne_top _ _),
    bernoulliMeasure_true_real_singleton, bernoulliMeasure_false_real_singleton]

/-- Concrete Bernoulli witness on `Bool` (`p = 1 / 3`, `q = 2 / 3`, in the `0 < klDiv < 2` regime)
satisfying `0 < (klDiv μ ν).toReal < ∫ x, |llr μ ν x| ∂μ` and
`∫ x, |llr μ ν x| ∂μ ≤ (klDiv μ ν).toReal + √(2 * (klDiv μ ν).toReal)`,
showing that the `+ √(2 * klDiv)` remainder in Giné–Nickl Proposition 6.1.7(ii) is strictly
needed. -/
theorem exists_bool_bernoulli_klDiv_lt_integral_abs_llr :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      klDiv μ ν ≠ ∞ ∧ 0 < (klDiv μ ν).toReal ∧
      (klDiv μ ν).toReal < ∫ x, |llr μ ν x| ∂μ ∧
      ∫ x, |llr μ ν x| ∂μ ≤ (klDiv μ ν).toReal + √(2 * (klDiv μ ν).toReal) := by
  let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let μ := bernoulliMeasure true false p
  let ν := bernoulliMeasure true false q
  have hkl := toReal_klDiv_bernoulli p q (by norm_num [q]) (by norm_num [q])
  have habs := integral_abs_llr_bernoulli p q (by norm_num [q]) (by norm_num [q])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl_val : (klDiv μ ν).toReal = (1 / 3 : ℝ) * Real.log 2 := by
    rw [hkl.2]
    dsimp [p, q]
    rw [show ((1 / 3 : ℝ) / (2 / 3 : ℝ)) = 2⁻¹ by norm_num,
      show ((1 - (1 / 3 : ℝ)) / (1 - (2 / 3 : ℝ))) = 2 by norm_num, Real.log_inv]
    ring
  have habs_val : ∫ x, |llr μ ν x| ∂μ = Real.log 2 := by
    rw [habs]
    dsimp [p, q]
    rw [show ((1 / 3 : ℝ) / (2 / 3 : ℝ)) = 2⁻¹ by norm_num,
      show ((1 - (1 / 3 : ℝ)) / (1 - (2 / 3 : ℝ))) = 2 by norm_num,
      Real.log_inv, abs_neg, abs_of_pos hlog2_pos]
    ring
  refine ⟨μ, ν, inferInstance, inferInstance, hkl.1, ?_, ?_,
    integral_abs_llr_le_toReal_klDiv_add_sqrt hkl.1⟩
  · rw [hkl_val]; positivity
  · rw [hkl_val, habs_val]; linarith

/-- Concrete Bernoulli witness on `Bool` (`p = 99 / 100`, `q = 1 / 100`, in the `2 ≤ klDiv`
regime) satisfying `2 ≤ (klDiv μ ν).toReal < ∫ x, |llr μ ν x| ∂μ` and
`∫ x, |llr μ ν x| ∂μ ≤ (klDiv μ ν).toReal + √(2 * (klDiv μ ν).toReal)`. -/
theorem exists_bool_bernoulli_two_le_klDiv_lt_integral_abs_llr :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      klDiv μ ν ≠ ∞ ∧ 2 ≤ (klDiv μ ν).toReal ∧
      (klDiv μ ν).toReal < ∫ x, |llr μ ν x| ∂μ ∧
      ∫ x, |llr μ ν x| ∂μ ≤ (klDiv μ ν).toReal + √(2 * (klDiv μ ν).toReal) := by
  let p : unitInterval := ⟨99 / 100, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let μ := bernoulliMeasure true false p
  let ν := bernoulliMeasure true false q
  have hkl := toReal_klDiv_bernoulli p q (by norm_num [q]) (by norm_num [q])
  have habs := integral_abs_llr_bernoulli p q (by norm_num [q]) (by norm_num [q])
  have hlog99_pos : 0 < Real.log 99 := Real.log_pos (by norm_num)
  have hkl_val : (klDiv μ ν).toReal = (49 / 50 : ℝ) * Real.log 99 := by
    rw [hkl.2]
    dsimp [p, q]
    rw [show ((99 / 100 : ℝ) / (1 / 100 : ℝ)) = 99 by norm_num,
      show ((1 - (99 / 100 : ℝ)) / (1 - (1 / 100 : ℝ))) = (99 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have habs_val : ∫ x, |llr μ ν x| ∂μ = Real.log 99 := by
    rw [habs]
    dsimp [p, q]
    rw [show ((99 / 100 : ℝ) / (1 / 100 : ℝ)) = 99 by norm_num,
      show ((1 - (99 / 100 : ℝ)) / (1 - (1 / 100 : ℝ))) = (99 : ℝ)⁻¹ by norm_num,
      Real.log_inv, abs_neg, abs_of_pos hlog99_pos]
    ring
  have hlog99_gt : (3 : ℝ) < Real.log 99 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, exp_natCast_mul]
    rw [hexp3]
    have hlt3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith [sq_nonneg (Real.exp 1)]
  refine ⟨μ, ν, inferInstance, inferInstance, hkl.1, ?_, ?_,
    integral_abs_llr_le_toReal_klDiv_add_sqrt hkl.1⟩
  · rw [hkl_val]; linarith
  · rw [hkl_val, habs_val]; linarith

end Witnesses

end InformationTheory

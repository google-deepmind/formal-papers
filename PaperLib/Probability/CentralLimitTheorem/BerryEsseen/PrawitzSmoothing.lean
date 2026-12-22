module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.CentralLimitTheorem.PrawitzSmoothing
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzKernel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing

public section
/-!
# Esseen and Prawitz Characteristic-Function Smoothing Inequalities

This module develops characteristic-function smoothing inequalities for cumulative distribution
functions on `ℝ`, covering both the Beurling–Vaaler–Prawitz extremal majorant/minorant method
and Esseen's classical smoothing bound.

## Main definitions

* `prawitzSinWeight`: the imaginary frequency-domain weight
  `u ↦ (1 - u) * cos (π u) / sin (π u) + 1 / π` on `(0, 1)`.
* `prawitzComplexWeight`: the complex frequency-domain weight
  `u ↦ (1 - u) + I * prawitzSinWeight u`.
* `prawitzMajorant`: the bandlimited Beurling–Vaaler–Prawitz majorant
  `x ↦ 1 / 2 + ∫ u in 0..1, prawitzKernel u x T` of `1_{[0, ∞)}`.
* `prawitzMinorant`: the dual bandlimited minorant `x ↦ 1 - prawitzMajorant T (-x)`
  of `1_{(0, ∞)}`.

## Main results

* `indicator_Ici_le_prawitzMajorant`, `prawitzMinorant_le_indicator_Ioi`:
  pointwise majorization and minorization of the Heaviside step function.
* `cdf_le_prawitz_upper`, `prawitz_lower_le_cdf`:
  Prawitz's upper and lower bounds for the CDF of a probability measure with finite first moment
  in terms of its characteristic function on `[0, T]`.
* `abs_cdf_sub_cdf_le_prawitz`, `abs_cdf_sub_cdf_gaussianReal_le_prawitz`:
  two-distribution and Gaussian Prawitz smoothing inequalities.
* `abs_cdf_sub_cdf_le_esseen`, `abs_cdf_sub_cdf_gaussianReal_le_esseen`:
  Esseen's classical characteristic-function smoothing inequalities.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzSmoothing

/-! ### Part III: Prawitz characteristic-function smoothing inequalities -/

lemma integrable_prawitzMajorant_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y|) μ) (T x : ℝ) :
    Integrable (fun y : ℝ ↦ prawitzMajorant T (x - y)) μ := by
  have hcont : Continuous (fun y : ℝ ↦ prawitzMajorant T (x - y)) :=
    (continuous_prawitzMajorant T).comp (continuous_const.sub continuous_id)
  have hdom : Integrable
      (fun y : ℝ ↦ (1 / 2 + 1 + |T| * |x| / Real.pi) + (|T| / Real.pi) * |y|) μ :=
    (integrable_const _).add (hμ.const_mul _)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, prawitzMajorant]
  have hint : |∫ u in (0 : ℝ)..1, prawitzKernel u (x - y) T| ≤
      1 + |T| * |x - y| / Real.pi := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := fun u ↦ prawitzKernel u (x - y) T)
      (C := 1 + |T| * |x - y| / Real.pi) fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        rw [Real.norm_eq_abs]
        exact abs_prawitzKernel_le (Set.Ioc_subset_Icc_self hu) (x - y) T
    simpa [Real.norm_eq_abs] using h
  have hxy : |x - y| ≤ |x| + |y| := abs_sub x y
  have hmul : |T| * |x - y| / Real.pi ≤ |T| * (|x| + |y|) / Real.pi := by gcongr
  calc
    |1 / 2 + ∫ u in (0 : ℝ)..1, prawitzKernel u (x - y) T|
        ≤ |1 / 2| + |∫ u in (0 : ℝ)..1, prawitzKernel u (x - y) T| := abs_add_le _ _
    _ ≤ 1 / 2 + (1 + |T| * |x - y| / Real.pi) := by norm_num; linarith
    _ ≤ 1 / 2 + (1 + |T| * (|x| + |y|) / Real.pi) := by linarith
    _ = (1 / 2 + 1 + |T| * |x| / Real.pi) + (|T| / Real.pi) * |y| := by ring

lemma integral_prawitzKernel_eq_re_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x T : ℝ) :
    ∫ y : ℝ, prawitzKernel u (x - y) T ∂μ =
      (prawitzComplexWeight u *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun μ (T * u)).re := by
  have h_eq : ∀ y : ℝ, prawitzKernel u (x - y) T =
      (prawitzComplexWeight u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
        Complex.exp (((T * u : ℝ) : ℂ) * (y : ℂ) * Complex.I)).re := by
    intro y
    rw [prawitzKernel_eq_re_complexWeight hu (x - y) T]
    congr 1
    rw [mul_assoc (prawitzComplexWeight u), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hf : Integrable (fun y : ℝ ↦
      prawitzComplexWeight u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
        Complex.exp (((T * u : ℝ) : ℂ) * (y : ℂ) * Complex.I)) μ := by
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  simp_rw [h_eq, ← Complex.reCLM_apply]
  rw [Complex.reCLM.integral_comp_comm hf, integral_const_mul, charFun_apply_real]

lemma integral_prawitzKernel_neg_eq_re_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x T : ℝ) :
    ∫ y : ℝ, prawitzKernel u (y - x) T ∂μ =
      (star (prawitzComplexWeight u) *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun μ (T * u)).re := by
  set c : ℂ := star (prawitzComplexWeight u) * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ)))
  have hpoint : ∀ y : ℝ, prawitzKernel u (y - x) T =
      (c * Complex.exp (((T * u * y : ℝ) : ℂ) * Complex.I)).re := by
    intro y
    have hy : y - x = -(x - y) := by ring
    rw [hy, prawitzKernel_neg_eq_re_star_complexWeight hu (x - y) T]
    congr 1
    simp only [c, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hint : Integrable (fun y : ℝ ↦ c * Complex.exp (((T * u * y : ℝ) : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) ‖c‖ (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc
    ∫ y : ℝ, prawitzKernel u (y - x) T ∂μ
        = ∫ y : ℝ, (c * Complex.exp (((T * u * y : ℝ) : ℂ) * Complex.I)).re ∂μ := by
          simp_rw [hpoint]
    _ = (∫ y : ℝ, c * Complex.exp (((T * u * y : ℝ) : ℂ) * Complex.I) ∂μ).re :=
          integral_re hint
    _ = (c * ∫ y : ℝ, Complex.exp (((T * u * y : ℝ) : ℂ) * Complex.I) ∂μ).re := by
          rw [integral_const_mul]
    _ = (c * charFun μ (T * u)).re := by
          rw [charFun_apply_real]
          simp only [Complex.ofReal_mul]

lemma integral_prawitzMajorant_eq_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y|) μ) (T x : ℝ) :
    ∫ y : ℝ, prawitzMajorant T (x - y) ∂μ =
      1 / 2 + ∫ u in Set.Ioo (0 : ℝ) 1,
        (prawitzComplexWeight u *
          Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun μ (T * u)).re := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have h_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))),
      p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have h_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ prawitzKernel p.2 (x - p.1) T)
      (μ.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    refine AEStronglyMeasurable.congr ?_
      (h_ae.mono fun p hp ↦ (prawitzKernel_eq_cos_add_sin hp (x - p.1) T).symm)
    have h_sin_meas : Measurable prawitzSinWeight := by
      unfold prawitzSinWeight
      fun_prop
    fun_prop
  have h_dom : Integrable (fun p : ℝ × ℝ ↦ (1 + |T| * |x| / Real.pi) + (|T| / Real.pi) * |p.1|)
      (μ.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hg : Integrable (fun y : ℝ ↦ (1 + |T| * |x| / Real.pi) + (|T| / Real.pi) * |y|) μ :=
      (integrable_const _).add (hμ.const_mul _)
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
    · dsimp only
      exact integrable_const _
    · dsimp only
      simp only [integral_const, smul_eq_mul]
      exact hg.norm.const_mul _
  have h_int : Integrable (fun p : ℝ × ℝ ↦ prawitzKernel p.2 (x - p.1) T)
      (μ.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    refine h_dom.mono' h_meas (h_ae.mono fun p hp ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |prawitzKernel p.2 (x - p.1) T|
        ≤ 1 + |T| * |x - p.1| / Real.pi :=
          abs_prawitzKernel_le (Set.Ioo_subset_Icc_self hp) (x - p.1) T
      _ ≤ 1 + |T| * (|x| + |p.1|) / Real.pi := by
          gcongr
          exact abs_sub x p.1
      _ = (1 + |T| * |x| / Real.pi) + (|T| / Real.pi) * |p.1| := by ring
  have h_rw : ∀ y : ℝ, prawitzMajorant T (x - y) =
      1 / 2 + ∫ u in Set.Ioo (0 : ℝ) 1, prawitzKernel u (x - y) T := fun y ↦ by
    simp only [prawitzMajorant, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp_rw [h_rw]
  rw [integral_add (integrable_const _) h_int.integral_prod_left, integral_integral_swap h_int]
  simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
    integral_prawitzKernel_eq_re_charFun hu x T

lemma integral_prawitzMinorant_eq_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y|) μ) (T x : ℝ) :
    ∫ y : ℝ, prawitzMinorant T (x - y) ∂μ =
      1 / 2 - ∫ u in Set.Ioo (0 : ℝ) 1,
        (star (prawitzComplexWeight u) *
          Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun μ (T * u)).re := by
  have hmin : ∀ y : ℝ, prawitzMinorant T (x - y) = 1 - prawitzMajorant (-T) (x - y) := by
    intro y
    rw [prawitzMinorant, prawitzMajorant_scale T (-(x - y)), prawitzMajorant_scale (-T) (x - y)]
    rw [show T * -(x - y) = -T * (x - y) by ring]
  simp_rw [hmin]
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_prawitzMajorant_sub hμ (-T) x),
    integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_prawitzMajorant_eq_charFun hμ (-T) x]
  have hre : ∀ u : ℝ,
      (prawitzComplexWeight u *
        Complex.exp (-(Complex.I * (((-T) * u * x : ℝ) : ℂ))) * charFun μ ((-T) * u)).re =
      (star (prawitzComplexWeight u) *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun μ (T * u)).re := by
    intro u
    rw [← Complex.conj_re]
    congr 1
    simp only [Complex.star_def, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    rw [show (-T) * u = -(T * u) by ring, charFun_neg, Complex.conj_conj,
      show -((-Complex.I) * (((-(T * u) * x : ℝ) : ℂ))) = -(Complex.I * ((T * u * x : ℝ) : ℂ)) by
        push_cast; ring]
  simp_rw [hre]
  ring

/-- **Prawitz's upper smoothing inequality**: for any probability measure `μ` on `ℝ` with finite
first moment and any bandwidth `T > 0`, the CDF of `μ` at `x` is bounded above by the Prawitz
frequency-domain integral over `(0, 1)`. -/
theorem cdf_le_prawitz_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y|) μ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    cdf μ x ≤ 1 / 2 + ∫ u in Set.Ioo (0 : ℝ) 1,
      (prawitzComplexWeight u *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun μ (T * u)).re := by
  rw [← integral_prawitzMajorant_eq_charFun hμ T x, cdf_eq_real,
    ← integral_indicator_one measurableSet_Iic]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
    (integrable_prawitzMajorant_sub hμ T x) (fun y ↦ ?_)
  have h_ind : (Set.Iic x).indicator (1 : ℝ → ℝ) y =
      (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) (x - y) := by
    by_cases hy : y ≤ x
    · simp [Set.indicator, hy, sub_nonneg.mpr hy]
    · simp [Set.indicator, hy, mt sub_nonneg.mp hy]
  rw [h_ind]
  exact indicator_Ici_le_prawitzMajorant hT (x - y)

/-- **Prawitz's lower smoothing inequality**: for any probability measure `μ` on `ℝ` with finite
first moment and any bandwidth `T > 0`, the CDF of `μ` at `x` is bounded below by the dual
Prawitz frequency-domain integral over `(0, 1)`. -/
theorem prawitz_lower_le_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y|) μ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    1 / 2 - ∫ u in Set.Ioo (0 : ℝ) 1,
      (star (prawitzComplexWeight u) *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun μ (T * u)).re ≤
      cdf μ x := by
  rw [← integral_prawitzMinorant_eq_charFun hμ T x]
  have h_int_min : Integrable (fun y : ℝ ↦ prawitzMinorant T (x - y)) μ := by
    have h_eq :
        (fun y : ℝ ↦ prawitzMinorant T (x - y)) = fun y : ℝ ↦ 1 - prawitzMajorant (-T) (x - y) := by
      funext y
      simp only [prawitzMinorant]
      rw [prawitzMajorant_scale T (-(x - y)), prawitzMajorant_scale (-T) (x - y),
        show T * -(x - y) = -T * (x - y) by ring]
    rw [h_eq]
    exact (integrable_const (1 : ℝ)).sub (integrable_prawitzMajorant_sub hμ (-T) x)
  have h_ind :
      (fun y : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (x - y)) =
        (Set.Iio x).indicator (1 : ℝ → ℝ) := by
    funext y
    by_cases hy : y < x <;> simp [Set.indicator, hy, sub_pos]
  have h_int_ind :
      Integrable (fun y : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (x - y)) μ := by
    rw [h_ind]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  calc
    ∫ y : ℝ, prawitzMinorant T (x - y) ∂μ
        ≤ ∫ y : ℝ, (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (x - y) ∂μ :=
      integral_mono h_int_min h_int_ind (fun y ↦ prawitzMinorant_le_indicator_Ioi hT (x - y))
    _ = ∫ y : ℝ, (Set.Iio x).indicator (1 : ℝ → ℝ) y ∂μ := by rw [h_ind]
    _ = μ.real (Set.Iio x) := integral_indicator_one measurableSet_Iio
    _ ≤ μ.real (Set.Iic x) := measureReal_mono Set.Iio_subset_Iic_self
    _ = cdf μ x := (cdf_eq_real μ x).symm

lemma norm_charFun_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y|) μ) (t : ℝ) :
    ‖charFun μ t - 1‖ ≤ |t| * ∫ y : ℝ, |y| ∂μ := by
  have hint : Integrable (fun y : ℝ ↦ Complex.exp (t * y * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [show (t : ℂ) * (y : ℂ) * Complex.I = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  have hsub : charFun μ t - 1 = ∫ y : ℝ, (Complex.exp (t * y * Complex.I) - 1) ∂μ := by
    rw [integral_sub hint (integrable_const 1), ← charFun_apply_real]
    simp
  have hbound : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
    intro θ
    have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
        Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
      have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
      have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        ring_nf at this ⊢
        linarith
      calc
        (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ
            = (Real.sin θ ^ 2 + Real.cos θ ^ 2) + 1 - 2 * Real.cos θ := by ring
        _ = 2 - 2 * Real.cos θ := by rw [Real.sin_sq_add_cos_sq]; ring
        _ = 4 * Real.sin (θ / 2) ^ 2 := by linarith
    have h3 : 4 * Real.sin (θ / 2) ^ 2 ≤ |θ| ^ 2 := by
      have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq.mpr Real.abs_sin_le_abs
      rw [sq_abs]
      linarith
    exact le_of_sq_le_sq (by linarith) (abs_nonneg θ)
  calc
    ‖charFun μ t - 1‖ = ‖∫ y : ℝ, (Complex.exp (t * y * Complex.I) - 1) ∂μ‖ := by rw [hsub]
    _ ≤ ∫ y : ℝ, ‖Complex.exp (t * y * Complex.I) - 1‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, |t| * |y| ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ norm_nonneg _)
        (hμ.const_mul |t|) (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [show (t : ℂ) * (y : ℂ) * Complex.I = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simpa [abs_mul] using hbound (t * y)
    _ = |t| * ∫ y : ℝ, |y| ∂μ := integral_const_mul |t| _

lemma integrableOn_norm_prawitzComplexWeight_mul_charFun_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun y : ℝ ↦ |y|) μ) (hν : Integrable (fun y : ℝ ↦ |y|) ν) (T : ℝ) :
    IntegrableOn
      (fun u : ℝ ↦ ‖prawitzComplexWeight u‖ * ‖charFun μ (T * u) - charFun ν (T * u)‖)
      (Set.Ioo (0 : ℝ) 1) := by
  set M : ℝ := |T| * ((∫ y : ℝ, |y| ∂μ) + (∫ y : ℝ, |y| ∂ν))
  have hIμ : 0 ≤ ∫ y : ℝ, |y| ∂μ := integral_nonneg fun y ↦ abs_nonneg y
  have hIν : 0 ≤ ∫ y : ℝ, |y| ∂ν := integral_nonneg fun y ↦ abs_nonneg y
  have hM : 0 ≤ M := by positivity
  have hcont (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Continuous (charFun ρ) := by
    change Continuous fun t : ℝ ↦ charFun ρ t
    simp only [charFun_apply]
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro t
      fun_prop
    · intro t
      filter_upwards with x
      simp [Complex.norm_exp]
    · filter_upwards with x
      fun_prop
  have hmeas : Measurable
      (fun u : ℝ ↦ ‖prawitzComplexWeight u‖ * ‖charFun μ (T * u) - charFun ν (T * u)‖) := by
    refine Measurable.mul ?_ ?_
    · refine Measurable.norm ?_
      unfold prawitzComplexWeight prawitzSinWeight
      fun_prop
    · refine Measurable.norm ?_
      exact ((hcont μ).comp (continuous_const.mul continuous_id)).measurable.sub
        ((hcont ν).comp (continuous_const.mul continuous_id)).measurable
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine (integrable_const ((1 + 1 / Real.pi) * M)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  have hsub : ‖charFun μ (T * u) - charFun ν (T * u)‖ ≤ u * M := by
    calc ‖charFun μ (T * u) - charFun ν (T * u)‖
        = ‖(charFun μ (T * u) - 1) - (charFun ν (T * u) - 1)‖ := by ring_nf
      _ ≤ ‖charFun μ (T * u) - 1‖ + ‖charFun ν (T * u) - 1‖ := norm_sub_le _ _
      _ ≤ |T * u| * (∫ y : ℝ, |y| ∂μ) + |T * u| * (∫ y : ℝ, |y| ∂ν) :=
          add_le_add (norm_charFun_sub_one_le hμ (T * u)) (norm_charFun_sub_one_le hν (T * u))
      _ = u * M := by
          rw [abs_mul, abs_of_pos hu.1]
          dsimp [M]
          ring
  calc ‖prawitzComplexWeight u‖ * ‖charFun μ (T * u) - charFun ν (T * u)‖
      ≤ ‖prawitzComplexWeight u‖ * (u * M) := by gcongr
    _ = (u * ‖prawitzComplexWeight u‖) * M := by ring
    _ ≤ (1 + 1 / Real.pi) * M := by
        gcongr
        exact mul_norm_prawitzComplexWeight_le hu

/-- **Prawitz's two-distribution smoothing inequality**: for any two probability measures `μ, ν`
on `ℝ` with finite first moments and any bandwidth `T > 0`, the Kolmogorov distance at `x` is
controlled by the Prawitz-weighted characteristic-function discrepancy plus the triangular-window
smoothing error of `ν`. -/
theorem abs_cdf_sub_cdf_le_prawitz {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun y : ℝ ↦ |y|) μ) (hν : Integrable (fun y : ℝ ↦ |y|) ν)
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |cdf μ x - cdf ν x| ≤
      (∫ u in Set.Ioo (0 : ℝ) 1,
        ‖prawitzComplexWeight u‖ * ‖charFun μ (T * u) - charFun ν (T * u)‖) +
      2 * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) * ‖charFun ν (T * u)‖ := by
  have hcont_cf : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Continuous (charFun ρ) := by
    intro ρ _
    have hdef : charFun ρ = fun t ↦ ∫ y : ℝ, Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) ∂ρ := by
      ext t
      rw [charFun_apply_real]
      congr 1
      ext y
      congr 1
      push_cast
      ring
    rw [hdef]
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro t
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable
    · intro t
      exact Filter.Eventually.of_forall fun y ↦ by
        rw [Complex.norm_exp_ofReal_mul_I]
    · exact Filter.Eventually.of_forall fun y ↦
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)).mul continuous_const)
  let e : ℝ → ℂ := fun u ↦ Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ)))
  have he_eq : ∀ u : ℝ, e u = Complex.exp (((-(T * u * x) : ℝ) : ℂ) * Complex.I) := fun u ↦ by
    dsimp only [e]
    congr 1
    push_cast
    ring
  have he_norm : ∀ u : ℝ, ‖e u‖ = 1 := fun u ↦ by
    rw [he_eq, Complex.norm_exp_ofReal_mul_I]
  have hexp_sub_one : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
    intro θ
    have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h1 : 2 * (θ / 2) = θ := by ring
        rw [h1] at this
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        have h1 : 2 * (θ / 2) = θ := by ring
        rwa [h1] at this
      have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
          4 * Real.sin (θ / 2) ^ 2 := by
        rw [hcos, hsin]
        have := Real.sin_sq_add_cos_sq (θ / 2)
        nlinarith
      rw [htrig, sq_abs]
      have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have hsq' : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]
  have he_sub_one : ∀ u : ℝ, ‖e u - 1‖ ≤ |T * u * x| := fun u ↦ by
    rw [he_eq]
    simpa [abs_neg] using hexp_sub_one (-(T * u * x))
  have hcont_e : Continuous e := by
    dsimp only [e]
    fun_prop
  have hsum_w : ∀ u : ℝ,
      prawitzComplexWeight u + star (prawitzComplexWeight u) = ((2 * (1 - u) : ℝ) : ℂ) :=
    fun u ↦ by
      simp only [prawitzComplexWeight, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      push_cast
      ring
  have hcont_sin : ContinuousOn prawitzSinWeight (Set.Ioo (0 : ℝ) 1) := by
    unfold prawitzSinWeight
    refine ContinuousOn.add (ContinuousOn.mul (continuous_const.sub continuous_id).continuousOn ?_)
      continuousOn_const
    refine ContinuousOn.div
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_
    intro u hu
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
      (by nlinarith [Real.pi_pos, hu.2]))
  have hcont_w : ContinuousOn prawitzComplexWeight (Set.Ioo (0 : ℝ) 1) := by
    unfold prawitzComplexWeight
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont_sin))
  have hint_gen : ∀ (s : ℝ → ℂ), ContinuousOn s (Set.Ioo (0 : ℝ) 1) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, (s u).re = 1 - u) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖s u‖ = ‖prawitzComplexWeight u‖) →
      ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable (fun y : ℝ ↦ |y|) ρ →
      IntegrableOn (fun u : ℝ ↦ (s u * e u * charFun ρ (T * u)).re) (Set.Ioo (0 : ℝ) 1) := by
    intro s hs_cont hs_re hs_norm ρ _ hρ
    let M : ℝ := 1 + (1 + 1 / Real.pi) * (|T| * (∫ y : ℝ, |y| ∂ρ) + |T * x|)
    have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_const (by simp)
    have hcont : ContinuousOn (fun u : ℝ ↦ (s u * e u * charFun ρ (T * u)).re)
        (Set.Ioo (0 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn
        ((hs_cont.mul hcont_e.continuousOn).mul
          (((hcont_cf ρ).comp (continuous_const.mul continuous_id)).continuousOn))
    refine hconst.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs]
    have hsplit : s u * e u * charFun ρ (T * u) =
        s u + s u * (e u * charFun ρ (T * u) - 1) := by ring
    rw [hsplit, Complex.add_re]
    have h1 : |(s u).re| ≤ 1 := by
      rw [hs_re u hu, abs_of_pos (by linarith [hu.2])]
      linarith [hu.1]
    have h2 : |(s u * (e u * charFun ρ (T * u) - 1)).re| ≤
        ‖s u‖ * ‖e u * charFun ρ (T * u) - 1‖ := by
      calc |(s u * (e u * charFun ρ (T * u) - 1)).re|
          ≤ ‖s u * (e u * charFun ρ (T * u) - 1)‖ := Complex.abs_re_le_norm _
        _ = ‖s u‖ * ‖e u * charFun ρ (T * u) - 1‖ := norm_mul _ _
    have h3 : ‖e u * charFun ρ (T * u) - 1‖ ≤ u * (|T| * (∫ y : ℝ, |y| ∂ρ) + |T * x|) := by
      have hsplit2 : e u * charFun ρ (T * u) - 1 =
          e u * (charFun ρ (T * u) - 1) + (e u - 1) := by ring
      rw [hsplit2]
      calc ‖e u * (charFun ρ (T * u) - 1) + (e u - 1)‖
          ≤ ‖e u * (charFun ρ (T * u) - 1)‖ + ‖e u - 1‖ := norm_add_le _ _
        _ = ‖charFun ρ (T * u) - 1‖ + ‖e u - 1‖ := by rw [norm_mul, he_norm, one_mul]
        _ ≤ |T * u| * (∫ y : ℝ, |y| ∂ρ) + |T * u * x| :=
            add_le_add (norm_charFun_sub_one_le hρ (T * u)) (he_sub_one u)
        _ = u * (|T| * (∫ y : ℝ, |y| ∂ρ) + |T * x|) := by
            have hTu : |T * u| = |T| * u := by
              rw [abs_mul, abs_of_pos hu.1]
            have hTux : |T * u * x| = |T * x| * u := by
              have : T * u * x = (T * x) * u := by ring
              rw [this, abs_mul, abs_of_pos hu.1]
            rw [hTu, hTux]
            ring
    have hC_nonneg : 0 ≤ |T| * (∫ y : ℝ, |y| ∂ρ) + |T * x| :=
      add_nonneg (mul_nonneg (abs_nonneg _) (integral_nonneg fun y ↦ abs_nonneg y)) (abs_nonneg _)
    have h4 : ‖s u‖ * ‖e u * charFun ρ (T * u) - 1‖ ≤
        (1 + 1 / Real.pi) * (|T| * (∫ y : ℝ, |y| ∂ρ) + |T * x|) := by
      calc ‖s u‖ * ‖e u * charFun ρ (T * u) - 1‖
          ≤ ‖s u‖ * (u * (|T| * (∫ y : ℝ, |y| ∂ρ) + |T * x|)) :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = (u * ‖prawitzComplexWeight u‖) * (|T| * (∫ y : ℝ, |y| ∂ρ) + |T * x|) := by
            rw [hs_norm u hu]; ring
        _ ≤ (1 + 1 / Real.pi) * (|T| * (∫ y : ℝ, |y| ∂ρ) + |T * x|) :=
            mul_le_mul_of_nonneg_right (mul_norm_prawitzComplexWeight_le hu) hC_nonneg
    calc |(s u).re + (s u * (e u * charFun ρ (T * u) - 1)).re|
        ≤ |(s u).re| + |(s u * (e u * charFun ρ (T * u) - 1)).re| := abs_add_le _ _
      _ ≤ 1 + (1 + 1 / Real.pi) * (|T| * (∫ y : ℝ, |y| ∂ρ) + |T * x|) :=
          add_le_add h1 (h2.trans h4)
  have hint_U : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable (fun y : ℝ ↦ |y|) ρ →
      IntegrableOn (fun u : ℝ ↦ (prawitzComplexWeight u * e u * charFun ρ (T * u)).re)
        (Set.Ioo (0 : ℝ) 1) := fun ρ _ hρ ↦
    hint_gen prawitzComplexWeight hcont_w (fun u _ ↦ by simp [prawitzComplexWeight])
      (fun _ _ ↦ rfl) ρ hρ
  have hint_L : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable (fun y : ℝ ↦ |y|) ρ →
      IntegrableOn (fun u : ℝ ↦ (star (prawitzComplexWeight u) * e u * charFun ρ (T * u)).re)
        (Set.Ioo (0 : ℝ) 1) := fun ρ _ hρ ↦
    hint_gen (fun u ↦ star (prawitzComplexWeight u))
      (continuous_star.comp_continuousOn hcont_w)
      (fun u _ ↦ by simp [prawitzComplexWeight])
      (fun u _ ↦ norm_star _) ρ hρ
  have hint_diff : IntegrableOn
      (fun u : ℝ ↦ ‖prawitzComplexWeight u‖ * ‖charFun μ (T * u) - charFun ν (T * u)‖)
      (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_norm_prawitzComplexWeight_mul_charFun_sub hμ hν T
  have hint_tail : IntegrableOn (fun u : ℝ ↦ (1 - u) * ‖charFun ν (T * u)‖)
      (Set.Ioo (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u) * ‖charFun ν (T * u)‖)
        (Set.Ioo (0 : ℝ) 1) :=
      (continuous_const.sub continuous_id).continuousOn.mul
        ((continuous_norm.comp ((hcont_cf ν).comp
          (continuous_const.mul continuous_id))).continuousOn)
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hu.2]) (norm_nonneg _))]
    calc (1 - u) * ‖charFun ν (T * u)‖
        ≤ (1 - u) * 1 := mul_le_mul_of_nonneg_left (norm_charFun_le_one _) (by linarith [hu.2])
      _ ≤ 1 := by linarith [hu.1]
  have hU_sub : (∫ u in Set.Ioo (0 : ℝ) 1,
      (prawitzComplexWeight u * e u * charFun μ (T * u)).re) -
    (∫ u in Set.Ioo (0 : ℝ) 1,
      (prawitzComplexWeight u * e u * charFun ν (T * u)).re) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ‖prawitzComplexWeight u‖ * ‖charFun μ (T * u) - charFun ν (T * u)‖ := by
    rw [← integral_sub (hint_U μ hμ) (hint_U ν hν)]
    refine setIntegral_mono_on ((hint_U μ hμ).sub (hint_U ν hν)) hint_diff measurableSet_Ioo ?_
    intro u _
    have hsub : (prawitzComplexWeight u * e u * charFun μ (T * u)).re -
        (prawitzComplexWeight u * e u * charFun ν (T * u)).re =
        (prawitzComplexWeight u * e u * (charFun μ (T * u) - charFun ν (T * u))).re := by
      rw [← Complex.sub_re]
      congr 1
      ring
    rw [hsub]
    calc (prawitzComplexWeight u * e u * (charFun μ (T * u) - charFun ν (T * u))).re
        ≤ ‖prawitzComplexWeight u * e u * (charFun μ (T * u) - charFun ν (T * u))‖ :=
          Complex.re_le_norm _
      _ = ‖prawitzComplexWeight u‖ * ‖charFun μ (T * u) - charFun ν (T * u)‖ := by
          rw [norm_mul, norm_mul, he_norm, mul_one]
  have hL_sub : (∫ u in Set.Ioo (0 : ℝ) 1,
      (star (prawitzComplexWeight u) * e u * charFun μ (T * u)).re) -
    (∫ u in Set.Ioo (0 : ℝ) 1,
      (star (prawitzComplexWeight u) * e u * charFun ν (T * u)).re) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ‖prawitzComplexWeight u‖ * ‖charFun μ (T * u) - charFun ν (T * u)‖ := by
    rw [← integral_sub (hint_L μ hμ) (hint_L ν hν)]
    refine setIntegral_mono_on ((hint_L μ hμ).sub (hint_L ν hν)) hint_diff measurableSet_Ioo ?_
    intro u _
    have hsub : (star (prawitzComplexWeight u) * e u * charFun μ (T * u)).re -
        (star (prawitzComplexWeight u) * e u * charFun ν (T * u)).re =
        (star (prawitzComplexWeight u) * e u * (charFun μ (T * u) - charFun ν (T * u))).re := by
      rw [← Complex.sub_re]
      congr 1
      ring
    rw [hsub]
    calc (star (prawitzComplexWeight u) * e u * (charFun μ (T * u) - charFun ν (T * u))).re
        ≤ ‖star (prawitzComplexWeight u) * e u * (charFun μ (T * u) - charFun ν (T * u))‖ :=
          Complex.re_le_norm _
      _ = ‖prawitzComplexWeight u‖ * ‖charFun μ (T * u) - charFun ν (T * u)‖ := by
          rw [norm_mul, norm_mul, norm_star, he_norm, mul_one]
  have hUL_ν : (∫ u in Set.Ioo (0 : ℝ) 1,
      (prawitzComplexWeight u * e u * charFun ν (T * u)).re) +
    (∫ u in Set.Ioo (0 : ℝ) 1,
      (star (prawitzComplexWeight u) * e u * charFun ν (T * u)).re) ≤
      2 * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) * ‖charFun ν (T * u)‖ := by
    rw [← integral_add (hint_U ν hν) (hint_L ν hν), ← integral_const_mul]
    refine setIntegral_mono_on ((hint_U ν hν).add (hint_L ν hν))
      (hint_tail.const_mul 2) measurableSet_Ioo ?_
    intro u hu
    have hadd : (prawitzComplexWeight u * e u * charFun ν (T * u)).re +
        (star (prawitzComplexWeight u) * e u * charFun ν (T * u)).re =
        2 * (1 - u) * (e u * charFun ν (T * u)).re := by
      rw [← Complex.add_re]
      have hfac : prawitzComplexWeight u * e u * charFun ν (T * u) +
          star (prawitzComplexWeight u) * e u * charFun ν (T * u) =
          ((2 * (1 - u) : ℝ) : ℂ) * (e u * charFun ν (T * u)) := by
        rw [← hsum_w u]
        ring
      rw [hfac, Complex.re_ofReal_mul]
    rw [hadd]
    have hle : (e u * charFun ν (T * u)).re ≤ ‖charFun ν (T * u)‖ := by
      calc (e u * charFun ν (T * u)).re
          ≤ ‖e u * charFun ν (T * u)‖ := Complex.re_le_norm _
        _ = ‖charFun ν (T * u)‖ := by rw [norm_mul, he_norm, one_mul]
    have h2 : 0 ≤ 2 * (1 - u) := by linarith [hu.2]
    calc 2 * (1 - u) * (e u * charFun ν (T * u)).re
        ≤ 2 * (1 - u) * ‖charFun ν (T * u)‖ := mul_le_mul_of_nonneg_left hle h2
      _ = 2 * ((1 - u) * ‖charFun ν (T * u)‖) := by ring
  have hUμ := cdf_le_prawitz_upper hμ hT x
  have hLμ := prawitz_lower_le_cdf hμ hT x
  have hUν := cdf_le_prawitz_upper hν hT x
  have hLν := prawitz_lower_le_cdf hν hT x
  rw [abs_le]
  constructor
  · linarith
  · linarith

lemma two_mul_integral_one_sub_mul_norm_charFun_gaussianReal_le (m : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {T : ℝ} (hT : 0 < T) :
    2 * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) * ‖charFun (gaussianReal m v) (T * u)‖ ≤
      Real.sqrt (2 * Real.pi / (v : ℝ)) / T := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set b : ℝ := (v : ℝ) * T ^ 2 / 2 with hb_def
  have hb : 0 < b := by positivity
  have hnorm : ∀ u : ℝ, ‖charFun (gaussianReal m v) (T * u)‖ = Real.exp (-b * u ^ 2) := by
    intro u
    rw [charFun_gaussianReal, Complex.norm_exp]
    congr 1
    simp [hb_def, pow_two]
    ring
  have h1 : ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) * ‖charFun (gaussianReal m v) (T * u)‖ ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-b * u ^ 2) := by
    simp_rw [hnorm]
    refine setIntegral_mono_on ?_ (integrable_exp_neg_mul_sq hb).integrableOn measurableSet_Ioo ?_
    · exact ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2)))).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    · intro u hu
      have h1u : 1 - u ≤ 1 := by linarith [hu.1]
      calc (1 - u) * Real.exp (-b * u ^ 2)
          ≤ 1 * Real.exp (-b * u ^ 2) := by gcongr
        _ = Real.exp (-b * u ^ 2) := one_mul _
  have h2 : ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-b * u ^ 2) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u ^ 2) :=
    setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ h ↦ h.1)
  have h3 : 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u ^ 2) =
      Real.sqrt (2 * Real.pi / (v : ℝ)) / T := by
    rw [integral_gaussian_Ioi b]
    have hpi : Real.pi / b = (2 * Real.pi / (v : ℝ)) / T ^ 2 := by
      rw [hb_def]
      field_simp [hv_pos.ne', hT.ne']
    rw [hpi, Real.sqrt_div (by positivity), Real.sqrt_sq hT.le]
    ring
  linarith

/-- **Prawitz's Gaussian smoothing inequality**: specialization of `abs_cdf_sub_cdf_le_prawitz`
to a non-degenerate Gaussian reference measure `gaussianReal m v`, with explicit smoothing error
`√(2π / v) / T`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_prawitz {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ ↦ |y|) μ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal m v) x| ≤
      (∫ u in Set.Ioo (0 : ℝ) 1,
        ‖prawitzComplexWeight u‖ *
          ‖charFun μ (T * u) - charFun (gaussianReal m v) (T * u)‖) +
      Real.sqrt (2 * Real.pi / (v : ℝ)) / T := by
  have hν : Integrable (fun y : ℝ ↦ |y|) (gaussianReal m v) := by
    simpa [Real.norm_eq_abs] using ((memLp_id_gaussianReal 1).integrable le_rfl).norm
  calc
    |cdf μ x - cdf (gaussianReal m v) x|
      ≤ (∫ u in Set.Ioo (0 : ℝ) 1,
          ‖prawitzComplexWeight u‖ *
            ‖charFun μ (T * u) - charFun (gaussianReal m v) (T * u)‖) +
        2 * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - u) * ‖charFun (gaussianReal m v) (T * u)‖ :=
      abs_cdf_sub_cdf_le_prawitz hμ hν hT x
    _ ≤ (∫ u in Set.Ioo (0 : ℝ) 1,
          ‖prawitzComplexWeight u‖ *
            ‖charFun μ (T * u) - charFun (gaussianReal m v) (T * u)‖) +
        Real.sqrt (2 * Real.pi / (v : ℝ)) / T := by
      gcongr
      exact two_mul_integral_one_sub_mul_norm_charFun_gaussianReal_le m hv hT

/-! ### Part IV: Esseen's characteristic-function smoothing inequalities -/

/-- **Esseen's smoothing inequality** for two probability measures `μ, ν` on `ℝ` where `cdf ν` is
`M`-Lipschitz: for any `T > 0` such that `t ↦ ‖charFun μ t - charFun ν t‖ / t` is integrable
on `(0, T]`,
`|cdf μ x - cdf ν x| ≤ (2 / π) ∫_0^T ‖charFun μ t - charFun ν t‖ / t dt + 24 M / (π T)`. -/
theorem abs_cdf_sub_cdf_le_esseen (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M T : ℝ} (hM : 0 ≤ M)
    (hν_lip : ∀ u v : ℝ, |cdf ν u - cdf ν v| ≤ M * |u - v|)
    (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioc 0 T))
    (x : ℝ) :
    |cdf μ x - cdf ν x| ≤
      2 / Real.pi * (∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun ν t‖ / t) +
        24 * M / (Real.pi * T) := by
  refine (ProbabilityTheory.abs_cdf_sub_cdf_le_of_integrableOn_Ioc μ ν hM hν_lip hT hint x).trans ?_
  gcongr

/-- **Esseen's Gaussian smoothing inequality**: specialization of `abs_cdf_sub_cdf_le_esseen`
to a non-degenerate Gaussian reference measure `gaussianReal m v`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_esseen (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μ t - charFun (gaussianReal m v) t‖ / t) (Set.Ioc 0 T))
    (x : ℝ) :
    |cdf μ x - cdf (gaussianReal m v) x| ≤
      2 / Real.pi *
        (∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun (gaussianReal m v) t‖ / t) +
        24 / (Real.pi * Real.sqrt (2 * Real.pi * (v : ℝ)) * T) := by
  exact (abs_cdf_sub_cdf_gaussianReal_le μ m hv hT hint x).trans_eq (by ring)

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzSmoothing

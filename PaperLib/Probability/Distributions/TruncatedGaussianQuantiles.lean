module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.Distributions.TruncatedGaussianMixture
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Distributions.BivariateGaussian.Basic
import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Peakedness, Quantile Monotonicity, and Continuity for Truncated Gaussian Mixtures

Develops Plackett's bivariate normal rectangle monotonicity, peakedness monotonicity in the mixing
weight `ρ` for `truncGaussianMixLaw K a ρ`, antitonicity and continuity of the two-sided quantiles
`truncGaussianMixQuantile K a α ρ`, and standard normal quantile comparisons.

## References

* Zhen Zhong, Per Johansson, Junni L. Zhang, *A Two-stage Inference Procedure for Sample Local
  Average Treatment Effects in Randomized Experiments*, arXiv:2409.13300 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section PeakednessAndQuantiles

/-- Two-sided critical value `(truncGaussianMixLaw K a ρ).quantile (1 - α / 2)`. -/
def truncGaussianMixQuantile (K : ℕ) (a α ρ : ℝ) : ℝ :=
  (truncGaussianMixLaw K a ρ).quantile (1 - α / 2)

/-- Unfolding identity for `ProbabilityTheory.truncGaussianMixQuantile`. -/
theorem truncGaussianMixQuantile_def (K : ℕ) (a α ρ : ℝ) :
    truncGaussianMixQuantile K a α ρ = (truncGaussianMixLaw K a ρ).quantile (1 - α / 2) := by rfl

private lemma cdf_chiSquaredMeasure_pos_aux {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    0 < cdf (chiSquaredMeasure k) a := by
  rw [cdf_chiSquaredMeasure_eq hk a]; exact regularizedGamma_pos (half_pos hk) (half_pos ha)

private lemma cdf_chiSquaredMeasure_eq_zero_of_neg_aux (k : ℝ) {x : ℝ} (hx : x < 0) :
    cdf (chiSquaredMeasure k) x = 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [chiSquaredMeasure_of_neg hk, cdf_zero, ite_eq_right (not_le.mpr hx)]
  · rw [cdf_chiSquaredMeasure_zero, ite_eq_right (not_le.mpr hx)]
  · have := isProbabilityMeasure_chiSquaredMeasure hk.le
    exact Measure.cdf_eq_zero_of_ae_lt _ ((ae_nonneg_chiSquaredMeasure k).mono fun _ ↦ hx.trans_le)

private lemma cdf_chiSquared_mul_ite_abs_le_sqrt_aux (k : ℝ) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    cdf (chiSquaredMeasure k) (a - x ^ 2) * (if |x| ≤ √a then (1 : ℝ) else 0) =
      cdf (chiSquaredMeasure k) (a - x ^ 2) := by
  by_cases hx : |x| ≤ √a
  · simp [hx]
  · have h1 : a < x ^ 2 := by
      have hsq : (√a) ^ 2 < |x| ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (sqrt_nonneg a), abs_abs]; exact not_le.mp hx)
      rwa [sq_sqrt ha, sq_abs] at hsq
    rw [ite_eq_right hx, mul_zero, cdf_chiSquaredMeasure_eq_zero_of_neg_aux k (sub_neg.mpr h1)]

private lemma hasDerivAt_bivariateStdGaussianPDF_corr (x y : ℝ) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (fun t ↦ bivariateStdGaussianPDF x y t)
      (((s * (1 - s ^ 2) + (1 + s ^ 2) * x * y - s * (x ^ 2 + y ^ 2)) / (1 - s ^ 2) ^ 2) *
        bivariateStdGaussianPDF x y s) s := by
  have h1s : 0 < 1 - s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * s) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s) using 1; ring
  have hpref : HasDerivAt (fun t : ℝ ↦ (2 * π * √(1 - t ^ 2))⁻¹)
      (s / (1 - s ^ 2) * (2 * π * √(1 - s ^ 2))⁻¹) s := by
    have hsq : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-s / √(1 - s ^ 2)) s := by
      convert hq.sqrt h1s.ne' using 1; field_simp
    have hne : 2 * π * √(1 - s ^ 2) ≠ 0 := by positivity
    convert (hsq.const_mul (2 * π)).inv hne using 1
    field_simp [h1s.ne', hne, Real.pi_ne_zero, (sqrt_pos.mpr h1s).ne']; rw [sq_sqrt h1s.le]
  have hexp_arg : HasDerivAt (fun t : ℝ ↦ -(x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2)))
      (((1 + s ^ 2) * x * y - s * (x ^ 2 + y ^ 2)) / (1 - s ^ 2) ^ 2) s := by
    have hnum : HasDerivAt (fun t : ℝ ↦ -(x ^ 2 - 2 * t * x * y + y ^ 2)) (2 * x * y) s := by
      convert ((hasDerivAt_id s).const_mul (2 * x * y)).add_const (-(x ^ 2 + y ^ 2)) using 1
      · funext t; dsimp; ring
      · ring
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t ^ 2)) (-4 * s) s := by
      convert hq.const_mul 2 using 1; ring
    convert hnum.div hden (by positivity) using 1; field_simp [h1s.ne']; ring
  refine ((hpref.mul hexp_arg.exp).congr_of_eventuallyEq (Filter.mem_of_superset
    ((isOpen_lt continuous_abs continuous_const).mem_nhds (show s ∈ {t : ℝ | |t| < 1} from hs))
    fun _ ↦ bivariateStdGaussianPDF_of_abs_lt_one)).congr_deriv ?_
  rw [bivariateStdGaussianPDF_of_abs_lt_one hs]; field_simp [h1s.ne']; ring

private lemma hasDerivAt_deriv_left_bivariateStdGaussianPDF (x y : ℝ) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (fun v ↦ -(x - s * v) / (1 - s ^ 2) * bivariateStdGaussianPDF x v s)
      (((s * (1 - s ^ 2) + (1 + s ^ 2) * x * y - s * (x ^ 2 + y ^ 2)) / (1 - s ^ 2) ^ 2) *
        bivariateStdGaussianPDF x y s) y := by
  have h1s : 0 < 1 - s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hlin : HasDerivAt (fun v ↦ -(x - s * v) / (1 - s ^ 2)) (s / (1 - s ^ 2)) y := by
    convert (((hasDerivAt_id y).const_mul s).sub_const x).div_const (1 - s ^ 2) using 1
    · funext v; dsimp; ring
    · simp
  convert hlin.mul (hasDerivAt_bivariateStdGaussianPDF_right x y hs) using 1
  field_simp [h1s.ne']; ring

private lemma bivariateRect_eq_four_cdf {c r s : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hs : |s| ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | |p.1| ≤ c ∧ |s * p.1 + √(1 - s ^ 2) * p.2| ≤ r} =
      bivariateStdGaussianCDF c r s - bivariateStdGaussianCDF (-c) r s -
        bivariateStdGaussianCDF c (-r) s + bivariateStdGaussianCDF (-c) (-r) s := by
  have hm_rect : MeasurableSet (Icc (-c) c ×ˢ Icc (-r) r) :=
    isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet
  rw [show {p : ℝ × ℝ | |p.1| ≤ c ∧ |s * p.1 + √(1 - s ^ 2) * p.2| ≤ r} =
      (fun p : ℝ × ℝ ↦ (p.1, s * p.1 + √(1 - s ^ 2) * p.2)) ⁻¹' (Icc (-c) c ×ˢ Icc (-r) r) by
      ext p; simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_Icc, abs_le],
    Measure.real_def, ← Measure.map_apply (by fun_prop) hm_rect,
    ← bivariateStdGaussian_eq_map_prod_gaussianReal hs]
  have hnull_x (a : ℝ) : bivariateStdNormal s ({a} ×ˢ (univ : Set ℝ)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    rw [bivariateStdGaussian_eq_map_prod_gaussianReal hs, Measure.map_apply (by fun_prop)
      ((measurableSet_singleton a).prod MeasurableSet.univ), show (fun p : ℝ × ℝ ↦
      (p.1, s * p.1 + √(1 - s ^ 2) * p.2)) ⁻¹' ({a} ×ˢ (univ : Set ℝ)) = {a} ×ˢ univ by ext p; simp,
      Measure.prod_prod, measure_singleton, zero_mul]
  have hnull_y (b : ℝ) : bivariateStdNormal s ((univ : Set ℝ) ×ˢ {b}) = 0 := by
    rw [← bivariateStdGaussian_map_swap s, Measure.map_apply measurable_swap
      (MeasurableSet.univ.prod (measurableSet_singleton b)), show (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹'
      ((univ : Set ℝ) ×ˢ {b}) = {b} ×ˢ (univ : Set ℝ) by ext p; simp, hnull_x b]
  have hIoc_eq : (bivariateStdNormal s).real (Icc (-c) c ×ˢ Icc (-r) r) =
      (bivariateStdNormal s).real (Ioc (-c) c ×ˢ Ioc (-r) r) := by
    refine measureReal_congr (ae_eq_set.mpr ⟨measure_mono_null (fun p ⟨⟨hp1, hp2⟩, hnot⟩ ↦ by
      by_cases h1 : p.1 = -c
      · exact Or.inl ⟨h1, trivial⟩
      · refine Or.inr ⟨trivial, ?_⟩; by_contra h2
        exact hnot ⟨⟨lt_of_le_of_ne hp1.1 (Ne.symm h1), hp1.2⟩,
          ⟨lt_of_le_of_ne hp2.1 (Ne.symm h2), hp2.2⟩⟩)
      (measure_union_null (hnull_x (-c)) (hnull_y (-r))), measure_mono_null (fun _ hp ↦
      (hp.2 (Set.prod_mono (Ioc_subset_Icc_self (a := -c) (b := c))
        (Ioc_subset_Icc_self (a := -r) (b := r)) hp.1)).elim) measure_empty⟩)
  change (bivariateStdNormal s).real (Icc (-c) c ×ˢ Icc (-r) r) = _; rw [hIoc_eq]
  have hsplit_x (A : Set ℝ) (hA : MeasurableSet A) : (bivariateStdNormal s).real (Ioc (-c) c ×ˢ A) =
      (bivariateStdNormal s).real (Iic c ×ˢ A) - (bivariateStdNormal s).real (Iic (-c) ×ˢ A) := by
    rw [show Iic c ×ˢ A = (Iic (-c) ×ˢ A) ∪ (Ioc (-c) c ×ˢ A) by
      rw [← Set.union_prod, Set.Iic_union_Ioc_eq_Iic (by linarith)], measureReal_union
      (Set.disjoint_prod.mpr (Or.inl (Set.disjoint_left.mpr fun _ h1 h2 ↦
        not_lt.mpr (mem_Iic.mp h1) (mem_Ioc.mp h2).1))) (measurableSet_Ioc.prod hA)]; ring
  have hsplit_y (B : Set ℝ) (hB : MeasurableSet B) : (bivariateStdNormal s).real (B ×ˢ Ioc (-r) r) =
      (bivariateStdNormal s).real (B ×ˢ Iic r) - (bivariateStdNormal s).real (B ×ˢ Iic (-r)) := by
    rw [show B ×ˢ Iic r = (B ×ˢ Iic (-r)) ∪ (B ×ˢ Ioc (-r) r) by
      rw [← Set.prod_union, Set.Iic_union_Ioc_eq_Iic (by linarith)], measureReal_union
      (Set.disjoint_prod.mpr (Or.inr (Set.disjoint_left.mpr fun _ h1 h2 ↦
        not_lt.mpr (mem_Iic.mp h1) (mem_Ioc.mp h2).1))) (hB.prod measurableSet_Ioc)]; ring
  rw [hsplit_x _ measurableSet_Ioc, hsplit_y _ measurableSet_Iic, hsplit_y _ measurableSet_Iic]
  simp only [← bivariateStdGaussianCDF_def]; ring

private lemma continuousOn_bivariateStdGaussianCDF_Icc (x y : ℝ) :
    ContinuousOn (fun s ↦ bivariateStdGaussianCDF x y s) (Icc 0 1) := by
  intro s₀ hs₀; rcases eq_or_lt_of_le hs₀.2 with rfl | hs1
  · rw [ContinuousWithinAt, bivariateStdGaussianCDF_one]
    refine ((tendsto_bivariateStdGaussianCDF_one x y).sup (by
      rw [tendsto_pure_left, ← bivariateStdGaussianCDF_one]; exact fun _ h ↦ mem_of_mem_nhds h)
      ).mono_left ?_
    rw [← nhdsWithin_singleton, ← nhdsWithin_union, Iio_union_right]
    exact nhdsWithin_mono 1 Icc_subset_Iic_self
  · have habs0 : |s₀| < 1 := abs_lt.mpr ⟨by linarith [hs₀.1], hs1⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, bivariateStdGaussianCDF_eq_integral_cdf x y habs0]
    refine (tendsto_integral_filter_of_dominated_convergence (fun u ↦ gaussianPDFReal 0 1 u)
      (Eventually.of_forall fun s ↦ ((measurable_gaussianPDFReal 0 1).mul
        ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ae_of_all _ fun u ↦ by
        simp only [Pi.mul_apply, Function.comp_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (cdf_nonneg _ _))]
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (cdf_le_one _ _))
      (integrable_gaussianPDFReal 0 1).integrableOn (ae_of_all _ fun u ↦ ?_)).congr'
      (Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds
        (show s₀ ∈ {t : ℝ | |t| < 1} from habs0)) fun s hs ↦
        (bivariateStdGaussianCDF_eq_integral_cdf x y hs).symm)
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    have h1s : 0 < 1 - s₀ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s₀]
    exact continuousAt_const.mul ((Measure.continuous_cdf_of_noAtoms _).continuousAt.comp
      ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2)))
        (sqrt_pos.mpr h1s).ne'))

private lemma hasDerivAt_bivariateGaussian_rect {c r s₀ : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | |p.1| ≤ c ∧ |s * p.1 + √(1 - s ^ 2) * p.2| ≤ r})
      (2 * (bivariateStdGaussianPDF c r s₀ - bivariateStdGaussianPDF c (-r) s₀)) s₀ := by
  have habs0 : |s₀| < 1 := abs_lt.mpr ⟨by linarith [hs₀.1], hs₀.2⟩
  let δ : ℝ := min (s₀ / 2) ((1 - s₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2))
  have hS_sub : ∀ s ∈ Metric.ball s₀ δ, s ∈ Ioo (0 : ℝ) 1 := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
    exact ⟨by linarith [min_le_left (s₀ / 2) ((1 - s₀) / 2)],
      by linarith [min_le_right (s₀ / 2) ((1 - s₀) / 2)]⟩
  let m : ℝ := 1 - (s₀ + δ) ^ 2
  have hm_pos : 0 < m := by
    have : s₀ + δ < 1 := by linarith [min_le_right (s₀ / 2) ((1 - s₀) / 2)]
    dsimp [m]; nlinarith [hs₀.1, hδ]
  let B : ℝ := (1 + 2 * (c * r) + (c ^ 2 + r ^ 2)) / m ^ 2 * (2 * π * √m)⁻¹
  let Φ' : ℝ → ℝ × ℝ → ℝ := fun s p ↦
    ((s * (1 - s ^ 2) + (1 + s ^ 2) * p.1 * p.2 - s * (p.1 ^ 2 + p.2 ^ 2)) / (1 - s ^ 2) ^ 2) *
      bivariateStdGaussianPDF p.1 p.2 s
  let μR : Measure (ℝ × ℝ) := volume.restrict (Icc (-c) c ×ˢ Icc (-r) r)
  have : IsFiniteMeasure μR := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hm : MeasurableSet (Icc (-c) c ×ˢ Icc (-r) r) :=
    isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet
  have hF_eq : (fun s : ℝ ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p : ℝ × ℝ | |p.1| ≤ c ∧ |s * p.1 + √(1 - s ^ 2) * p.2| ≤ r}) =ᶠ[𝓝 s₀]
      fun s ↦ ∫ p : ℝ × ℝ, bivariateStdGaussianPDF p.1 p.2 s ∂μR := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    have habs : |s| < 1 := abs_lt.mpr ⟨by linarith [(hS_sub s hs).1], (hS_sub s hs).2⟩
    dsimp [μR]; rw [show {p : ℝ × ℝ | |p.1| ≤ c ∧ |s * p.1 + √(1 - s ^ 2) * p.2| ≤ r} =
        (fun p : ℝ × ℝ ↦ (p.1, s * p.1 + √(1 - s ^ 2) * p.2)) ⁻¹' (Icc (-c) c ×ˢ Icc (-r) r) by
        ext p; simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_Icc, abs_le],
      Measure.real_def, ← Measure.map_apply (by fun_prop) hm,
      ← bivariateStdGaussian_eq_map_prod_gaussianReal habs.le,
      bivariateStdGaussian_eq_withDensity habs, withDensity_apply _ hm,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_bivariateStdGaussianPDF s).integrableOn
        (ae_of_all _ fun p ↦ bivariateStdGaussianPDF_nonneg p.1 p.2 s),
      ENNReal.toReal_ofReal (setIntegral_nonneg hm fun p _ ↦
        bivariateStdGaussianPDF_nonneg p.1 p.2 s)]
  have hbound : ∀ᵐ p ∂μR, ∀ s ∈ Metric.ball s₀ δ, ‖Φ' s p‖ ≤ B := by
    refine ae_restrict_of_forall_mem hm ?_; rintro ⟨x, y⟩ ⟨hx, hy⟩ s hs
    have hs01 := hS_sub s hs; have habs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs01.1], hs01.2⟩
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs01.1, hs01.2]
    have h1s_ge : m ≤ 1 - s ^ 2 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs; dsimp [m]
      nlinarith [hs₀.1, hδ, hs01.1]
    have hpdf_le : bivariateStdGaussianPDF x y s ≤ (2 * π * √m)⁻¹ := by
      rw [bivariateStdGaussianPDF_of_abs_lt_one habs]
      have hquad : 0 ≤ x ^ 2 - 2 * s * x * y + y ^ 2 := by
        rw [show x ^ 2 - 2 * s * x * y + y ^ 2 = (x - s * y) ^ 2 + (1 - s ^ 2) * y ^ 2 by ring]
        positivity
      exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hquad) (by positivity)))).trans (by gcongr)
    have hnum_le : |s * (1 - s ^ 2) + (1 + s ^ 2) * x * y - s * (x ^ 2 + y ^ 2)| ≤
        1 + 2 * (c * r) + (c ^ 2 + r ^ 2) := by
      have hxy : |x * y| ≤ c * r := by
        rw [abs_mul]; exact mul_le_mul (abs_le.mpr hx) (abs_le.mpr hy) (abs_nonneg _) hc
      have hx2 : x ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hc, abs_le])
      have hy2 : y ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hr, abs_le])
      have h1 : |s * (1 - s ^ 2)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hs01.1.le h1s.le)]; nlinarith [hs01.1, hs01.2]
      have h2 : |(1 + s ^ 2) * x * y| ≤ 2 * (c * r) := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + s ^ 2)]
        exact mul_le_mul (by nlinarith [hs01.1, hs01.2]) hxy (abs_nonneg _) (by positivity)
      have h3 : |s * (x ^ 2 + y ^ 2)| ≤ c ^ 2 + r ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg hs01.1.le (by positivity))]
        nlinarith [hs01.1, hs01.2, sq_nonneg x, sq_nonneg y]
      linarith [abs_sub (s * (1 - s ^ 2) + (1 + s ^ 2) * x * y) (s * (x ^ 2 + y ^ 2)),
        abs_add_le (s * (1 - s ^ 2)) ((1 + s ^ 2) * x * y)]
    dsimp only [Φ', B]; rw [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (bivariateStdGaussianPDF_nonneg x y s), abs_sq]
    exact mul_le_mul (div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hm_pos)
      (sq_le_sq.mpr (by rw [abs_of_nonneg hm_pos.le, abs_of_nonneg h1s.le]; exact h1s_ge)))
      hpdf_le (bivariateStdGaussianPDF_nonneg _ _ _) (by positivity)
  have hΦ'_meas : AEStronglyMeasurable (Φ' s₀) μR := (by fun_prop :
    Measurable fun p : ℝ × ℝ ↦ Φ' s₀ p).aestronglyMeasurable
  have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun s ↦ (measurable_bivariateStdGaussianPDF s).aestronglyMeasurable)
    (integrable_bivariateStdGaussianPDF s₀).integrableOn hΦ'_meas hbound (integrable_const B)
    (ae_of_all _ fun p s hs ↦ hasDerivAt_bivariateStdGaussianPDF_corr p.1 p.2
      (abs_lt.mpr ⟨by linarith [(hS_sub s hs).1], (hS_sub s hs).2⟩))
  refine (hderiv_int.2.congr_of_eventuallyEq hF_eq).congr_deriv ?_
  have hinner (x : ℝ) : ∫ y in (-r)..r, Φ' s₀ (x, y) =
      (-(x - s₀ * r) / (1 - s₀ ^ 2) * bivariateStdGaussianPDF x r s₀) -
      (-(x - s₀ * (-r)) / (1 - s₀ ^ 2) * bivariateStdGaussianPDF x (-r) s₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_deriv_left_bivariateStdGaussianPDF x y habs0)
      (Continuous.intervalIntegrable (Continuous.mul (by fun_prop)
        (continuous_iff_continuousAt.mpr fun y ↦
          (hasDerivAt_bivariateStdGaussianPDF_right x y habs0).continuousAt)) _ _)
  rw [Measure.volume_eq_prod, setIntegral_prod (fun p ↦ Φ' s₀ p) hderiv_int.1,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), hinner x]]
  have houter : ∫ x in (-c)..c,
        ((-(x - s₀ * r) / (1 - s₀ ^ 2) * bivariateStdGaussianPDF x r s₀) -
          (-(x - s₀ * (-r)) / (1 - s₀ ^ 2) * bivariateStdGaussianPDF x (-r) s₀)) =
      (bivariateStdGaussianPDF c r s₀ - bivariateStdGaussianPDF c (-r) s₀) -
        (bivariateStdGaussianPDF (-c) r s₀ - bivariateStdGaussianPDF (-c) (-r) s₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
      (hasDerivAt_bivariateStdGaussianPDF_left x r habs0).sub
        (hasDerivAt_bivariateStdGaussianPDF_left x (-r) habs0))
      (Continuous.intervalIntegrable ((Continuous.mul (by fun_prop)
        (continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_bivariateStdGaussianPDF_left x r habs0).continuousAt)).sub
        (Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_bivariateStdGaussianPDF_left x (-r) habs0).continuousAt))) _ _)
  rw [houter, bivariateStdGaussianPDF_neg_neg c r s₀,
    show bivariateStdGaussianPDF (-c) r s₀ = bivariateStdGaussianPDF c (-r) s₀ by
      simpa using (bivariateStdGaussianPDF_neg_neg (-c) r s₀).symm]; ring

/-- **Plackett's bivariate normal rectangle monotonicity**: for `0 ≤ c` and `0 ≤ r`,
`s ↦ P(|Z₁| ≤ c ∧ |s Z₁ + √(1 - s²) Z₂| ≤ r)` is monotone non-decreasing on `Set.Icc 0 1`. -/
theorem monotoneOn_measureReal_bivariateGaussian_rect {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    MonotoneOn (fun s : ℝ ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p : ℝ × ℝ | |p.1| ≤ c ∧ |s * p.1 + √(1 - s ^ 2) * p.2| ≤ r}) (Icc 0 1) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p : ℝ × ℝ | |p.1| ≤ c ∧ |s * p.1 + √(1 - s ^ 2) * p.2| ≤ r}) (Icc 0 1) :=
    ((((continuousOn_bivariateStdGaussianCDF_Icc c r).sub
      (continuousOn_bivariateStdGaussianCDF_Icc (-c) r)).sub
      (continuousOn_bivariateStdGaussianCDF_Icc c (-r))).add
      (continuousOn_bivariateStdGaussianCDF_Icc (-c) (-r))).congr fun s hs ↦
      bivariateRect_eq_four_cdf hc hr (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont (fun s hs ↦
    (hasDerivAt_bivariateGaussian_rect hc hr
      (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  rw [interior_Icc] at hs; rw [(hasDerivAt_bivariateGaussian_rect hc hr hs).deriv]
  have habs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  rw [bivariateStdGaussianPDF_of_abs_lt_one habs, bivariateStdGaussianPDF_of_abs_lt_one habs]
  have hle : Real.exp (-(c ^ 2 - 2 * s * c * (-r) + (-r) ^ 2) / (2 * (1 - s ^ 2))) ≤
      Real.exp (-(c ^ 2 - 2 * s * c * r + r ^ 2) / (2 * (1 - s ^ 2))) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by linarith [mul_nonneg (mul_nonneg hs.1.le hc) hr]) (by positivity))
  have hpref : 0 ≤ (2 * π * √(1 - s ^ 2))⁻¹ := by positivity
  nlinarith

private lemma truncGaussianMixLaw_abs_integral_eq {K : ℕ} {a c : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hc : 0 ≤ c) (ρ : ℝ) : 2 * cdf (truncGaussianMixLaw K a ρ) c - 1 =
      (cdf (chiSquaredMeasure K) a)⁻¹ * ∫ p : ℝ × ℝ,
        (if |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c then (1 : ℝ) else 0) *
          cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - p.2 ^ 2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let g : ℝ → ℝ := fun y ↦ cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - y ^ 2)
  have hg_meas : Measurable g :=
    (monotone_cdf _).measurable.comp (measurable_const.sub (measurable_id.pow_const 2))
  have hcpos := cdf_chiSquaredMeasure_pos_aux (Nat.cast_pos.mpr hK) ha
  have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
  have := isNegInvariant_truncGaussianMixLaw K a ρ
  have := isProbabilityMeasure_truncNormCoordLaw hK ha
  have hm_set : MeasurableSet {p : ℝ × ℝ | |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c} :=
    (isClosed_le (continuous_abs.comp (by fun_prop)) continuous_const).measurableSet
  rw [← Measure.cdf_map_abs_of_isNegInvariant (truncGaussianMixLaw K a ρ) hc,
    Measure.cdf_map _ _ (by fun_prop), truncGaussianMixLaw_def, Measure.real_def,
    Measure.map_apply (by fun_prop) (measurableSet_Iic.preimage continuous_abs.measurable)]
  change ((((gaussianReal 0 1).prod (truncNormCoordLaw K a))
    {p : ℝ × ℝ | |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c})).toReal = _
  rw [truncNormCoordLaw_eq_withDensity hK ha, show volume.withDensity
        (fun y ↦ ENNReal.ofReal (truncNormCoordPDFReal K a y)) =
      (gaussianReal 0 1).withDensity (fun y ↦ ENNReal.ofReal
        ((cdf (chiSquaredMeasure K) a)⁻¹ * g y)) by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul volume (measurable_gaussianPDF 0 1) (hg_meas.const_mul _).ennreal_ofReal]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [Pi.mul_apply, truncNormCoordPDFReal_of_pos hK ha y, gaussianPDF_def,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y)]
    congr 1; dsimp [g]; rw [mul_assoc (gaussianPDFReal 0 1 y),
      cdf_chiSquared_mul_ite_abs_le_sqrt_aux ((K : ℝ) - 1) ha.le y]; ring,
    prod_withDensity_right (hg_meas.const_mul _).ennreal_ofReal, withDensity_apply _ hm_set]
  have hnn : 0 ≤ᵐ[(gaussianReal 0 1).prod (gaussianReal 0 1)] fun p : ℝ × ℝ ↦
      (if |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c then (1 : ℝ) else 0) *
        ((cdf (chiSquaredMeasure K) a)⁻¹ * g p.2) :=
    ae_of_all _ fun p ↦ mul_nonneg (by split_ifs <;> norm_num)
      (mul_nonneg (inv_nonneg.mpr hcpos.le) (cdf_nonneg _ _))
  have hint : Integrable (fun p : ℝ × ℝ ↦ (if |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c then (1 : ℝ) else 0)
      * ((cdf (chiSquaredMeasure K) a)⁻¹ * g p.2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound ((Measurable.ite hm_set measurable_const measurable_const).mul
      (measurable_const.mul (hg_meas.comp measurable_snd))).aestronglyMeasurable
      (cdf (chiSquaredMeasure K) a)⁻¹ (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> norm_num)
          (mul_nonneg (inv_nonneg.mpr hcpos.le) (cdf_nonneg _ _)))]
        exact (mul_le_mul (by split_ifs <;> norm_num)
          (mul_le_of_le_one_right (inv_nonneg.mpr hcpos.le) (cdf_le_one _ _))
          (mul_nonneg (inv_nonneg.mpr hcpos.le) (cdf_nonneg _ _)) zero_le_one).trans_eq (one_mul _))
  rw [show ∫⁻ p in {p : ℝ × ℝ | |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c},
        ENNReal.ofReal ((cdf (chiSquaredMeasure K) a)⁻¹ * g p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ENNReal.ofReal (∫ p : ℝ × ℝ, (if |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c then (1 : ℝ) else 0) *
          ((cdf (chiSquaredMeasure K) a)⁻¹ * g p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) by
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn, ← lintegral_indicator hm_set]
      exact lintegral_congr fun p ↦ by
        by_cases hp : |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c <;>
          simp [indicator_of_mem, indicator_of_notMem, hp],
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    show (fun p : ℝ × ℝ ↦ (if |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c then (1 : ℝ) else 0) *
        ((cdf (chiSquaredMeasure K) a)⁻¹ * g p.2)) = fun p ↦ (cdf (chiSquaredMeasure K) a)⁻¹ *
        ((if |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c then (1 : ℝ) else 0) * g p.2) by ext p; ring,
    integral_const_mul]

private lemma lintegral_layer_bivariate_mono {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ y, 0 ≤ g y) (hg_le : ∀ y, g y ≤ 1) (c ρ : ℝ) :
    ENNReal.ofReal (∫ p : ℝ × ℝ, (if |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c then (1 : ℝ) else 0) * g p.2
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      ∫⁻ t in Ioi (0 : ℝ), ((gaussianReal 0 1).prod (gaussianReal 0 1))
        {p : ℝ × ℝ | |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c ∧ t < g p.2} := by
  have hm_set : MeasurableSet {p : ℝ × ℝ | |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c} :=
    (isClosed_le (continuous_abs.comp (by fun_prop)) continuous_const).measurableSet
  have hnn : 0 ≤ᵐ[(gaussianReal 0 1).prod (gaussianReal 0 1)] fun p : ℝ × ℝ ↦
      (if |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c then (1 : ℝ) else 0) * g p.2 :=
    ae_of_all _ fun p ↦ mul_nonneg (by split_ifs <;> norm_num) (hg_nn _)
  have hint : Integrable (fun p : ℝ × ℝ ↦
      (if |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c then (1 : ℝ) else 0) * g p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound ((Measurable.ite hm_set measurable_const measurable_const).mul
      (hg_meas.comp measurable_snd)).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hg_nn _))]
      by_cases h : |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c <;> simp [h, hg_le])
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn, lintegral_eq_lintegral_meas_lt _ hnn
    hint.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ (by
    ext p; simp only [mem_ofPred_eq]
    by_cases h : |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c <;> simp [h, not_lt.mpr ht.le])

/-- **Peakedness monotonicity**: for `0 < K`, `0 < a`, and `0 ≤ c`,
`ρ ↦ cdf (truncGaussianMixLaw K a ρ) c` is monotone non-decreasing on `Set.Icc 0 1`. -/
theorem cdf_truncGaussianMixLaw_monotone_of_nonneg {K : ℕ} {a c : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hc : 0 ≤ c) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 1) :
    cdf (truncGaussianMixLaw K a ρ₁) c ≤ cdf (truncGaussianMixLaw K a ρ₂) c := by
  let g : ℝ → ℝ := fun y ↦ cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - y ^ 2)
  have hg_meas : Measurable g :=
    (monotone_cdf _).measurable.comp (measurable_const.sub (measurable_id.pow_const 2))
  have hcpos := cdf_chiSquaredMeasure_pos_aux (Nat.cast_pos.mpr hK) ha
  suffices hle : ∫ p : ℝ × ℝ, (if |√(1 - ρ₁) * p.1 + √ρ₁ * p.2| ≤ c then (1 : ℝ) else 0) * g p.2
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      ∫ p : ℝ × ℝ, (if |√(1 - ρ₂) * p.1 + √ρ₂ * p.2| ≤ c then (1 : ℝ) else 0) * g p.2
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) by
    linarith [truncGaussianMixLaw_abs_integral_eq hK ha hc ρ₁,
      truncGaussianMixLaw_abs_integral_eq hK ha hc ρ₂,
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcpos.le)]
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p ↦
    mul_nonneg (by split_ifs <;> norm_num) (cdf_nonneg _ _)),
    lintegral_layer_bivariate_mono hg_meas (fun _ ↦ cdf_nonneg _ _) (fun _ ↦ cdf_le_one _ _) c ρ₁,
    lintegral_layer_bivariate_mono hg_meas (fun _ ↦ cdf_nonneg _ _) (fun _ ↦ cdf_le_one _ _) c ρ₂]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  by_cases hne : {y : ℝ | t < g y}.Nonempty
  · have hbdd : BddAbove {u : ℝ | t < g u} := ⟨√a, fun u hu ↦ by
      by_contra hlt
      have hgt : a < u ^ 2 := by
        have hsq : (√a) ^ 2 < u ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (sqrt_nonneg a)]; exact (not_le.mp hlt).trans_le (le_abs_self u))
        rwa [sq_sqrt ha.le] at hsq
      have hgz : cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - u ^ 2) = 0 :=
        cdf_chiSquaredMeasure_eq_zero_of_neg_aux ((K : ℝ) - 1) (sub_neg.mpr hgt)
      have htu : t < (cdf (chiSquaredMeasure ((K : ℝ) - 1)) (a - u ^ 2) : ℝ) := hu
      rw [hgz] at htu; linarith [mem_Ioi.mp ht]⟩
    let r₀ : ℝ := sSup {y : ℝ | t < g y}
    have hr₀_nonneg : 0 ≤ r₀ := let ⟨y, hy⟩ := hne
      (abs_nonneg y).trans (le_csSup hbdd (by dsimp [g]; simpa [sq_abs] using hy))
    have hsub1 (y : ℝ) (hy : t < g y) : |y| ≤ r₀ :=
      le_csSup hbdd (by dsimp [g]; simpa [sq_abs] using hy)
    have hsub2 (y : ℝ) (hy : |y| < r₀) : t < g y := by
      obtain ⟨u, hu, hyu⟩ := exists_lt_of_lt_csSup hne hy
      have hsq : y ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs y, ← sq_abs u]
        exact sq_le_sq' (by linarith [abs_nonneg y, le_abs_self u]) (hyu.le.trans (le_abs_self u))
      exact hu.trans_le (monotone_cdf _ (by linarith))
    have hmeas_eq (ρ : ℝ) : ((gaussianReal 0 1).prod (gaussianReal 0 1))
          {p : ℝ × ℝ | |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c ∧ t < g p.2} =
        ((gaussianReal 0 1).prod (gaussianReal 0 1))
          {p : ℝ × ℝ | |p.1| ≤ r₀ ∧ |√ρ * p.1 + √(1 - ρ) * p.2| ≤ c} := by
      have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      have hnull_r0 :
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | |p.2| = r₀} = 0 := by
        rw [show {p : ℝ × ℝ | |p.2| = r₀} = univ ×ˢ ({r₀} ∪ {-r₀}) by
          ext p; simp [abs_eq hr₀_nonneg, or_comm], Measure.prod_prod,
          measure_union_null (measure_singleton r₀) (measure_singleton (-r₀)), mul_zero]
      have hset : {p : ℝ × ℝ | |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c ∧ t < g p.2}
          =ᵐ[(gaussianReal 0 1).prod (gaussianReal 0 1)]
          {p : ℝ × ℝ | |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c ∧ |p.2| ≤ r₀} :=
        ae_eq_set.mpr ⟨measure_mono_null (fun p ⟨h1, h2⟩ ↦ (h2 ⟨h1.1, hsub1 p.2 h1.2⟩).elim)
          hnull_r0, measure_mono_null (fun p ⟨h1, h2⟩ ↦ by
            by_contra hne_r0; exact h2 ⟨h1.1, hsub2 p.2 (lt_of_le_of_ne h1.2 hne_r0)⟩) hnull_r0⟩
      rw [measure_congr hset]; conv_rhs =>
        rw [← Measure.prod_swap (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)]
      have hmS : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ r₀ ∧ |√ρ * p.1 + √(1 - ρ) * p.2| ≤ c} :=
        (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet.inter
          (isClosed_le (continuous_abs.comp ((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd))) continuous_const).measurableSet
      rw [Measure.map_apply measurable_swap hmS]
      exact congrArg _ (by
        ext ⟨x, y⟩; simp only [mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
        rw [add_comm, and_comm])
    rw [hmeas_eq ρ₁, hmeas_eq ρ₂]
    have hmon := monotoneOn_measureReal_bivariateGaussian_rect hr₀_nonneg hc
      ⟨sqrt_nonneg ρ₁, sqrt_le_one.mpr (hρ.trans hρ₂)⟩
      ⟨sqrt_nonneg ρ₂, sqrt_le_one.mpr hρ₂⟩ (sqrt_le_sqrt hρ)
    dsimp only at hmon; rw [sq_sqrt hρ₁, sq_sqrt (hρ₁.trans hρ), Measure.real_def,
      Measure.real_def] at hmon
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hmon
  · have hemp (ρ : ℝ) : {p : ℝ × ℝ | |√(1 - ρ) * p.1 + √ρ * p.2| ≤ c ∧ t < g p.2} = ∅ :=
      eq_empty_of_forall_notMem fun p hp ↦ hne ⟨p.2, hp.2⟩
    rw [hemp ρ₁, hemp ρ₂]

private lemma cdf_truncGaussianMixLaw_zero_eq_half {K : ℕ} {a ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : cdf (truncGaussianMixLaw K a ρ) 0 = 1 / 2 := by
  have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
  have := nullSingletonClass_truncGaussianMixLaw hK ha hρ
  have := isNegInvariant_truncGaussianMixLaw K a ρ
  have h := Measure.cdf_map_abs_of_isNegInvariant (truncGaussianMixLaw K a ρ) le_rfl
  rw [Measure.cdf_map _ _ (by fun_prop), show (|·|) ⁻¹' Iic (0 : ℝ) = {0} by ext x; simp,
    Measure.real_def, measure_singleton, ENNReal.toReal_zero] at h; linarith

/-- **Quantile antitonicity**: for `0 < K`, `0 < a`, and `α ∈ (0, 1)`,
`ρ ↦ truncGaussianMixQuantile K a α ρ` is antitone on `Set.Icc 0 1`. -/
theorem antitoneOn_truncGaussianMixQuantile {K : ℕ} {a α : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α < 1) : AntitoneOn (truncGaussianMixQuantile K a α) (Icc 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hle
  rw [truncGaussianMixQuantile_def, truncGaussianMixQuantile_def,
    Measure.quantile_le_iff _ (by linarith) (by linarith)]
  have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ₁
  have := nullSingletonClass_truncGaussianMixLaw hK ha hρ₁
  have hq_nonneg : 0 ≤ (truncGaussianMixLaw K a ρ₁).quantile (1 - α / 2) := by
    by_contra hlt; linarith [cdf_truncGaussianMixLaw_zero_eq_half hK ha hρ₁,
      Measure.le_cdf_quantile (truncGaussianMixLaw K a ρ₁) (by linarith : 1 - α / 2 < 1),
      monotone_cdf (truncGaussianMixLaw K a ρ₁) (le_of_not_ge hlt)]
  exact (Measure.cdf_quantile_of_noAtoms (truncGaussianMixLaw K a ρ₁)
    (by linarith) (by linarith)).ge.trans
    (cdf_truncGaussianMixLaw_monotone_of_nonneg hK ha hq_nonneg hρ₁.1 hle hρ₂.2)

/-- At `ρ = 0`, `truncGaussianMixQuantile K a α 0 = stdNormalQuantile (1 - α / 2)`. -/
theorem truncGaussianMixQuantile_zero {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a) (α : ℝ) :
    truncGaussianMixQuantile K a α 0 = stdNormalQuantile (1 - α / 2) := by
  rw [truncGaussianMixQuantile_def, truncGaussianMixLaw_zero hK ha, stdNormalQuantile_eq_quantile]

/-- Exact CDF inversion at `truncGaussianMixQuantile K a α ρ` for `α ∈ (0, 1)` and `ρ ∈ [0, 1]`. -/
theorem cdf_truncGaussianMixLaw_quantile {K : ℕ} {a α ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    cdf (truncGaussianMixLaw K a ρ) (truncGaussianMixQuantile K a α ρ) = 1 - α / 2 := by
  have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
  have := nullSingletonClass_truncGaussianMixLaw hK ha hρ; rw [truncGaussianMixQuantile_def]
  exact Measure.cdf_quantile_of_noAtoms _ (by linarith) (by linarith)

/-- For `0 < K`, `0 < a`, `α ∈ (0, 1)`, and `ρ ∈ [0, 1]`, `0 < truncGaussianMixQuantile K a α ρ`.
-/
theorem truncGaussianMixQuantile_pos {K : ℕ} {a α ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    0 < truncGaussianMixQuantile K a α ρ := by
  by_contra hle; have hmono := monotone_cdf (truncGaussianMixLaw K a ρ) (not_lt.mp hle)
  rw [cdf_truncGaussianMixLaw_quantile hK ha hα0 hα1 hρ,
    cdf_truncGaussianMixLaw_zero_eq_half hK ha hρ] at hmono; linarith

/-- Standard normal upper bound: `truncGaussianMixQuantile K a α ρ ≤ stdNormalQuantile (1 - α / 2)`
for `0 < K`, `0 < a`, `α ∈ (0, 1)`, and `ρ ∈ [0, 1]`. -/
theorem truncGaussianMixQuantile_le_stdNormal {K : ℕ} {a α ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    truncGaussianMixQuantile K a α ρ ≤ stdNormalQuantile (1 - α / 2) := by
  rw [← truncGaussianMixQuantile_zero hK ha α]
  exact antitoneOn_truncGaussianMixQuantile hK ha hα0 hα1 ⟨le_rfl, zero_le_one⟩ hρ hρ.1

/-- Exact two-sided central probability: for `0 < K`, `0 < a`, `α ∈ (0, 1)`, and `ρ ∈ [0, 1]`,
`(truncGaussianMixLaw K a ρ).real {x | |x| ≤ truncGaussianMixQuantile K a α ρ} = 1 - α`. -/
theorem measureReal_abs_le_truncGaussianMixQuantile {K : ℕ} {a α ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (truncGaussianMixLaw K a ρ).real {x | |x| ≤ truncGaussianMixQuantile K a α ρ} = 1 - α := by
  have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
  have := isNegInvariant_truncGaussianMixLaw K a ρ
  have hcdf := Measure.cdf_map_abs_of_isNegInvariant (truncGaussianMixLaw K a ρ)
    (truncGaussianMixQuantile_pos hK ha hα0 hα1 hρ).le
  rw [Measure.cdf_map _ _ (by fun_prop), cdf_truncGaussianMixLaw_quantile hK ha hα0 hα1 hρ] at hcdf
  change (truncGaussianMixLaw K a ρ).real ((|·|) ⁻¹' Iic (truncGaussianMixQuantile K a α ρ)) = _
  linarith

/-- Continuity of `ρ ↦ truncGaussianMixQuantile K a α ρ` on `Set.Icc 0 1` for `0 < K`, `0 < a`,
and `α ∈ (0, 1)`. -/
theorem continuousOn_truncGaussianMixQuantile {K : ℕ} {a α : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α < 1) : ContinuousOn (truncGaussianMixQuantile K a α) (Icc 0 1) := by
  intro ρ₀ hρ₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let q₀ := truncGaussianMixQuantile K a α ρ₀
  have hcdf₀ : cdf (truncGaussianMixLaw K a ρ₀) q₀ = 1 - α / 2 :=
    cdf_truncGaussianMixLaw_quantile hK ha hα0 hα1 hρ₀
  have hleft_lt : cdf (truncGaussianMixLaw K a ρ₀) (q₀ - ε) < 1 - α / 2 := by
    by_cases h0 : cdf (truncGaussianMixLaw K a ρ₀) (q₀ - ε) = 0
    · rw [h0]; linarith
    · have hmem1 : q₀ - ε ∈ cdf (truncGaussianMixLaw K a ρ₀) ⁻¹' Ioo 0 1 := by
        refine ⟨lt_of_le_of_ne (cdf_nonneg _ _) (Ne.symm h0), ?_⟩
        exact ((monotone_cdf _ (by linarith)).trans_eq hcdf₀).trans_lt (by linarith)
      have hmem2 : q₀ ∈ cdf (truncGaussianMixLaw K a ρ₀) ⁻¹' Ioo 0 1 :=
        ⟨by rw [hcdf₀]; linarith, by rw [hcdf₀]; linarith⟩
      rw [← hcdf₀]
      exact strictMonoOn_cdf_truncGaussianMixLaw hK ha hρ₀ hmem1 hmem2 (by linarith)
  have hright_gt : 1 - α / 2 < cdf (truncGaussianMixLaw K a ρ₀) (q₀ + ε) := by
    by_cases h1 : cdf (truncGaussianMixLaw K a ρ₀) (q₀ + ε) = 1
    · rw [h1]; linarith
    · have hmem1 : q₀ ∈ cdf (truncGaussianMixLaw K a ρ₀) ⁻¹' Ioo 0 1 :=
        ⟨by rw [hcdf₀]; linarith, by rw [hcdf₀]; linarith⟩
      have hmem2 : q₀ + ε ∈ cdf (truncGaussianMixLaw K a ρ₀) ⁻¹' Ioo 0 1 := by
        refine ⟨?_, lt_of_le_of_ne (cdf_le_one _ _) h1⟩
        exact (by linarith : (0 : ℝ) < 1 - α / 2).trans_le
          (hcdf₀.symm.trans_le (monotone_cdf _ (by linarith)))
      rw [← hcdf₀]
      exact strictMonoOn_cdf_truncGaussianMixLaw hK ha hρ₀ hmem1 hmem2 (by linarith)
  have ht_left := tendsto_cdf_truncGaussianMixLaw hK ha self_mem_nhdsWithin hρ₀
    continuousWithinAt_id (q₀ - ε)
  have ht_right := tendsto_cdf_truncGaussianMixLaw hK ha self_mem_nhdsWithin hρ₀
    continuousWithinAt_id (q₀ + ε)
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 ht_left).2 _ hleft_lt,
    (tendsto_order.1 ht_right).1 _ hright_gt] with ρ hρ hL hR
  have hcdf_ρ : cdf (truncGaussianMixLaw K a ρ) (truncGaussianMixQuantile K a α ρ) = 1 - α / 2 :=
    cdf_truncGaussianMixLaw_quantile hK ha hα0 hα1 hρ
  dsimp only [id_eq] at hL hR
  have h1 : q₀ - ε < truncGaussianMixQuantile K a α ρ := by
    by_contra hnot
    linarith [monotone_cdf (truncGaussianMixLaw K a ρ) (not_lt.mp hnot), hcdf_ρ, hL]
  have h2 : truncGaussianMixQuantile K a α ρ < q₀ + ε := by
    by_contra hnot
    linarith [monotone_cdf (truncGaussianMixLaw K a ρ) (not_lt.mp hnot), hcdf_ρ, hR]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Filter convergence of `truncGaussianMixQuantile K a α (ρ i)` when `ρ i → ρ₀ ∈ [0, 1]`. -/
theorem tendsto_truncGaussianMixQuantile {K : ℕ} {a α : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α < 1) {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} {ρ₀ : ℝ}
    (hρ_mem : ∀ᶠ i in l, ρ i ∈ Icc (0 : ℝ) 1) (hρ₀ : ρ₀ ∈ Icc (0 : ℝ) 1)
    (hρ : Tendsto ρ l (𝓝 ρ₀)) :
    Tendsto (fun i ↦ truncGaussianMixQuantile K a α (ρ i)) l
      (𝓝 (truncGaussianMixQuantile K a α ρ₀)) :=
  (continuousOn_truncGaussianMixQuantile hK ha hα0 hα1 ρ₀ hρ₀).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ hρ_mem)

end PeakednessAndQuantiles

end ProbabilityTheory

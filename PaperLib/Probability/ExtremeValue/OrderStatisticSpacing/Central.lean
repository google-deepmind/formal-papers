module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Central Order-Statistic Asymptotic Normality (David–Nagaraja Theorem 8.5.1)

This module proves asymptotic normality of central order statistics for independent identically
distributed real samples with positive density at the target quantile (David and Nagaraja,
*Order Statistics*, Theorem 8.5.1):

1. **Galois-adjunction quantile differentiation**
   (`MeasureTheory.Measure.quantile_cdf_eq_of_hasDerivAt`,
   `MeasureTheory.Measure.hasDerivAt_quantile_of_hasDerivAt_cdf`):
   if `0 < cdf μ x_q < 1` and `HasDerivAt (cdf μ) f_q x_q` with `0 < f_q`, then
   `μ.quantile (cdf μ x_q) = x_q` and `HasDerivAt μ.quantile f_q⁻¹ (cdf μ x_q)`.
2. **Joint standardized Gamma CLT and central Beta CLT**:
   bivariate central limit theorem for independent standardized Gamma pairs toward
   `multivariateGaussian 0 1` (`ProbabilityTheory.tendstoInDistribution_prod_std_gammaMeasure`)
   and Slutsky-ratio central limit theorem for `ProbabilityTheory.centralBetaMeasure`
   (`ProbabilityTheory.tendstoInDistribution_central_betaMeasure`).
3. **David–Nagaraja central order-statistic CLT**:
   quantile-Beta coupling via
   `TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile` and the stochastic
   delta method (`MeasureTheory.TendstoInDistribution.smul_sub_of_measurable_of_hasFDerivAt`)
   yielding `ProbabilityTheory.tendstoInDistribution_central_orderStatistic`, together with its
   `n = id` specialization (`ProbabilityTheory.tendstoInDistribution_central_orderStatistic_nat`),
   1-based rank specialization
   (`ProbabilityTheory.tendstoInDistribution_central_orderStatistic_oneBased`), and an explicit
   example on `expMeasure 1` (`ProbabilityTheory.exists_central_orderStatistic_clt_witness`).

## Main declarations

* `MeasureTheory.Measure.quantile_cdf_eq_of_hasDerivAt`,
  `MeasureTheory.Measure.hasDerivAt_quantile_of_hasDerivAt_cdf`: quantile inversion,
  differentiability, and inverse derivative of `μ.quantile` at `cdf μ x_q` when
  `HasDerivAt (cdf μ) f_q x_q` with `0 < f_q`.
* `ProbabilityTheory.centralBetaMeasure`,
  `ProbabilityTheory.tendstoInDistribution_prod_std_gammaMeasure`,
  `ProbabilityTheory.tendstoInDistribution_central_betaMeasure`: joint standardized Gamma CLT and
  central Beta order-statistic CLT.
* `ProbabilityTheory.indexedOrderStat`, `ProbabilityTheory.extendSample`,
  `ProbabilityTheory.tendstoInDistribution_central_orderStatistic`,
  `ProbabilityTheory.tendstoInDistribution_central_orderStatistic_nat`,
  `ProbabilityTheory.tendstoInDistribution_central_orderStatistic_oneBased`,
  `ProbabilityTheory.exists_central_orderStatistic_clt_witness`: central order-statistic asymptotic
  normality and an explicit example on `expMeasure 1`.

## References

* Chunmei Xu, Shengheng Liu, Yongming Huang, Bjorn Ottersten, Dusit Niyato, *Random Aggregate
  Beamforming for Over-the-Air Federated Learning in Large-Scale Networks*, arXiv:2403.18946
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Galois-Adjunction Quantile Differentiation -/

namespace MeasureTheory.Measure

/-- If `0 < cdf μ x_q < 1` and `cdf μ` is differentiable at `x_q` with strictly positive
derivative `f_q`, then `μ.quantile (cdf μ x_q) = x_q`. -/
theorem quantile_cdf_eq_of_hasDerivAt (μ : Measure ℝ) {x_q f_q : ℝ}
    (hq0 : 0 < cdf μ x_q) (hq1 : cdf μ x_q < 1)
    (hderiv : HasDerivAt (cdf μ) f_q x_q) (hf : 0 < f_q) :
    μ.quantile (cdf μ x_q) = x_q := by
  refine le_antisymm ((μ.quantile_le_iff hq0 hq1).mpr le_rfl) ?_
  by_contra! hlt
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hderiv.tendsto_slope (f_q / 2) (half_pos hf)
  let y : ℝ := max (μ.quantile (cdf μ x_q)) (x_q - δ / 2)
  have hqy : μ.quantile (cdf μ x_q) ≤ y := le_max_left _ _
  have hy_lt : y < x_q := max_lt hlt (by linarith)
  have hy_dist : dist y x_q < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
    linarith [le_max_right (μ.quantile (cdf μ x_q)) (x_q - δ / 2)]
  have hslope := hδ hy_lt.ne hy_dist
  rw [Real.dist_eq, abs_lt] at hslope
  have hslope_pos : f_q / 2 < slope (cdf μ) x_q y := by linarith [hslope.1]
  rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hy_lt)] at hslope_pos
  have hcdf_lt : cdf μ y < cdf μ x_q := by nlinarith
  have hle_cdf : cdf μ x_q ≤ cdf μ y :=
    (μ.le_cdf_quantile hq1).trans (monotone_cdf μ hqy)
  exact not_lt_of_ge hle_cdf hcdf_lt

/-- **Galois-adjunction quantile differentiation**: if `0 < cdf μ x_q < 1` and `cdf μ` is
differentiable at `x_q` with strictly positive derivative `f_q`, then `μ.quantile` is
differentiable at `cdf μ x_q` with derivative `f_q⁻¹`. -/
theorem hasDerivAt_quantile_of_hasDerivAt_cdf
    (μ : Measure ℝ) {x_q f_q : ℝ}
    (hq0 : 0 < cdf μ x_q) (hq1 : cdf μ x_q < 1)
    (hderiv : HasDerivAt (cdf μ) f_q x_q) (hf : 0 < f_q) :
    HasDerivAt μ.quantile f_q⁻¹ (cdf μ x_q) := by
  set q : ℝ := cdf μ x_q
  have hq_pos : 0 < q := hq0
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hq_eq : μ.quantile q = x_q := quantile_cdf_eq_of_hasDerivAt μ hq0 hq1 hderiv hf
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := min (f_q / 4) (ε * f_q ^ 2 / 8)
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ f_q / 4 := min_le_left _ _
  have hη_le2 : η ≤ ε * f_q ^ 2 / 8 := min_le_right _ _
  have hf_sub_pos : 0 < f_q - 2 * η := by linarith
  have hf_add_pos : 0 < f_q + 2 * η := by linarith
  have hinv_upper : (f_q - 2 * η)⁻¹ < f_q⁻¹ + ε := by
    have h1 : (f_q - 2 * η)⁻¹ - f_q⁻¹ = 2 * η / (f_q * (f_q - 2 * η)) := by
      field_simp [hf.ne', hf_sub_pos.ne']
      ring
    have h2 : 2 * η / (f_q * (f_q - 2 * η)) ≤ (ε * f_q ^ 2 / 4) / (f_q * (f_q / 2)) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hf.le)
    have h3 : (ε * f_q ^ 2 / 4) / (f_q * (f_q / 2)) = ε / 2 := by
      field_simp [hf.ne']
      ring
    linarith
  have hinv_lower : f_q⁻¹ - ε < (f_q + 2 * η)⁻¹ := by
    have h1 : f_q⁻¹ - (f_q + 2 * η)⁻¹ = 2 * η / (f_q * (f_q + 2 * η)) := by
      field_simp [hf.ne', hf_add_pos.ne']
      ring
    have h2 : 2 * η / (f_q * (f_q + 2 * η)) ≤ (ε * f_q ^ 2 / 4) / (f_q * f_q) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hf.le)
    have h3 : (ε * f_q ^ 2 / 4) / (f_q * f_q) = ε / 4 := by
      field_simp [hf.ne']
    linarith
  obtain ⟨δ_x, hδx_pos, hδx⟩ := Metric.tendsto_nhdsWithin_nhds.mp hderiv.tendsto_slope η hη_pos
  refine ⟨min (min q (1 - q)) (δ_x * (f_q - 2 * η)), by positivity, fun {u} hu hdist ↦ ?_⟩
  have hu_ne : u ≠ q := hu
  rw [Real.dist_eq] at hdist
  have hu0 : 0 < u := by
    linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).1, min_le_left q (1 - q)]
  have hu1 : u < 1 := by
    linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).2, min_le_right q (1 - q)]
  have hdx_bound : |u - q| < δ_x * (f_q - 2 * η) := hdist.trans_le (min_le_right _ _)
  have hslope_bounds : (f_q + 2 * η)⁻¹ ≤ slope μ.quantile q u ∧
      slope μ.quantile q u ≤ (f_q - 2 * η)⁻¹ := by
    rcases lt_or_gt_of_ne hu_ne with hu_lt | hu_gt
    · set h : ℝ := q - u
      have hh : 0 < h := sub_pos.mpr hu_lt
      have hh_bound : h < δ_x * (f_q - 2 * η) := by
        have habs : |u - q| = h := by rw [abs_of_neg (sub_neg.mpr hu_lt)]; ring
        linarith
      let x_hi : ℝ := x_q - h / (f_q + 2 * η)
      let x_lo : ℝ := x_q - h / (f_q - 2 * η)
      have hx_hi_lt : x_hi < x_q := sub_lt_self _ (div_pos hh hf_add_pos)
      have hx_lo_lt : x_lo < x_q := sub_lt_self _ (div_pos hh hf_sub_pos)
      have hx_lo_dist : dist x_lo x_q < δ_x := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lo_lt), neg_sub, sub_sub_cancel,
          div_lt_iff₀ hf_sub_pos]
        exact hh_bound
      have hx_hi_dist : dist x_hi x_q < δ_x := by
        refine lt_of_le_of_lt ?_ hx_lo_dist
        rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hx_hi_lt),
          abs_of_neg (sub_neg.mpr hx_lo_lt)]
        simp only [x_hi, x_lo, neg_sub, sub_sub_cancel]
        exact div_le_div_of_nonneg_left hh.le hf_sub_pos (by linarith)
      have hs_hi := (abs_lt.mp (by simpa [Real.dist_eq] using hδx hx_hi_lt.ne hx_hi_dist)).2
      have hs_hi' : slope (cdf μ) x_q x_hi < f_q + η := by linarith
      rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hx_hi_lt)] at hs_hi'
      have hu_le_hi : u ≤ cdf μ x_hi := by
        have hstep : (f_q + η) * (x_hi - x_q) = -((f_q + η) / (f_q + 2 * η)) * h := by
          dsimp [x_hi]; ring
        have hrat : (f_q + η) / (f_q + 2 * η) < 1 := (div_lt_one hf_add_pos).mpr (by linarith)
        have hmul : -h < -((f_q + η) / (f_q + 2 * η)) * h := by nlinarith
        linarith
      have hq_le_hi : μ.quantile u ≤ x_hi := (μ.quantile_le_iff hu0 hu1).mpr hu_le_hi
      have hs_lo := (abs_lt.mp (by simpa [Real.dist_eq] using hδx hx_lo_lt.ne hx_lo_dist)).1
      have hs_lo' : f_q - η < slope (cdf μ) x_q x_lo := by linarith
      rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hx_lo_lt)] at hs_lo'
      have hlo_lt_u : cdf μ x_lo < u := by
        have hstep : (f_q - η) * (x_lo - x_q) = -((f_q - η) / (f_q - 2 * η)) * h := by
          dsimp [x_lo]; ring
        have hrat : 1 < (f_q - η) / (f_q - 2 * η) := (one_lt_div hf_sub_pos).mpr (by linarith)
        have hmul : -((f_q - η) / (f_q - 2 * η)) * h < -h := by nlinarith
        linarith
      have hlo_lt_q : x_lo < μ.quantile u := (μ.lt_quantile_iff hu0 hu1).mpr hlo_lt_u
      rw [slope_def_field, hq_eq, show (μ.quantile u - x_q) / (u - q) =
          (x_q - μ.quantile u) / h from by dsimp [h]; field_simp [hh.ne']; ring]
      refine ⟨(le_div_iff₀ hh).mpr ?_, ((div_lt_iff₀ hh).mpr ?_).le⟩
      · have h1 : h / (f_q + 2 * η) ≤ x_q - μ.quantile u := by
          dsimp [x_hi] at hq_le_hi; linarith
        simpa [div_eq_mul_inv, mul_comm] using h1
      · have h1 : x_q - μ.quantile u < h / (f_q - 2 * η) := by
          dsimp [x_lo] at hlo_lt_q; linarith
        simpa [div_eq_mul_inv, mul_comm] using h1
    · set h : ℝ := u - q
      have hh : 0 < h := sub_pos.mpr hu_gt
      have hh_bound : h < δ_x * (f_q - 2 * η) := by
        have habs : |u - q| = h := abs_of_pos hh
        linarith
      let x_hi : ℝ := x_q + h / (f_q - 2 * η)
      let x_lo : ℝ := x_q + h / (f_q + 2 * η)
      have hx_hi_gt : x_q < x_hi := lt_add_of_pos_right _ (div_pos hh hf_sub_pos)
      have hx_lo_gt : x_q < x_lo := lt_add_of_pos_right _ (div_pos hh hf_add_pos)
      have hx_hi_dist : dist x_hi x_q < δ_x := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx_hi_gt), add_sub_cancel_left,
          div_lt_iff₀ hf_sub_pos]
        exact hh_bound
      have hx_lo_dist : dist x_lo x_q < δ_x := by
        refine lt_of_le_of_lt ?_ hx_hi_dist
        rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hx_lo_gt),
          abs_of_pos (sub_pos.mpr hx_hi_gt)]
        simp only [x_lo, x_hi, add_sub_cancel_left]
        exact div_le_div_of_nonneg_left hh.le hf_sub_pos (by linarith)
      have hs_hi := (abs_lt.mp (by simpa [Real.dist_eq] using hδx hx_hi_gt.ne' hx_hi_dist)).1
      have hs_hi' : f_q - η < slope (cdf μ) x_q x_hi := by linarith
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hx_hi_gt)] at hs_hi'
      have hu_le_hi : u ≤ cdf μ x_hi := by
        have hstep : (f_q - η) * (x_hi - x_q) = ((f_q - η) / (f_q - 2 * η)) * h := by
          dsimp [x_hi]; ring
        have hrat : 1 < (f_q - η) / (f_q - 2 * η) := (one_lt_div hf_sub_pos).mpr (by linarith)
        have hmul : h < ((f_q - η) / (f_q - 2 * η)) * h := by nlinarith
        linarith
      have hq_le_hi : μ.quantile u ≤ x_hi := (μ.quantile_le_iff hu0 hu1).mpr hu_le_hi
      have hs_lo := (abs_lt.mp (by simpa [Real.dist_eq] using hδx hx_lo_gt.ne' hx_lo_dist)).2
      have hs_lo' : slope (cdf μ) x_q x_lo < f_q + η := by linarith
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hx_lo_gt)] at hs_lo'
      have hlo_lt_u : cdf μ x_lo < u := by
        have hstep : (f_q + η) * (x_lo - x_q) = ((f_q + η) / (f_q + 2 * η)) * h := by
          dsimp [x_lo]; ring
        have hrat : (f_q + η) / (f_q + 2 * η) < 1 := (div_lt_one hf_add_pos).mpr (by linarith)
        have hmul : ((f_q + η) / (f_q + 2 * η)) * h < h := by nlinarith
        linarith
      have hlo_lt_q : x_lo < μ.quantile u := (μ.lt_quantile_iff hu0 hu1).mpr hlo_lt_u
      rw [slope_def_field, hq_eq]
      change (f_q + 2 * η)⁻¹ ≤ (μ.quantile u - x_q) / h ∧
        (μ.quantile u - x_q) / h ≤ (f_q - 2 * η)⁻¹
      refine ⟨(le_div_iff₀ hh).mpr ?_, (div_le_iff₀ hh).mpr ?_⟩
      · have h1 : h / (f_q + 2 * η) < μ.quantile u - x_q := by
          dsimp [x_lo] at hlo_lt_q; linarith
        simpa [div_eq_mul_inv, mul_comm] using h1.le
      · have h1 : μ.quantile u - x_q ≤ h / (f_q - 2 * η) := by
          dsimp [x_hi] at hq_le_hi; linarith
        simpa [div_eq_mul_inv, mul_comm] using h1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end MeasureTheory.Measure

/-! ### 2. Joint Standardized Gamma CLT and Central Beta Order-Statistic CLT -/

namespace ProbabilityTheory

section CentralBetaCLT

/-- Totalized Beta law `betaMeasure (k n + 1) (n - k n)` for central uniform order statistics,
defaulting to `gaussianReal 0 1` when `n ≤ k n` so `IsProbabilityMeasure` holds unconditionally. -/
@[expose]
noncomputable def centralBetaMeasure (k : ℕ → ℕ) (n : ℕ) : Measure ℝ :=
  if _ : k n < n then betaMeasure ((k n : ℝ) + 1) ((n - k n : ℕ) : ℝ) else gaussianReal 0 1

/-- Unfolding lemma for `ProbabilityTheory.centralBetaMeasure`. -/
theorem centralBetaMeasure_def (k : ℕ → ℕ) (n : ℕ) :
    centralBetaMeasure k n =
      if _ : k n < n then betaMeasure ((k n : ℝ) + 1) ((n - k n : ℕ) : ℝ) else gaussianReal 0 1 :=
  rfl

/-- Evaluation of `ProbabilityTheory.centralBetaMeasure` when `k n < n`. -/
@[simp]
theorem centralBetaMeasure_of_lt (k : ℕ → ℕ) {n : ℕ} (h : k n < n) :
    centralBetaMeasure k n = betaMeasure ((k n : ℝ) + 1) ((n - k n : ℕ) : ℝ) :=
  dite_eq_left h

/-- Evaluation of `ProbabilityTheory.centralBetaMeasure` when `¬ k n < n`. -/
theorem centralBetaMeasure_of_not_lt (k : ℕ → ℕ) {n : ℕ} (h : ¬ k n < n) :
    centralBetaMeasure k n = gaussianReal 0 1 :=
  dite_eq_right h

/-- Evaluation of `ProbabilityTheory.centralBetaMeasure` on a constant index function
`fun _ ↦ k`. -/
@[simp]
theorem centralBetaMeasure_const (k n : ℕ) :
    centralBetaMeasure (fun _ ↦ k) n =
      if _ : k < n then betaMeasure ((k : ℝ) + 1) ((n - k : ℕ) : ℝ) else gaussianReal 0 1 :=
  rfl

/-- Unconditional probability measure instance for `ProbabilityTheory.centralBetaMeasure`. -/
instance isProbabilityMeasure_centralBetaMeasure (k : ℕ → ℕ) (n : ℕ) :
    IsProbabilityMeasure (centralBetaMeasure k n) := by
  rw [centralBetaMeasure_def]
  split_ifs with h
  · have ha : (0 : ℝ) < (k n : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < ((n - k n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
    exact isProbabilityMeasureBeta ha hb
  · infer_instance

private lemma tendstoInDistribution_std_gammaMeasure_nat
    {μ : ℕ → Measure ℝ} [∀ m, IsProbabilityMeasure (μ m)]
    (hμ : ∀ m, μ m = gammaMeasure ((m + 1 : ℕ) : ℝ) 1) :
    TendstoInDistribution
      (fun (m : ℕ) (x : ℝ) ↦ (√((m + 1 : ℕ) : ℝ))⁻¹ * (x - ((m + 1 : ℕ) : ℝ)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μInf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let E : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j - 1
  have hE_indep : iIndepFun E μInf :=
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).comp
      (fun _ x ↦ x - 1) (fun _ ↦ measurable_id.sub measurable_const)
  have hE0_law : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (expMeasure 1) μInf :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) 0).hasLaw
  have hE_ident (j : ℕ) : IdentDistrib (E j) (E 0) μInf μInf := by
    have hj : HasLaw (fun ω : ℕ → ℝ ↦ ω j) (expMeasure 1) μInf :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
    have hsub : Measurable (fun x : ℝ ↦ x - 1) := measurable_id.sub measurable_const
    exact ⟨(hsub.comp (measurable_pi_apply j)).aemeasurable,
      (hsub.comp (measurable_pi_apply 0)).aemeasurable, by
        rw [show E j = (fun x ↦ x - 1) ∘ (fun ω : ℕ → ℝ ↦ ω j) from rfl,
          show E 0 = (fun x ↦ x - 1) ∘ (fun ω : ℕ → ℝ ↦ ω 0) from rfl,
          ← Measure.map_map hsub (measurable_pi_apply j),
          ← Measure.map_map hsub (measurable_pi_apply 0), hj.map_eq, hE0_law.map_eq]⟩
  have hmean0 : μInf[E 0] = 0 := by
    have hsub_int : ∫ ω, (ω 0 - 1) ∂μInf = ∫ x, (x - 1) ∂expMeasure 1 := by
      rw [← hE0_law.map_eq, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
    rw [hsub_int, integral_sub (by simpa only [pow_one] using integrable_pow_expMeasure one_pos 1)
      (integrable_const 1), integral_id_expMeasure one_pos, integral_const]
    simp
  have hsq0 : μInf[E 0 ^ 2] = 1 := by
    have hsq_int : ∫ ω, (ω 0 - 1) ^ 2 ∂μInf = ∫ x, (x - 1) ^ 2 ∂expMeasure 1 := by
      rw [← hE0_law.map_eq, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
    have hmean_e : (expMeasure 1)[id] = 1 := by
      change ∫ x, x ∂expMeasure 1 = 1
      simp [integral_id_expMeasure one_pos]
    change ∫ ω, (ω 0 - 1) ^ 2 ∂μInf = 1
    calc
      ∫ ω, (ω 0 - 1) ^ 2 ∂μInf = ∫ x, (id x - (expMeasure 1)[id]) ^ 2 ∂expMeasure 1 := by
        rw [hsq_int, hmean_e]; rfl
      _ = Var[id; expMeasure 1] := (variance_eq_integral measurable_id.aemeasurable).symm
      _ = 1 := by simp [variance_id_expMeasure one_pos]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (HasLaw.id (μ := gaussianReal 0 1))
    hmean0 hsq0 hE_indep hE_ident
  have hclt_succ : TendstoInDistribution
      (fun (m : ℕ) (ω : ℕ → ℝ) ↦
        (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.range (m + 1), E j ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μInf) (gaussianReal 0 1) :=
    ⟨fun m ↦ hclt.forall_aemeasurable (m + 1), hclt.aemeasurable_limit,
      hclt.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  refine ⟨fun m ↦ by fun_prop, aemeasurable_id, ?_⟩
  refine hclt_succ.tendsto.congr fun m ↦ (Measure.toProbabilityMeasure_inj _ _).mpr ?_
  have hsum_law : μInf.map (fun ω ↦ ∑ j ∈ Finset.range (m + 1), ω j) =
      gammaMeasure ((m + 1 : ℕ) : ℝ) 1 := by
    have hpi : HasLaw (fun ω (j : Fin (m + 1)) ↦ ω j)
        (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1) μInf :=
      ((iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).precomp
        Fin.val_injective).hasLaw_pi fun j ↦
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
    have hsum_eq : (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range (m + 1), ω j) =
        (fun z : Fin (m + 1) → ℝ ↦ ∑ j : Fin (m + 1), z j) ∘
          fun ω (j : Fin (m + 1)) ↦ ω j := by
      funext ω; exact (Fin.sum_univ_eq_sum_range ω (m + 1)).symm
    have hproj_m : Measurable (fun (ω : ℕ → ℝ) (j : Fin (m + 1)) ↦ ω (j : ℕ)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ)
    have hsum_m : Measurable (fun z : Fin (m + 1) → ℝ ↦ ∑ j : Fin (m + 1), z j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
    rw [hsum_eq, ← Measure.map_map hsum_m hproj_m, hpi.map_eq]
    exact map_sum_pi_expMeasure_eq_gammaMeasure (Nat.succ_pos m) one_pos
  have hfun_eq : (fun ω : ℕ → ℝ ↦ (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.range (m + 1), E j ω) =
      (fun x : ℝ ↦ (√((m + 1 : ℕ) : ℝ))⁻¹ * (x - ((m + 1 : ℕ) : ℝ))) ∘
        fun ω ↦ ∑ j ∈ Finset.range (m + 1), ω j := by
    funext ω; simp [E, Finset.sum_sub_distrib]
  rw [hfun_eq, ← Measure.map_map (by fun_prop)
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j), hsum_law, hμ m]

/-- **Joint standardized Gamma CLT**: for diverging natural-number sequences `a, b → ∞`, the
independent standardized Gamma pair converges in distribution to `multivariateGaussian 0 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem tendstoInDistribution_prod_std_gammaMeasure
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    {Q : ℕ → Measure (ℝ × ℝ)} [∀ m, IsProbabilityMeasure (Q m)]
    (hQ : ∀ m, Q m = (gammaMeasure ((a m + 1 : ℕ) : ℝ) 1).prod
      (gammaMeasure ((b m + 1 : ℕ) : ℝ) 1)) :
    TendstoInDistribution
      (fun m (z : ℝ × ℝ) ↦ WithLp.toLp 2
        ![(√((a m + 1 : ℕ) : ℝ))⁻¹ * (z.1 - ((a m + 1 : ℕ) : ℝ)),
          (√((b m + 1 : ℕ) : ℝ))⁻¹ * (z.2 - ((b m + 1 : ℕ) : ℝ))])
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      Q (multivariateGaussian 0 1) := by
  let U₁ : ℕ → ℝ → ℝ := fun m x ↦ (√((a m + 1 : ℕ) : ℝ))⁻¹ * (x - ((a m + 1 : ℕ) : ℝ))
  let U₂ : ℕ → ℝ → ℝ := fun m y ↦ (√((b m + 1 : ℕ) : ℝ))⁻¹ * (y - ((b m + 1 : ℕ) : ℝ))
  let Z : ℕ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun m z ↦ WithLp.toLp 2 ![U₁ m z.1, U₂ m z.2]
  have hZ_meas (m : ℕ) : Measurable (Z m) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  let _ : ∀ j : ℕ, IsProbabilityMeasure (gammaMeasure ((j + 1 : ℕ) : ℝ) 1) :=
    fun j ↦ isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hbase := tendstoInDistribution_std_gammaMeasure_nat
    (μ := fun j : ℕ ↦ gammaMeasure ((j + 1 : ℕ) : ℝ) 1) (fun _ ↦ rfl)
  have hU₁_clt : TendstoInDistribution U₁ atTop (id : ℝ → ℝ)
      (fun m ↦ gammaMeasure ((a m + 1 : ℕ) : ℝ) 1) (gaussianReal 0 1) :=
    hbase.comp_tendsto ha
  have hU₂_clt : TendstoInDistribution U₂ atTop (id : ℝ → ℝ)
      (fun m ↦ gammaMeasure ((b m + 1 : ℕ) : ℝ) 1) (gaussianReal 0 1) :=
    hbase.comp_tendsto hb
  rw [tendstoInDistribution_iff_forall_inner (fun m ↦ (hZ_meas m).aemeasurable) aemeasurable_id]
  intro u
  have hinner_meas : Measurable (fun z' : EuclideanSpace ℝ (Fin 2) ↦ ⟪z', u⟫) :=
    (continuous_id.inner continuous_const).measurable
  refine TendstoInDistribution.of_tendsto_charFun
    (fun m ↦ (hinner_meas.comp (hZ_meas m)).aemeasurable) hinner_meas.aemeasurable fun t ↦ ?_
  have hchar_m (m : ℕ) :
      charFun ((Q m).map (fun z ↦ ⟪Z m z, u⟫)) t =
        charFun ((gammaMeasure ((a m + 1 : ℕ) : ℝ) 1).map (U₁ m)) (t * u 0) *
          charFun ((gammaMeasure ((b m + 1 : ℕ) : ℝ) 1).map (U₂ m)) (t * u 1) := by
    let _ := isProbabilityMeasure_gammaMeasure
      (by positivity : (0 : ℝ) < ((a m + 1 : ℕ) : ℝ)) one_pos
    let _ := isProbabilityMeasure_gammaMeasure
      (by positivity : (0 : ℝ) < ((b m + 1 : ℕ) : ℝ)) one_pos
    have hZu_aem : AEMeasurable (fun z ↦ ⟪Z m z, u⟫) (Q m) :=
      (hinner_meas.comp (hZ_meas m)).aemeasurable
    rw [charFun_apply_real, integral_map hZu_aem (by fun_prop), hQ m]
    have hsplit : (fun z : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * (⟪Z m z, u⟫ : ℂ) * Complex.I)) =
        fun z : ℝ × ℝ ↦
          Complex.exp (((t * u 0 : ℝ) : ℂ) * (U₁ m z.1 : ℂ) * Complex.I) *
            Complex.exp (((t * u 1 : ℝ) : ℂ) * (U₂ m z.2 : ℂ) * Complex.I) := by
      funext z
      rw [← Complex.exp_add]
      congr 1
      have hin : ⟪Z m z, u⟫ = U₁ m z.1 * u 0 + U₂ m z.2 * u 1 := by
        simp [Z, PiLp.inner_apply, Fin.sum_univ_two]
        ring
      rw [hin]
      push_cast
      ring
    rw [hsplit, integral_prod_mul
      (f := fun x ↦ Complex.exp (((t * u 0 : ℝ) : ℂ) * (U₁ m x : ℂ) * Complex.I))
      (g := fun y ↦ Complex.exp (((t * u 1 : ℝ) : ℂ) * (U₂ m y : ℂ) * Complex.I))]
    congr 1 <;> rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hchar_m]
  have hlim1 := hU₁_clt.tendsto_charFun (t * u 0)
  have hlim2 := hU₂_clt.tendsto_charFun (t * u 1)
  rw [Measure.map_id] at hlim1 hlim2
  have hprod := hlim1.mul hlim2
  let v_u : ℝ≥0 := ⟨u.ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec u.ofLp,
    Matrix.PosSemidef.one.dotProduct_mulVec_nonneg u.ofLp⟩
  have hv_eq : (v_u : ℝ) = u 0 ^ 2 + u 1 ^ 2 := by
    change u.ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec u.ofLp = u 0 ^ 2 + u 1 ^ 2
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have htarget :
      charFun (gaussianReal 0 1) (t * u 0) * charFun (gaussianReal 0 1) (t * u 1) =
        charFun ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
          (fun z' ↦ ⟪z', u⟫)) t := by
    have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun z' ↦ ⟪z', u⟫) = gaussianReal 0 v_u := by
      rw [map_inner_right_multivariateGaussian 0 u Matrix.PosSemidef.one, inner_zero_left]
    rw [hmap, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    rw [hv_eq]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
      zero_sub]
    push_cast
    ring
  exact htarget ▸ hprod

private lemma measurableSet_ge_abs_sub (c d : ℝ) : MeasurableSet {x : ℝ | c ≤ |x - d|} :=
  measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))

private lemma tendsto_prob_const_mul_std_gamma_ge_zero
    {a : ℕ → ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (gammaMeasure ((a m + 1 : ℕ) : ℝ) 1).real
      {x : ℝ | ε ≤ |c m * ((√((a m + 1 : ℕ) : ℝ))⁻¹ * (x - ((a m + 1 : ℕ) : ℝ)))|})
      atTop (𝓝 0) := by
  have hbound_lim : Tendsto (fun m ↦ (c m) ^ 2 / ε ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, zero_div] using (hc.pow 2).div_const (ε ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_lim
  refine Eventually.of_forall fun m ↦ ?_
  let am : ℕ := a m + 1
  have ha_pos : (0 : ℝ) < (am : ℝ) := by dsimp [am]; positivity
  by_cases hc0 : c m = 0
  · have hemp : {x : ℝ | ε ≤ |c m * ((√(am : ℝ))⁻¹ * (x - (am : ℝ)))|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, hc0, zero_mul, abs_zero] at hx; linarith
    rw [hemp, measureReal_empty]; positivity
  · have hpos_c : 0 < |c m| := abs_pos.mpr hc0
    have hsq : 0 < √(am : ℝ) := Real.sqrt_pos.mpr ha_pos
    have hsub : {x : ℝ | ε ≤ |c m * ((√(am : ℝ))⁻¹ * (x - (am : ℝ)))|} ⊆
        {x : ℝ | ε / |c m| * √(am : ℝ) ≤ |x - (am : ℝ)|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, abs_mul, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _)] at hx ⊢
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos_c]
      have h1 : ε * √(am : ℝ) ≤ |c m| * ((√(am : ℝ))⁻¹ * |x - (am : ℝ)|) * √(am : ℝ) :=
        mul_le_mul_of_nonneg_right hx hsq.le
      have h2 : |c m| * ((√(am : ℝ))⁻¹ * |x - (am : ℝ)|) * √(am : ℝ) =
          |c m| * |x - (am : ℝ)| := by field_simp [hsq.ne']
      linarith
    let _ := isProbabilityMeasure_gammaMeasure ha_pos one_pos
    have hcheb := meas_ge_le_variance_div_sq (memLp_id_gammaMeasure ha_pos one_pos)
      (div_pos (mul_pos hε hsq) hpos_c)
    have hmean : (gammaMeasure (am : ℝ) 1)[id] = (am : ℝ) := by
      change ∫ x, x ∂gammaMeasure (am : ℝ) 1 = _
      simpa only [div_one] using integral_id_gammaMeasure ha_pos one_pos
    have hvar : Var[id; gammaMeasure (am : ℝ) 1] = (am : ℝ) := by
      simpa only [one_pow, div_one] using variance_id_gammaMeasure ha_pos one_pos
    rw [hmean, hvar] at hcheb
    calc
      (gammaMeasure (am : ℝ) 1).real {x | ε ≤ |c m * ((√(am : ℝ))⁻¹ * (x - (am : ℝ)))|}
          ≤ (gammaMeasure (am : ℝ) 1).real {x | ε / |c m| * √(am : ℝ) ≤ |x - (am : ℝ)|} :=
        measureReal_mono hsub
      _ ≤ (am : ℝ) / (ε / |c m| * √(am : ℝ)) ^ 2 := by
        rw [measureReal_def]
        have hcheb' : (gammaMeasure (am : ℝ) 1)
            {x | ε / |c m| * √(am : ℝ) ≤ |x - (am : ℝ)|} ≤
            ENNReal.ofReal ((am : ℝ) / (ε / |c m| * √(am : ℝ)) ^ 2) := by
          convert hcheb using 2
          · ext x; simp [div_mul_eq_mul_div]
          · ring
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb').trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      _ = (c m) ^ 2 / ε ^ 2 := by
        rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt ha_pos.le]
        field_simp [ha_pos.ne', hc0, hε.ne']

private lemma tendsto_prob_gammaMeasure_abs_sub_ge_zero {a : ℕ → ℕ} {c : ℕ → ℝ}
    (ha : ∀ᶠ m in atTop, 0 < a m) (hc : ∀ᶠ m in atTop, 0 < c m)
    (hratio : Tendsto (fun m ↦ (a m : ℝ) / (c m) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m ↦ (gammaMeasure (a m : ℝ) 1).real {x | c m ≤ |x - (a m : ℝ)|})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hratio
  filter_upwards [ha, hc] with m ham hcm
  have ha_pos : (0 : ℝ) < (a m : ℝ) := by exact_mod_cast ham
  let _ := isProbabilityMeasure_gammaMeasure ha_pos one_pos
  have hcheb := meas_ge_le_variance_div_sq (memLp_id_gammaMeasure ha_pos one_pos) hcm
  have hmean : (gammaMeasure (a m : ℝ) 1)[id] = (a m : ℝ) := by
    change ∫ x, x ∂gammaMeasure (a m : ℝ) 1 = _
    simpa only [div_one] using integral_id_gammaMeasure ha_pos one_pos
  have hvar : Var[id; gammaMeasure (a m : ℝ) 1] = (a m : ℝ) := by
    simpa only [one_pow, div_one] using variance_id_gammaMeasure ha_pos one_pos
  rw [hmean, hvar] at hcheb
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Central uniform/Beta order-statistic CLT**: for `q ∈ (0, 1)`, `n m → ∞`, eventually
`k m < n m`, and `√(n m) * (k m / n m - q) → 0`, the standardized Beta law
`√(n m) * (U - q) / √(q * (1 - q))` under `centralBetaMeasure (fun _ ↦ k m) (n m)` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_central_betaMeasure
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ → ℕ}
    (hn_top : Tendsto n atTop atTop)
    (hkn : ∀ᶠ m in atTop, k m < n m)
    (hdiff : Tendsto (fun m ↦ √(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - q)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun m (u : ℝ) ↦ √(n m : ℝ) * (u - q) / √(q * (1 - q)))
      atTop (id : ℝ → ℝ)
      (fun m ↦ centralBetaMeasure (fun _ ↦ k m) (n m))
      (gaussianReal 0 1) := by
  have hq1_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hvar_pos : 0 < q * (1 - q) := mul_pos hq0 hq1_pos
  have hn_real_top : Tendsto (fun m ↦ (n m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_top
  have hn_pos_ev : ∀ᶠ m in atTop, 0 < n m := hn_top.eventually_gt_atTop 0
  have hkn_ratio : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 q) := by
    have hinv_sqrt : Tendsto (fun m ↦ (√(n m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn_real_top)
    have hsub0 : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ) - q) atTop (𝓝 0) := by
      have hev : (fun m ↦ (k m : ℝ) / (n m : ℝ) - q) =ᶠ[atTop]
          fun m ↦ (√(n m : ℝ))⁻¹ * (√(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - q)) := by
        filter_upwards [hn_pos_ev] with m hm
        have hsn : √(n m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
        field_simp [hsn]
      exact Tendsto.congr' hev.symm (by simpa only [mul_zero] using hinv_sqrt.mul hdiff)
    simpa only [sub_add_cancel, zero_add] using hsub0.add_const q
  have hk_top : Tendsto k atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    refine tendsto_atTop_mono' atTop ?_ (hn_real_top.const_mul_atTop (half_pos hq0))
    filter_upwards [hn_pos_ev, hkn_ratio.eventually (Ici_mem_nhds (half_lt_self hq0))] with m hm hq2
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm
    exact (le_div_iff₀ hn_pos).mp hq2
  let a : ℕ → ℕ := k
  let b : ℕ → ℕ := fun m ↦ n m - k m - 1
  have hb_eq : ∀ᶠ m in atTop, b m + 1 = n m - k m :=
    hkn.mono fun m hm ↦ by dsimp [b]; omega
  have hb_top : Tendsto b atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    have hrem_ratio : Tendsto (fun m ↦ ((n m - k m : ℕ) : ℝ) / (n m : ℝ)) atTop (𝓝 (1 - q)) := by
      have hev : (fun m ↦ ((n m - k m : ℕ) : ℝ) / (n m : ℝ)) =ᶠ[atTop]
          fun m ↦ 1 - (k m : ℝ) / (n m : ℝ) := by
        filter_upwards [hkn, hn_pos_ev] with m hkm hn0
        have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hn0
        rw [Nat.cast_sub hkm.le]
        field_simp [hn_pos.ne']
      exact Tendsto.congr' hev.symm (tendsto_const_nhds.sub hkn_ratio)
    have hdiff_top : Tendsto (fun m ↦ ((n m - k m : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hn_real_top.const_mul_atTop (half_pos hq1_pos))
      filter_upwards [hn_pos_ev, hrem_ratio.eventually (Ici_mem_nhds (half_lt_self hq1_pos))] with
        m hm hq2
      have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm
      exact (le_div_iff₀ hn_pos).mp hq2
    have hev : (fun m ↦ (b m : ℝ)) =ᶠ[atTop] fun m ↦ ((n m - k m : ℕ) : ℝ) - 1 := by
      filter_upwards [hkn] with m hm
      dsimp [b]
      rw [Nat.cast_sub (Nat.sub_pos_of_lt hm), Nat.cast_one]
    exact Tendsto.congr' hev.symm (hdiff_top.atTop_add tendsto_const_nhds)
  let Q : ℕ → Measure (ℝ × ℝ) := fun m ↦
    (gammaMeasure ((a m + 1 : ℕ) : ℝ) 1).prod (gammaMeasure ((b m + 1 : ℕ) : ℝ) 1)
  let _ : ∀ m, IsProbabilityMeasure (Q m) := fun m ↦ by
    let _ := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < ((a m + 1 : ℕ) : ℝ))
      one_pos
    let _ := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < ((b m + 1 : ℕ) : ℝ))
      one_pos
    infer_instance
  let W₁ : ℕ → ℝ × ℝ → ℝ := fun m z ↦
    (√((a m + 1 : ℕ) : ℝ))⁻¹ * (z.1 - ((a m + 1 : ℕ) : ℝ))
  let W₂ : ℕ → ℝ × ℝ → ℝ := fun m z ↦
    (√((b m + 1 : ℕ) : ℝ))⁻¹ * (z.2 - ((b m + 1 : ℕ) : ℝ))
  let W : ℕ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun m z ↦
    WithLp.toLp 2 ![W₁ m z, W₂ m z]
  have hW_clt : TendstoInDistribution W atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) Q (multivariateGaussian 0 1) :=
    tendstoInDistribution_prod_std_gammaMeasure hk_top hb_top (fun _ ↦ rfl)
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![√(1 - q), -√q]
  have hL_clt : TendstoInDistribution (fun m z ↦ ⟪W m z, v⟫) atTop
      (id : ℝ → ℝ) Q (gaussianReal 0 1) := by
    have hcomp := hW_clt.continuous_comp (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, v⟫)
      (continuous_id.inner continuous_const)
    have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, v⟫) = gaussianReal 0 1 := by
      rw [map_inner_right_multivariateGaussian 0 v Matrix.PosSemidef.one, inner_zero_left]
      congr 1
      apply NNReal.coe_injective
      change v.ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v.ofLp = 1
      simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, mul_neg, neg_neg,
        Real.mul_self_sqrt hq1_pos.le, Real.mul_self_sqrt hq0.le]
      ring
    refine ⟨hcomp.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hlim : ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun x ↦ ⟪x, v⟫)).toProbabilityMeasure =
        ((gaussianReal 0 1).map id).toProbabilityMeasure :=
      (Measure.toProbabilityMeasure_inj _ _).mpr (hmap.trans Measure.map_id.symm)
    exact hlim ▸ hcomp.tendsto
  let A : ℕ → ℝ × ℝ → ℝ := fun m z ↦
    ((1 - q) * z.1 - q * z.2) / √((n m : ℝ) * q * (1 - q))
  let S : ℕ → ℝ × ℝ → ℝ := fun m z ↦ (z.1 + z.2) / (n m : ℝ)
  have hA_clt : TendstoInDistribution A atTop (id : ℝ → ℝ) Q (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hL_clt (fun m ↦ by fun_prop)
      fun ε hε ↦ ?_
    let c₁ : ℕ → ℝ := fun m ↦ √(1 - q) * (√(((k m : ℝ) + 1) / (q * (n m : ℝ))) - 1)
    let c₂ : ℕ → ℝ := fun m ↦ √q * (√(((n m : ℝ) - (k m : ℝ)) / ((1 - q) * (n m : ℝ))) - 1)
    let d : ℕ → ℝ := fun m ↦
      ((1 - q) * ((k m : ℝ) + 1) - q * ((n m : ℝ) - (k m : ℝ))) / √((n m : ℝ) * q * (1 - q))
    have hc₁_lim : Tendsto c₁ atTop (𝓝 0) := by
      have hrat : Tendsto (fun m ↦ ((k m : ℝ) + 1) / (q * (n m : ℝ))) atTop (𝓝 1) := by
        have hev : (fun m ↦ ((k m : ℝ) + 1) / (q * (n m : ℝ))) =ᶠ[atTop]
            fun m ↦ ((k m : ℝ) / (n m : ℝ) + 1 / (n m : ℝ)) / q := by
          filter_upwards [hn_pos_ev] with m hm
          have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm
          field_simp [hn_pos.ne', hq0.ne']
        refine Tendsto.congr' hev.symm ?_
        have hnum := hkn_ratio.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn_real_top)
        simpa only [add_zero, div_self hq0.ne'] using hnum.div_const q
      have hsub := ((Real.continuous_sqrt.tendsto 1).comp hrat).sub_const 1
      simpa only [Function.comp_def, Real.sqrt_one, sub_self, mul_zero] using
        hsub.const_mul (√(1 - q))
    have hc₂_lim : Tendsto c₂ atTop (𝓝 0) := by
      have hrat : Tendsto (fun m ↦ ((n m : ℝ) - (k m : ℝ)) / ((1 - q) * (n m : ℝ)))
          atTop (𝓝 1) := by
        have hev : (fun m ↦ ((n m - k m : ℕ) : ℝ) / ((1 - q) * (n m : ℝ))) =ᶠ[atTop]
            fun m ↦ (1 - (k m : ℝ) / (n m : ℝ)) / (1 - q) := by
          filter_upwards [hkn, hn_pos_ev] with m hkm hm
          have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm
          rw [Nat.cast_sub hkm.le]
          field_simp [hn_pos.ne', hq1_pos.ne']
        have hlim : Tendsto (fun m ↦ (1 - (k m : ℝ) / (n m : ℝ)) / (1 - q)) atTop (𝓝 1) := by
          simpa only [div_self hq1_pos.ne'] using
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hkn_ratio).div_const (1 - q)
        have hlim' := Tendsto.congr' hev.symm hlim
        refine hlim'.congr' ?_
        filter_upwards [hkn] with m hkm
        rw [Nat.cast_sub hkm.le]
      have hsub := ((Real.continuous_sqrt.tendsto 1).comp hrat).sub_const 1
      simpa only [Function.comp_def, Real.sqrt_one, sub_self, mul_zero] using hsub.const_mul (√q)
    have hd_lim : Tendsto d atTop (𝓝 0) := by
      have hden : Tendsto (fun m ↦ √((n m : ℝ) * q * (1 - q))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp ((hn_real_top.atTop_mul_const hq0).atTop_mul_const hq1_pos)
      have hev : d =ᶠ[atTop] fun m ↦
          (√(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - q)) / √(q * (1 - q)) +
            (1 - q) / √((n m : ℝ) * q * (1 - q)) := by
        filter_upwards [hn_pos_ev] with m hm
        have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm
        have hsn_pos : 0 < √(n m : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hsv_pos : 0 < √(q * (1 - q)) := Real.sqrt_pos.mpr hvar_pos
        dsimp only [d]
        rw [mul_assoc (n m : ℝ) q (1 - q), Real.sqrt_mul hn_pos.le (q * (1 - q))]
        have hdiv_sn : (n m : ℝ) / √(n m : ℝ) = √(n m : ℝ) := Real.div_sqrt
        calc
          ((1 - q) * ((k m : ℝ) + 1) - q * ((n m : ℝ) - (k m : ℝ))) /
              (√(n m : ℝ) * √(q * (1 - q)))
              = ((n m : ℝ) / √(n m : ℝ)) * (((k m : ℝ) / (n m : ℝ) - q) / √(q * (1 - q))) +
                  (1 - q) / (√(n m : ℝ) * √(q * (1 - q))) := by
            field_simp [hn_pos.ne', hsn_pos.ne', hsv_pos.ne']
            ring
          _ = (√(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - q)) / √(q * (1 - q)) +
                (1 - q) / (√(n m : ℝ) * √(q * (1 - q))) := by
            rw [hdiv_sn]
            ring
      have h1 : Tendsto (fun m ↦ (√(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - q)) / √(q * (1 - q)))
          atTop (𝓝 0) := by
        simpa only [zero_div] using hdiff.div_const (√(q * (1 - q)))
      have h2 : Tendsto (fun m ↦ (1 - q) / √((n m : ℝ) * q * (1 - q))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      exact Tendsto.congr' hev.symm (by simpa only [add_zero] using h1.add h2)
    have ht1 : Tendsto (fun m ↦ (Q m).real {z | ε / 3 ≤ |c₁ m * W₁ m z|}) atTop (𝓝 0) := by
      have hbase1 := tendsto_prob_const_mul_std_gamma_ge_zero (a := a) hc₁_lim
        (by positivity : 0 < ε / 3)
      refine hbase1.congr fun m ↦ ?_
      have hfst : (Q m).map Prod.fst = gammaMeasure ((a m + 1 : ℕ) : ℝ) 1 := by
        let _ := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < ((a m + 1 : ℕ) : ℝ))
          one_pos
        let _ := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < ((b m + 1 : ℕ) : ℝ))
          one_pos
        dsimp only [Q]
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [← hfst, map_measureReal_apply measurable_fst
        (measurableSet_le measurable_const (by fun_prop))]
      rfl
    have ht2 : Tendsto (fun m ↦ (Q m).real {z | ε / 3 ≤ |c₂ m * W₂ m z|}) atTop (𝓝 0) := by
      have hbase2 := tendsto_prob_const_mul_std_gamma_ge_zero (a := b) hc₂_lim
        (by positivity : 0 < ε / 3)
      refine hbase2.congr fun m ↦ ?_
      have hsnd : (Q m).map Prod.snd = gammaMeasure ((b m + 1 : ℕ) : ℝ) 1 := by
        let _ := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < ((a m + 1 : ℕ) : ℝ))
          one_pos
        let _ := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < ((b m + 1 : ℕ) : ℝ))
          one_pos
        dsimp only [Q]
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      rw [← hsnd, map_measureReal_apply measurable_snd
        (measurableSet_le measurable_const (by fun_prop))]
      rfl
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using ht1.add ht2)
    filter_upwards [hkn, hb_eq,
      hd_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))]
      with m hkm hbm hdm
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast (Nat.zero_le (k m)).trans_lt hkm
    have hd_lt : |d m| < ε / 3 := by simpa [Real.dist_eq] using hdm
    have hsub : {z : ℝ × ℝ | ε ≤ dist (A m z) ⟪W m z, v⟫} ⊆
        {z : ℝ × ℝ | ε / 3 ≤ |c₁ m * W₁ m z|} ∪ {z : ℝ × ℝ | ε / 3 ≤ |c₂ m * W₂ m z|} := by
      intro z hz
      simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq] at hz ⊢
      have hdecomp : A m z - ⟪W m z, v⟫ = c₁ m * W₁ m z - c₂ m * W₂ m z + d m := by
        have hin : ⟪W m z, v⟫ = √(1 - q) * W₁ m z - √q * W₂ m z := by
          simp [W, v, PiLp.inner_apply, Fin.sum_univ_two]
          ring
        rw [hin]
        have ha_cast : ((a m + 1 : ℕ) : ℝ) = (k m : ℝ) + 1 := by
          dsimp [a]; push_cast; ring
        have hb_cast : ((b m + 1 : ℕ) : ℝ) = (n m : ℝ) - (k m : ℝ) := by
          rw [hbm, Nat.cast_sub hkm.le]
        have ha_pos : (0 : ℝ) < (k m : ℝ) + 1 := by positivity
        have hb_pos : (0 : ℝ) < (n m : ℝ) - (k m : ℝ) := sub_pos.mpr (by exact_mod_cast hkm)
        have hsn_pos : 0 < √(n m : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq0
        have hsq1_pos : 0 < √(1 - q) := Real.sqrt_pos.mpr hq1_pos
        have hsk_pos : 0 < √((k m : ℝ) + 1) := Real.sqrt_pos.mpr ha_pos
        have hsr_pos : 0 < √((n m : ℝ) - (k m : ℝ)) := Real.sqrt_pos.mpr hb_pos
        have hden_eq : √((n m : ℝ) * q * (1 - q)) = √(n m : ℝ) * √q * √(1 - q) := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n m : ℝ) * q) (1 - q),
            Real.sqrt_mul hn_pos.le q]
        have ht1_eq : (c₁ m + √(1 - q)) * W₁ m z =
            ((1 - q) * (z.1 - ((k m : ℝ) + 1))) / √((n m : ℝ) * q * (1 - q)) := by
          dsimp only [c₁, W₁]
          rw [ha_cast, hden_eq, Real.sqrt_div ha_pos.le, Real.sqrt_mul hq0.le (n m : ℝ)]
          field_simp [hsn_pos.ne', hsq_pos.ne', hsq1_pos.ne', hsk_pos.ne']
          rw [Real.sq_sqrt hq1_pos.le]
          ring
        have ht2_eq : (c₂ m + √q) * W₂ m z =
            (q * (z.2 - ((n m : ℝ) - (k m : ℝ)))) / √((n m : ℝ) * q * (1 - q)) := by
          dsimp only [c₂, W₂]
          rw [hb_cast, hden_eq, Real.sqrt_div hb_pos.le, Real.sqrt_mul hq1_pos.le (n m : ℝ)]
          field_simp [hsn_pos.ne', hsq_pos.ne', hsq1_pos.ne', hsr_pos.ne']
          rw [Real.sq_sqrt hq0.le]
          ring
        have hsplit_num : (1 - q) * z.1 - q * z.2 =
            (1 - q) * (z.1 - ((k m : ℝ) + 1)) - q * (z.2 - ((n m : ℝ) - (k m : ℝ))) +
              ((1 - q) * ((k m : ℝ) + 1) - q * ((n m : ℝ) - (k m : ℝ))) := by
          ring
        have hA_eq : A m z = (c₁ m + √(1 - q)) * W₁ m z - (c₂ m + √q) * W₂ m z + d m := by
          dsimp only [A]
          rw [hsplit_num, add_div, sub_div, ← ht1_eq, ← ht2_eq]
        linarith
      have htri : |A m z - ⟪W m z, v⟫| ≤ |c₁ m * W₁ m z| + |c₂ m * W₂ m z| + |d m| := by
        rw [hdecomp]
        have h1 := abs_add_le (c₁ m * W₁ m z - c₂ m * W₂ m z) (d m)
        have h2 := abs_sub (c₁ m * W₁ m z) (c₂ m * W₂ m z)
        linarith
      by_contra hnot
      push Not at hnot
      linarith
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hS_prob (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m ↦ (Q m).real {z | ε ≤ |S m z - 1|}) atTop (𝓝 0) := by
    let s : ℕ → ℕ := fun m ↦ (a m + 1) + (b m + 1)
    have hs_eq : ∀ᶠ m in atTop, s m = n m + 1 :=
      hb_eq.mono fun m hm ↦ by dsimp [s, a]; omega
    have hratio : Tendsto (fun m ↦ (s m : ℝ) / ((ε / 2) * (n m : ℝ)) ^ 2) atTop (𝓝 0) := by
      have hev : (fun m ↦ (s m : ℝ) / ((ε / 2) * (n m : ℝ)) ^ 2) =ᶠ[atTop]
          fun m ↦ (1 + 1 / (n m : ℝ)) * (1 / ((ε / 2) ^ 2 * (n m : ℝ))) := by
        filter_upwards [hs_eq, hn_pos_ev] with m hs hn0
        have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hn0
        rw [hs, Nat.cast_add, Nat.cast_one]
        field_simp [hn_pos.ne', hε.ne']
      refine Tendsto.congr' hev.symm ?_
      have h1 : Tendsto (fun m ↦ (1 : ℝ) + 1 / (n m : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hn_real_top)
      have h2 : Tendsto (fun m ↦ (1 : ℝ) / ((ε / 2) ^ 2 * (n m : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hn_real_top.const_mul_atTop (by positivity))
      simpa only [mul_zero] using h1.mul h2
    have hcheb := tendsto_prob_gammaMeasure_abs_sub_ge_zero
      (Eventually.of_forall fun m ↦ Nat.add_pos_left (Nat.succ_pos _) _)
      (hn_pos_ev.mono fun m hm ↦ mul_pos (half_pos hε) (by exact_mod_cast hm))
      hratio
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcheb
    filter_upwards [hn_pos_ev, hs_eq, hn_real_top.eventually_gt_atTop (2 / ε)] with m hm hs hn_big
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm
    have h1n : (1 : ℝ) / (n m : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]
      linarith [(div_lt_iff₀ hε).mp hn_big]
    have hsub : {z : ℝ × ℝ | ε ≤ |S m z - 1|} ⊆
        (fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹'
          {x : ℝ | (ε / 2) * (n m : ℝ) ≤ |x - (s m : ℝ)|} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S] at hz ⊢
      have hrew : (z.1 + z.2) / (n m : ℝ) - 1 =
          (z.1 + z.2 - (s m : ℝ)) / (n m : ℝ) + 1 / (n m : ℝ) := by
        rw [hs, Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne']; ring
      have htri : |(z.1 + z.2) / (n m : ℝ) - 1| ≤
          |z.1 + z.2 - (s m : ℝ)| / (n m : ℝ) + 1 / (n m : ℝ) := by
        rw [hrew]
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hn_pos, abs_of_pos (one_div_pos.mpr hn_pos)]
      have hge : ε / 2 ≤ |z.1 + z.2 - (s m : ℝ)| / (n m : ℝ) := by linarith
      exact (le_div_iff₀ hn_pos).mp hge
    have hmap_add : (Q m).map (fun z : ℝ × ℝ ↦ z.1 + z.2) = gammaMeasure (s m : ℝ) 1 := by
      have ha_p : (0 : ℝ) < ((a m + 1 : ℕ) : ℝ) := by positivity
      have hb_p : (0 : ℝ) < ((b m + 1 : ℕ) : ℝ) := by positivity
      have hconv : (Q m).map (fun z : ℝ × ℝ ↦ z.1 + z.2) =
          gammaMeasure ((a m + 1 : ℕ) : ℝ) 1 ∗ gammaMeasure ((b m + 1 : ℕ) : ℝ) 1 := rfl
      rw [hconv, gammaMeasure_conv_gammaMeasure ha_p hb_p one_pos]
      congr 1; dsimp [s]; push_cast; ring
    calc
      (Q m).real {z | ε ≤ |S m z - 1|}
          ≤ (Q m).real ((fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹'
              {x : ℝ | (ε / 2) * (n m : ℝ) ≤ |x - (s m : ℝ)|}) :=
        measureReal_mono hsub
      _ = (gammaMeasure (s m : ℝ) 1).real
            {x : ℝ | (ε / 2) * (n m : ℝ) ≤ |x - (s m : ℝ)|} := by
        rw [← hmap_add, map_measureReal_apply (by fun_prop) (measurableSet_ge_abs_sub _ _)]
  have hW_div := hA_clt.div_of_tendsto_measure_abs_sub_ge one_ne_zero (fun m ↦ by fun_prop) hS_prob
  refine ⟨fun m ↦ by fun_prop, aemeasurable_id, ?_⟩
  have hlim_eq :
      ((gaussianReal 0 1).map (fun x : ℝ ↦ x / 1)).toProbabilityMeasure =
        ((gaussianReal 0 1).map id).toProbabilityMeasure := by
    refine (Measure.toProbabilityMeasure_inj _ _).mpr ?_
    rw [show (fun x : ℝ ↦ x / 1) = id by funext x; exact div_one x]
  rw [← hlim_eq]
  refine hW_div.tendsto.congr' ?_
  filter_upwards [hkn, hb_eq, hn_pos_ev] with m hkm hbm hm
  refine (Measure.toProbabilityMeasure_inj _ _).mpr ?_
  let φ : ℝ → ℝ := fun u ↦ √(n m : ℝ) * (u - q) / √(q * (1 - q))
  have hφ_m : Measurable φ := by fun_prop
  have hdiv_m : Measurable (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) := by fun_prop
  have hgm : (Q m).map (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) =
      centralBetaMeasure (fun _ ↦ k m) (n m) := by
    rw [centralBetaMeasure_const, dite_eq_left hkm]
    dsimp only [Q, a]
    rw [hbm, Nat.cast_add, Nat.cast_one, Nat.cast_sub hkm.le]
    exact map_div_add_gammaMeasure (by positivity) (sub_pos.mpr (by exact_mod_cast hkm)) one_pos
  have hae : (fun z : ℝ × ℝ ↦ A m z / S m z) =ᵐ[Q m] φ ∘ fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2) := by
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := ((a m + 1 : ℕ) : ℝ)) (r := 1)
      (b := ((b m + 1 : ℕ) : ℝ)) (s := 1)] with z hz
    have hsum_pos : 0 < z.1 + z.2 := add_pos hz.1 hz.2
    have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm
    have hsn_pos : 0 < √(n m : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsv_pos : 0 < √(q * (1 - q)) := Real.sqrt_pos.mpr hvar_pos
    simp only [Function.comp_apply, A, S, φ]
    rw [mul_assoc (n m : ℝ) q (1 - q), Real.sqrt_mul hn_pos.le (q * (1 - q))]
    have hdiv_sn : (n m : ℝ) / √(n m : ℝ) = √(n m : ℝ) := Real.div_sqrt
    calc
      ((1 - q) * z.1 - q * z.2) / (√(n m : ℝ) * √(q * (1 - q))) / ((z.1 + z.2) / (n m : ℝ))
          = ((n m : ℝ) / √(n m : ℝ)) *
              (((1 - q) * z.1 - q * z.2) / ((z.1 + z.2) * √(q * (1 - q)))) := by
        field_simp [hsum_pos.ne', hn_pos.ne', hsn_pos.ne', hsv_pos.ne']
      _ = √(n m : ℝ) * (z.1 / (z.1 + z.2) - q) / √(q * (1 - q)) := by
        rw [hdiv_sn]
        field_simp [hsum_pos.ne', hsv_pos.ne']
        ring
  rw [Measure.map_congr hae, ← Measure.map_map hφ_m hdiv_m, hgm]

/-- Sample-size `n m = m` specialization of
`ProbabilityTheory.tendstoInDistribution_central_betaMeasure`. -/
theorem tendstoInDistribution_central_betaMeasure_nat
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ → ℕ}
    (hkm : ∀ᶠ m in atTop, k m < m)
    (hdiff : Tendsto (fun (m : ℕ) ↦ √(m : ℝ) * ((k m : ℝ) / (m : ℝ) - q)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (m : ℕ) (u : ℝ) ↦ √(m : ℝ) * (u - q) / √(q * (1 - q)))
      atTop (id : ℝ → ℝ)
      (fun m ↦ centralBetaMeasure k m)
      (gaussianReal 0 1) :=
  tendstoInDistribution_central_betaMeasure hq0 hq1 tendsto_id hkm hdiff

end CentralBetaCLT

/-! ### 3. David & Nagaraja Theorem 8.5.1 (Central Order-Statistic CLT) -/

section CentralOrderStatCLT

/-- Totalized `k`-th order statistic (`0`-indexed) of an `n`-element sample `X n · ω`, defaulting
to `0` when `n ≤ k`. -/
@[expose]
noncomputable def indexedOrderStat {Ω : Type*} (X : (n : ℕ) → Fin n → Ω → ℝ)
    (n k : ℕ) (ω : Ω) : ℝ :=
  if _ : k < n then TauCeti.orderStatistic ⟨k, ‹_›⟩ (fun i ↦ X n i ω) else 0

/-- Unfolding lemma for `ProbabilityTheory.indexedOrderStat`. -/
theorem indexedOrderStat_def {Ω : Type*} (X : (n : ℕ) → Fin n → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    indexedOrderStat X n k ω =
      if _ : k < n then TauCeti.orderStatistic ⟨k, ‹_›⟩ (fun i ↦ X n i ω) else 0 :=
  rfl

/-- Evaluation of `ProbabilityTheory.indexedOrderStat` when `k < n`. -/
@[simp]
theorem indexedOrderStat_of_lt {Ω : Type*} (X : (n : ℕ) → Fin n → Ω → ℝ)
    {n k : ℕ} (h : k < n) (ω : Ω) :
    indexedOrderStat X n k ω = TauCeti.orderStatistic ⟨k, h⟩ (fun i ↦ X n i ω) :=
  dite_eq_left h

/-- Evaluation of `ProbabilityTheory.indexedOrderStat` when `¬ k < n`. -/
theorem indexedOrderStat_of_not_lt {Ω : Type*} (X : (n : ℕ) → Fin n → Ω → ℝ)
    {n k : ℕ} (h : ¬ k < n) (ω : Ω) :
    indexedOrderStat X n k ω = 0 :=
  dite_eq_right h

/-- Measurability of `ProbabilityTheory.indexedOrderStat` when every coordinate `X n i` is
measurable. -/
@[fun_prop]
theorem measurable_indexedOrderStat {Ω : Type*} [MeasurableSpace Ω]
    {X : (n : ℕ) → Fin n → Ω → ℝ} (hX : ∀ n i, Measurable (X n i)) (n k : ℕ) :
    Measurable (indexedOrderStat X n k) := by
  by_cases h : k < n
  · have heq : indexedOrderStat X n k = fun ω ↦ TauCeti.orderStatistic ⟨k, h⟩ (fun i ↦ X n i ω) :=
      funext fun ω ↦ indexedOrderStat_of_lt X h ω
    rw [heq]
    exact (TauCeti.measurable_orderStatistic ⟨k, h⟩).comp (measurable_pi_iff.mpr (hX n))
  · have heq : indexedOrderStat X n k = fun _ ↦ (0 : ℝ) :=
      funext fun ω ↦ indexedOrderStat_of_not_lt X h ω
    rw [heq]
    exact measurable_const

/-- Extends a finite-length sample `X : Fin n → Ω → ℝ` to a size-indexed family
`(m : ℕ) → Fin m → Ω → ℝ` supported at `m = n`. -/
@[expose]
def extendSample {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (m : ℕ) (i : Fin m) (ω : Ω) : ℝ :=
  if h : m = n then X (Fin.cast h i) ω else 0

/-- Unfolding lemma for `ProbabilityTheory.extendSample`. -/
theorem extendSample_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (m : ℕ) (i : Fin m) (ω : Ω) :
    extendSample X m i ω = if h : m = n then X (Fin.cast h i) ω else 0 :=
  rfl

/-- Evaluation of `ProbabilityTheory.extendSample` at the sample size `n`. -/
@[simp]
theorem extendSample_self {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    extendSample X n i ω = X i ω :=
  dite_eq_left rfl

/-- Evaluation of `ProbabilityTheory.extendSample` when `m ≠ n`. -/
theorem extendSample_of_ne {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) {m : ℕ} (h : m ≠ n)
    (i : Fin m) (ω : Ω) :
    extendSample X m i ω = 0 :=
  dite_eq_right h

private lemma aemeasurable_indexedOrderStat_extend {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (k : ℕ)
    (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (indexedOrderStat (extendSample X) n k) P := by
  by_cases h : k < n
  · have heq : indexedOrderStat (extendSample X) n k =
        fun ω ↦ TauCeti.orderStatistic ⟨k, h⟩ (fun i ↦ X i ω) := by
      funext ω; simp [h]
    rw [heq]
    exact (TauCeti.measurable_orderStatistic ⟨k, h⟩).comp_aemeasurable (aemeasurable_pi_iff.mpr hX)
  · have heq : indexedOrderStat (extendSample X) n k = fun _ ↦ (0 : ℝ) :=
      funext fun ω ↦ indexedOrderStat_of_not_lt (extendSample X) h ω
    rw [heq]
    exact aemeasurable_const

private lemma hasLaw_indexedOrderStat_extend {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {n k : ℕ} (hkn : k < n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    HasLaw (indexedOrderStat (extendSample X) n k)
      ((betaMeasure ((k : ℝ) + 1) ((n - k : ℕ) : ℝ)).map μ.quantile) P := by
  have h := (hasLaw_map (TauCeti.measurable_orderStatistic ⟨k, hkn⟩).aemeasurable).comp
    (hindep.hasLaw_pi hlaw)
  rw [TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile,
    ← Nat.cast_sub hkn.le] at h
  have heq : (TauCeti.orderStatistic ⟨k, hkn⟩ ∘ fun ω i ↦ X i ω) =
      indexedOrderStat (extendSample X) n k := by
    funext ω; simp [hkn]
  rwa [heq] at h

/-- **David & Nagaraja Theorem 8.5.1 (Central Order-Statistic Asymptotic Normality)**:
for i.i.d. real samples `X m : Fin (n m) → Ω m → ℝ` with common law `μ`, if `0 < cdf μ x_q < 1`,
`HasDerivAt (cdf μ) f_q x_q` with `0 < f_q`, `n m → ∞`, eventually `k m < n m`, and
`√(n m) * (k m / n m - cdf μ x_q) → 0`, then
`√(n m) * f_q * ((indexedOrderStat (extendSample (X m)) (n m) (k m) - x_q) /`
`  √(cdf μ x_q * (1 - cdf μ x_q)))`
converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_central_orderStatistic
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x_q f_q : ℝ} (hq0 : 0 < cdf μ x_q) (hq1 : cdf μ x_q < 1)
    (hderiv : HasDerivAt (cdf μ) f_q x_q) (hf : 0 < f_q)
    {n k : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hkn : ∀ᶠ m in atTop, k m < n m)
    (hdiff : Tendsto (fun m ↦ √(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - cdf μ x_q))
      atTop (𝓝 0))
    {X : (m : ℕ) → Fin (n m) → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (X m) (P m))
    (hlaw : ∀ m i, HasLaw (X m i) μ (P m))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) * f_q *
        ((indexedOrderStat (extendSample (X m)) (n m) (k m) ω - x_q) /
          √(cdf μ x_q * (1 - cdf μ x_q))))
      atTop Z P P' := by
  set q : ℝ := cdf μ x_q
  have hq_eq : μ.quantile q = x_q :=
    Measure.quantile_cdf_eq_of_hasDerivAt μ hq0 hq1 hderiv hf
  have hq_deriv : HasDerivAt μ.quantile f_q⁻¹ q :=
    Measure.hasDerivAt_quantile_of_hasDerivAt_cdf μ hq0 hq1 hderiv hf
  have hbeta_clt := tendstoInDistribution_central_betaMeasure hq0 hq1 hn_top hkn hdiff
  let r : ℕ → ℝ := fun m ↦ √(n m : ℝ) / √(q * (1 - q))
  have hr_top : Tendsto r atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_top)).atTop_div_const
      (Real.sqrt_pos.mpr (mul_pos hq0 (sub_pos.mpr hq1)))
  have hbeta_smul : TendstoInDistribution (fun m (u : ℝ) ↦ r m • (u - q)) atTop
      (id : ℝ → ℝ) (fun m ↦ centralBetaMeasure (fun _ ↦ k m) (n m)) (gaussianReal 0 1) := by
    have heq : (fun m (u : ℝ) ↦ r m • (u - q)) =
        fun m (u : ℝ) ↦ √(n m : ℝ) * (u - q) / √(q * (1 - q)) := by
      ext m u
      simp [r, smul_eq_mul, div_mul_eq_mul_div]
    rwa [heq]
  have hdelta := hbeta_smul.smul_sub_of_measurable_of_hasFDerivAt hr_top
    (fun _ ↦ aemeasurable_id) μ.measurable_quantile hq_deriv.hasFDerivAt
  have hquant_clt : TendstoInDistribution
      (fun m (u : ℝ) ↦ √(n m : ℝ) * f_q * ((μ.quantile u - x_q) / √(q * (1 - q))))
      atTop (id : ℝ → ℝ) (fun m ↦ centralBetaMeasure (fun _ ↦ k m) (n m)) (gaussianReal 0 1) := by
    have hcomp := hdelta.continuous_comp (g := fun y : ℝ ↦ f_q * y)
      (continuous_const.mul continuous_id)
    have hfun1 : (fun m ↦ (fun y : ℝ ↦ f_q * y) ∘
        fun u : ℝ ↦ r m • (μ.quantile u - μ.quantile q)) =
        fun m (u : ℝ) ↦ √(n m : ℝ) * f_q * ((μ.quantile u - x_q) / √(q * (1 - q))) := by
      ext m u
      simp only [Function.comp_apply, hq_eq, r, smul_eq_mul]
      ring
    have hfun2 : ((fun y : ℝ ↦ f_q * y) ∘
        fun ω' : ℝ ↦ (ContinuousLinearMap.toSpanSingleton ℝ f_q⁻¹) (id ω')) = id := by
      ext z
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, id_eq,
        smul_eq_mul]
      rw [mul_comm z f_q⁻¹, ← mul_assoc, mul_inv_cancel₀ hf.ne', one_mul]
    rw [hfun1, hfun2] at hcomp
    exact hcomp
  let ψ : ℕ → ℝ → ℝ := fun m x ↦ √(n m : ℝ) * f_q * ((x - x_q) / √(q * (1 - q)))
  have hY_aem (m : ℕ) : AEMeasurable
      (fun ω ↦ ψ m (indexedOrderStat (extendSample (X m)) (n m) (k m) ω)) (P m) :=
    (by fun_prop : Continuous (ψ m)).measurable.comp_aemeasurable
      (aemeasurable_indexedOrderStat_extend (k m) fun i ↦ (hlaw m i).aemeasurable)
  refine ⟨hY_aem, hZ.aemeasurable, ?_⟩
  have hlim_eq :
      ((gaussianReal 0 1).map id).toProbabilityMeasure = (P'.map Z).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (Measure.map_id.trans hZ.map_eq.symm)
  rw [← hlim_eq]
  refine hquant_clt.tendsto.congr' ?_
  filter_upwards [hkn] with m hkm
  refine (Measure.toProbabilityMeasure_inj _ _).mpr ?_
  have hord_law : HasLaw (indexedOrderStat (extendSample (X m)) (n m) (k m))
      ((centralBetaMeasure (fun _ ↦ k m) (n m)).map μ.quantile) (P m) := by
    rw [centralBetaMeasure_const, dite_eq_left hkm]
    exact hasLaw_indexedOrderStat_extend hkm (hindep m) (hlaw m)
  have hcomp_law : HasLaw (fun ω ↦ ψ m (indexedOrderStat (extendSample (X m)) (n m) (k m) ω))
      (((centralBetaMeasure (fun _ ↦ k m) (n m)).map μ.quantile).map (ψ m)) (P m) :=
    (hasLaw_map (by fun_prop : Continuous (ψ m)).measurable.aemeasurable).comp hord_law
  rw [hcomp_law.map_eq, Measure.map_map (by fun_prop : Continuous (ψ m)).measurable
    μ.measurable_quantile]
  rfl

/-- Sample-size `n m = m` specialization of
`ProbabilityTheory.tendstoInDistribution_central_orderStatistic`. -/
theorem tendstoInDistribution_central_orderStatistic_nat
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x_q f_q : ℝ} (hq0 : 0 < cdf μ x_q) (hq1 : cdf μ x_q < 1)
    (hderiv : HasDerivAt (cdf μ) f_q x_q) (hf : 0 < f_q)
    {k : ℕ → ℕ} (hkn : ∀ᶠ m in atTop, k m < m)
    (hdiff : Tendsto (fun (m : ℕ) ↦ √(m : ℝ) * ((k m : ℝ) / (m : ℝ) - cdf μ x_q))
      atTop (𝓝 0))
    {X : (m : ℕ) → Fin m → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (X m) (P m))
    (hlaw : ∀ m i, HasLaw (X m i) μ (P m))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ √(m : ℝ) * f_q *
        ((indexedOrderStat (extendSample (X m)) m (k m) ω - x_q) /
          √(cdf μ x_q * (1 - cdf μ x_q))))
      atTop Z P P' :=
  tendstoInDistribution_central_orderStatistic hq0 hq1 hderiv hf tendsto_id hkn hdiff
    hindep hlaw hZ

/-- One-based rank specialization of
`ProbabilityTheory.tendstoInDistribution_central_orderStatistic`
for ranks `1 ≤ S m ≤ n m` satisfying `√(n m) * (S m / n m - cdf μ x_q) → 0`. -/
theorem tendstoInDistribution_central_orderStatistic_oneBased
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x_q f_q : ℝ} (hq0 : 0 < cdf μ x_q) (hq1 : cdf μ x_q < 1)
    (hderiv : HasDerivAt (cdf μ) f_q x_q) (hf : 0 < f_q)
    {n S : ℕ → ℕ} (hn_top : Tendsto n atTop atTop)
    (hSn : ∀ᶠ m in atTop, 1 ≤ S m ∧ S m ≤ n m)
    (hdiff : Tendsto (fun m ↦ √(n m : ℝ) * ((S m : ℝ) / (n m : ℝ) - cdf μ x_q))
      atTop (𝓝 0))
    {X : (m : ℕ) → Fin (n m) → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (X m) (P m))
    (hlaw : ∀ m i, HasLaw (X m i) μ (P m))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ √(n m : ℝ) * f_q *
        ((indexedOrderStat (extendSample (X m)) (n m) (S m - 1) ω - x_q) /
          √(cdf μ x_q * (1 - cdf μ x_q))))
      atTop Z P P' := by
  have hkn : ∀ᶠ m in atTop, S m - 1 < n m :=
    hSn.mono fun m ⟨h1, h2⟩ ↦ by omega
  have hn_real_top : Tendsto (fun m ↦ (n m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_top
  have hinv_sqrt : Tendsto (fun m ↦ (√(n m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn_real_top)
  have hdiff_k : Tendsto (fun m ↦ √(n m : ℝ) * (((S m - 1 : ℕ) : ℝ) / (n m : ℝ) - cdf μ x_q))
      atTop (𝓝 0) := by
    have hev : (fun m ↦ √(n m : ℝ) * (((S m - 1 : ℕ) : ℝ) / (n m : ℝ) - cdf μ x_q)) =ᶠ[atTop]
        fun m ↦ √(n m : ℝ) * ((S m : ℝ) / (n m : ℝ) - cdf μ x_q) - (√(n m : ℝ))⁻¹ := by
      filter_upwards [hSn] with m ⟨h1, h2⟩
      have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast (h1.trans h2)
      have hsn_pos : 0 < √(n m : ℝ) := Real.sqrt_pos.mpr hn_pos
      rw [Nat.cast_sub h1, Nat.cast_one]
      calc
        √(n m : ℝ) * (((S m : ℝ) - 1) / (n m : ℝ) - cdf μ x_q)
            = √(n m : ℝ) * ((S m : ℝ) / (n m : ℝ) - cdf μ x_q) - √(n m : ℝ) / (n m : ℝ) := by
          ring
        _ = √(n m : ℝ) * ((S m : ℝ) / (n m : ℝ) - cdf μ x_q) - (√(n m : ℝ))⁻¹ := by
          rw [Real.sqrt_div_self]
    exact Tendsto.congr' hev.symm (by simpa only [sub_zero] using hdiff.sub hinv_sqrt)
  exact tendstoInDistribution_central_orderStatistic hq0 hq1 hderiv hf hn_top hkn hdiff_k
    hindep hlaw hZ

/-- Active non-vacuity witness for `ProbabilityTheory.tendstoInDistribution_central_orderStatistic`
at the median `x_q = Real.log 2` of the standard exponential law `expMeasure 1`. -/
theorem exists_central_orderStatistic_clt_witness :
    ∃ (x_q f_q : ℝ) (n k : ℕ → ℕ)
      (P : (m : ℕ) → Measure (Fin (n m) → ℝ)) (_ : ∀ m, IsProbabilityMeasure (P m)),
      (∀ m, P m = Measure.pi fun _ ↦ expMeasure 1) ∧
      0 < cdf (expMeasure 1) x_q ∧ cdf (expMeasure 1) x_q < 1 ∧
      HasDerivAt (cdf (expMeasure 1)) f_q x_q ∧ 0 < f_q ∧
      Tendsto n atTop atTop ∧ (∀ m, k m < n m) ∧
      Tendsto (fun m ↦ √(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - cdf (expMeasure 1) x_q))
        atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun m (ω : Fin (n m) → ℝ) ↦ √(n m : ℝ) * f_q *
          ((indexedOrderStat (extendSample (fun (i : Fin (n m)) (ω : Fin (n m) → ℝ) ↦ ω i))
            (n m) (k m) ω - x_q) /
            √(cdf (expMeasure 1) x_q * (1 - cdf (expMeasure 1) x_q))))
        atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let x_q : ℝ := Real.log 2
  let f_q : ℝ := 1 / 2
  let n : ℕ → ℕ := fun m ↦ 2 * (m + 1)
  let k : ℕ → ℕ := fun m ↦ m + 1
  let P : (m : ℕ) → Measure (Fin (n m) → ℝ) := fun m ↦ Measure.pi fun _ ↦ expMeasure 1
  let X : (m : ℕ) → Fin (n m) → (Fin (n m) → ℝ) → ℝ := fun _ i ω ↦ ω i
  have hx_pos : 0 < x_q := Real.log_pos one_lt_two
  have hexp_log : Real.exp (-x_q) = 1 / 2 := by
    dsimp [x_q]
    rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  have hcdf_eq : cdf (expMeasure 1) x_q = 1 / 2 := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hx_pos.le, one_mul, hexp_log]
    norm_num
  have hq0 : 0 < cdf (expMeasure 1) x_q := by rw [hcdf_eq]; norm_num
  have hq1 : cdf (expMeasure 1) x_q < 1 := by rw [hcdf_eq]; norm_num
  have hf_pos : 0 < f_q := by dsimp [f_q]; norm_num
  have hderiv : HasDerivAt (cdf (expMeasure 1)) f_q x_q := by
    have h0 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-x_q)) x_q := by
      simpa using (hasDerivAt_neg x_q).exp.const_sub 1
    have hev : (fun x : ℝ ↦ 1 - Real.exp (-x)) =ᶠ[𝓝 x_q] cdf (expMeasure 1) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with x hx
      rw [cdf_expMeasure_eq one_pos, ite_eq_left (le_of_lt hx), one_mul]
    rw [hexp_log] at h0
    exact h0.congr_of_eventuallyEq hev.symm
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp [n]; omega) tendsto_id
  have hkn : ∀ m, k m < n m := fun m ↦ by dsimp [k, n]; omega
  have hdiff : Tendsto (fun m ↦ √(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - cdf (expMeasure 1) x_q))
      atTop (𝓝 0) := by
    have heq : (fun m ↦ √(n m : ℝ) * ((k m : ℝ) / (n m : ℝ) - cdf (expMeasure 1) x_q)) =
        fun _ ↦ (0 : ℝ) := by
      ext m
      rw [hcdf_eq]
      dsimp [k, n]
      push_cast
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm1]
      ring
    rw [heq]
    exact tendsto_const_nhds
  have hindep (m : ℕ) : iIndepFun (X m) (P m) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw (m : ℕ) (i : Fin (n m)) : HasLaw (X m i) (expMeasure 1) (P m) :=
    (measurePreserving_eval (fun _ : Fin (n m) ↦ expMeasure 1) i).hasLaw
  have hclt := tendstoInDistribution_central_orderStatistic hq0 hq1 hderiv hf_pos hn_top
    (Eventually.of_forall hkn) hdiff hindep hlaw (HasLaw.id (μ := gaussianReal 0 1))
  exact ⟨x_q, f_q, n, k, P, fun _ ↦ inferInstance, fun _ ↦ rfl, hq0, hq1, hderiv, hf_pos,
    hn_top, hkn, hdiff, hclt⟩

end CentralOrderStatCLT

end ProbabilityTheory

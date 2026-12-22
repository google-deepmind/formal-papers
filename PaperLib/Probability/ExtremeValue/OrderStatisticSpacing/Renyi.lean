module

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Quantile
import TauCeti.Probability.StochasticOrder.Basic
import TauCeti.Probability.StochasticOrder.Conditional
import TauCeti.Probability.StochasticOrder.Coupling
import TauCeti.Probability.StochasticOrder.Density
import TauCeti.Probability.StochasticOrder.Dispersive
import TauCeti.Probability.StochasticOrder.HazardRate
import TauCeti.Probability.StochasticOrder.Integral
import TauCeti.Probability.StochasticOrder.LikelihoodRatio
import TauCeti.Probability.StochasticOrder.Mixture
import TauCeti.Probability.StochasticOrder.Sequential
import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.StochasticOrder.WeakLimit

/-!
# Rényi Exponential Spacings, Hill Estimator, and Finite-Sum Stochastic Dominance

This module builds on `OrderStatisticSpacing.Disintegration` and `TauCeti` probability theory to
develop the exponential probability integral transform, exact Rényi spacing and Gamma laws for
upper order statistics, the Hill tail-index estimator, and finite-sum first-order stochastic
dominance.

1. **Exponential probability integral transform & Rényi upper-spacing laws**:
   `map_neg_log_one_sub_cdf_eq_expMeasure`, `map_neg_log_one_sub_cdf_cond_Ioi`, definitions of
   `logSurvivalSpacingStat` and `hillEstimator`, `map_sum_pi_expMeasure_eq_gammaMeasure`,
   exact Rényi law `hasLaw_upperLogSurvivalSpacings`, sample-mean law
   `hasLaw_logSurvivalSpacingStat`, and Gamma law `hasLaw_mul_logSurvivalSpacingStat_gammaMeasure`.
2. **Finite-sum affine stochastic dominance**:
   `cdf_map_sum_pi_le` and `cdf_map_affine_sum_pi_le` propagating first-order stochastic dominance
   through i.i.d. finite sums and nonnegatively scaled affine transforms.

## Main declarations

* `ProbabilityTheory.map_neg_log_one_sub_cdf_eq_expMeasure`,
  `ProbabilityTheory.map_neg_log_one_sub_cdf_cond_Ioi`:
  exponential probability integral transform and its conditional-excess form.
* `ProbabilityTheory.logSurvivalSpacingStat`, `ProbabilityTheory.hillEstimator`:
  empirical log-survival spacing statistic and Hill tail-index estimator.
* `ProbabilityTheory.map_sum_pi_expMeasure_eq_gammaMeasure`,
  `ProbabilityTheory.hasLaw_upperLogSurvivalSpacings`,
  `ProbabilityTheory.hasLaw_logSurvivalSpacingStat`,
  `ProbabilityTheory.hasLaw_mul_logSurvivalSpacingStat_gammaMeasure`:
  exact Rényi exponential and Gamma laws for upper log-survival spacings.
* `ProbabilityTheory.cdf_map_sum_pi_le`, `ProbabilityTheory.cdf_map_affine_sum_pi_le`:
  first-order stochastic dominance for finite i.i.d. sums and affine maps.

## References

* Jiyuan Tan, Jose Blanchet, Vasilis Syrgkanis, *Estimation of Treatment Effects in Extreme and
  Unobserved Data*, arXiv:2506.14051 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open PaperLib.ProbabilityTheory (sortTuple sortTuple_apply measurable_sortTuple)
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Exponential Probability Integral Transform and Rényi Upper Spacings -/

section RenyiSpacings

private lemma nullSingletonClass_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : NullSingletonClass μ :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩

private lemma ae_cdf_lt_one_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : ∀ᵐ x ∂μ, cdf μ x < 1 := by
  let _ : NullSingletonClass μ := nullSingletonClass_of_continuous_cdf hcont
  have h0 : μ (cdf μ ⁻¹' {(1 : ℝ)}) = 0 := by
    rw [← Measure.map_apply (monotone_cdf μ).measurable (measurableSet_singleton 1),
      Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton 1)
  refine ae_iff.mpr ?_
  refine measure_mono_null (fun x hx ↦ ?_) h0
  exact Set.mem_singleton_iff.mpr (le_antisymm (cdf_le_one μ x) (not_lt.mp hx))

private lemma map_neg_log_one_sub_volume_Icc :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u ↦ -Real.log (1 - u)) = expMeasure 1 := by
  let _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmeas : Measurable (fun u : ℝ ↦ -Real.log (1 - u)) := by fun_prop
  let _ : IsProbabilityMeasure
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u ↦ -Real.log (1 - u))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ ?_
  ext y
  rw [Measure.cdf_map _ _ hmeas.aemeasurable, cdf_expMeasure_eq one_pos y, one_mul]
  split_ifs with hy
  · have hae : ((fun u : ℝ ↦ -Real.log (1 - u)) ⁻¹' Set.Iic y) ∩ Set.Icc (0 : ℝ) 1 =ᵐ[volume]
        Set.Icc (0 : ℝ) (1 - Real.exp (-y)) := by
      have hdiff :
          ((fun u : ℝ ↦ -Real.log (1 - u)) ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) \ {(1 : ℝ)} =
          Set.Icc (0 : ℝ) (1 - Real.exp (-y)) \ {(1 : ℝ)} := by
        ext u
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hlog, hu0, hu1⟩, hne1⟩
          have hpos : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu1 hne1)
          have hge : Real.exp (-y) ≤ 1 - u := by
            rw [← Real.exp_log hpos]
            exact Real.exp_le_exp.mpr (by linarith)
          exact ⟨⟨hu0, by linarith⟩, hne1⟩
        · rintro ⟨⟨hu0, hule⟩, hne1⟩
          have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos _
          have hpos : 0 < 1 - u := by linarith
          have hle1 : u ≤ 1 := by linarith
          have hlog : -y ≤ Real.log (1 - u) := by
            rw [Real.le_log_iff_exp_le hpos]; linarith
          exact ⟨⟨by linarith, hu0, hle1⟩, hne1⟩
      have h1 : ((fun u : ℝ ↦ -Real.log (1 - u)) ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) =ᵐ[volume]
          ((fun u : ℝ ↦ -Real.log (1 - u)) ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1) \ {(1 : ℝ)} :=
        (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 1))).symm
      have h2 : Set.Icc (0 : ℝ) (1 - Real.exp (-y)) \ {(1 : ℝ)} =ᵐ[volume]
          Set.Icc (0 : ℝ) (1 - Real.exp (-y)) :=
        sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 1))
      exact h1.trans (hdiff ▸ h2)
    rw [measureReal_restrict_apply (hmeas measurableSet_Iic), measureReal_congr hae,
      measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  · push Not at hy
    have hemp : ((fun u : ℝ ↦ -Real.log (1 - u)) ⁻¹' Set.Iic y) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u ⟨hlog, hu0, hu1⟩ ↦ ?_
      simp only [Set.mem_preimage, Set.mem_Iic] at hlog
      have hnonneg : 0 ≤ -Real.log (1 - u) := by
        rcases eq_or_lt_of_le hu1 with rfl | hlt
        · simp
        · exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hu1) (by linarith))
      linarith
    rw [measureReal_restrict_apply (hmeas measurableSet_Iic), hemp, measureReal_empty]

/-- **Exponential probability integral transform**: if a Borel probability measure `μ` on `ℝ` has
continuous CDF, then `x ↦ -Real.log (1 - cdf μ x)` pushes `μ` forward to `expMeasure 1`. -/
theorem map_neg_log_one_sub_cdf_eq_expMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) :
    μ.map (fun x ↦ -Real.log (1 - cdf μ x)) = expMeasure 1 := by
  let _ : NullSingletonClass μ := nullSingletonClass_of_continuous_cdf hcont
  have h1 : Measurable (fun u : ℝ ↦ -Real.log (1 - u)) := by fun_prop
  have h2 : Measurable (cdf μ) := (monotone_cdf μ).measurable
  have hcomp : (fun x ↦ -Real.log (1 - cdf μ x)) = (fun u ↦ -Real.log (1 - u)) ∘ cdf μ := rfl
  rw [hcomp, ← Measure.map_map h1 h2, Measure.cdf_map_eq_volume_restrict μ]
  exact map_neg_log_one_sub_volume_Icc

/-- Conditional-excess exponential probability integral transform: if `μ` has continuous CDF and
`cdf μ q < 1`, then `x ↦ -Real.log (1 - cdf μ x) + Real.log (1 - cdf μ q)` pushes
`cond μ (Set.Ioi q)` forward to `expMeasure 1`. -/
theorem map_neg_log_one_sub_cdf_cond_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {q : ℝ} (hq : cdf μ q < 1) :
    (cond μ (Set.Ioi q)).map (fun x ↦ -Real.log (1 - cdf μ x) + Real.log (1 - cdf μ q)) =
      expMeasure 1 := by
  let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi hq
  have hcont_q : Continuous (cdf (cond μ (Set.Ioi q))) := continuous_cdf_cond_Ioi hcont hq
  have hae_gt : ∀ᵐ x ∂cond μ (Set.Ioi q), q < x := by
    rw [ae_iff, show {a : ℝ | ¬ q < a} = Set.Iic q by ext a; simp]
    exact cond_Ioi_Iic_self μ q
  have hae_lt1 : ∀ᵐ x ∂cond μ (Set.Ioi q), cdf μ x < 1 := by
    rw [ae_iff, cond_apply measurableSet_Ioi]
    have h0 : μ {x | ¬ cdf μ x < 1} = 0 := ae_iff.mp (ae_cdf_lt_one_of_continuous_cdf hcont)
    rw [measure_mono_null Set.inter_subset_right h0, mul_zero]
  have hae_eq :
      (fun x ↦ -Real.log (1 - cdf μ x) + Real.log (1 - cdf μ q)) =ᵐ[cond μ (Set.Ioi q)]
        fun x ↦ -Real.log (1 - cdf (cond μ (Set.Ioi q)) x) := by
    filter_upwards [hae_gt, hae_lt1] with x hqx hx1
    rw [one_sub_cdf_cond_Ioi_of_le hq hqx.le,
      Real.log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hq).ne']
    ring
  rw [Measure.map_congr hae_eq]
  exact map_neg_log_one_sub_cdf_eq_expMeasure hcont_q

/-- Empirical log-survival spacing statistic
`log (1 - F₀ (X_{(n - k : n)})) - k⁻¹ * ∑ i : Fin k, log (1 - F₀ (X_{(n - k + 1 + i : n)}))`. -/
noncomputable def logSurvivalSpacingStat {Ω : Type*} (F₀ : ℝ → ℝ) (X : ℕ → Ω → ℝ) (n k : ℕ)
    (ω : Ω) : ℝ :=
  Real.log (1 - F₀ (thresholdOrderStat X n k ω)) -
    (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (1 - F₀ (upperOrderStats X n k ω i))

/-- Function-level unfolding of `ProbabilityTheory.logSurvivalSpacingStat`. -/
theorem logSurvivalSpacingStat_def {Ω : Type*} (F₀ : ℝ → ℝ) (X : ℕ → Ω → ℝ) (n k : ℕ) :
    logSurvivalSpacingStat F₀ X n k = fun ω ↦
      Real.log (1 - F₀ (thresholdOrderStat X n k ω)) -
        (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (1 - F₀ (upperOrderStats X n k ω i)) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.logSurvivalSpacingStat`. -/
@[simp, grind =]
theorem logSurvivalSpacingStat_apply {Ω : Type*} (F₀ : ℝ → ℝ) (X : ℕ → Ω → ℝ) (n k : ℕ)
    (ω : Ω) :
    logSurvivalSpacingStat F₀ X n k ω =
      Real.log (1 - F₀ (thresholdOrderStat X n k ω)) -
        (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (1 - F₀ (upperOrderStats X n k ω i)) :=
  (rfl)

/-- Measurability of `logSurvivalSpacingStat F₀ X n k` when `F₀` and each `X j` are measurable. -/
@[fun_prop]
theorem measurable_logSurvivalSpacingStat {Ω : Type*} [MeasurableSpace Ω] {F₀ : ℝ → ℝ}
    (hF₀ : Measurable F₀) {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (n k : ℕ) :
    Measurable (logSurvivalSpacingStat F₀ X n k) := by
  have h1 : Measurable (fun ω ↦ Real.log (1 - F₀ (thresholdOrderStat X n k ω))) :=
    Real.measurable_log.comp
      (measurable_const.sub (hF₀.comp (measurable_thresholdOrderStat hX n k)))
  have h2 : Measurable (fun ω ↦ ∑ i : Fin k, Real.log (1 - F₀ (upperOrderStats X n k ω i))) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Real.measurable_log.comp (measurable_const.sub
        (hF₀.comp ((measurable_pi_apply i).comp (measurable_upperOrderStats hX n k))))
  exact h1.sub (measurable_const.mul h2)

/-- For `0 < k`, `logSurvivalSpacingStat F₀ X n k ω` equals the average of the `k` upper
log-survival spacings `-log (1 - F₀ (X_{(n - k + 1 + i : n)})) + log (1 - F₀ (X_{(n - k : n)}))`. -/
theorem logSurvivalSpacingStat_eq_inv_mul_sum {Ω : Type*} (F₀ : ℝ → ℝ) (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hk : 0 < k) (ω : Ω) :
    logSurvivalSpacingStat F₀ X n k ω =
      (k : ℝ)⁻¹ * ∑ i : Fin k,
        (-Real.log (1 - F₀ (upperOrderStats X n k ω i)) +
          Real.log (1 - F₀ (thresholdOrderStat X n k ω))) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [logSurvivalSpacingStat_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, mul_neg,
    ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
  ring

/-- Hill tail-index estimator
`k⁻¹ * ∑ i : Fin k, log (X_{(n - k + 1 + i : n)}) - log (X_{(n - k : n)})`. -/
noncomputable def hillEstimator {Ω : Type*} (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (upperOrderStats X n k ω i) -
    Real.log (thresholdOrderStat X n k ω)

/-- Function-level unfolding of `ProbabilityTheory.hillEstimator`. -/
theorem hillEstimator_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n k : ℕ) :
    hillEstimator X n k = fun ω ↦
      (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (upperOrderStats X n k ω i) -
        Real.log (thresholdOrderStat X n k ω) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.hillEstimator`. -/
@[simp, grind =]
theorem hillEstimator_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    hillEstimator X n k ω =
      (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (upperOrderStats X n k ω i) -
        Real.log (thresholdOrderStat X n k ω) :=
  (rfl)

/-- Measurability of `hillEstimator X n k` when every coordinate `X j` is measurable. -/
@[fun_prop]
theorem measurable_hillEstimator {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (n k : ℕ) :
    Measurable (hillEstimator X n k) := by
  have h1 : Measurable (fun ω ↦ ∑ i : Fin k, Real.log (upperOrderStats X n k ω i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Real.measurable_log.comp ((measurable_pi_apply i).comp (measurable_upperOrderStats hX n k))
  have h2 : Measurable (fun ω ↦ Real.log (thresholdOrderStat X n k ω)) :=
    Real.measurable_log.comp (measurable_thresholdOrderStat hX n k)
  exact (measurable_const.mul h1).sub h2

private lemma map_sum_pi_succ {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (k : ℕ) :
    (Measure.pi fun _ : Fin (k + 1) ↦ ρ).map (fun u ↦ ∑ i : Fin (k + 1), u i) =
      ρ ∗ ((Measure.pi fun _ : Fin k ↦ ρ).map (fun u ↦ ∑ i : Fin k, u i)) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ρ) 0
  have hsum_m : Measurable (fun u : Fin k → ℝ ↦ ∑ j : Fin k, u j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hprod_m : Measurable (Prod.map (id : ℝ → ℝ) (fun u : Fin k → ℝ ↦ ∑ j : Fin k, u j)) :=
    measurable_id.prodMap hsum_m
  have hadd_m : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hsum : (fun z : Fin (k + 1) → ℝ ↦ ∑ j : Fin (k + 1), z j) =
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        Prod.map id (fun u : Fin k → ℝ ↦ ∑ j : Fin k, u j) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0 := by
    funext z
    simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
  rw [hsum, ← Measure.map_map hadd_m (hprod_m.comp (MeasurableEquiv.piFinSuccAbove _ 0).measurable),
    ← Measure.map_map hprod_m (MeasurableEquiv.piFinSuccAbove _ 0).measurable,
    hmp.map_eq, ← Measure.map_prod_map _ _ measurable_id hsum_m, Measure.map_id]
  rfl

/-- The sum of `k` (`0 < k`) i.i.d. `expMeasure r` random variables (`0 < r`) has law
`gammaMeasure (k : ℝ) r`. -/
theorem map_sum_pi_expMeasure_eq_gammaMeasure {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin k ↦ expMeasure r).map (fun z ↦ ∑ j : Fin k, z j) =
      gammaMeasure (k : ℝ) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction m with
  | zero =>
    let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    have hfun : (fun z : Fin 1 → ℝ ↦ ∑ j : Fin 1, z j) =
        MeasurableEquiv.funUnique (Fin 1) ℝ := by
      funext z; simp [MeasurableEquiv.funUnique]
    rw [hfun]
    exact (measurePreserving_funUnique (expMeasure r) (Fin 1)).map_eq.trans (by simp [expMeasure])
  | succ m ih =>
    let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    rw [map_sum_pi_succ (m + 1), ih, show expMeasure r = gammaMeasure 1 r from rfl,
      gammaMeasure_conv_gammaMeasure one_pos (by positivity) hr]
    congr 1
    push_cast
    ring

private lemma measureReal_sortTuple_cond_Ioi_log_spacing {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {q : ℝ} (hq : cdf μ q < 1) {k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : MeasurableSet S) :
    ((Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (sortTuple k)).real
        {v : Fin k → ℝ | (fun i ↦ -Real.log (1 - cdf μ (v i)) + Real.log (1 - cdf μ q)) ∈ S} =
      ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map (sortTuple k)).real S := by
  let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi hq
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let A : Set ℝ := {x | cdf μ x < 1}
  let gq : ℝ → ℝ := fun x ↦ -Real.log (1 - cdf μ x) + Real.log (1 - cdf μ q)
  have hgq_meas : Measurable gq :=
    ((Real.measurable_log.comp (measurable_const.sub (monotone_cdf μ).measurable)).neg).add
      measurable_const
  have hpi_g_meas : Measurable (fun x : Fin k → ℝ ↦ fun i : Fin k ↦ gq (x i)) :=
    measurable_pi_iff.mpr fun i ↦ hgq_meas.comp (measurable_pi_apply i)
  have hTq : MeasurableSet {v : Fin k → ℝ | (fun i ↦ gq (v i)) ∈ S} := hS.preimage hpi_g_meas
  have hmono : MonotoneOn gq A := by
    intro x hx y hy hxy
    dsimp only [gq]
    have hsub : 1 - cdf μ y ≤ 1 - cdf μ x := by linarith [monotone_cdf μ hxy]
    have hlog : Real.log (1 - cdf μ y) ≤ Real.log (1 - cdf μ x) :=
      Real.log_le_log (sub_pos.mpr hy) hsub
    linarith
  have hae_A : ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)), ∀ i : Fin k, x i ∈ A := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hcond_A : ∀ᵐ t ∂cond μ (Set.Ioi q), t ∈ A := by
      rw [ae_iff, cond_apply measurableSet_Ioi]
      have h0 : μ {t | t ∉ A} = 0 := ae_iff.mp (ae_cdf_lt_one_of_continuous_cdf hcont)
      rw [measure_mono_null Set.inter_subset_right h0, mul_zero]
    exact (Measure.tendsto_eval_ae_ae (i := i)).eventually hcond_A
  have hcomm : (fun x : Fin k → ℝ ↦ fun i ↦ gq (sortTuple k x i)) =ᵐ[
      Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)]
      fun x ↦ sortTuple k (fun i ↦ gq (x i)) := by
    filter_upwards [hae_A] with x hx
    funext i
    simp only [sortTuple_apply]
    exact (TauCeti.orderStatistic_comp_of_monotoneOn gq hmono hx i).symm
  have hmap_pi :
      (Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (fun x i ↦ gq (x i)) =
        Measure.pi fun _ : Fin k ↦ expMeasure 1 := by
    rw [Measure.pi_map_pi fun _ ↦ hgq_meas.aemeasurable]
    congr 1; funext _
    exact map_neg_log_one_sub_cdf_cond_Ioi hcont hq
  rw [map_measureReal_apply (measurable_sortTuple k) hTq]
  have hpre_ae : (sortTuple k ⁻¹' {v : Fin k → ℝ | (fun i ↦ gq (v i)) ∈ S}) =ᵐ[
      Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)]
      ((sortTuple k ∘ fun x i ↦ gq (x i)) ⁻¹' S) := by
    filter_upwards [hcomm] with x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
    rw [hx]
  rw [measureReal_congr hpre_ae,
    ← map_measureReal_apply ((measurable_sortTuple k).comp hpi_g_meas) hS,
    ← Measure.map_map (measurable_sortTuple k) hpi_g_meas, hmap_pi]

/-- **Exact Rényi upper log-survival spacing distribution**: for i.i.d. real random variables `X`
with continuous common CDF `F₀ = cdf (P.map (X 0))` and `k < n`, the `k` upper log-survival
spacings `i ↦ -log (1 - F₀ (X_{(n - k + 1 + i : n)})) + log (1 - F₀ (X_{(n - k : n)}))` have the
law of `k` sorted i.i.d. standard exponential variables. -/
theorem hasLaw_upperLogSurvivalSpacings
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) :
    HasLaw
      (fun ω (i : Fin k) ↦
        -Real.log (1 - cdf (P.map (X 0)) (upperOrderStats X n k ω i)) +
          Real.log (1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)))
      ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map (sortTuple k)) P := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : NullSingletonClass μ := nullSingletonClass_of_continuous_cdf hcont
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let g : ℝ → ℝ → ℝ := fun q x ↦ -Real.log (1 - cdf μ x) + Real.log (1 - cdf μ q)
  have hg_meas : Measurable (Function.uncurry g) := by
    have hc : Measurable (cdf μ) := (monotone_cdf μ).measurable
    exact ((Real.measurable_log.comp (measurable_const.sub (hc.comp measurable_snd))).neg).add
      (Real.measurable_log.comp (measurable_const.sub (hc.comp measurable_fst)))
  let Y : Ω → Fin k → ℝ := fun ω i ↦ g (thresholdOrderStat X n k ω) (upperOrderStats X n k ω i)
  have hY_meas : Measurable Y :=
    measurable_pi_iff.mpr fun i ↦
      hg_meas.comp ((measurable_thresholdOrderStat hmeas n k).prodMk
        ((measurable_pi_apply i).comp (measurable_upperOrderStats hmeas n k)))
  refine ⟨hY_meas.aemeasurable, ?_⟩
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map (sortTuple k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sortTuple k).aemeasurable).mpr inferInstance
  let A : Set ℝ := {q | cdf μ q < 1}
  have hA : MeasurableSet A := measurableSet_lt (monotone_cdf μ).measurable measurable_const
  have hae_thr : ∀ᵐ ω ∂P, thresholdOrderStat X n k ω ∈ A := by
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, cdf μ (X j ω) < 1 := by
      refine ae_all_iff.mpr fun j ↦ ?_
      refine (ae_map_iff (hmeas j).aemeasurable hA).mp ?_
      rw [(hident j).map_eq]
      exact ae_cdf_lt_one_of_continuous_cdf hcont
    filter_upwards [hall] with ω hω
    rw [thresholdOrderStat_eq_orderStatistic X hkn ω, TauCeti.orderStatistic_def]
    exact hω _
  have hA_prob : (P.map (thresholdOrderStat X n k)).real A = 1 := by
    have hA_one : P (thresholdOrderStat X n k ⁻¹' A) = 1 := by
      rw [← prob_compl_eq_zero_iff (hA.preimage (measurable_thresholdOrderStat hmeas n k))]
      exact ae_iff.mp hae_thr
    rw [map_measureReal_apply (measurable_thresholdOrderStat hmeas n k) hA, measureReal_def,
      hA_one, ENNReal.toReal_one]
  ext S hS
  have hreal : (P.map Y).real S =
      ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map (sortTuple k)).real S := by
    rw [map_measureReal_apply hY_meas hS]
    let T : Set (ℝ × (Fin k → ℝ)) := {p : ℝ × (Fin k → ℝ) | (fun i ↦ g p.1 (p.2 i)) ∈ S}
    have hT : MeasurableSet T :=
      hS.preimage (measurable_pi_iff.mpr fun i ↦
        hg_meas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
    have hset_ae : (Y ⁻¹' S : Set Ω) =ᵐ[P]
        {ω | thresholdOrderStat X n k ω ∈ A ∧
          (thresholdOrderStat X n k ω, upperOrderStats X n k ω) ∈ T} := by
      filter_upwards [hae_thr] with ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, T]
      exact ⟨fun h ↦ ⟨hω, h⟩, fun h ↦ h.2⟩
    have hslice (q : ℝ) (hq : q ∈ A) :
        ((Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (sortTuple k)).real {v | (q, v) ∈ T} =
          ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map (sortTuple k)).real S := by
      simpa only [T, Set.mem_ofPred_eq] using
        measureReal_sortTuple_cond_Ioi_log_spacing hcont hq hS
    rw [measureReal_congr hset_ae,
      measureReal_threshold_and_upperOrderStats_mem_eq_integral hindep hident hmeas hkn hA
        Subset.rfl hT,
      setIntegral_congr_fun hA hslice, setIntegral_const, smul_eq_mul, hA_prob, one_mul]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- **Exact law of `logSurvivalSpacingStat`**: for i.i.d. real random variables `X` with continuous
common CDF `F₀ = cdf (P.map (X 0))` and `0 < k < n`, `logSurvivalSpacingStat F₀ X n k` has the law
of the sample mean `k⁻¹ * ∑ j : Fin k, E j` of `k` i.i.d. `expMeasure 1` variables. -/
theorem hasLaw_logSurvivalSpacingStat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    HasLaw (logSurvivalSpacingStat (cdf (P.map (X 0))) X n k)
      ((Measure.pi fun _ : Fin k ↦ expMeasure 1).map (fun z ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, z j)) P := by
  have hsp := hasLaw_upperLogSurvivalSpacings hindep hident hmeas hcont hkn
  let avg : (Fin k → ℝ) → ℝ := fun z ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, z j
  have havg_meas : Measurable avg :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  have hcomp_eq : avg ∘ sortTuple k = avg := by
    funext z
    simp only [Function.comp_apply, avg, sortTuple_apply, TauCeti.orderStatistic_def]
    rw [Equiv.sum_comp (Tuple.sort z) z]
  have hstat_eq : logSurvivalSpacingStat (cdf (P.map (X 0))) X n k =
      avg ∘ fun ω (i : Fin k) ↦
        -Real.log (1 - cdf (P.map (X 0)) (upperOrderStats X n k ω i)) +
          Real.log (1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)) := by
    funext ω
    exact logSurvivalSpacingStat_eq_inv_mul_sum _ X hk0 ω
  rw [hstat_eq]
  have hpush := (hasLaw_map havg_meas.aemeasurable).comp hsp
  rwa [Measure.map_map havg_meas (measurable_sortTuple k), hcomp_eq] at hpush

/-- **Exact Gamma law of `k * logSurvivalSpacingStat`**: for i.i.d. real random variables `X` with
continuous common CDF `F₀ = cdf (P.map (X 0))` and `0 < k < n`, the scaled log-survival spacing
statistic `(k : ℝ) * logSurvivalSpacingStat F₀ X n k` has law `gammaMeasure (k : ℝ) 1`. -/
theorem hasLaw_mul_logSurvivalSpacingStat_gammaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    HasLaw (fun ω ↦ (k : ℝ) * logSurvivalSpacingStat (cdf (P.map (X 0))) X n k ω)
      (gammaMeasure (k : ℝ) 1) P := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hlaw := hasLaw_logSurvivalSpacingStat hindep hident hmeas hcont hk0 hkn
  have hmul := (hasLaw_map (measurable_const_mul (k : ℝ)).aemeasurable).comp hlaw
  have havg_m : Measurable (fun z : Fin k → ℝ ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, z j) :=
    (measurable_const_mul (k : ℝ)⁻¹).comp
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  rw [Measure.map_map (measurable_const_mul (k : ℝ)) havg_m] at hmul
  have hfun : ((k : ℝ) * ·) ∘ (fun z : Fin k → ℝ ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, z j) =
      fun z ↦ ∑ j : Fin k, z j := by
    funext z
    simp [Function.comp_apply, ← mul_assoc, mul_inv_cancel₀ hk_ne]
  rw [hfun, map_sum_pi_expMeasure_eq_gammaMeasure hk0 one_pos] at hmul
  exact hmul

end RenyiSpacings

/-! ### 2. Finite-Sum Affine Stochastic Dominance -/

section StochasticDominance

/-- First-order stochastic dominance is preserved by sums of `k` i.i.d. draws: if `cdf ν ≤ cdf μ`
pointwise, then `cdf ((Measure.pi fun _ : Fin k ↦ ν).map sum)` is at most
`cdf ((Measure.pi fun _ : Fin k ↦ μ).map sum)`. -/
theorem cdf_map_sum_pi_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, cdf ν x ≤ cdf μ x) (k : ℕ) :
    ∀ x, cdf ((Measure.pi fun _ : Fin k ↦ ν).map (fun u ↦ ∑ i : Fin k, u i)) x ≤
      cdf ((Measure.pi fun _ : Fin k ↦ μ).map (fun u ↦ ∑ i : Fin k, u i)) x := by
  induction k with
  | zero =>
    intro x
    have h0 (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
        (Measure.pi fun _ : Fin 0 ↦ ρ).map (fun u : Fin 0 → ℝ ↦ ∑ i : Fin 0, u i) =
          Measure.dirac 0 := by
      simp [Measure.map_const]
    rw [h0 ν, h0 μ]
  | succ k ih =>
    have hsum_meas : Measurable (fun u : Fin k → ℝ ↦ ∑ i : Fin k, u i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    let _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin k ↦ μ).map (fun u ↦ ∑ i : Fin k, u i)) :=
      (Measure.isProbabilityMeasure_map_iff hsum_meas.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin k ↦ ν).map (fun u ↦ ∑ i : Fin k, u i)) :=
      (Measure.isProbabilityMeasure_map_iff hsum_meas.aemeasurable).mpr inferInstance
    intro x
    rw [map_sum_pi_succ k, map_sum_pi_succ k]
    exact Measure.cdf_conv_le_cdf_conv h ih x

/-- First-order stochastic dominance for nonnegatively scaled affine transforms of `k` i.i.d. sums:
if `cdf ν ≤ cdf μ` pointwise and `0 ≤ a`, then
`cdf ((Measure.pi fun _ : Fin k ↦ ν).map (fun u ↦ a * ∑ i, u i + b)) ≤
  cdf ((Measure.pi fun _ : Fin k ↦ μ).map (fun u ↦ a * ∑ i, u i + b))`. -/
theorem cdf_map_affine_sum_pi_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ x, cdf ν x ≤ cdf μ x) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (k : ℕ) :
    ∀ x, cdf ((Measure.pi fun _ : Fin k ↦ ν).map (fun u ↦ a * (∑ i : Fin k, u i) + b)) x ≤
      cdf ((Measure.pi fun _ : Fin k ↦ μ).map (fun u ↦ a * (∑ i : Fin k, u i) + b)) x := by
  have hsum_meas : Measurable (fun u : Fin k → ℝ ↦ ∑ i : Fin k, u i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have haff_meas : Measurable (fun t : ℝ ↦ a * t + b) := by fun_prop
  have haff_mono : Monotone (fun t : ℝ ↦ a * t + b) := fun s t hst ↦ by
    dsimp only; linarith [mul_le_mul_of_nonneg_left hst ha]
  let _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin k ↦ μ).map (fun u ↦ ∑ i : Fin k, u i)) :=
    (Measure.isProbabilityMeasure_map_iff hsum_meas.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin k ↦ ν).map (fun u ↦ ∑ i : Fin k, u i)) :=
    (Measure.isProbabilityMeasure_map_iff hsum_meas.aemeasurable).mpr inferInstance
  intro x
  have hcomp : (fun u : Fin k → ℝ ↦ a * (∑ i : Fin k, u i) + b) =
      (fun t : ℝ ↦ a * t + b) ∘ (fun u : Fin k → ℝ ↦ ∑ i : Fin k, u i) := rfl
  rw [hcomp, ← Measure.map_map haff_meas hsum_meas, ← Measure.map_map haff_meas hsum_meas]
  exact Measure.cdf_map_le_cdf_map_of_monotone haff_mono (cdf_map_sum_pi_le h k) x

end StochasticDominance

end ProbabilityTheory

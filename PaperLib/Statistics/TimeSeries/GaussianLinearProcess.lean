/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.TimeSeries.FunctionalDependence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
public import TauCeti.Probability.Moments.Variance

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stationary Causal Gaussian Linear Processes

This module constructs and analyzes stationary causal $L^2$ Gaussian linear processes
$$G_t(\omega) = \sum_{j = 0}^{\infty} a_j \omega_{t - j}$$
on the canonical two-sided i.i.d. standard Gaussian sequence space
`(ℤ → ℝ, stdGaussianSeqMeasure)` for **every** square-summable filter `a : ℕ → ℝ`
(`Summable (fun j : ℕ ↦ (a j) ^ 2)`), covering both short-memory and long-memory regimes
(such as $a_j = (j + 1)^{-\beta}$ for $1/2 < \beta \le 1$, where $\sum_j |a_j| = \infty$).

## Main declarations

* `ProbabilityTheory.stdGaussianSeqMeasure`: the two-sided i.i.d. standard Gaussian product
  measure `Measure.infinitePi (fun _ : ℤ ↦ gaussianReal 0 1)` on `ℤ → ℝ`.
* `ProbabilityTheory.linearPartialSum`: finite causal partial sum
  `∑ j ∈ Finset.range N, a j * ω (t - j)`.
* `ProbabilityTheory.gaussianLinearProcess`: pointwise `limUnder atTop` of `linearPartialSum`,
  which is genuinely `Measurable[innovationFiltration ℝ t]` and equals the a.s. and $L^2$ limit
  of `linearPartialSum a t N` whenever `∑' j, (a j) ^ 2 < ∞`.
* `ProbabilityTheory.gaussianLinearPast` and `ProbabilityTheory.gaussianLinearFuture`: exact
  orthogonal decomposition $G_{n + i} = \Pi_{n, i} + U_{n, i}$ into an $\mathcal{F}_n$-measurable
  past innovation part and a future innovation part independent of $\mathcal{F}_n$.
* `ProbabilityTheory.longMemoryFilter`: explicit non-vacuity witness $a_j = (j + 1)^{-3/4}$
  with square-summable but non-summable coefficients.
* `ProbabilityTheory.measurable_innovationFiltration_gaussianLinearProcess`,
  `ProbabilityTheory.ae_tendsto_linearPartialSum`,
  `ProbabilityTheory.tendsto_eLpNorm_linearPartialSum`: exact $\mathcal{F}_t$-measurability,
  almost-sure convergence (via martingale convergence), and $L^2$ convergence.
* `ProbabilityTheory.integral_gaussianLinearProcess_eq_zero`,
  `ProbabilityTheory.variance_gaussianLinearProcess_eq`,
  `ProbabilityTheory.covariance_gaussianLinearProcess_eq`: mean zero and exact autocovariance
  $\mathrm{Cov}(G_s, G_t) = \sum_{j : \mathbb{N}} a_j a_{j + |t - s|}$.
* `ProbabilityTheory.hasLaw_gaussianLinearProcess`,
  `ProbabilityTheory.hasLaw_fintype_gaussianLinearProcess`: univariate `gaussianReal` and general
  finite-dimensional `multivariateGaussian` laws.
* `ProbabilityTheory.gaussianLinearProcess_eq_past_add_future_ae`,
  `ProbabilityTheory.indepFun_past_future_gaussianLinear`,
  `ProbabilityTheory.hasLaw_fintype_gaussianLinearPast`,
  `ProbabilityTheory.hasLaw_fintype_gaussianLinearFuture`: exact past/future splitting,
  independence, and joint multivariate Gaussian laws.
* `ProbabilityTheory.summable_sq_longMemoryFilter`,
  `ProbabilityTheory.not_summable_longMemoryFilter`,
  `ProbabilityTheory.longMemoryFilter_nonvacuous_witness`: non-vacuity witnesses linking
  `GaussianLinearProcess` and `FunctionalDependence` in the genuine long-memory regime.

## References

* Percy S. Zhai, Maggie Cheng, Wei Biao Wu, *Valid and Efficient Split Conformal Regression for
  Time Series*, arXiv:2609.33866 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal NNReal BigOperators ProbabilityTheory InnerProductSpace Matrix

namespace ProbabilityTheory

section Definitions

/-- Canonical two-sided i.i.d. standard Gaussian sequence measure on `ℤ → ℝ`. -/
noncomputable def stdGaussianSeqMeasure : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1

/-- Definitional equality for `stdGaussianSeqMeasure`. -/
lemma stdGaussianSeqMeasure_def :
    stdGaussianSeqMeasure = Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1 := rfl

instance isProbabilityMeasure_stdGaussianSeqMeasure :
    IsProbabilityMeasure stdGaussianSeqMeasure := by
  rw [stdGaussianSeqMeasure_def]; infer_instance

/-- Finite causal linear partial sum $\sum_{j = 0}^{N - 1} a_j \omega_{t - j}$. -/
def linearPartialSum (a : ℕ → ℝ) (t : ℤ) (N : ℕ) (ω : ℤ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, a j * ω (t - (j : ℤ))

/-- Definitional equality for `linearPartialSum`. -/
lemma linearPartialSum_def (a : ℕ → ℝ) (t : ℤ) (N : ℕ) :
    linearPartialSum a t N = fun ω ↦ ∑ j ∈ Finset.range N, a j * ω (t - (j : ℤ)) := rfl

/-- Evaluation lemma for `linearPartialSum`. -/
@[simp, grind =]
lemma linearPartialSum_apply (a : ℕ → ℝ) (t : ℤ) (N : ℕ) (ω : ℤ → ℝ) :
    linearPartialSum a t N ω = ∑ j ∈ Finset.range N, a j * ω (t - (j : ℤ)) := rfl

/-- Stationary causal Gaussian linear process $G_t(\omega) = \lim_{N \to \infty}
\sum_{j = 0}^{N - 1} a_j \omega_{t - j}$ (taking value `0` on the null set of divergence). -/
noncomputable def gaussianLinearProcess (a : ℕ → ℝ) (t : ℤ) (ω : ℤ → ℝ) : ℝ :=
  limUnder atTop fun N ↦ linearPartialSum a t N ω

/-- Definitional equality for `gaussianLinearProcess`. -/
lemma gaussianLinearProcess_def (a : ℕ → ℝ) (t : ℤ) :
    gaussianLinearProcess a t = fun ω ↦ limUnder atTop fun N ↦ linearPartialSum a t N ω := rfl

/-- Evaluation lemma for `gaussianLinearProcess`. -/
@[simp, grind =]
lemma gaussianLinearProcess_apply (a : ℕ → ℝ) (t : ℤ) (ω : ℤ → ℝ) :
    gaussianLinearProcess a t ω = limUnder atTop fun N ↦ linearPartialSum a t N ω := rfl

end Definitions

section CoordBasics

private lemma measurePreserving_eval_stdGaussian (k : ℤ) :
    MeasurePreserving (fun ω : ℤ → ℝ ↦ ω k) stdGaussianSeqMeasure (gaussianReal 0 1) := by
  rw [stdGaussianSeqMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1) k

private lemma hasLaw_eval_stdGaussian (k : ℤ) :
    HasLaw (fun ω : ℤ → ℝ ↦ ω k) (gaussianReal 0 1) stdGaussianSeqMeasure where
  aemeasurable := (measurable_pi_apply k).aemeasurable
  map_eq := (measurePreserving_eval_stdGaussian k).map_eq

private lemma memLp_two_eval_stdGaussian (k : ℤ) :
    MemLp (fun ω : ℤ → ℝ ↦ ω k) 2 stdGaussianSeqMeasure :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_eval_stdGaussian k)

private lemma integral_eval_stdGaussian (k : ℤ) :
    ∫ ω, ω k ∂stdGaussianSeqMeasure = 0 := by
  rw [(hasLaw_eval_stdGaussian k).integral_eq, integral_id_gaussianReal]

private lemma integral_sq_eval_stdGaussian (k : ℤ) :
    ∫ ω, (ω k) ^ 2 ∂stdGaussianSeqMeasure = 1 := by
  have hvar : Var[fun ω : ℤ → ℝ ↦ ω k; stdGaussianSeqMeasure] = 1 := by
    rw [(hasLaw_eval_stdGaussian k).variance_eq, variance_id_gaussianReal]; simp
  rw [variance_eq_integral (measurable_pi_apply k).aemeasurable, integral_eval_stdGaussian] at hvar
  simpa using hvar

private lemma integral_mul_eval_stdGaussian {k l : ℤ} (hkl : k ≠ l) :
    ∫ ω, ω k * ω l ∂stdGaussianSeqMeasure = 0 := by
  have hind : IndepFun (fun ω : ℤ → ℝ ↦ ω k) (fun ω : ℤ → ℝ ↦ ω l) stdGaussianSeqMeasure :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ gaussianReal 0 1)).indepFun hkl
  rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply k).aestronglyMeasurable
    (measurable_pi_apply l).aestronglyMeasurable, integral_eval_stdGaussian, zero_mul]

private lemma memLp_two_linearPartialSum (a : ℕ → ℝ) (t : ℤ) (N : ℕ) :
    MemLp (linearPartialSum a t N) 2 stdGaussianSeqMeasure := by
  change MemLp (fun ω ↦ ∑ j ∈ Finset.range N, a j * ω (t - (j : ℤ))) 2 stdGaussianSeqMeasure
  have hsum : (fun ω : ℤ → ℝ ↦ ∑ j ∈ Finset.range N, a j * ω (t - (j : ℤ))) =
      ∑ j ∈ Finset.range N, fun ω ↦ a j * ω (t - (j : ℤ)) := by ext ω; simp
  rw [hsum]
  exact memLp_finsetSum' (Finset.range N) fun j _ ↦
    (memLp_two_eval_stdGaussian (t - (j : ℤ))).const_mul (a j)

private lemma integral_linearPartialSum (a : ℕ → ℝ) (t : ℤ) (N : ℕ) :
    ∫ ω, linearPartialSum a t N ω ∂stdGaussianSeqMeasure = 0 := by
  simp only [linearPartialSum_apply]
  rw [integral_finsetSum (Finset.range N) fun j _ ↦
    ((memLp_two_eval_stdGaussian (t - (j : ℤ))).const_mul (a j)).integrable one_le_two]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, integral_eval_stdGaussian, mul_zero]

private lemma integral_linearPartialSum_mul (a : ℕ → ℝ) (s t : ℤ) (M N : ℕ) :
    ∫ ω, linearPartialSum a s M ω * linearPartialSum a t N ω ∂stdGaussianSeqMeasure =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range N,
        if s - (j : ℤ) = t - (k : ℤ) then a j * a k else 0 := by
  have hint : ∀ j ∈ Finset.range M, ∀ k ∈ Finset.range N,
      Integrable (fun ω : ℤ → ℝ ↦ (a j * ω (s - (j : ℤ))) * (a k * ω (t - (k : ℤ))))
        stdGaussianSeqMeasure := fun _ _ _ _ ↦
    ((memLp_two_eval_stdGaussian _).const_mul _).integrable_mul
      ((memLp_two_eval_stdGaussian _).const_mul _)
  simp_rw [linearPartialSum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ hint j hj k hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k hk ↦ hint j hj k hk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun ω : ℤ → ℝ ↦ (a j * ω (s - (j : ℤ))) * (a k * ω (t - (k : ℤ)))) =
      fun ω ↦ (a j * a k) * (ω (s - (j : ℤ)) * ω (t - (k : ℤ))) by ext ω; ring,
    integral_const_mul]
  split_ifs with heq
  · rw [heq, show (fun ω : ℤ → ℝ ↦ ω (t - (k : ℤ)) * ω (t - (k : ℤ))) =
      fun ω ↦ (ω (t - (k : ℤ))) ^ 2 by ext ω; ring, integral_sq_eval_stdGaussian, mul_one]
  · rw [integral_mul_eval_stdGaussian heq, mul_zero]

private lemma integral_sq_linearPartialSum_sub (a : ℕ → ℝ) (t : ℤ) {M N : ℕ} (hMN : M ≤ N) :
    ∫ ω, (linearPartialSum a t N ω - linearPartialSum a t M ω) ^ 2 ∂stdGaussianSeqMeasure =
      ∑ j ∈ Finset.Ico M N, (a j) ^ 2 := by
  have hdiff : ∀ ω, linearPartialSum a t N ω - linearPartialSum a t M ω =
      ∑ j ∈ Finset.Ico M N, a j * ω (t - (j : ℤ)) := fun ω ↦ by
    simp only [linearPartialSum_apply]
    rw [← Finset.sum_range_add_sum_Ico _ hMN]; ring
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  have hint : ∀ j ∈ Finset.Ico M N, ∀ k ∈ Finset.Ico M N,
      Integrable (fun ω : ℤ → ℝ ↦ (a j * ω (t - (j : ℤ))) * (a k * ω (t - (k : ℤ))))
        stdGaussianSeqMeasure := fun _ _ _ _ ↦
    ((memLp_two_eval_stdGaussian _).const_mul _).integrable_mul
      ((memLp_two_eval_stdGaussian _).const_mul _)
  rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ hint j hj k hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k hk ↦ hint j hj k hk, Finset.sum_eq_single j]
  · rw [show (fun ω : ℤ → ℝ ↦ (a j * ω (t - (j : ℤ))) * (a j * ω (t - (j : ℤ)))) =
        fun ω ↦ (a j * a j) * (ω (t - (j : ℤ))) ^ 2 by ext ω; ring,
      integral_const_mul, integral_sq_eval_stdGaussian, mul_one]
  · intro k _ hkj
    rw [show (fun ω : ℤ → ℝ ↦ (a j * ω (t - (j : ℤ))) * (a k * ω (t - (k : ℤ)))) =
        fun ω ↦ (a j * a k) * (ω (t - (j : ℤ)) * ω (t - (k : ℤ))) by ext ω; ring,
      integral_const_mul, integral_mul_eval_stdGaussian (by omega), mul_zero]
  · intro h; exact (h hj).elim

private lemma integral_sq_eq_eLpNorm_toReal_sq' {f : (ℤ → ℝ) → ℝ}
    (hf : MemLp f 2 stdGaussianSeqMeasure) :
    ∫ ω, (f ω) ^ 2 ∂stdGaussianSeqMeasure = (eLpNorm f 2 stdGaussianSeqMeasure).toReal ^ 2 := by
  have h1 := Lp.integral_norm_sq_eq_norm_sq (hf.toLp f)
  rw [Lp.norm_toLp] at h1
  refine (integral_congr_ae ?_).trans h1
  filter_upwards [hf.coeFn_toLp] with ω hω
  simp [hω]

end CoordBasics

section ConvergenceAndMeasurability

/-- Exact $\mathcal{F}_t$-measurability of each finite partial sum `linearPartialSum a t N`. -/
theorem measurable_innovationFiltration_linearPartialSum (a : ℕ → ℝ) (t : ℤ) (N : ℕ) :
    Measurable[innovationFiltration ℝ t] (linearPartialSum a t N) :=
  Finset.measurable_sum (Finset.range N) fun _ _ ↦
    measurable_const.mul (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : ℤ → ℝ) ↦ ω i) (S := Set.Iic t) (Set.mem_Iic.mpr (by omega)))

/-- Exact $\mathcal{F}_t$-measurability of the causal Gaussian linear process
`gaussianLinearProcess a t`. -/
theorem measurable_innovationFiltration_gaussianLinearProcess (a : ℕ → ℝ) (t : ℤ) :
    Measurable[innovationFiltration ℝ t] (gaussianLinearProcess a t) := by
  let _ : MeasurableSpace (ℤ → ℝ) := innovationFiltration ℝ t
  exact (StronglyMeasurable.limUnder fun N ↦
    (measurable_innovationFiltration_linearPartialSum a t N).stronglyMeasurable).measurable

/-- Global measurability of `gaussianLinearProcess a t`. -/
theorem measurable_gaussianLinearProcess (a : ℕ → ℝ) (t : ℤ) :
    Measurable (gaussianLinearProcess a t) :=
  (measurable_innovationFiltration_gaussianLinearProcess a t).mono
    (innovationFiltration_le ℝ t) le_rfl

/-- **Almost-sure convergence of `linearPartialSum`.** For every square-summable filter
`a : ℕ → ℝ`, the partial sums $\sum_{j = 0}^{N - 1} a_j \omega_{t - j}$ form an $L^2$-bounded
martingale and converge almost surely to `gaussianLinearProcess a t`. -/
theorem ae_tendsto_linearPartialSum {a : ℕ → ℝ} (ha : Summable (fun j : ℕ ↦ (a j) ^ 2)) (t : ℤ) :
    ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun N ↦ linearPartialSum a t N ω) atTop (𝓝 (gaussianLinearProcess a t ω)) := by
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (ℤ → ℝ)) :=
    { seq := fun N ↦ TauCeti.Probability.blockSigma (fun i (ω : ℤ → ℝ) ↦ ω i)
        {i : ℤ | ∃ j : ℕ, j < N ∧ i = t - (j : ℤ)}
      mono' := fun _ _ hmn ↦ TauCeti.Probability.blockSigma_mono
        fun _ ⟨j, hj, hi⟩ ↦ ⟨j, lt_of_lt_of_le hj hmn, hi⟩
      le' := fun _ ↦ TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i }
  have hadapt : StronglyAdapted 𝒢 (linearPartialSum a t) := fun N ↦
    (Finset.measurable_sum (Finset.range N) fun j hj ↦ measurable_const.mul
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (ω : ℤ → ℝ) ↦ ω i)
        (S := {i : ℤ | ∃ k : ℕ, k < N ∧ i = t - (k : ℤ)})
        ⟨j, Finset.mem_range.mp hj, rfl⟩)).stronglyMeasurable
  have hmart : Martingale (linearPartialSum a t) 𝒢 stdGaussianSeqMeasure := by
    refine martingale_of_condExp_sub_eq_zero_nat hadapt
      (fun N ↦ (memLp_two_linearPartialSum a t N).integrable one_le_two) fun N ↦ ?_
    have hdiff : linearPartialSum a t (N + 1) - linearPartialSum a t N =
        fun ω ↦ a N * ω (t - (N : ℤ)) := by
      ext ω; simp [linearPartialSum_apply, Finset.sum_range_succ]
    rw [hdiff]
    have hdisj : Disjoint ({t - (N : ℤ)} : Set ℤ)
        {i : ℤ | ∃ j : ℕ, j < N ∧ i = t - (j : ℤ)} := by
      rw [Set.disjoint_left]; rintro i (rfl : i = t - (N : ℤ)) ⟨j, hj, hij⟩; omega
    have hind_σ : Indep
        (TauCeti.Probability.blockSigma (fun i (ω : ℤ → ℝ) ↦ ω i) {t - (N : ℤ)})
        (𝒢 N) stdGaussianSeqMeasure :=
      TauCeti.Probability.indep_blockSigma_of_disjoint
        (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1))
        (fun i ↦ measurable_pi_apply i) hdisj
    have hm1 : StronglyMeasurable[
        TauCeti.Probability.blockSigma (fun i (ω : ℤ → ℝ) ↦ ω i) {t - (N : ℤ)}]
        (fun ω : ℤ → ℝ ↦ a N * ω (t - (N : ℤ))) :=
      (measurable_const.mul (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (ω : ℤ → ℝ) ↦ ω i) (Set.mem_singleton _))).stronglyMeasurable
    have hce := condExp_indep_eq
      (TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i) (𝒢.le N) hm1 hind_σ
    refine hce.trans (ae_of_all _ fun _ ↦ ?_)
    rw [integral_const_mul, integral_eval_stdGaussian, mul_zero]; rfl
  let R : ℝ≥0 := ⟨Real.sqrt (∑' j : ℕ, (a j) ^ 2), Real.sqrt_nonneg _⟩
  have hbdd : ∀ N : ℕ, eLpNorm (linearPartialSum a t N) 1 stdGaussianSeqMeasure ≤ (R : ℝ≥0∞) :=
    fun N ↦ by
      have h12 : eLpNorm (linearPartialSum a t N) 1 stdGaussianSeqMeasure ≤
          eLpNorm (linearPartialSum a t N) 2 stdGaussianSeqMeasure :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      refine h12.trans ?_
      have hsq_eq : (eLpNorm (linearPartialSum a t N) 2 stdGaussianSeqMeasure).toReal ^ 2 =
          ∑ j ∈ Finset.range N, (a j) ^ 2 := by
        rw [← integral_sq_eq_eLpNorm_toReal_sq' (memLp_two_linearPartialSum a t N)]
        simpa [linearPartialSum_apply] using integral_sq_linearPartialSum_sub a t (Nat.zero_le N)
      have hle_tsum : (eLpNorm (linearPartialSum a t N) 2 stdGaussianSeqMeasure).toReal ^ 2 ≤
          ∑' j : ℕ, (a j) ^ 2 := by
        rw [hsq_eq]; exact ha.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
      have htoReal : (eLpNorm (linearPartialSum a t N) 2 stdGaussianSeqMeasure).toReal ≤ (R : ℝ) :=
        calc (eLpNorm (linearPartialSum a t N) 2 stdGaussianSeqMeasure).toReal
            = Real.sqrt ((eLpNorm (linearPartialSum a t N) 2 stdGaussianSeqMeasure).toReal ^ 2) :=
              (Real.sqrt_sq ENNReal.toReal_nonneg).symm
          _ ≤ Real.sqrt (∑' j : ℕ, (a j) ^ 2) := Real.sqrt_le_sqrt hle_tsum
      rw [← ENNReal.ofReal_toReal (memLp_two_linearPartialSum a t N).eLpNorm_ne_top,
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal htoReal
  have hbdd' : (⨆ N, eLpNorm (linearPartialSum a t N) 1 stdGaussianSeqMeasure) < ∞ :=
    (iSup_le hbdd).trans_lt ENNReal.coe_lt_top
  filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd hbdd'] with ω ⟨c, hc⟩
  rwa [gaussianLinearProcess_apply, hc.limUnder_eq]

/-- **$L^2$ convergence of `linearPartialSum`.** For every square-summable filter `a : ℕ → ℝ`,
`linearPartialSum a t N → gaussianLinearProcess a t` in $L^2(\text{stdGaussianSeqMeasure})$. -/
theorem tendsto_eLpNorm_linearPartialSum {a : ℕ → ℝ} (ha : Summable (fun j : ℕ ↦ (a j) ^ 2))
    (t : ℤ) :
    Tendsto (fun N ↦ eLpNorm (linearPartialSum a t N - gaussianLinearProcess a t) 2
      stdGaussianSeqMeasure) atTop (𝓝 0) := by
  have hcauchy : CauchySeq (fun N ↦ (memLp_two_linearPartialSum a t N).toLp
      (linearPartialSum a t N)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (a j) ^ 2) atTop
        (𝓝 (∑' j : ℕ, (a j) ^ 2)) := ha.hasSum.tendsto_sum_nat
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp htail.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_edist, Lp.edist_toLp_toLp]
    have hsub_mem : MemLp (linearPartialSum a t n - linearPartialSum a t m) 2
        stdGaussianSeqMeasure :=
      (memLp_two_linearPartialSum a t n).sub (memLp_two_linearPartialSum a t m)
    have hnorm_sq : (eLpNorm (linearPartialSum a t m - linearPartialSum a t n) 2
        stdGaussianSeqMeasure).toReal ^ 2 = ∑ j ∈ Finset.Ico m n, (a j) ^ 2 := by
      rw [show linearPartialSum a t m - linearPartialSum a t n =
          -(linearPartialSum a t n - linearPartialSum a t m) by ext ω; simp,
        eLpNorm_neg, ← integral_sq_eq_eLpNorm_toReal_sq' hsub_mem]
      simpa only [Pi.sub_apply] using integral_sq_linearPartialSum_sub a t hmn
    have hico_lt : ∑ j ∈ Finset.Ico m n, (a j) ^ 2 < ε ^ 2 := by
      have hdist := hN₀ n hn m hm
      rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hdist
      exact hdist
    have hlt_sq : (eLpNorm (linearPartialSum a t m - linearPartialSum a t n) 2
        stdGaussianSeqMeasure).toReal ^ 2 < ε ^ 2 := hnorm_sq.symm ▸ hico_lt
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (linearPartialSum a t m -
      linearPartialSum a t n) 2 stdGaussianSeqMeasure)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_eLp : Tendsto (fun N ↦ eLpNorm (linearPartialSum a t N - (L : (ℤ → ℝ) → ℝ)) 2
      stdGaussianSeqMeasure) atTop (𝓝 0) := by
    rw [tendsto_iff_edist_tendsto_0] at hL
    refine hL.congr fun N ↦ ?_
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae (((memLp_two_linearPartialSum a t N).coeFn_toLp).sub EventuallyEq.rfl)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hL_eLp).exists_seq_tendsto_ae
  have hL_eq : (L : (ℤ → ℝ) → ℝ) =ᵐ[stdGaussianSeqMeasure] gaussianLinearProcess a t := by
    filter_upwards [hφ_ae, ae_tendsto_linearPartialSum ha t] with ω h1 h2
    exact tendsto_nhds_unique h1 (h2.comp hφ_mono.tendsto_atTop)
  refine hL_eLp.congr fun N ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hL_eq)

/-- Every square-summable Gaussian linear process lies in $L^2(\text{stdGaussianSeqMeasure})$. -/
theorem memLp_two_gaussianLinearProcess {a : ℕ → ℝ} (ha : Summable (fun j : ℕ ↦ (a j) ^ 2))
    (t : ℤ) : MemLp (gaussianLinearProcess a t) 2 stdGaussianSeqMeasure := by
  obtain ⟨N, hN⟩ :=
    ENNReal.tendsto_atTop_zero.mp (tendsto_eLpNorm_linearPartialSum ha t) 1 zero_lt_one
  have hdiff : MemLp (linearPartialSum a t N - gaussianLinearProcess a t) 2 stdGaussianSeqMeasure :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (lt_of_le_of_lt (hN N le_rfl) ENNReal.one_lt_top)
  have heq : gaussianLinearProcess a t =
      linearPartialSum a t N - (linearPartialSum a t N - gaussianLinearProcess a t) := by
    ext ω; simp
  rw [heq]; exact (memLp_two_linearPartialSum a t N).sub hdiff

/-- Zero mean of the stationary causal Gaussian linear process. -/
theorem integral_gaussianLinearProcess_eq_zero {a : ℕ → ℝ}
    (ha : Summable (fun j : ℕ ↦ (a j) ^ 2)) (t : ℤ) :
    ∫ ω, gaussianLinearProcess a t ω ∂stdGaussianSeqMeasure = 0 := by
  have h1 : Tendsto (fun N ↦ eLpNorm (linearPartialSum a t N - gaussianLinearProcess a t) 1
      stdGaussianSeqMeasure) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_linearPartialSum ha t) (fun _ ↦ zero_le) fun _ ↦
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hint_lim : Tendsto (fun N ↦ ∫ ω, linearPartialSum a t N ω ∂stdGaussianSeqMeasure) atTop
      (𝓝 (∫ ω, gaussianLinearProcess a t ω ∂stdGaussianSeqMeasure)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1' : Tendsto (fun N ↦ (eLpNorm (linearPartialSum a t N - gaussianLinearProcess a t) 1
        stdGaussianSeqMeasure).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    filter_upwards [(Metric.tendsto_nhds.mp h1') ε hε] with N hN
    rw [Real.dist_eq, ← integral_sub
      ((memLp_two_linearPartialSum a t N).integrable one_le_two)
      ((memLp_two_gaussianLinearProcess ha t).integrable one_le_two)]
    have hsub := ((memLp_two_linearPartialSum a t N).sub
      (memLp_two_gaussianLinearProcess ha t)).integrable one_le_two
    have hnorm_le : |∫ ω, (linearPartialSum a t N ω - gaussianLinearProcess a t ω)
        ∂stdGaussianSeqMeasure| ≤
        (eLpNorm (linearPartialSum a t N - gaussianLinearProcess a t) 1
          stdGaussianSeqMeasure).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hsub.aestronglyMeasurable]
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        norm_integral_le_integral_norm
          (fun ω ↦ linearPartialSum a t N ω - gaussianLinearProcess a t ω)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hN
    exact hnorm_le.trans_lt hN
  have hconst : Tendsto (fun N ↦ ∫ ω, linearPartialSum a t N ω ∂stdGaussianSeqMeasure)
      atTop (𝓝 0) := by
    simpa only [integral_linearPartialSum] using (tendsto_const_nhds (x := (0 : ℝ)))
  exact tendsto_nhds_unique hint_lim hconst

/-- Exact covariance formula for a causal Gaussian linear process:
$$\mathrm{Cov}(G_s, G_t) = \sum_{j = 0}^{\infty} a_j \, a_{j + (t - s).toNat}$$
whenever $s \le t$. -/
theorem covariance_gaussianLinearProcess_eq_of_le {a : ℕ → ℝ}
    (ha : Summable (fun j : ℕ ↦ (a j) ^ 2)) {s t : ℤ} (hst : s ≤ t) :
    cov[gaussianLinearProcess a s, gaussianLinearProcess a t; stdGaussianSeqMeasure] =
      ∑' j : ℕ, a j * a (j + (t - s).toNat) := by
  let d : ℕ := (t - s).toNat
  have hLp_s : Tendsto (fun N ↦ (memLp_two_linearPartialSum a s N).toLp
      (linearPartialSum a s N)) atTop
      (𝓝 ((memLp_two_gaussianLinearProcess ha s).toLp (gaussianLinearProcess a s))) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using tendsto_eLpNorm_linearPartialSum ha s
  have hLp_t : Tendsto (fun N ↦ (memLp_two_linearPartialSum a t (N + d)).toLp
      (linearPartialSum a t (N + d))) atTop
      (𝓝 ((memLp_two_gaussianLinearProcess ha t).toLp (gaussianLinearProcess a t))) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp, Function.comp_def] using
      (tendsto_eLpNorm_linearPartialSum ha t).comp (tendsto_add_atTop_nat d)
  have hinner_lim : Tendsto (fun N ↦ ∫ ω, linearPartialSum a s N ω *
      linearPartialSum a t (N + d) ω ∂stdGaussianSeqMeasure) atTop
      (𝓝 (∫ ω, gaussianLinearProcess a s ω *
        gaussianLinearProcess a t ω ∂stdGaussianSeqMeasure)) := by
    have hinner_eq : ∀ N, inner ℝ ((memLp_two_linearPartialSum a s N).toLp
        (linearPartialSum a s N))
        ((memLp_two_linearPartialSum a t (N + d)).toLp (linearPartialSum a t (N + d))) =
        ∫ ω, linearPartialSum a s N ω * linearPartialSum a t (N + d) ω ∂stdGaussianSeqMeasure :=
      fun N ↦ by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(memLp_two_linearPartialSum a s N).coeFn_toLp,
          (memLp_two_linearPartialSum a t (N + d)).coeFn_toLp] with ω h1 h2
        simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
    have hinner_lim' : inner ℝ
        ((memLp_two_gaussianLinearProcess ha s).toLp (gaussianLinearProcess a s))
        ((memLp_two_gaussianLinearProcess ha t).toLp (gaussianLinearProcess a t)) =
        ∫ ω, gaussianLinearProcess a s ω * gaussianLinearProcess a t ω ∂stdGaussianSeqMeasure := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_two_gaussianLinearProcess ha s).coeFn_toLp,
        (memLp_two_gaussianLinearProcess ha t).coeFn_toLp] with ω h1 h2
      simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
    simpa only [hinner_eq, hinner_lim'] using Filter.Tendsto.inner (𝕜 := ℝ) hLp_s hLp_t
  have hsum_eq : ∀ N, ∫ ω, linearPartialSum a s N ω * linearPartialSum a t (N + d) ω
      ∂stdGaussianSeqMeasure = ∑ j ∈ Finset.range N, a j * a (j + d) := fun N ↦ by
    rw [integral_linearPartialSum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [Finset.sum_eq_single (j + d)]
    · simp [show s - (j : ℤ) = t - ((j + d : ℕ) : ℤ) by omega]
    · intro k _ hkd
      simp [show s - (j : ℤ) ≠ t - (k : ℤ) by omega]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  have hsummable : Summable (fun j : ℕ ↦ a j * a (j + d)) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ ↦ (a j) ^ 2 + (a (j + d)) ^ 2)
      (ha.add ((summable_nat_add_iff d).mpr ha)) fun j ↦ ?_
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|a j| - |a (j + d)|), sq_abs (a j), sq_abs (a (j + d)),
      abs_mul (a j) (a (j + d))]
  have hcov_eq_int : cov[gaussianLinearProcess a s, gaussianLinearProcess a t;
      stdGaussianSeqMeasure] =
      ∫ ω, gaussianLinearProcess a s ω * gaussianLinearProcess a t ω ∂stdGaussianSeqMeasure := by
    rw [covariance_eq_sub (memLp_two_gaussianLinearProcess ha s)
      (memLp_two_gaussianLinearProcess ha t),
      integral_gaussianLinearProcess_eq_zero ha s, zero_mul, sub_zero]
    rfl
  rw [hcov_eq_int]
  exact tendsto_nhds_unique (by simpa only [hsum_eq] using hinner_lim)
    hsummable.hasSum.tendsto_sum_nat

/-- Symmetric covariance formula for a causal Gaussian linear process at arbitrary indices
`s, t`. -/
theorem covariance_gaussianLinearProcess_eq {a : ℕ → ℝ} (ha : Summable (fun j : ℕ ↦ (a j) ^ 2))
    (s t : ℤ) :
    cov[gaussianLinearProcess a s, gaussianLinearProcess a t; stdGaussianSeqMeasure] =
      ∑' j : ℕ, a j * a (j + (t - s).natAbs) := by
  rcases le_total s t with hst | hts
  · have hnat : (t - s).natAbs = (t - s).toNat := by omega
    rw [hnat]; exact covariance_gaussianLinearProcess_eq_of_le ha hst
  · rw [covariance_comm]
    have hnat : (t - s).natAbs = (s - t).toNat := by omega
    rw [hnat]; exact covariance_gaussianLinearProcess_eq_of_le ha hts

/-- Exact variance of a causal Gaussian linear process:
$\mathrm{Var}(G_t) = \sum_{j = 0}^\infty a_j^2$. -/
theorem variance_gaussianLinearProcess_eq {a : ℕ → ℝ} (ha : Summable (fun j : ℕ ↦ (a j) ^ 2))
    (t : ℤ) :
    Var[gaussianLinearProcess a t; stdGaussianSeqMeasure] = ∑' j : ℕ, (a j) ^ 2 := by
  rw [← covariance_self (measurable_gaussianLinearProcess a t).aemeasurable,
    covariance_gaussianLinearProcess_eq_of_le ha le_rfl]
  simp [sq]

end ConvergenceAndMeasurability

section GaussianLaws

/-- Helper: characteristic function of any finite linear combination of independent standard
Gaussian coordinates `ω k`. -/
private lemma charFun_linearComb_eval {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (idx : ι → ℤ) (hidx : Set.InjOn idx s) (u : ℝ) :
    charFun (stdGaussianSeqMeasure.map fun ω ↦ ∑ i ∈ s, c i * ω (idx i)) u =
      Complex.exp (-(u ^ 2 * (∑ i ∈ s, (c i) ^ 2) / 2 : ℝ)) := by
  have hind : iIndepFun (fun i : s ↦ fun ω : ℤ → ℝ ↦ c i.val * ω (idx i.val))
      stdGaussianSeqMeasure := by
    have hi : iIndepFun (fun i : s ↦ fun ω : ℤ → ℝ ↦ ω (idx i.val)) stdGaussianSeqMeasure :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1)).precomp
        fun i j hij ↦ Subtype.ext (hidx i.property j.property hij)
    exact hi.comp (fun i x ↦ c i.val * x) fun _ ↦ measurable_const.mul measurable_id
  have hsum_eq : (fun ω : ℤ → ℝ ↦ ∑ i ∈ s, c i * ω (idx i)) =
      fun ω ↦ ∑ i : s, c i.val * ω (idx i.val) := by
    ext ω; exact (Finset.sum_attach s fun i ↦ c i * ω (idx i)).symm
  rw [hsum_eq, (hind.restrict Finset.univ).charFun_map_fun_finsetSum_eq_prod
    (fun i _ ↦ (measurable_const.mul (measurable_pi_apply (idx i.val))).aemeasurable)]
  have hterm : ∀ i : s, charFun (stdGaussianSeqMeasure.map fun ω ↦ c i.val * ω (idx i.val)) u =
      Complex.exp (-(u ^ 2 * (c i.val) ^ 2 / 2 : ℝ)) := fun i ↦ by
    rw [charFun_map_mul_comp (measurable_pi_apply (idx i.val)).aemeasurable,
      (measurePreserving_eval_stdGaussian (idx i.val)).map_eq, charFun_gaussianReal]
    push_cast; congr 1; ring
  rw [Finset.prod_apply, Finset.prod_congr rfl fun i _ ↦ hterm i, ← Complex.exp_sum]
  congr 1
  have hreal_eq : ∑ i : s, -(u ^ 2 * (c i.val) ^ 2 / 2) = -(u ^ 2 * (∑ i ∈ s, (c i) ^ 2) / 2) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_coe_sort s fun i ↦ (c i) ^ 2]
  have hcx := congrArg Complex.ofReal hreal_eq
  rw [Complex.ofReal_sum] at hcx
  simpa only [Complex.ofReal_neg] using hcx

/-- Helper: Lipschitz bound `‖exp (x * I) - exp (y * I)‖ ≤ |x - y|` on the unit circle. -/
private lemma norm_exp_ofReal_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp (x * I) - Complex.exp (y * I)‖ ≤ |x - y| := by
  have hexp : Complex.exp (y * I) * Complex.exp (I * ((x - y : ℝ) : ℂ)) =
      Complex.exp (x * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hfac : Complex.exp (x * I) - Complex.exp (y * I) =
      Complex.exp (y * I) * (Complex.exp (I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, hexp]
  rw [hfac, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
  have hsin : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
  linarith

/-- Helper: characteristic functions converge under $L^2$ convergence of real random variables. -/
private lemma tendsto_charFun_of_tendsto_eLpNorm {X : ℕ → (ℤ → ℝ) → ℝ} {Y : (ℤ → ℝ) → ℝ}
    (hX : ∀ N, MemLp (X N) 2 stdGaussianSeqMeasure) (hY : MemLp Y 2 stdGaussianSeqMeasure)
    (hconv : Tendsto (fun N ↦ eLpNorm (X N - Y) 2 stdGaussianSeqMeasure) atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun N ↦ charFun (stdGaussianSeqMeasure.map (X N)) u) atTop
      (𝓝 (charFun (stdGaussianSeqMeasure.map Y) u)) := by
  have hchar_eq : ∀ (f : (ℤ → ℝ) → ℝ), AEMeasurable f stdGaussianSeqMeasure →
      charFun (stdGaussianSeqMeasure.map f) u =
        ∫ ω, Complex.exp ((u * f ω : ℝ) * I) ∂stdGaussianSeqMeasure := fun f hf ↦ by
    rw [charFun_apply_real, integral_map hf
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((u : ℂ) * (x : ℂ) * I)).aestronglyMeasurable]
    congr 1; ext ω; push_cast; rfl
  rw [hchar_eq Y hY.aemeasurable]
  simp_rw [fun N ↦ hchar_eq (X N) (hX N).aemeasurable]
  have h1 : Tendsto (fun N ↦ (eLpNorm (X N - Y) 1 stdGaussianSeqMeasure).toReal) atTop (𝓝 0) := by
    have h1_enn : Tendsto (fun N ↦ eLpNorm (X N - Y) 1 stdGaussianSeqMeasure) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ ↦ zero_le) fun _ ↦
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1_enn
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hscale : Tendsto (fun N ↦ |u| * (eLpNorm (X N - Y) 1 stdGaussianSeqMeasure).toReal)
      atTop (𝓝 0) := by simpa using h1.const_mul |u|
  filter_upwards [(Metric.tendsto_nhds.mp hscale) ε hε] with N hN
  rw [dist_eq_norm]
  have hint_exp : ∀ (f : (ℤ → ℝ) → ℝ), AEMeasurable f stdGaussianSeqMeasure →
      Integrable (fun ω ↦ Complex.exp ((u * f ω : ℝ) * I)) stdGaussianSeqMeasure := fun f hf ↦
    Integrable.of_bound
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((u * x : ℝ) * I)).measurable.comp_aemeasurable hf).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [← integral_sub (hint_exp (X N) (hX N).aemeasurable) (hint_exp Y hY.aemeasurable)]
  have hpt : ∀ ω, ‖Complex.exp ((u * X N ω : ℝ) * I) - Complex.exp ((u * Y ω : ℝ) * I)‖ ≤
      |u| * ‖X N ω - Y ω‖ := fun ω ↦ by
    have hlip := norm_exp_ofReal_mul_I_sub_le (u * X N ω) (u * Y ω)
    simpa [← mul_sub, abs_mul, Real.norm_eq_abs] using hlip
  have hsub_int := ((hX N).sub hY).integrable one_le_two
  have hle : ‖∫ ω, (Complex.exp ((u * X N ω : ℝ) * I) - Complex.exp ((u * Y ω : ℝ) * I))
      ∂stdGaussianSeqMeasure‖ ≤ |u| * (eLpNorm (X N - Y) 1 stdGaussianSeqMeasure).toReal :=
    calc ‖∫ ω, (Complex.exp ((u * X N ω : ℝ) * I) - Complex.exp ((u * Y ω : ℝ) * I))
            ∂stdGaussianSeqMeasure‖
        ≤ ∫ ω, ‖Complex.exp ((u * X N ω : ℝ) * I) - Complex.exp ((u * Y ω : ℝ) * I)‖
            ∂stdGaussianSeqMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |u| * ‖X N ω - Y ω‖ ∂stdGaussianSeqMeasure :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hsub_int.norm.const_mul |u|) (ae_of_all _ hpt)
      _ = |u| * ∫ ω, ‖(X N - Y) ω‖ ∂stdGaussianSeqMeasure := integral_const_mul _ _
      _ = |u| * (eLpNorm (X N - Y) 1 stdGaussianSeqMeasure).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
            ← integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg u) ENNReal.toReal_nonneg)] at hN
  exact hle.trans_lt hN

/-- **Univariate Gaussian law of a causal Gaussian linear process.** For any square-summable
filter `a`, $G_t \sim \mathcal{N}(0, \sum_{j = 0}^\infty a_j^2)$. -/
theorem hasLaw_gaussianLinearProcess {a : ℕ → ℝ} (ha : Summable (fun j : ℕ ↦ (a j) ^ 2)) (t : ℤ) :
    HasLaw (gaussianLinearProcess a t)
      (gaussianReal 0 ⟨∑' j : ℕ, (a j) ^ 2, tsum_nonneg fun _ ↦ sq_nonneg _⟩)
      stdGaussianSeqMeasure where
  aemeasurable := (measurable_gaussianLinearProcess a t).aemeasurable
  map_eq := by
    let v : ℝ≥0 := ⟨∑' j : ℕ, (a j) ^ 2, tsum_nonneg fun _ ↦ sq_nonneg _⟩
    have : IsProbabilityMeasure (stdGaussianSeqMeasure.map (gaussianLinearProcess a t)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_gaussianLinearProcess a t).aemeasurable).mpr
        inferInstance
    refine Measure.ext_of_charFun (ν := gaussianReal 0 v) (funext fun u ↦ ?_)
    have hlim1 := tendsto_charFun_of_tendsto_eLpNorm (memLp_two_linearPartialSum a t)
      (memLp_two_gaussianLinearProcess ha t) (tendsto_eLpNorm_linearPartialSum ha t) u
    have hcharN : ∀ N, charFun (stdGaussianSeqMeasure.map (linearPartialSum a t N)) u =
        Complex.exp (-(u ^ 2 * (∑ j ∈ Finset.range N, (a j) ^ 2) / 2 : ℝ)) := fun N ↦
      charFun_linearComb_eval (Finset.range N) a (fun j ↦ t - (j : ℤ))
        (fun _ _ _ _ h ↦ by dsimp at h; omega) u
    have hlim2 : Tendsto (fun N ↦ charFun (stdGaussianSeqMeasure.map (linearPartialSum a t N)) u)
        atTop (𝓝 (charFun (gaussianReal 0 v) u)) := by
      simp_rw [hcharN]
      have hreal : Tendsto (fun N ↦ -(u ^ 2 * (∑ j ∈ Finset.range N, (a j) ^ 2) / 2)) atTop
          (𝓝 (-(u ^ 2 * (∑' j : ℕ, (a j) ^ 2) / 2))) :=
        ((ha.hasSum.tendsto_sum_nat.const_mul (u ^ 2)).div_const 2).neg
      have hcx : Tendsto
          (fun N ↦ Complex.exp (-(u ^ 2 * (∑ j ∈ Finset.range N, (a j) ^ 2) / 2 : ℝ)))
          atTop (𝓝 (Complex.exp (-(u ^ 2 * (∑' j : ℕ, (a j) ^ 2) / 2 : ℝ)))) := by
        simpa [Function.comp_def] using
          (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp hreal
      convert hcx using 1
      rw [charFun_gaussianReal]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      congr 1
      rw [show (v : ℝ) = ∑' j : ℕ, (a j) ^ 2 from rfl]
      ring
    exact tendsto_nhds_unique hlim1 hlim2

/-- **General finite-dimensional multivariate Gaussian law.** For any finite index type `ι`,
time indices `τ : ι → ℤ`, and square-summable filters `a : ι → ℕ → ℝ`, the random vector
$\omega \mapsto (G^{(i)}_{\tau(i)}(\omega))_{i \in \iota}$ in `EuclideanSpace ℝ ι` has law
`multivariateGaussian 0 Σ` where
$\Sigma_{i, k} = \mathrm{Cov}(G^{(i)}_{\tau(i)}, G^{(k)}_{\tau(k)})$. -/
theorem hasLaw_fintype_gaussianLinearProcess_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℕ → ℝ) (ha : ∀ i, Summable (fun j : ℕ ↦ (a i j) ^ 2)) (τ : ι → ℤ) :
    HasLaw
      (fun ω : ℤ → ℝ ↦ WithLp.toLp 2 (fun i : ι ↦ gaussianLinearProcess (a i) (τ i) ω))
      (multivariateGaussian 0 (Matrix.of fun i k : ι ↦
        cov[gaussianLinearProcess (a i) (τ i), gaussianLinearProcess (a k) (τ k);
          stdGaussianSeqMeasure]))
      stdGaussianSeqMeasure := by
  let V : (ℤ → ℝ) → EuclideanSpace ℝ ι :=
    fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ gaussianLinearProcess (a i) (τ i) ω)
  let S : Matrix ι ι ℝ := Matrix.of fun i k : ι ↦
    cov[gaussianLinearProcess (a i) (τ i), gaussianLinearProcess (a k) (τ k);
      stdGaussianSeqMeasure]
  have hV_meas : Measurable V :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i ↦ measurable_gaussianLinearProcess (a i) (τ i))
  have hV_mem : MemLp V 2 stdGaussianSeqMeasure := by
    have hmem_pi : MemLp (fun ω i ↦ gaussianLinearProcess (a i) (τ i) ω) 2 stdGaussianSeqMeasure :=
      memLp_pi_iff.mpr fun i ↦ memLp_two_gaussianLinearProcess (ha i) (τ i)
    exact ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap).comp_memLp' hmem_pi
  have : IsProbabilityMeasure (stdGaussianSeqMeasure.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV_meas.aemeasurable).mpr inferInstance
  have hS_psd : S.PosSemidef := by
    have hcov_eq : S = TauCeti.covMatrix (stdGaussianSeqMeasure.map V) := by
      ext i k
      rw [TauCeti.covMatrix_apply]
      have hcoord : ∀ j : ι, (fun y : EuclideanSpace ℝ ι ↦ y j) ∘ V =
          gaussianLinearProcess (a j) (τ j) := fun _ ↦ rfl
      have hcm := covariance_map (μ := stdGaussianSeqMeasure) (Z := V)
        (X := fun y : EuclideanSpace ℝ ι ↦ y i) (Y := fun y : EuclideanSpace ℝ ι ↦ y k)
        (EuclideanSpace.proj i).continuous.aestronglyMeasurable
        (EuclideanSpace.proj k).continuous.aestronglyMeasurable
        hV_meas.aemeasurable
      rw [hcm, hcoord i, hcoord k]; rfl
    rw [hcov_eq]
    have hmap_mem : MemLp id 2 (stdGaussianSeqMeasure.map V) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hV_meas.aemeasurable).mpr hV_mem
    exact TauCeti.posSemidef_covMatrix (stdGaussianSeqMeasure.map V) hmap_mem
  refine ⟨hV_meas.aemeasurable, Measure.ext_of_charFun (funext fun x ↦ ?_)⟩
  rw [charFun_multivariateGaussian hS_psd]
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub]
  have hchar_inner : charFun (stdGaussianSeqMeasure.map V) x =
      charFun (stdGaussianSeqMeasure.map fun ω ↦ ∑ i : ι, x i * gaussianLinearProcess (a i) (τ i) ω)
        1 := by
    have hmeasY : Measurable (fun ω : ℤ → ℝ ↦ ∑ i : ι, x i * gaussianLinearProcess (a i) (τ i) ω) :=
      Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (measurable_gaussianLinearProcess (a i) (τ i))
    rw [charFun_apply, charFun_apply_real,
      integral_map hV_meas.aemeasurable
        (by fun_prop : Continuous fun y : EuclideanSpace ℝ ι ↦
          Complex.exp ((⟪y, x⟫_ℝ : ℂ) * I)).aestronglyMeasurable,
      integral_map hmeasY.aemeasurable
        (by fun_prop : Continuous fun r : ℝ ↦
          Complex.exp (((1 : ℝ) : ℂ) * (r : ℂ) * I)).aestronglyMeasurable]
    congr 1; ext ω; congr 1
    simp [V, PiLp.inner_apply, mul_comm]
  rw [hchar_inner]
  let YN : ℕ → (ℤ → ℝ) → ℝ := fun N ω ↦ ∑ i : ι, x i * linearPartialSum (a i) (τ i) N ω
  let Y : (ℤ → ℝ) → ℝ := fun ω ↦ ∑ i : ι, x i * gaussianLinearProcess (a i) (τ i) ω
  have hYN_mem : ∀ N, MemLp (YN N) 2 stdGaussianSeqMeasure := fun N ↦ by
    have : YN N = ∑ i : ι, fun ω ↦ x i * linearPartialSum (a i) (τ i) N ω := by ext ω; simp [YN]
    rw [this]; exact memLp_finsetSum' Finset.univ fun i _ ↦
      (memLp_two_linearPartialSum (a i) (τ i) N).const_mul (x i)
  have hY_mem : MemLp Y 2 stdGaussianSeqMeasure := by
    have : Y = ∑ i : ι, fun ω ↦ x i * gaussianLinearProcess (a i) (τ i) ω := by ext ω; simp [Y]
    rw [this]; exact memLp_finsetSum' Finset.univ fun i _ ↦
      (memLp_two_gaussianLinearProcess (ha i) (τ i)).const_mul (x i)
  have hY_conv : Tendsto (fun N ↦ eLpNorm (YN N - Y) 2 stdGaussianSeqMeasure) atTop (𝓝 0) := by
    have hterm_lim : ∀ i : ι, Tendsto (fun N ↦ ENNReal.ofReal |x i| *
        eLpNorm (linearPartialSum (a i) (τ i) N - gaussianLinearProcess (a i) (τ i)) 2
          stdGaussianSeqMeasure) atTop (𝓝 0) := fun i ↦ by
      simpa [mul_comm] using ENNReal.Tendsto.const_mul
        (tendsto_eLpNorm_linearPartialSum (ha i) (τ i)) (Or.inr ENNReal.ofReal_ne_top)
    have hsum_lim : Tendsto (fun N ↦ ∑ i : ι, ENNReal.ofReal |x i| *
        eLpNorm (linearPartialSum (a i) (τ i) N - gaussianLinearProcess (a i) (τ i)) 2
          stdGaussianSeqMeasure) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ fun i _ ↦ hterm_lim i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) fun N ↦ ?_
    have hsub : YN N - Y = ∑ i : ι, fun ω ↦ x i *
        (linearPartialSum (a i) (τ i) N - gaussianLinearProcess (a i) (τ i)) ω := by
      ext ω; simp [YN, Y, ← Finset.sum_sub_distrib, mul_sub]
    rw [hsub]
    calc eLpNorm (∑ i : ι, fun ω ↦ x i *
            (linearPartialSum (a i) (τ i) N - gaussianLinearProcess (a i) (τ i)) ω) 2
            stdGaussianSeqMeasure
        ≤ ∑ i : ι, eLpNorm (fun ω ↦ x i *
            (linearPartialSum (a i) (τ i) N - gaussianLinearProcess (a i) (τ i)) ω) 2
            stdGaussianSeqMeasure := eLpNorm_sum_le one_le_two
      _ = ∑ i : ι, ENNReal.ofReal |x i| *
            eLpNorm (linearPartialSum (a i) (τ i) N - gaussianLinearProcess (a i) (τ i)) 2
              stdGaussianSeqMeasure := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change eLpNorm (x i • (linearPartialSum (a i) (τ i) N -
            gaussianLinearProcess (a i) (τ i))) 2 stdGaussianSeqMeasure = _
          rw [eLpNorm_const_smul, eNorm_eq_ofReal_abs]
  have hchar_lim := tendsto_charFun_of_tendsto_eLpNorm hYN_mem hY_mem hY_conv 1
  have hchar_YN : ∀ N, charFun (stdGaussianSeqMeasure.map (YN N)) 1 =
      Complex.exp (-(Var[YN N; stdGaussianSeqMeasure] / 2 : ℝ)) := fun N ↦ by
    let K : Finset ℤ := Finset.univ.biUnion fun i : ι ↦
      (Finset.range N).image fun j : ℕ ↦ τ i - (j : ℤ)
    let c : ℤ → ℝ := fun k ↦ ∑ i : ι,
      if 0 ≤ τ i - k ∧ (τ i - k).toNat < N then x i * a i (τ i - k).toNat else 0
    have hYN_eq : YN N = fun ω ↦ ∑ k ∈ K, c k * ω k := by
      ext ω
      simp only [YN, linearPartialSum_apply, c, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hite : ∀ k : ℤ, (if 0 ≤ τ i - k ∧ (τ i - k).toNat < N then
            x i * a i (τ i - k).toNat else 0) * ω k =
          if 0 ≤ τ i - k ∧ (τ i - k).toNat < N then
            x i * a i (τ i - k).toNat * ω k else 0 := fun k ↦ by split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_filter]
      refine (Finset.sum_nbij' (fun j ↦ τ i - (j : ℤ)) (fun k ↦ (τ i - k).toNat)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩, by have := Finset.mem_range.mp hj; omega⟩)
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2.2)
        (fun j _ ↦ by omega)
        (fun k hk ↦ by have := (Finset.mem_filter.mp hk).2.1; omega)
        (fun j _ ↦ by simp only [sub_sub_cancel, Int.toNat_natCast]; ring))
    have hvar_eq : Var[YN N; stdGaussianSeqMeasure] = ∑ k ∈ K, (c k) ^ 2 := by
      have hmeasK : Measurable (fun ω : ℤ → ℝ ↦ ∑ k ∈ K, c k * ω k) :=
        Finset.measurable_sum K fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
      rw [hYN_eq, variance_eq_integral hmeasK.aemeasurable]
      have hmean : ∫ ω, ∑ k ∈ K, c k * ω k ∂stdGaussianSeqMeasure = 0 := by
        rw [integral_finsetSum K fun k _ ↦
          ((memLp_two_eval_stdGaussian k).const_mul _).integrable one_le_two]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [integral_const_mul, integral_eval_stdGaussian, mul_zero]
      simp_rw [hmean, sub_zero, sq, Finset.sum_mul, Finset.mul_sum]
      have hint : ∀ k ∈ K, ∀ l ∈ K, Integrable (fun ω : ℤ → ℝ ↦ (c k * ω k) * (c l * ω l))
          stdGaussianSeqMeasure := fun _ _ _ _ ↦
        ((memLp_two_eval_stdGaussian _).const_mul _).integrable_mul
          ((memLp_two_eval_stdGaussian _).const_mul _)
      rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦ hint k hk l hl]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_finsetSum _ fun l hl ↦ hint k hk l hl, Finset.sum_eq_single k]
      · rw [show (fun ω : ℤ → ℝ ↦ (c k * ω k) * (c k * ω k)) =
            fun ω ↦ (c k * c k) * (ω k) ^ 2 by ext ω; ring,
          integral_const_mul, integral_sq_eval_stdGaussian, mul_one]
      · intro l _ hlk
        rw [show (fun ω : ℤ → ℝ ↦ (c k * ω k) * (c l * ω l)) =
            fun ω ↦ (c k * c l) * (ω k * ω l) by ext ω; ring,
          integral_const_mul, integral_mul_eval_stdGaussian hlk.symm, mul_zero]
      · intro h; exact (h hk).elim
    rw [hvar_eq, hYN_eq]
    simpa only [id_eq, one_pow, one_mul] using
      charFun_linearComb_eval K c id (fun _ _ _ _ h ↦ h) 1
  have hvar_lim : Tendsto (fun N ↦ Var[YN N; stdGaussianSeqMeasure]) atTop
      (𝓝 (Var[Y; stdGaussianSeqMeasure])) :=
    tendsto_variance_of_tendsto_eLpNorm_sub hY_mem hYN_mem hY_conv
  have hvar_Y : Var[Y; stdGaussianSeqMeasure] = x ⬝ᵥ S *ᵥ x := by
    have hsumY : Y = fun ω ↦ ∑ i : ι, x i * gaussianLinearProcess (a i) (τ i) ω := rfl
    rw [hsumY, variance_fun_sum fun i ↦ (memLp_two_gaussianLinearProcess (ha i) (τ i)).const_mul _]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    simp only [S, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hchar_lim2 : Tendsto (fun N ↦ charFun (stdGaussianSeqMeasure.map (YN N)) 1) atTop
      (𝓝 (Complex.exp (-(↑(x ⬝ᵥ S *ᵥ x) / 2)))) := by
    simp_rw [hchar_YN]
    have hreal : Tendsto (fun N ↦ -(Var[YN N; stdGaussianSeqMeasure] / 2)) atTop
        (𝓝 (-(x ⬝ᵥ S *ᵥ x / 2))) := by
      simpa [hvar_Y] using (hvar_lim.div_const 2).neg
    have hcx : Tendsto (fun N ↦ Complex.exp (-(Var[YN N; stdGaussianSeqMeasure] / 2 : ℝ)))
        atTop (𝓝 (Complex.exp (-(x ⬝ᵥ S *ᵥ x / 2 : ℝ)))) := by
      simpa [Function.comp_def] using
        (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp hreal
    simpa only [ofReal_neg, ofReal_div, ofReal_ofNat] using hcx
  exact tendsto_nhds_unique hchar_lim hchar_lim2

/-- **Finite-dimensional multivariate Gaussian law for a single filter `a`.** For any finite index
type `ι` and times `τ : ι → ℤ`, the vector `(G_{τ i})_{i ∈ ι}` on `EuclideanSpace ℝ ι` has law
`multivariateGaussian 0 Σ` with $\Sigma_{i, k} = \mathrm{Cov}(G_{\tau(i)}, G_{\tau(k)})$. -/
theorem hasLaw_fintype_gaussianLinearProcess {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℕ → ℝ} (ha : Summable (fun j : ℕ ↦ (a j) ^ 2)) (τ : ι → ℤ) :
    HasLaw
      (fun ω : ℤ → ℝ ↦ WithLp.toLp 2 (fun i : ι ↦ gaussianLinearProcess a (τ i) ω))
      (multivariateGaussian 0 (Matrix.of fun i k : ι ↦
        cov[gaussianLinearProcess a (τ i), gaussianLinearProcess a (τ k); stdGaussianSeqMeasure]))
      stdGaussianSeqMeasure :=
  hasLaw_fintype_gaussianLinearProcess_family (fun _ ↦ a) (fun _ ↦ ha) τ

end GaussianLaws

section PastFutureSplitting

/-- Past-innovation component $\Pi_{n, i} = \sum_{j = 0}^\infty a_{j + i} \omega_{n - j}$ of
$G_{n + i}$ relative to the innovation history $\mathcal{F}_n$. -/
noncomputable def gaussianLinearPast (a : ℕ → ℝ) (n : ℤ) (i : ℕ) (ω : ℤ → ℝ) : ℝ :=
  gaussianLinearProcess (fun j ↦ a (j + i)) n ω

/-- Definitional equality for `gaussianLinearPast`. -/
lemma gaussianLinearPast_def (a : ℕ → ℝ) (n : ℤ) (i : ℕ) :
    gaussianLinearPast a n i = gaussianLinearProcess (fun j ↦ a (j + i)) n := rfl

/-- Evaluation lemma for `gaussianLinearPast`. -/
@[simp, grind =]
lemma gaussianLinearPast_apply (a : ℕ → ℝ) (n : ℤ) (i : ℕ) (ω : ℤ → ℝ) :
    gaussianLinearPast a n i ω = gaussianLinearProcess (fun j ↦ a (j + i)) n ω := rfl

/-- Future-innovation component $U_{n, i} = \sum_{j = 0}^{i - 1} a_j \omega_{n + i - j}$ of
$G_{n + i}$ depending exclusively on innovations strictly after time $n$. -/
def gaussianLinearFuture (a : ℕ → ℝ) (n : ℤ) (i : ℕ) (ω : ℤ → ℝ) : ℝ :=
  linearPartialSum a (n + (i : ℤ)) i ω

/-- Definitional equality for `gaussianLinearFuture`. -/
lemma gaussianLinearFuture_def (a : ℕ → ℝ) (n : ℤ) (i : ℕ) :
    gaussianLinearFuture a n i = linearPartialSum a (n + (i : ℤ)) i := rfl

/-- Evaluation lemma for `gaussianLinearFuture`. -/
@[simp, grind =]
lemma gaussianLinearFuture_apply (a : ℕ → ℝ) (n : ℤ) (i : ℕ) (ω : ℤ → ℝ) :
    gaussianLinearFuture a n i ω = ∑ j ∈ Finset.range i, a j * ω (n + (i : ℤ) - (j : ℤ)) := rfl

/-- Exact $\mathcal{F}_n$-measurability of the past component `gaussianLinearPast a n i`. -/
theorem measurable_innovationFiltration_gaussianLinearPast (a : ℕ → ℝ) (n : ℤ) (i : ℕ) :
    Measurable[innovationFiltration ℝ n] (gaussianLinearPast a n i) :=
  measurable_innovationFiltration_gaussianLinearProcess (fun j ↦ a (j + i)) n

/-- Exact future-$\sigma$-algebra measurability of `gaussianLinearFuture a n i`. -/
theorem measurable_futureInnovationFiltration_gaussianLinearFuture (a : ℕ → ℝ) (n : ℤ) (i : ℕ) :
    Measurable[futureInnovationFiltration ℝ n] (gaussianLinearFuture a n i) := by
  refine Finset.measurable_sum (Finset.range i) fun j hj ↦ ?_
  have hji : j < i := Finset.mem_range.mp hj
  exact measurable_const.mul (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun k (ω : ℤ → ℝ) ↦ ω k) (S := Set.Ioi n) (Set.mem_Ioi.mpr (by omega)))

/-- **Exact past/future additive splitting.** For every square-summable filter `a`, time `n : ℤ`,
and horizon `i : ℕ`, $G_{n + i} = \Pi_{n, i} + U_{n, i}$ almost surely. -/
theorem gaussianLinearProcess_eq_past_add_future_ae {a : ℕ → ℝ}
    (ha : Summable (fun j : ℕ ↦ (a j) ^ 2)) (n : ℤ) (i : ℕ) :
    gaussianLinearProcess a (n + (i : ℤ)) =ᵐ[stdGaussianSeqMeasure]
      fun ω ↦ gaussianLinearPast a n i ω + gaussianLinearFuture a n i ω := by
  have ha_shift : Summable (fun j : ℕ ↦ (a (j + i)) ^ 2) := (summable_nat_add_iff i).mpr ha
  filter_upwards [ae_tendsto_linearPartialSum ha (n + (i : ℤ)),
    ae_tendsto_linearPartialSum ha_shift n] with ω h1 h2
  have hsplit : ∀ N : ℕ, linearPartialSum a (n + (i : ℤ)) (N + i) ω =
      linearPartialSum (fun j ↦ a (j + i)) n N ω + gaussianLinearFuture a n i ω := fun N ↦ by
    simp only [linearPartialSum_apply, gaussianLinearFuture_apply]
    rw [add_comm N i, Finset.sum_range_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm i j]; congr 2; push_cast; ring
  have h1' : Tendsto (fun N ↦ linearPartialSum a (n + (i : ℤ)) (N + i) ω) atTop
      (𝓝 (gaussianLinearProcess a (n + (i : ℤ)) ω)) :=
    h1.comp (tendsto_add_atTop_nat i)
  have h2' : Tendsto (fun N ↦ linearPartialSum (fun j ↦ a (j + i)) n N ω +
      gaussianLinearFuture a n i ω) atTop
      (𝓝 (gaussianLinearPast a n i ω + gaussianLinearFuture a n i ω)) :=
    h2.add tendsto_const_nhds
  exact tendsto_nhds_unique h1' (by simpa only [hsplit] using h2')

/-- **Independence of past and future innovation vectors.** For any index types `ι₁, ι₂` and
horizons `d₁ : ι₁ → ℕ`, `d₂ : ι₂ → ℕ`, the past vector `(Π_{n, d₁ k})` and the future vector
`(U_{n, d₂ l})` are independent under `stdGaussianSeqMeasure`. -/
theorem indepFun_past_future_gaussianLinear {ι₁ ι₂ : Type*} (a : ℕ → ℝ) (n : ℤ)
    (d₁ : ι₁ → ℕ) (d₂ : ι₂ → ℕ) :
    IndepFun (fun ω k ↦ gaussianLinearPast a n (d₁ k) ω)
      (fun ω l ↦ gaussianLinearFuture a n (d₂ l) ω) stdGaussianSeqMeasure := by
  have hind := indep_innovationFiltration_futureInnovationFiltration
    (fun _ : ℤ ↦ gaussianReal 0 1) n
  have hm₁ : Measurable[innovationFiltration ℝ n] (fun ω k ↦ gaussianLinearPast a n (d₁ k) ω) :=
    (@measurable_pi_iff (ℤ → ℝ) ι₁ (fun _ ↦ ℝ) (innovationFiltration ℝ n) _ _).mpr fun k ↦
      measurable_innovationFiltration_gaussianLinearPast a n (d₁ k)
  have hm₂ : Measurable[futureInnovationFiltration ℝ n]
      (fun ω l ↦ gaussianLinearFuture a n (d₂ l) ω) :=
    (@measurable_pi_iff (ℤ → ℝ) ι₂ (fun _ ↦ ℝ) (futureInnovationFiltration ℝ n) _ _).mpr fun l ↦
      measurable_futureInnovationFiltration_gaussianLinearFuture a n (d₂ l)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hm₁.comap_le) hm₂.comap_le

/-- **Joint multivariate Gaussian law of the past component vector.** -/
theorem hasLaw_fintype_gaussianLinearPast {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℕ → ℝ} (ha : Summable (fun j : ℕ ↦ (a j) ^ 2)) (n : ℤ) (d : ι → ℕ) :
    HasLaw
      (fun ω : ℤ → ℝ ↦ WithLp.toLp 2 (fun k : ι ↦ gaussianLinearPast a n (d k) ω))
      (multivariateGaussian 0 (Matrix.of fun k l : ι ↦
        cov[gaussianLinearPast a n (d k), gaussianLinearPast a n (d l); stdGaussianSeqMeasure]))
      stdGaussianSeqMeasure :=
  hasLaw_fintype_gaussianLinearProcess_family
    (fun k j ↦ a (j + d k)) (fun k ↦ (summable_nat_add_iff (d k)).mpr ha) (fun _ ↦ n)

/-- **Joint multivariate Gaussian law of the future component vector.** -/
theorem hasLaw_fintype_gaussianLinearFuture {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℕ → ℝ) (n : ℤ) (d : ι → ℕ) :
    HasLaw
      (fun ω : ℤ → ℝ ↦ WithLp.toLp 2 (fun k : ι ↦ gaussianLinearFuture a n (d k) ω))
      (multivariateGaussian 0 (Matrix.of fun k l : ι ↦
        cov[gaussianLinearFuture a n (d k), gaussianLinearFuture a n (d l); stdGaussianSeqMeasure]))
      stdGaussianSeqMeasure := by
  let b : ι → ℕ → ℝ := fun k j ↦ if j < d k then a j else 0
  have hb : ∀ k, Summable (fun j : ℕ ↦ (b k j) ^ 2) := fun k ↦
    summable_of_ne_finset_zero (s := Finset.range (d k)) fun j hj ↦ by
      simp [b, Finset.mem_range.not.mp hj]
  have heq : ∀ k, gaussianLinearProcess (b k) (n + (d k : ℤ)) = gaussianLinearFuture a n (d k) :=
    fun k ↦ by
      ext ω
      have hconst : ∀ N ≥ d k, linearPartialSum (b k) (n + (d k : ℤ)) N ω =
          gaussianLinearFuture a n (d k) ω := fun N hN ↦ by
        simp only [linearPartialSum_apply, gaussianLinearFuture_apply]
        rw [← Finset.sum_subset (Finset.range_mono hN) (fun j _ hj ↦ by
          simp [b, Finset.mem_range.not.mp hj])]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [b, Finset.mem_range.mp hj]
      have htend : Tendsto (fun N ↦ linearPartialSum (b k) (n + (d k : ℤ)) N ω) atTop
          (𝓝 (gaussianLinearFuture a n (d k) ω)) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨d k, fun N hN ↦ (hconst N hN).symm⟩)
      exact htend.limUnder_eq
  simpa only [heq] using hasLaw_fintype_gaussianLinearProcess_family b hb (fun k ↦ n + (d k : ℤ))

end PastFutureSplitting

section NonVacuityWitness

/-- Explicit long-memory causal filter $a_j = (j + 1)^{-3/4}$, which is square-summable
($\sum_j a_j^2 < \infty$) yet fails absolute summability ($\sum_j a_j = \infty$). -/
noncomputable def longMemoryFilter (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) ^ (-(3 / 4 : ℝ))

/-- Definitional equality for `longMemoryFilter`. -/
lemma longMemoryFilter_def (j : ℕ) :
    longMemoryFilter j = ((j : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := rfl

/-- `longMemoryFilter` is square-summable (since $2 \cdot (3/4) = 3/2 > 1$). -/
theorem summable_sq_longMemoryFilter : Summable (fun j : ℕ ↦ (longMemoryFilter j) ^ 2) := by
  have h : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))).congr
      fun j ↦ by push_cast; exact (Real.rpow_neg (by positivity) (3 / 2 : ℝ)).symm
  refine h.congr fun j ↦ ?_
  rw [longMemoryFilter_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; norm_num

/-- `longMemoryFilter` is NOT summable (since $3/4 \le 1$), confirming genuine long memory. -/
theorem not_summable_longMemoryFilter : ¬ Summable longMemoryFilter := by
  intro hsum
  have h1 : Summable (fun j : ℕ ↦ ((j : ℝ) ^ (3 / 4 : ℝ))⁻¹) := by
    refine (summable_nat_add_iff 1).mp (hsum.congr fun j ↦ ?_)
    rw [longMemoryFilter_def, Real.rpow_neg (by positivity)]; push_cast; rfl
  exact (not_lt.mpr (by norm_num : (3 / 4 : ℝ) ≤ 1)) (Real.summable_nat_rpow_inv.mp h1)

/-- **Non-vacuity witness** instantiating both the stationary long-memory Gaussian linear process
theory (positive variance, exact Gaussian law, past/future splitting) and the long-memory
polynomial convolution variance rate at $\gamma = 3 / 4$. -/
theorem longMemoryFilter_nonvacuous_witness :
    0 < Var[gaussianLinearProcess longMemoryFilter 0; stdGaussianSeqMeasure] ∧
    (∃ K > 0, ∀ m : ℕ, 2 ≤ m →
      (∑' j : ℤ, (∑ t ∈ Finset.range m,
        if j ≤ (t : ℤ) then longMemoryFilter ((t : ℤ) - j).toNat else 0) ^ 2) / (m : ℝ) ^ 2 ≤
        K * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  constructor
  · rw [variance_gaussianLinearProcess_eq summable_sq_longMemoryFilter 0]
    have h0 : 0 < (longMemoryFilter 0) ^ 2 := by simp [longMemoryFilter_def]
    exact h0.trans_le (summable_sq_longMemoryFilter.le_tsum 0 fun _ _ ↦ sq_nonneg _)
  · obtain ⟨K, hK, hbound⟩ :=
      tsum_sq_sum_shifted_div_sq_le_of_lt_one (γ := 3 / 4) (by norm_num) (by norm_num)
    refine ⟨K, hK, fun m hm ↦ ?_⟩
    have h := @hbound 1 longMemoryFilter
      (fun j ↦ Real.rpow_nonneg (by positivity) _)
      (fun j ↦ by simp [longMemoryFilter_def]) m hm
    simpa [show (1 : ℝ) - 2 * (3 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num] using h

end NonVacuityWitness

end ProbabilityTheory

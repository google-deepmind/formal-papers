module

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.Distributions.GammaConvolution
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import PaperLib.Statistics.Sufficiency.CochranSampleMean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Scale-Free Gamma Characterizations, Order-Statistic Dispersion, and Open Conjectures

This module develops scale-free characterizations of Gamma probability laws on `ℝ`, finite-sample
order-statistic dispersion functionals (`sampleRange` and `sampleGiniMeanDiff`), Pitman--Marsaglia
ratio independence, the moment-free and smoothness-free Lukacs--Hwang--Hu characterization of Gamma
distributions via independence of the sample mean and sample coefficient of variation, and the two
smoothness-free open conjectures of G. D. Lin and J. M. Stoyanov (2022, Conjectures 1 and 2), proved
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsGammaLaw`: predicate asserting that a Borel measure `μ` on `ℝ` equals
  `gammaScaleMeasure a b` for some `0 < a` and `0 < b` (equivalently `gammaMeasure a r` for some
  `0 < a` and `0 < r`), with probability, atomlessness, positive support, and non-Dirac APIs.
* `ProbabilityTheory.sampleRange`: finite-sample range `x_{(n)} - x_{(1)}` on `Fin n → ℝ`
  (returning `0` at `n = 0`), with nonnegativity, definiteness, shift invariance, nonnegative
  scaling homogeneity, permutation invariance, measurability, and `Fin 2` bridges to
  `unbiasedSampleVariance` and `unbiasedSampleStdDev`.
* `ProbabilityTheory.sampleGiniMeanDiff`: Gini's mean difference
  `(n (n - 1))⁻¹ ∑ i, ∑ j, |x i - x j|` on `Fin n → ℝ`, together with
  `ProbabilityTheory.sum_abs_sub_of_monotone`, David--Nagaraja linear and centered order-statistic
  representations, definiteness for `2 ≤ n`, and `sampleGiniMeanDiff = sampleRange` on `Fin 2`.
* `ProbabilityTheory.div_sampleMean_eq_mul_dirichletNormalize`,
  `ProbabilityTheory.indepFun_sampleMean_div_vec_of_isGammaLaw`,
  `ProbabilityTheory.indepFun_sampleMean_orderStatistic_div_vec_of_isGammaLaw`:
  Pitman--Marsaglia independence of the sample mean from the normalized sample vector and normalized
  order-statistic vector under Gamma laws.
* `ProbabilityTheory.indepFun_sampleMean_unbiasedSampleStdDev_div_pi_iff_isGammaLaw`,
  `ProbabilityTheory.indepFun_sampleMean_unbiasedSampleStdDev_div_iff_isGammaLaw`:
  Hwang--Hu (1999) moment-free and smoothness-free characterization of `IsGammaLaw μ` for `2 ≤ n`
  via independence of `sampleMean` and `unbiasedSampleStdDev / sampleMean`, together with
  `ProbabilityTheory.indepFun_sampleMean_sampleRange_div_fin_two_iff_isGammaLaw` and
  `ProbabilityTheory.indepFun_sampleMean_sampleGiniMeanDiff_div_fin_two_iff_isGammaLaw`.
* `ProbabilityTheory.LinStoyanovRangeGammaConjecture`,
  `ProbabilityTheory.LinStoyanovGiniGammaConjecture`: canonical open conjectures of Lin and Stoyanov
  (2022) for `3 ≤ n`, with `iIndepFun` transfer lemmas and concrete positive (`gammaScaleMeasure 2
  3`) and sharpness (`Measure.dirac 1`) witnesses.

## References

* Gwo Dong Lin, Jordan M. Stoyanov, *New Characterizations of the Gamma Distribution via
  Independence of Two Statistics by Using Anosov's Theorem*, arXiv:2207.11473 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Gamma Probability Laws on `ℝ` -/

section IsGammaLawAPI

/-- Predicate asserting that a Borel measure `μ` on `ℝ` is a shape--scale Gamma probability law
`gammaScaleMeasure a b` with positive shape `0 < a` and positive scale `0 < b`. -/
def IsGammaLaw (μ : Measure ℝ) : Prop :=
  ∃ a > 0, ∃ b > 0, μ = gammaScaleMeasure a b

/-- Definitional unfolding of `ProbabilityTheory.IsGammaLaw`. -/
lemma isGammaLaw_def (μ : Measure ℝ) :
    IsGammaLaw μ = (∃ a > 0, ∃ b > 0, μ = gammaScaleMeasure a b) := rfl

/-- Characterization of `ProbabilityTheory.IsGammaLaw` in terms of `gammaScaleMeasure`. -/
@[simp, grind =]
lemma isGammaLaw_iff (μ : Measure ℝ) :
    IsGammaLaw μ ↔ ∃ a > 0, ∃ b > 0, μ = gammaScaleMeasure a b := Iff.rfl

/-- Equivalence between shape--scale (`gammaScaleMeasure`) and shape--rate (`gammaMeasure`)
parameterizations of `ProbabilityTheory.IsGammaLaw`. -/
theorem isGammaLaw_iff_exists_gammaMeasure {μ : Measure ℝ} :
    IsGammaLaw μ ↔ ∃ a > 0, ∃ r > 0, μ = gammaMeasure a r := by
  refine ⟨fun ⟨a, ha, b, hb, hμ⟩ ↦
      ⟨a, ha, b⁻¹, inv_pos.mpr hb, hμ.trans (gammaScaleMeasure_def a b)⟩,
    fun ⟨a, ha, r, hr, hμ⟩ ↦ ⟨a, ha, r⁻¹, inv_pos.mpr hr, ?_⟩⟩
  rw [hμ, gammaScaleMeasure_def, inv_inv]

/-- Every `gammaScaleMeasure a b` with `0 < a` and `0 < b` satisfies `IsGammaLaw`. -/
theorem isGammaLaw_gammaScaleMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsGammaLaw (gammaScaleMeasure a b) := ⟨a, ha, b, hb, rfl⟩

/-- Every `gammaMeasure a r` with `0 < a` and `0 < r` satisfies `IsGammaLaw`. -/
theorem isGammaLaw_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsGammaLaw (gammaMeasure a r) := isGammaLaw_iff_exists_gammaMeasure.mpr ⟨a, ha, r, hr, rfl⟩

/-- Every measure satisfying `IsGammaLaw` is a probability measure. -/
theorem IsGammaLaw.isProbabilityMeasure {μ : Measure ℝ} (h : IsGammaLaw μ) :
    IsProbabilityMeasure μ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h; exact isProbabilityMeasure_gammaScaleMeasure ha hb

/-- Every measure satisfying `IsGammaLaw` has null singletons (is atomless). -/
theorem IsGammaLaw.nullSingletonClass {μ : Measure ℝ} (h : IsGammaLaw μ) :
    NullSingletonClass μ := by
  obtain ⟨_, _, _, _, rfl⟩ := h; infer_instance

/-- Every measure satisfying `IsGammaLaw` assigns zero mass to `(-∞, 0]`. -/
theorem IsGammaLaw.measure_Iic_zero {μ : Measure ℝ} (h : IsGammaLaw μ) : μ (Iic 0) = 0 := by
  obtain ⟨a, _, b, _, rfl⟩ := h; exact gammaScaleMeasure_Iic_zero a b

/-- Under any measure satisfying `IsGammaLaw`, almost every point is strictly positive. -/
theorem IsGammaLaw.ae_pos {μ : Measure ℝ} (h : IsGammaLaw μ) : ∀ᵐ x ∂μ, 0 < x :=
  ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) h.measure_Iic_zero)

/-- Every measure satisfying `IsGammaLaw` is non-degenerate (`μ ≠ Measure.dirac c`). -/
theorem IsGammaLaw.ne_dirac {μ : Measure ℝ} (h : IsGammaLaw μ) (c : ℝ) :
    μ ≠ Measure.dirac c := by
  intro hdir
  let _ : NullSingletonClass μ := h.nullSingletonClass
  have h0 : μ {c} = 0 := measure_singleton c
  rw [hdir, Measure.dirac_apply' c (measurableSet_singleton c), Set.indicator_of_mem rfl,
    Pi.one_apply] at h0
  exact one_ne_zero h0

end IsGammaLawAPI

/-! ### 2. Sample Range and Gini's Mean Difference on `Fin n → ℝ` -/

section SampleRangeAndGini

/-- Sample range `x_{(n)} - x_{(1)}` of a tuple `x : Fin n → ℝ` when `0 < n`, returning `0` when
`n = 0`. -/
noncomputable def sampleRange {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ x - TauCeti.orderStatistic ⟨0, h⟩ x
  else 0

/-- Definitional unfolding of `ProbabilityTheory.sampleRange`. -/
lemma sampleRange_def {n : ℕ} (x : Fin n → ℝ) :
    sampleRange x =
      if h : 0 < n then
        TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ x -
          TauCeti.orderStatistic ⟨0, h⟩ x
      else 0 := rfl

/-- On the empty tuple `Fin 0 → ℝ`, `sampleRange` evaluates to `0`. -/
@[simp, grind =]
lemma sampleRange_zero (x : Fin 0 → ℝ) : sampleRange x = 0 := by simp [sampleRange_def]

/-- For `0 < n`, `sampleRange x` equals the difference between the largest and smallest order
statistics of `x`. -/
lemma sampleRange_eq_sub {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    sampleRange x =
      TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x -
        TauCeti.orderStatistic ⟨0, hn⟩ x := by simp [sampleRange_def, hn]

/-- On `Fin (m + 1) → ℝ`, `sampleRange x` equals
`TauCeti.orderStatistic (Fin.last m) x - TauCeti.orderStatistic 0 x`. -/
@[simp, grind =]
lemma sampleRange_succ {m : ℕ} (x : Fin (m + 1) → ℝ) :
    sampleRange x = TauCeti.orderStatistic (Fin.last m) x - TauCeti.orderStatistic 0 x := by
  rw [sampleRange_eq_sub (Nat.succ_pos m)]; rfl

/-- `sampleRange x` is unconditionally nonnegative for every `n : ℕ`. -/
theorem sampleRange_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sampleRange x := by
  rcases n with _ | m
  · simp
  · rw [sampleRange_succ, sub_nonneg, TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort x (Fin.zero_le _)

/-- For `1 ≤ n`, `sampleRange x = 0` holds if and only if all coordinates of `x` coincide. -/
theorem sampleRange_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    sampleRange x = 0 ↔ ∀ i j, x i = x j := by
  rcases n with _ | m
  · omega
  · rw [sampleRange_succ, sub_eq_zero, TauCeti.orderStatistic_last, TauCeti.orderStatistic_zero]
    refine ⟨fun heq i j ↦ ?_, fun hall ↦ ?_⟩
    · have hi : x i = Finset.univ.inf' Finset.univ_nonempty x :=
        le_antisymm (heq ▸ Finset.le_sup' x (Finset.mem_univ i))
          (Finset.inf'_le x (Finset.mem_univ i))
      have hj : x j = Finset.univ.inf' Finset.univ_nonempty x :=
        le_antisymm (heq ▸ Finset.le_sup' x (Finset.mem_univ j))
          (Finset.inf'_le x (Finset.mem_univ j))
      exact hi.trans hj.symm
    · exact le_antisymm
        (Finset.sup'_le Finset.univ_nonempty x fun i _ ↦
          Finset.le_inf' Finset.univ_nonempty x fun j _ ↦ (hall i j).le)
        ((Finset.inf'_le x (Finset.mem_univ 0)).trans (Finset.le_sup' x (Finset.mem_univ 0)))

/-- Shift invariance of `sampleRange` for `1 ≤ n`. -/
theorem sampleRange_add_const {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (c : ℝ) :
    sampleRange (fun i ↦ x i + c) = sampleRange x := by
  rcases n with _ | m
  · omega
  · have hmono : Monotone (fun u : ℝ ↦ u + c) := fun _ _ h ↦ add_le_add_left h c
    have hcomp : (fun i ↦ x i + c) = (fun u : ℝ ↦ u + c) ∘ x := rfl
    rw [sampleRange_succ, sampleRange_succ, hcomp,
      TauCeti.orderStatistic_comp_of_monotone _ hmono,
      TauCeti.orderStatistic_comp_of_monotone _ hmono]
    ring

/-- Nonnegative scaling equivariance of `sampleRange`: for `0 ≤ c`,
`sampleRange (fun i ↦ c * x i) = c * sampleRange x`. -/
theorem sampleRange_const_mul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    sampleRange (fun i ↦ c * x i) = c * sampleRange x := by
  rcases n with _ | m
  · simp
  · have hmono : Monotone (fun u : ℝ ↦ c * u) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
    have hcomp : (fun i ↦ c * x i) = (fun u : ℝ ↦ c * u) ∘ x := rfl
    rw [sampleRange_succ, sampleRange_succ, hcomp,
      TauCeti.orderStatistic_comp_of_monotone _ hmono,
      TauCeti.orderStatistic_comp_of_monotone _ hmono]
    ring

/-- Permutation invariance of `sampleRange`. -/
theorem sampleRange_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sampleRange (x ∘ σ) = sampleRange x := by
  rcases n with _ | m <;> simp [sampleRange_succ, TauCeti.orderStatistic_comp_perm]

/-- `sampleRange` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_sampleRange {n : ℕ} : Measurable (sampleRange : (Fin n → ℝ) → ℝ) := by
  rcases n with _ | m
  · rw [show (sampleRange : (Fin 0 → ℝ) → ℝ) = fun _ ↦ 0 from funext sampleRange_zero]
    exact measurable_const
  · rw [show (sampleRange : (Fin (m + 1) → ℝ) → ℝ) =
        fun x ↦ TauCeti.orderStatistic (Fin.last m) x - TauCeti.orderStatistic 0 x from
      funext sampleRange_succ]
    exact (TauCeti.measurable_orderStatistic _).sub (TauCeti.measurable_orderStatistic _)

private lemma sampleRange_fin_two (x : Fin 2 → ℝ) : sampleRange x = |x 0 - x 1| := by
  rw [sampleRange_succ, TauCeti.orderStatistic_last, TauCeti.orderStatistic_zero]
  rcases le_total (x 0) (x 1) with hle | hge
  · have hsup : Finset.univ.sup' Finset.univ_nonempty x = x 1 :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ by
        fin_cases i <;> [exact hle; exact le_rfl]) (Finset.le_sup' x (Finset.mem_univ 1))
    have hinf : Finset.univ.inf' Finset.univ_nonempty x = x 0 :=
      le_antisymm (Finset.inf'_le x (Finset.mem_univ 0))
        (Finset.le_inf' Finset.univ_nonempty x fun i _ ↦ by
          fin_cases i <;> [exact le_rfl; exact hle])
    rw [hsup, hinf, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · have hsup : Finset.univ.sup' Finset.univ_nonempty x = x 0 :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ by
        fin_cases i <;> [exact le_rfl; exact hge]) (Finset.le_sup' x (Finset.mem_univ 0))
    have hinf : Finset.univ.inf' Finset.univ_nonempty x = x 1 :=
      le_antisymm (Finset.inf'_le x (Finset.mem_univ 1))
        (Finset.le_inf' Finset.univ_nonempty x fun i _ ↦ by
          fin_cases i <;> [exact hge; exact le_rfl])
    rw [hsup, hinf, abs_of_nonneg (sub_nonneg.mpr hge)]

/-- On `Fin 2 → ℝ`, the unbiased sample variance equals `(1 / 2) * sampleRange x ^ 2`. -/
theorem unbiasedSampleVariance_fin_two_eq_half_sampleRange_sq (x : Fin 2 → ℝ) :
    unbiasedSampleVariance x = (1 / 2 : ℝ) * sampleRange x ^ 2 := by
  rw [sampleRange_fin_two, sq_abs, unbiasedSampleVariance_def, sampleMean_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, Fintype.card_fin]
  norm_num; ring

/-- On `Fin 2 → ℝ`, the unbiased sample standard deviation equals `sampleRange x / √2`. -/
theorem unbiasedSampleStdDev_fin_two_eq_sampleRange_div_sqrt_two (x : Fin 2 → ℝ) :
    unbiasedSampleStdDev x = sampleRange x / √2 := by
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_fin_two_eq_half_sampleRange_sq,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_sq (sampleRange_nonneg x),
    one_div, Real.sqrt_inv, inv_mul_eq_div]

/-- Gini's mean difference `(n (n - 1))⁻¹ ∑ i, ∑ j, |x i - x j|` on `Fin n → ℝ`, returning `0`
when `n ≤ 1` via totalized division. -/
noncomputable def sampleGiniMeanDiff {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, |x i - x j|) / ((n : ℝ) * ((n : ℝ) - 1))

/-- Definitional unfolding of `ProbabilityTheory.sampleGiniMeanDiff`. -/
lemma sampleGiniMeanDiff_def {n : ℕ} :
    (sampleGiniMeanDiff : (Fin n → ℝ) → ℝ) =
      fun x ↦ (∑ i : Fin n, ∑ j : Fin n, |x i - x j|) / ((n : ℝ) * ((n : ℝ) - 1)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.sampleGiniMeanDiff`. -/
@[simp, grind =]
lemma sampleGiniMeanDiff_apply {n : ℕ} (x : Fin n → ℝ) :
    sampleGiniMeanDiff x =
      (∑ i : Fin n, ∑ j : Fin n, |x i - x j|) / ((n : ℝ) * ((n : ℝ) - 1)) := rfl

/-- `sampleGiniMeanDiff x` is unconditionally nonnegative for every `n : ℕ`. -/
theorem sampleGiniMeanDiff_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sampleGiniMeanDiff x := by
  rw [sampleGiniMeanDiff_apply]
  refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
  rcases n with _ | m
  · simp
  · have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hm)

/-- Shift invariance of `sampleGiniMeanDiff`. -/
theorem sampleGiniMeanDiff_add_const {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    sampleGiniMeanDiff (fun i ↦ x i + c) = sampleGiniMeanDiff x := by
  simp [sampleGiniMeanDiff_apply, add_sub_add_right_eq_sub]

/-- Scaling homogeneity of `sampleGiniMeanDiff`: scaling `x` by `c` scales `sampleGiniMeanDiff`
by `|c|`. -/
theorem sampleGiniMeanDiff_const_mul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    sampleGiniMeanDiff (fun i ↦ c * x i) = |c| * sampleGiniMeanDiff x := by
  simp only [sampleGiniMeanDiff_apply]
  have hnum : (∑ i : Fin n, ∑ j : Fin n, |c * x i - c * x j|) =
      |c| * ∑ i : Fin n, ∑ j : Fin n, |x i - x j| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, abs_mul]
  rw [hnum, mul_div_assoc]

/-- Permutation invariance of `sampleGiniMeanDiff`. -/
theorem sampleGiniMeanDiff_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sampleGiniMeanDiff (x ∘ σ) = sampleGiniMeanDiff x := by
  simp only [sampleGiniMeanDiff_apply, Function.comp_apply]
  congr 1
  rw [Equiv.sum_comp σ (fun i ↦ ∑ j : Fin n, |x i - x (σ j)|)]
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ |x i - x j|)

/-- `sampleGiniMeanDiff` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_sampleGiniMeanDiff {n : ℕ} :
    Measurable (sampleGiniMeanDiff : (Fin n → ℝ) → ℝ) := by
  rw [sampleGiniMeanDiff_def]; fun_prop

/-- Sorted order-statistic double-sum representation of `sampleGiniMeanDiff`. -/
theorem sampleGiniMeanDiff_eq_sum_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    sampleGiniMeanDiff x =
      (∑ i : Fin n, ∑ j : Fin n,
        |TauCeti.orderStatistic i x - TauCeti.orderStatistic j x|) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  simpa only [sampleGiniMeanDiff_apply, Function.comp_apply, TauCeti.orderStatistic_def] using
    (sampleGiniMeanDiff_comp_perm x (Tuple.sort x)).symm

/-- **Monotone double-sum identity** (David and Nagaraja 2003, pp. 249, 279): for any monotone
tuple `y : Fin n → ℝ`,
`∑ i, ∑ j, |y i - y j| = 4 * ∑ i, ((i + 1) - (n + 1) / 2) * y i`. -/
theorem sum_abs_sub_of_monotone {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) :
    ∑ i : Fin n, ∑ j : Fin n, |y i - y j| =
      4 * ∑ i : Fin n, (((i : ℕ) + 1 : ℝ) - ((n : ℝ) + 1) / 2) * y i := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hy' : Monotone (y ∘ Fin.castSucc) :=
      fun _ _ hab ↦ hy (Fin.castSucc_le_castSucc_iff.mpr hab)
    simp_rw [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, sub_self, abs_zero, add_zero]
    have hleft : ∀ i : Fin m, |y i.castSucc - y (Fin.last m)| = y (Fin.last m) - y i.castSucc :=
      fun i ↦ by rw [abs_of_nonpos (sub_nonpos.mpr (hy (Fin.le_last _)))]; ring
    have hright : ∀ j : Fin m, |y (Fin.last m) - y j.castSucc| = y (Fin.last m) - y j.castSucc :=
      fun j ↦ abs_of_nonneg (sub_nonneg.mpr (hy (Fin.le_last _)))
    simp_rw [hleft, hright, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hih := ih hy'
    simp only [Function.comp_apply] at hih
    rw [hih, Nat.cast_add, Nat.cast_one]
    have hlin : 4 * ∑ i : Fin m, (((i : ℕ) + 1 : ℝ) - ((m : ℝ) + 1) / 2) * y i.castSucc -
        2 * ∑ i : Fin m, y i.castSucc =
        4 * ∑ i : Fin m, (((i : ℕ) + 1 : ℝ) - ((m : ℝ) + 1 + 1) / 2) * y i.castSucc := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

/-- Linear L-statistic representation of `sampleGiniMeanDiff`
(David and Nagaraja 2003, pp. 249, 279). -/
theorem sampleGiniMeanDiff_eq_linear_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    sampleGiniMeanDiff x =
      4 / ((n : ℝ) * ((n : ℝ) - 1)) *
        ∑ i : Fin n, (((i : ℕ) + 1 : ℝ) - ((n : ℝ) + 1) / 2) *
          TauCeti.orderStatistic i x := by
  have hmono : Monotone (fun i ↦ TauCeti.orderStatistic i x) := fun _ _ hab ↦ by
    simp only [TauCeti.orderStatistic_def]; exact Tuple.monotone_sort x hab
  rw [sampleGiniMeanDiff_eq_sum_orderStatistic, sum_abs_sub_of_monotone hmono,
    div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Centered linear order-statistic representation of `sampleGiniMeanDiff`. -/
theorem sampleGiniMeanDiff_eq_centered_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    sampleGiniMeanDiff x =
      4 / ((n : ℝ) * ((n : ℝ) - 1)) *
        ∑ i : Fin n, (((i : ℕ) + 1 : ℝ) - ((n : ℝ) + 1) / 2) *
          (TauCeti.orderStatistic i x - sampleMean x) := by
  have hw0 : ∑ i : Fin n, (((i : ℕ) + 1 : ℝ) - ((n : ℝ) + 1) / 2) = 0 := by
    have h := sum_abs_sub_of_monotone (n := n) (y := fun _ ↦ (1 : ℝ)) monotone_const
    simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_one] at h
    linarith
  rw [sampleGiniMeanDiff_eq_linear_orderStatistic]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw0, zero_mul, sub_zero]

/-- For `2 ≤ n`, `sampleGiniMeanDiff x = 0` holds if and only if all coordinates of `x`
coincide. -/
theorem sampleGiniMeanDiff_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    sampleGiniMeanDiff x = 0 ↔ ∀ i j, x i = x j := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [sampleGiniMeanDiff_apply, div_eq_zero_iff, or_iff_left hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  refine ⟨fun hall i j ↦ ?_, fun hall i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [hall i j, sub_self, abs_zero]⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
    (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)))

/-- On `Fin 2 → ℝ`, `sampleGiniMeanDiff` coincides identically with `sampleRange`. -/
theorem sampleGiniMeanDiff_fin_two_eq_sampleRange (x : Fin 2 → ℝ) :
    sampleGiniMeanDiff x = sampleRange x := by
  rw [sampleRange_fin_two, sampleGiniMeanDiff_apply]
  simp_rw [Fin.sum_univ_two]
  simp only [sub_self, abs_zero, zero_add, add_zero, abs_sub_comm (x 1) (x 0)]
  ring

end SampleRangeAndGini

/-! ### 3. Pitman--Marsaglia--Dirichlet Ratio Independence for Gamma Samples -/

section PitmanMarsaglia

/-- Pointwise identity expressing the sample-mean ratio `x i / sampleMean x` on `Fin n → ℝ` as `n`
times `TauCeti.Probability.dirichletNormalize x i`, valid identically on `ℝ^n` (including when
`∑ j, x j = 0` or `n = 0`). -/
theorem div_sampleMean_eq_mul_dirichletNormalize {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    x i / sampleMean x = (n : ℝ) * TauCeti.Probability.dirichletNormalize x i := by
  rw [sampleMean_apply, Fintype.card_fin, TauCeti.Probability.dirichletNormalize_apply,
    div_div_eq_mul_div, mul_comm (x i) (n : ℝ), mul_div_assoc]

private lemma sampleMean_pos_of_forall_pos {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < sampleMean x := by
  rw [sampleMean_apply, Fintype.card_fin]
  exact div_pos (Finset.sum_pos (fun j _ ↦ hx j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
    (Nat.cast_pos.mpr hn)

private lemma ae_all_pos_of_hasLaw {n : ℕ} {μ : Measure ℝ} (hpos : μ (Iic 0) = 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) μ P) : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 < X i ω := by
  have hμ_pos : ∀ᵐ u ∂μ, u ∈ Ioi (0 : ℝ) :=
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) hpos)
  refine ae_all_iff.mpr fun i ↦ (ae_map_iff (hlaw i).aemeasurable measurableSet_Ioi).mp ?_
  rw [(hlaw i).map_eq]; exact hμ_pos

/-- **Pitman--Marsaglia ratio independence**: for `1 ≤ n` and mutually independent random variables
`X i` sharing a Gamma law `μ`, the sample mean `sampleMean (X · ω)` is independent of the
normalized sample vector `fun i ↦ X i ω / sampleMean (X · ω)`. -/
theorem indepFun_sampleMean_div_vec_of_isGammaLaw {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    (hμ : IsGammaLaw μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω i ↦ X i ω / sampleMean (fun j ↦ X j ω)) P := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, ha, r, hr, rfl⟩ := isGammaLaw_iff_exists_gammaMeasure.mp hμ
  have hdir := (TauCeti.Probability.indepFun_dirichletNormalize_sum_of_hasLaw_gammaMeasure
    (ι := Fin n) (a := fun _ ↦ a) (fun _ ↦ ha) hr hind hlaw).symm
  have hm2 : Measurable (fun (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) ↦ (n : ℝ) * u i) :=
    measurable_pi_iff.mpr fun i ↦
      measurable_const.mul (EuclideanSpace.proj i).continuous.measurable
  refine (hdir.comp (measurable_id.div_const (n : ℝ)) hm2).congr
    (Eventually.of_forall fun _ ↦ by simp [sampleMean_apply])
    (Eventually.of_forall fun ω ↦ funext fun i ↦
      (div_sampleMean_eq_mul_dirichletNormalize (fun j ↦ X j ω) i).symm)

/-- **Pitman--Marsaglia order-statistic ratio independence**: for `1 ≤ n` and mutually independent
random variables `X i` sharing a Gamma law `μ`, the sample mean `sampleMean (X · ω)` is independent
of `fun i ↦ TauCeti.orderStatistic i (X · ω) / sampleMean (X · ω)`. -/
theorem indepFun_sampleMean_orderStatistic_div_vec_of_isGammaLaw {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure ℝ} (hμ : IsGammaLaw μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω i ↦ TauCeti.orderStatistic i (fun k ↦ X k ω) / sampleMean (fun j ↦ X j ω)) P := by
  have hind_ord := (indepFun_sampleMean_div_vec_of_isGammaLaw hn hμ hind hlaw).comp measurable_id
    (measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i)
  refine hind_ord.congr EventuallyEq.rfl ?_
  filter_upwards [ae_all_pos_of_hasLaw hμ.measure_Iic_zero hlaw] with ω hω
  funext i
  have hm := sampleMean_pos_of_forall_pos hn hω
  exact TauCeti.orderStatistic_comp_of_monotone (fun u : ℝ ↦ u / sampleMean (fun j ↦ X j ω))
    (fun _ _ hab ↦ div_le_div_of_nonneg_right hab hm.le) i (fun k ↦ X k ω)

/-- Under any Gamma law `μ` and `1 ≤ n`, `sampleMean` and `sampleRange / sampleMean` are
independent for mutually independent observations `X i ~ μ`. -/
theorem indepFun_sampleMean_sampleRange_div_of_isGammaLaw {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure ℝ} (hμ : IsGammaLaw μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ sampleRange (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω)) P := by
  refine ((indepFun_sampleMean_div_vec_of_isGammaLaw hn hμ hind hlaw).comp
    measurable_id measurable_sampleRange).congr EventuallyEq.rfl ?_
  filter_upwards [ae_all_pos_of_hasLaw hμ.measure_Iic_zero hlaw] with ω hω
  have hm := sampleMean_pos_of_forall_pos hn hω
  dsimp only [Function.comp_apply, id_eq]
  rw [show (fun i ↦ X i ω / sampleMean (fun j ↦ X j ω)) =
      fun i ↦ (sampleMean (fun j ↦ X j ω))⁻¹ * X i ω from funext fun _ ↦ div_eq_inv_mul _ _,
    sampleRange_const_mul_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_eq_div]

/-- Under any Gamma law `μ` and `1 ≤ n`, `sampleMean` and `sampleGiniMeanDiff / sampleMean` are
independent for mutually independent observations `X i ~ μ`. -/
theorem indepFun_sampleMean_sampleGiniMeanDiff_div_of_isGammaLaw {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure ℝ} (hμ : IsGammaLaw μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ sampleGiniMeanDiff (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω)) P := by
  refine ((indepFun_sampleMean_div_vec_of_isGammaLaw hn hμ hind hlaw).comp
    measurable_id measurable_sampleGiniMeanDiff).congr EventuallyEq.rfl ?_
  filter_upwards [ae_all_pos_of_hasLaw hμ.measure_Iic_zero hlaw] with ω hω
  have hm := sampleMean_pos_of_forall_pos hn hω
  dsimp only [Function.comp_apply, id_eq]
  rw [show (fun i ↦ X i ω / sampleMean (fun j ↦ X j ω)) =
      fun i ↦ (sampleMean (fun j ↦ X j ω))⁻¹ * X i ω from funext fun _ ↦ div_eq_inv_mul _ _,
    sampleGiniMeanDiff_const_mul, abs_of_pos (inv_pos.mpr hm), inv_mul_eq_div]

end PitmanMarsaglia

/-! ### 4. Lukacs--Hwang--Hu Classical Gamma Characterization (`2 ≤ n`) -/

section LukacsHwangHu

private lemma indepFun_comp_iff_of_hasLaw {Ω 𝓧 α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {ρ : Measure 𝓧}
    [IsFiniteMeasure P] [IsFiniteMeasure ρ] {Z : Ω → 𝓧} (hZ : HasLaw Z ρ P) {f : 𝓧 → α}
    {g : 𝓧 → β} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f (Z ω)) (fun ω ↦ g (Z ω)) P ↔ IndepFun f g ρ := by
  have hmap : P.map (fun ω ↦ (f (Z ω), g (Z ω))) = ρ.map (fun x ↦ (f x, g x)) := by
    change P.map ((fun x ↦ (f x, g x)) ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg).aemeasurable hZ.aemeasurable,
      hZ.map_eq]
  have hid : IdentDistrib (fun ω ↦ (f (Z ω), g (Z ω))) (fun x ↦ (f x, g x)) P ρ :=
    ⟨(hf.prodMk hg).comp_aemeasurable hZ.aemeasurable, (hf.prodMk hg).aemeasurable, hmap⟩
  exact ⟨fun h ↦ indepFun_of_identDistrib_pair h hid,
    fun h ↦ indepFun_of_identDistrib_pair h hid.symm⟩

private lemma mul_exp_neg_le {u t : ℝ} (ht : 0 < t) : u * Real.exp (-t * u) ≤ 1 / t := by
  have h1 : t * u ≤ Real.exp (t * u) := by linarith [Real.add_one_le_exp (t * u)]
  have h2 : (t * u) * Real.exp (-t * u) ≤ 1 := by
    calc (t * u) * Real.exp (-t * u)
        ≤ Real.exp (t * u) * Real.exp (-t * u) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, show t * u + -t * u = 0 by ring, Real.exp_zero]
  rw [le_div_iff₀ ht]; linarith

private lemma sq_mul_exp_neg_le_of_nonneg {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    u ^ 2 * Real.exp (-t * u) ≤ 4 / t ^ 2 := by
  have h1 : t * u / 2 ≤ Real.exp (t * u / 2) := by linarith [Real.add_one_le_exp (t * u / 2)]
  have h2 : (t * u / 2) ^ 2 ≤ Real.exp (t * u) := by
    calc (t * u / 2) ^ 2 ≤ Real.exp (t * u / 2) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg ht.le hu) zero_le_two) h1 2
      _ = Real.exp (t * u) := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : (t * u / 2) ^ 2 * Real.exp (-t * u) ≤ 1 := by
    calc (t * u / 2) ^ 2 * Real.exp (-t * u)
        ≤ Real.exp (t * u) * Real.exp (-t * u) := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, show t * u + -t * u = 0 by ring, Real.exp_zero]
  rw [le_div_iff₀ (sq_pos_of_pos ht)]; linarith

private lemma laplace_derivs_of_ae_nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g) (hnn : ∀ᵐ a ∂ν, 0 ≤ g a)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Integrable (fun a ↦ Real.exp (-t₀ * g a)) ν ∧
      Integrable (fun a ↦ -g a * Real.exp (-t₀ * g a)) ν ∧
      Integrable (fun a ↦ g a ^ 2 * Real.exp (-t₀ * g a)) ν ∧
      HasDerivAt (fun t ↦ ∫ a, Real.exp (-t * g a) ∂ν)
        (∫ a, -g a * Real.exp (-t₀ * g a) ∂ν) t₀ ∧
      HasDerivAt (fun t ↦ ∫ a, -g a * Real.exp (-t * g a) ∂ν)
        (∫ a, g a ^ 2 * Real.exp (-t₀ * g a) ∂ν) t₀ := by
  have hs : Ioi (t₀ / 2) ∈ 𝓝 t₀ := Ioi_mem_nhds (half_lt_self ht₀)
  have hF0_int : Integrable (fun a ↦ Real.exp (-t₀ * g a)) ν :=
    Integrable.of_bound ((hg.const_mul (-t₀)).exp).aestronglyMeasurable 1
      (hnn.mono fun a ha ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht₀.le) ha)
  have hd1_pt : ∀ (a : α) (t : ℝ),
      HasDerivAt (fun s ↦ Real.exp (-s * g a)) (-g a * Real.exp (-t * g a)) t := fun a t ↦ by
    have hin : HasDerivAt (fun s : ℝ ↦ -s * g a) (-1 * g a) t :=
      (hasDerivAt_id t).neg.mul_const (g a)
    exact hin.exp.congr_deriv (by ring)
  obtain ⟨hF1_int, hd1⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun t a ↦ Real.exp (-t * g a)) (F' := fun t a ↦ -g a * Real.exp (-t * g a))
    (bound := fun _ ↦ 2 / t₀) hs
    (Eventually.of_forall fun t ↦ ((hg.const_mul (-t)).exp).aestronglyMeasurable)
    hF0_int (hg.neg.mul ((hg.const_mul (-t₀)).exp)).aestronglyMeasurable
    (hnn.mono fun a ha t (ht : t₀ / 2 < t) ↦ by
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
      exact (mul_exp_neg_le ht_pos).trans ((div_le_div_iff₀ ht_pos ht₀).mpr (by linarith)))
    (integrable_const _) (Eventually.of_forall fun a t _ ↦ hd1_pt a t)
  have hd2_pt : ∀ (a : α) (t : ℝ),
      HasDerivAt (fun s ↦ -g a * Real.exp (-s * g a)) (g a ^ 2 * Real.exp (-t * g a)) t :=
    fun a t ↦ ((hd1_pt a t).const_mul (-g a)).congr_deriv (by ring)
  obtain ⟨hF2_int, hd2⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun t a ↦ -g a * Real.exp (-t * g a)) (F' := fun t a ↦ g a ^ 2 * Real.exp (-t * g a))
    (bound := fun _ ↦ 16 / t₀ ^ 2) hs
    (Eventually.of_forall fun t ↦ (hg.neg.mul ((hg.const_mul (-t)).exp)).aestronglyMeasurable)
    hF1_int ((hg.pow_const 2).mul ((hg.const_mul (-t₀)).exp)).aestronglyMeasurable
    (hnn.mono fun a ha t (ht : t₀ / 2 < t) ↦ by
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      exact (sq_mul_exp_neg_le_of_nonneg ha ht_pos).trans
        ((div_le_div_iff₀ (sq_pos_of_pos ht_pos) (sq_pos_of_pos ht₀)).mpr (by nlinarith)))
    (integrable_const _) (Eventually.of_forall fun a t _ ↦ hd2_pt a t)
  exact ⟨hF0_int, hF1_int, hF2_int, hd1, hd2⟩

private lemma tendsto_laplace_nhdsGT_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g) (hnn : ∀ᵐ a ∂ν, 0 ≤ g a) :
    Tendsto (fun t : ℝ ↦ ∫ a, Real.exp (-t * g a) ∂ν) (𝓝[>] 0) (𝓝 1) := by
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (F := fun (t : ℝ) a ↦ Real.exp (-t * g a)) (bound := fun _ ↦ (1 : ℝ))
    (f := fun _ ↦ (1 : ℝ)) (l := 𝓝[>] (0 : ℝ))
    (Eventually.of_forall fun t ↦ ((hg.const_mul (-t)).exp).aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ hnn.mono fun a ha ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) ha)
    (integrable_const 1)
    (Eventually.of_forall fun a ↦ by
      have hc : Continuous fun t : ℝ ↦ Real.exp (-t * g a) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  simpa using hlim

private lemma integral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf_int : Integrable f ν) (hf_pos : ∀ᵐ a ∂ν, 0 < f a) :
    0 < ∫ a, f a ∂ν := by
  rw [integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int]
  have hcompl : ν (Function.support f)ᶜ = 0 := ae_iff.mp (hf_pos.mono fun _ ha ↦ ha.ne')
  have hle := measure_univ_le_add_compl (μ := ν) (s := Function.support f)
  rw [measure_univ, hcompl, add_zero] at hle
  exact zero_lt_one.trans_le hle

private lemma eq_on_Ioi_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ t > 0, HasDerivAt f 0 t) {t : ℝ} (ht : 0 < t) : f t = f 1 := by
  refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht zero_lt_one
  rw [fderivWithin_of_isOpen isOpen_Ioi hs, (hf s hs).hasFDerivAt.fderiv]
  ext; simp

private lemma eq_of_laplace_natCast_eq_of_Iic_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Iic 0) = 0) (hν : ν (Iic 0) = 0)
    (hlap : ∀ m : ℕ, ∫ u, Real.exp (-((m : ℝ) * u)) ∂μ = ∫ u, Real.exp (-((m : ℝ) * u)) ∂ν) :
    μ = ν := by
  have hretract : ∀ {η : Measure ℝ}, η (Iic 0) = 0 →
      (η.map Real.toNNReal).map (fun y : ℝ≥0 ↦ (y : ℝ)) = η := fun {η} hη ↦ by
    have hae : ∀ᵐ u ∂η, ((Real.toNNReal u : ℝ≥0) : ℝ) = u := by
      filter_upwards [ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) hη)] with u hu
      exact Real.coe_toNNReal u hu.le
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    exact (Measure.map_congr hae).trans Measure.map_id
  have hpush_lap : ∀ {η : Measure ℝ}, [IsProbabilityMeasure η] → η (Iic 0) = 0 → ∀ m : ℕ,
      ∫ y : ℝ≥0, Real.exp (-(m : ℝ) * (y : ℝ)) ∂(η.map Real.toNNReal) =
        ∫ u : ℝ, Real.exp (-((m : ℝ) * u)) ∂η := fun {η} _ hη m ↦ by
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ≥0 ↦ Real.exp (-(m : ℝ) * (y : ℝ))) _)]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) hη)] with u hu
    rw [Real.coe_toNNReal u hu.le, neg_mul]
  have hmap_eq : μ.map Real.toNNReal = ν.map Real.toNNReal :=
    TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun m ↦ by
      rw [hpush_lap hμ m, hpush_lap hν m, hlap m]
  rw [← hretract hμ, hmap_eq, hretract hν]

private lemma two_mul_le_sum_sq_sub_sum_sq {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    2 * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ ≤ (∑ i : Fin n, x i) ^ 2 - ∑ i : Fin n, x i ^ 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hexp : (∑ i : Fin n, x i) ^ 2 - ∑ i : Fin n, x i ^ 2 =
      ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else x p.1 * x p.2 := by
    have h1 : (∑ i : Fin n, x i) ^ 2 = ∑ p : Fin n × Fin n, x p.1 * x p.2 := by
      rw [sq, Finset.sum_mul, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    have h2 : ∑ i : Fin n, x i ^ 2 =
        ∑ p : Fin n × Fin n, (if p.1 = p.2 then x p.1 * x p.2 else 0) := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hexp]
  have hp_ne : (i₀, i₁) ≠ (i₁, i₀) := fun h ↦ hi₀₁ (Prod.mk.inj h).1
  have hle := Finset.sum_le_univ_sum_of_nonneg (s := {(i₀, i₁), (i₁, i₀)})
    (f := fun p : Fin n × Fin n ↦ if p.1 = p.2 then 0 else x p.1 * x p.2) fun p ↦ by
      split_ifs
      · exact le_rfl
      · exact (mul_pos (hx p.1) (hx p.2)).le
  rw [Finset.sum_pair hp_ne] at hle
  simp only [hi₀₁, hi₀₁.symm, ↓reduceIte] at hle
  linarith

/-- **Lukacs--Hwang--Hu Gamma characterization (product-measure form)**: for `2 ≤ n` and any
probability measure `μ` on `ℝ` with `μ (Iic 0) = 0` and `∀ c, μ ≠ Measure.dirac c`, independence of
`sampleMean` and `fun x ↦ unbiasedSampleStdDev x / sampleMean x` under `Measure.pi (fun _ ↦ μ)`
holds if and only if `IsGammaLaw μ` (Hwang and Hu 1999, *Ann. Inst. Statist. Math.* 51, 749--753).
-/
theorem indepFun_sampleMean_unbiasedSampleStdDev_div_pi_iff_isGammaLaw {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Iic 0) = 0)
    (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c) :
    IndepFun (sampleMean : (Fin n → ℝ) → ℝ)
      (fun x ↦ unbiasedSampleStdDev x / sampleMean x)
      (Measure.pi fun _ : Fin n ↦ μ) ↔ IsGammaLaw μ := by
  set ρ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hμ_pos : ∀ᵐ u ∂μ, 0 < u := ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_lt.mp hx) hpos)
  have hae_pos : ∀ᵐ x ∂ρ, ∀ i : Fin n, 0 < x i :=
    ae_all_pos_of_hasLaw hpos fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw
  constructor
  · intro hind
    let T : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i, x i
    let W : (Fin n → ℝ) → ℝ := fun x ↦
      1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) ^ 2 * (unbiasedSampleStdDev x / sampleMean x) ^ 2
    have hT_eq : T = (fun m : ℝ ↦ (n : ℝ) * m) ∘ sampleMean := funext fun x ↦ by
      dsimp only [T, Function.comp_apply, sampleMean_apply]
      rw [Fintype.card_fin, mul_div_cancel₀ _ hn_pos.ne']
    have hm_mean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
    have hT_meas : Measurable T := Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have hW_meas : Measurable W :=
      measurable_const.add
        (measurable_const.mul ((measurable_unbiasedSampleStdDev.div hm_mean).pow_const 2))
    have hind_TW : IndepFun T W ρ := by
      rw [hT_eq]
      exact hind.comp (measurable_const_mul (n : ℝ))
        (measurable_const.add (measurable_const.mul (measurable_id.pow_const 2)))
    have hW_ge : ∀ x, 1 / (n : ℝ) ≤ W x := fun _ ↦
      le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))
    have hW_ae_props : ∀ᵐ x ∂ρ, 0 < T x ∧ W x = (∑ i, x i ^ 2) / (T x) ^ 2 ∧ W x < 1 := by
      filter_upwards [hae_pos] with x hx
      have hTx_pos : 0 < T x := Finset.sum_pos (fun i _ ↦ hx i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hm_pos : 0 < sampleMean x := sampleMean_pos_of_forall_pos (by omega) hx
      have hss : ∑ i, x i ^ 2 =
          ((n : ℝ) - 1) * unbiasedSampleStdDev x ^ 2 + (n : ℝ) * sampleMean x ^ 2 := by
        have h1 := sum_sq_eq_sumSqDev_add_mul_sampleMean_sq x
        rw [Fintype.card_fin, sampleSumSqDev_apply] at h1
        have h2' : ∑ i, (x i - sampleMean x) ^ 2 = ((n : ℝ) - 1) * unbiasedSampleStdDev x ^ 2 := by
          rw [unbiasedSampleStdDev_sq, unbiasedSampleVariance_def, Fintype.card_fin,
            mul_div_cancel₀ _ hn1_pos.ne']
        linarith
      have hTeq : T x = (n : ℝ) * sampleMean x := by
        rw [sampleMean_apply, Fintype.card_fin, mul_div_cancel₀ _ hn_pos.ne']
      have hWeq : W x = (∑ i, x i ^ 2) / (T x) ^ 2 := by
        dsimp only [W]; rw [hss, hTeq, div_pow]; field_simp [hn_pos.ne', hm_pos.ne']; ring
      have hdiff_pos : 0 < (T x) ^ 2 - ∑ i, x i ^ 2 :=
        lt_of_lt_of_le (mul_pos (mul_pos zero_lt_two (hx ⟨0, by omega⟩)) (hx ⟨1, by omega⟩))
          (two_mul_le_sum_sq_sub_sum_sq hn hx)
      exact ⟨hTx_pos, hWeq, hWeq ▸ (div_lt_one (sq_pos_of_pos hTx_pos)).mpr (by linarith)⟩
    have hW_int : Integrable W ρ :=
      Integrable.of_bound hW_meas.aestronglyMeasurable 1 (hW_ae_props.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)).trans (hW_ge x))]
        exact hx.2.2.le)
    set c : ℝ := ∫ x, W x ∂ρ
    have hc_lt_one : c < 1 := by
      have hpos_int : 0 < ∫ x, (1 - W x) ∂ρ :=
        integral_pos_of_ae_pos ((integrable_const 1).sub hW_int)
          (hW_ae_props.mono fun _ hx ↦ sub_pos.mpr hx.2.2)
      rw [integral_sub (integrable_const 1) hW_int, integral_const, probReal_univ, one_smul]
        at hpos_int
      linarith
    have hc_gt_inv : 1 / (n : ℝ) < c := by
      have hge : 1 / (n : ℝ) ≤ c := by
        have hnn : 0 ≤ ∫ x, (W x - 1 / (n : ℝ)) ∂ρ :=
          integral_nonneg fun x ↦ sub_nonneg.mpr (hW_ge x)
        rw [integral_sub hW_int (integrable_const _), integral_const, probReal_univ, one_smul]
          at hnn
        linarith
      rcases hge.eq_or_lt with heq | hlt
      · exfalso
        have hint0 : ∫ x, (W x - 1 / (n : ℝ)) ∂ρ = 0 := by
          rw [integral_sub hW_int (integrable_const _), integral_const, probReal_univ, one_smul]
          linarith
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun x ↦ sub_nonneg.mpr (hW_ge x))
          (hW_int.sub (integrable_const _))).mp hint0
        let i₀ : Fin n := ⟨0, by omega⟩
        let i₁ : Fin n := ⟨1, by omega⟩
        have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
        have hae_eq : ∀ᵐ x ∂ρ, x i₀ = x i₁ := by
          filter_upwards [hae0, hae_pos] with x hx0 hxpos
          have hm_pos : 0 < sampleMean x := sampleMean_pos_of_forall_pos (by omega) hxpos
          have hW0 : ((n : ℝ) - 1) / (n : ℝ) ^ 2 *
              (unbiasedSampleStdDev x / sampleMean x) ^ 2 = 0 := by
            dsimp only [Pi.zero_apply, W] at hx0; linarith
          have hcoef_ne : ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≠ 0 := div_ne_zero hn1_pos.ne' (by positivity)
          have hsd0 : unbiasedSampleStdDev x = 0 :=
            (div_eq_zero_iff.mp (sq_eq_zero_iff.mp
              ((mul_eq_zero.mp hW0).resolve_left hcoef_ne))).resolve_right hm_pos.ne'
          have hvar0 : unbiasedSampleVariance x = 0 := by
            rw [← unbiasedSampleStdDev_sq, hsd0, sq, zero_mul]
          exact (unbiasedSampleVariance_eq_zero_iff (by simp [hn]) x).mp hvar0 i₀ i₁
        have hind01 : IndepFun (fun x : Fin n → ℝ ↦ x i₀) (fun x : Fin n → ℝ ↦ x i₁) ρ :=
          (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) fun _ ↦ aemeasurable_id).indepFun hi₀₁
        have hlaw_pair : HasLaw (fun x : Fin n → ℝ ↦ (x i₀, x i₁)) (μ.prod μ) ρ :=
          (indepFun_iff_hasLaw_prodMk_prod
            (measurePreserving_eval (fun _ : Fin n ↦ μ) i₀).hasLaw
            (measurePreserving_eval (fun _ : Fin n ↦ μ) i₁).hasLaw).mp hind01
        have hae_prod : ∀ᵐ p ∂(μ.prod μ), p.1 = p.2 := by
          rw [← hlaw_pair.map_eq]
          exact (ae_map_iff hlaw_pair.aemeasurable isClosed_diagonal.measurableSet).mpr hae_eq
        obtain ⟨d, hd⟩ := (Measure.ae_ae_of_ae_prod hae_prod).exists
        have hdir : μ = Measure.dirac d := by
          simpa using (hasLaw_dirac_of_ae_eq (P := μ) (X := id) (hd.mono fun _ hv ↦ hv.symm)).map_eq
        exact hnd d hdir
      · exact hlt
    let φ : ℝ → ℝ := fun t ↦ ∫ u, Real.exp (-t * u) ∂μ
    let φ₁ : ℝ → ℝ := fun t ↦ ∫ u, -u * Real.exp (-t * u) ∂μ
    let φ₂ : ℝ → ℝ := fun t ↦ ∫ u, u ^ 2 * Real.exp (-t * u) ∂μ
    let ψ : ℝ → ℝ := fun t ↦ ∫ x, Real.exp (-t * T x) ∂ρ
    let ψ₁ : ℝ → ℝ := fun t ↦ ∫ x, -T x * Real.exp (-t * T x) ∂ρ
    let ψ₂ : ℝ → ℝ := fun t ↦ ∫ x, (T x) ^ 2 * Real.exp (-t * T x) ∂ρ
    have hμ_nn : ∀ᵐ u ∂μ, 0 ≤ u := hμ_pos.mono fun _ hu ↦ hu.le
    have hT_nn_ae : ∀ᵐ x ∂ρ, 0 ≤ T x := hW_ae_props.mono fun _ hx ↦ hx.1.le
    have hφ_props : ∀ {t : ℝ}, 0 < t →
        Integrable (fun u ↦ Real.exp (-t * u)) μ ∧
        Integrable (fun u ↦ -u * Real.exp (-t * u)) μ ∧
        Integrable (fun u ↦ u ^ 2 * Real.exp (-t * u)) μ ∧
        HasDerivAt φ (φ₁ t) t ∧ HasDerivAt φ₁ (φ₂ t) t :=
      fun ht ↦ laplace_derivs_of_ae_nonneg (g := fun u ↦ u) measurable_id hμ_nn ht
    have hψ_props : ∀ {t : ℝ}, 0 < t →
        Integrable (fun x ↦ Real.exp (-t * T x)) ρ ∧
        Integrable (fun x ↦ -T x * Real.exp (-t * T x)) ρ ∧
        Integrable (fun x ↦ (T x) ^ 2 * Real.exp (-t * T x)) ρ ∧
        HasDerivAt ψ (ψ₁ t) t ∧ HasDerivAt ψ₁ (ψ₂ t) t :=
      fun ht ↦ laplace_derivs_of_ae_nonneg hT_meas hT_nn_ae ht
    have hφ_pos : ∀ {t : ℝ}, 0 < t → 0 < φ t := fun ht ↦
      integral_pos_of_ae_pos (hφ_props ht).1 (Eventually.of_forall fun _ ↦ Real.exp_pos _)
    have hφ₁_neg : ∀ {t : ℝ}, 0 < t → φ₁ t < 0 := fun {t} ht ↦ by
      have hpos_neg : 0 < ∫ u, u * Real.exp (-t * u) ∂μ :=
        integral_pos_of_ae_pos
          (((hφ_props ht).2.1.neg).congr
            (Eventually.of_forall fun u ↦ by dsimp only [Pi.neg_apply]; ring))
          (hμ_pos.mono fun u hu ↦ mul_pos hu (Real.exp_pos _))
      have heq : φ₁ t = -∫ u, u * Real.exp (-t * u) ∂μ := by
        dsimp only [φ₁]; rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      linarith
    have hψ_eq_pow : ∀ t : ℝ, ψ t = (φ t) ^ n := fun t ↦ by
      have hexp : ∀ x : Fin n → ℝ, Real.exp (-t * T x) = ∏ i : Fin n, Real.exp (-t * x i) :=
        fun x ↦ by rw [← Real.exp_sum]; congr 1; dsimp only [T]; rw [Finset.mul_sum]
      dsimp only [ψ]; simp_rw [hexp]
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (_ : Fin n) (u : ℝ) ↦ Real.exp (-t * u))]
      simp [φ]
    have hψ₁_eq : ∀ {t : ℝ}, 0 < t → ψ₁ t = (n : ℝ) * (φ t) ^ (n - 1) * φ₁ t := fun {t} ht ↦ by
      have hd_pow : HasDerivAt (fun s ↦ (φ s) ^ n) ((n : ℝ) * (φ t) ^ (n - 1) * φ₁ t) t :=
        (hφ_props ht).2.2.2.1.pow n
      have hd_ψ : HasDerivAt (fun s ↦ (φ s) ^ n) (ψ₁ t) t := by
        simpa only [funext hψ_eq_pow] using (hψ_props ht).2.2.2.1
      exact hd_ψ.unique hd_pow
    have hψ₂_eq : ∀ {t : ℝ}, 0 < t →
        ψ₂ t = (n : ℝ) * ((n : ℝ) - 1) * (φ t) ^ (n - 2) * (φ₁ t) ^ 2 +
          (n : ℝ) * (φ t) ^ (n - 1) * φ₂ t := fun {t} ht ↦ by
      have hev : ψ₁ =ᶠ[𝓝 t] fun y ↦ (n : ℝ) * (((fun s ↦ (φ s) ^ (n - 1)) * φ₁) y) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp only [Pi.mul_apply, hψ₁_eq hs, mul_assoc]
      have hd_pow : HasDerivAt (fun s ↦ (φ s) ^ (n - 1))
          (((n - 1 : ℕ) : ℝ) * (φ t) ^ (n - 1 - 1) * φ₁ t) t :=
        (hφ_props ht).2.2.2.1.pow (n - 1)
      have hd_rhs :=
        ((hd_pow.mul (hφ_props ht).2.2.2.2).const_mul (n : ℝ)).congr_of_eventuallyEq hev
      have heq := (hψ_props ht).2.2.2.2.unique hd_rhs
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, show n - 1 - 1 = n - 2 by omega] at heq
      linarith
    have hode : ∀ {t : ℝ}, 0 < t →
        (1 - c) * φ t * φ₂ t = c * ((n : ℝ) - 1) * (φ₁ t) ^ 2 := fun {t} ht ↦ by
      have hcoord : ∀ i : Fin n,
          Integrable (fun x : Fin n → ℝ ↦ x i ^ 2 * Real.exp (-t * T x)) ρ ∧
            ∫ x : Fin n → ℝ, x i ^ 2 * Real.exp (-t * T x) ∂ρ = φ₂ t * (φ t) ^ (n - 1) := by
        intro i
        let f : Fin n → ℝ → ℝ := fun j u ↦
          if j = i then u ^ 2 * Real.exp (-t * u) else Real.exp (-t * u)
        have hf_prod : ∀ x : Fin n → ℝ, ∏ j : Fin n, f j (x j) = x i ^ 2 * Real.exp (-t * T x) :=
          fun x ↦ by
            rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ i)]
            have her : ∏ j ∈ Finset.univ.erase i, f j (x j) =
                ∏ j ∈ Finset.univ.erase i, Real.exp (-t * x j) :=
              Finset.prod_congr rfl fun j hj ↦ by
                have hne := Finset.ne_of_mem_erase hj; simp [f, hne]
            have hexp : Real.exp (-t * T x) =
                Real.exp (-t * x i) * ∏ j ∈ Finset.univ.erase i, Real.exp (-t * x j) := by
              have hsum : -t * T x = ∑ j : Fin n, (-t * x j) := by dsimp [T]; rw [Finset.mul_sum]
              rw [hsum, Real.exp_sum, ← Finset.mul_prod_erase Finset.univ
                (fun j ↦ Real.exp (-t * x j)) (Finset.mem_univ i)]
            have hfi : f i (x i) = x i ^ 2 * Real.exp (-t * x i) := by simp [f]
            rw [hfi, her, hexp]; ring
        have hf_int : ∀ j : Fin n, Integrable (f j) μ := fun j ↦ by
          dsimp only [f]; split_ifs
          · exact (hφ_props ht).2.2.1
          · exact (hφ_props ht).1
        have hprod_int : Integrable (fun x : Fin n → ℝ ↦ x i ^ 2 * Real.exp (-t * T x)) ρ := by
          simpa only [hf_prod] using MeasureTheory.Integrable.fintype_prod hf_int
        have hprod_eq : ∫ x : Fin n → ℝ, x i ^ 2 * Real.exp (-t * T x) ∂ρ =
            φ₂ t * (φ t) ^ (n - 1) := by
          simp_rw [← hf_prod]
          rw [MeasureTheory.integral_fintype_prod_eq_prod f,
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ ∫ u, f j u ∂μ) (Finset.mem_univ i)]
          have hi_eq : ∫ u, f i u ∂μ = φ₂ t := by simp [f, φ₂]
          have her_eq : ∏ j ∈ Finset.univ.erase i, (∫ u, f j u ∂μ) = (φ t) ^ (n - 1) := by
            have hc_er : ∀ j ∈ Finset.univ.erase i, (∫ u, f j u ∂μ) = φ t := fun j hj ↦ by
              have hne := Finset.ne_of_mem_erase hj; simp [f, φ, hne]
            rw [Finset.prod_congr rfl hc_er, Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          rw [hi_eq, her_eq]
        exact ⟨hprod_int, hprod_eq⟩
      have hI1 : ∫ x : Fin n → ℝ, (∑ i, x i ^ 2) * Real.exp (-t * T x) ∂ρ =
          (n : ℝ) * φ₂ t * (φ t) ^ (n - 1) := by
        simp_rw [Finset.sum_mul]
        rw [integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
        simp_rw [(hcoord _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hI2 : ∫ x : Fin n → ℝ, (∑ i, x i ^ 2) * Real.exp (-t * T x) ∂ρ = c * ψ₂ t := by
        have hae_mul : (fun x : Fin n → ℝ ↦ (∑ i, x i ^ 2) * Real.exp (-t * T x)) =ᵐ[ρ]
            fun x ↦ W x * ((T x) ^ 2 * Real.exp (-t * T x)) := by
          filter_upwards [hW_ae_props] with x hx
          rw [hx.2.1, ← mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hx.1).ne']
        rw [integral_congr_ae hae_mul]
        have hind_W_exp : IndepFun W (fun x ↦ (T x) ^ 2 * Real.exp (-t * T x)) ρ :=
          hind_TW.symm.comp measurable_id
            ((measurable_id.pow_const 2).mul ((measurable_id.const_mul (-t)).exp))
        exact hind_W_exp.integral_mul_eq_mul_integral hW_int.aestronglyMeasurable
          (hψ_props ht).2.2.1.aestronglyMeasurable
      have hcomb : (n : ℝ) * φ₂ t * (φ t) ^ (n - 1) =
          c * ((n : ℝ) * ((n : ℝ) - 1) * (φ t) ^ (n - 2) * (φ₁ t) ^ 2 +
            (n : ℝ) * (φ t) ^ (n - 1) * φ₂ t) := by rw [← hI1, hI2, hψ₂_eq ht]
      have hpow_split : (φ t) ^ (n - 1) = (φ t) ^ (n - 2) * φ t := by
        rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
      rw [hpow_split] at hcomb
      have hfac : (n : ℝ) * (φ t) ^ (n - 2) *
          ((1 - c) * φ t * φ₂ t - c * ((n : ℝ) - 1) * (φ₁ t) ^ 2) = 0 := by linarith
      have hpos_fac : 0 < (n : ℝ) * (φ t) ^ (n - 2) := mul_pos hn_pos (pow_pos (hφ_pos ht) _)
      linarith [(mul_eq_zero.mp hfac).resolve_left hpos_fac.ne']
    have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt_one
    have hnc1 : 0 < (n : ℝ) * c - 1 := by linarith [(div_lt_iff₀ hn_pos).mp hc_gt_inv]
    set a : ℝ := (1 - c) / ((n : ℝ) * c - 1)
    have ha : 0 < a := div_pos h1mc hnc1
    have ha_ode : ∀ {t : ℝ}, 0 < t → a * φ t * φ₂ t = (a + 1) * (φ₁ t) ^ 2 := fun {t} ht ↦ by
      have hrel : (1 - c) * (a + 1) = a * (c * ((n : ℝ) - 1)) := by
        have ha_mul : a * ((n : ℝ) * c - 1) = 1 - c := div_mul_cancel₀ (1 - c) hnc1.ne'
        have hdiff : (1 - c) * (a + 1) - a * (c * ((n : ℝ) - 1)) =
            (1 - c) - a * ((n : ℝ) * c - 1) := by ring
        linarith
      have hmul : (1 - c) * (a * φ t * φ₂ t - (a + 1) * (φ₁ t) ^ 2) = 0 := by
        calc (1 - c) * (a * φ t * φ₂ t - (a + 1) * (φ₁ t) ^ 2)
            = a * ((1 - c) * φ t * φ₂ t) - ((1 - c) * (a + 1)) * (φ₁ t) ^ 2 := by ring
          _ = a * (c * ((n : ℝ) - 1) * (φ₁ t) ^ 2) -
                (a * (c * ((n : ℝ) - 1))) * (φ₁ t) ^ 2 := by rw [hode ht, hrel]
          _ = 0 := by ring
      linarith [(mul_eq_zero.mp hmul).resolve_left h1mc.ne']
    let h : ℝ → ℝ := fun t ↦ (φ t) ^ (-1 / a)
    let h₁ : ℝ → ℝ := fun t ↦ -(1 / a) * (φ t) ^ (-1 / a - 1) * φ₁ t
    have hh_d1 : ∀ {t : ℝ}, 0 < t → HasDerivAt h (h₁ t) t := fun {t} ht ↦
      ((hφ_props ht).2.2.2.1.rpow_const (Or.inl (hφ_pos ht).ne')).congr_deriv (by dsimp [h₁]; ring)
    have hh₁_d0 : ∀ t > 0, HasDerivAt h₁ 0 t := fun t ht ↦ by
      have hfun : h₁ = fun s ↦ -(1 / a) * (((fun u ↦ (φ u) ^ (-1 / a - 1)) * φ₁) s) :=
        funext fun _ ↦ mul_assoc _ _ _
      rw [hfun]
      have hdrpow : HasDerivAt (fun s ↦ (φ s) ^ (-1 / a - 1))
          (φ₁ t * (-1 / a - 1) * (φ t) ^ (-1 / a - 1 - 1)) t :=
        (hφ_props ht).2.2.2.1.rpow_const (Or.inl (hφ_pos ht).ne')
      refine ((hdrpow.mul (hφ_props ht).2.2.2.2).const_mul (-(1 / a))).congr_deriv ?_
      have hrpow_split : (φ t) ^ (-1 / a - 1) = (φ t) ^ (-1 / a - 1 - 1) * φ t := by
        rw [← Real.rpow_add_one (hφ_pos ht).ne']; congr 1; ring
      rw [hrpow_split]
      have hker : (-1 / a - 1) * (φ₁ t) ^ 2 + φ t * φ₂ t = 0 := by
        have hstep := ha_ode ht; field_simp [ha.ne']; linarith
      calc -(1 / a) * (φ₁ t * (-1 / a - 1) * (φ t) ^ (-1 / a - 1 - 1) * φ₁ t +
              (φ t) ^ (-1 / a - 1 - 1) * φ t * φ₂ t)
          = -(1 / a) * (φ t) ^ (-1 / a - 1 - 1) *
              ((-1 / a - 1) * (φ₁ t) ^ 2 + φ t * φ₂ t) := by ring
        _ = 0 := by rw [hker, mul_zero]
    set b : ℝ := h₁ 1
    have hb : 0 < b := by
      dsimp only [b, h₁]
      have hrp : 0 < (φ 1) ^ (-1 / a - 1) := Real.rpow_pos_of_pos (hφ_pos zero_lt_one) _
      have hpos1 : 0 < (1 / a) * (φ 1) ^ (-1 / a - 1) * (-φ₁ 1) :=
        mul_pos (mul_pos (div_pos zero_lt_one ha) hrp) (neg_pos.mpr (hφ₁_neg zero_lt_one))
      linarith
    have hh₁_const : ∀ {t : ℝ}, 0 < t → h₁ t = b :=
      fun ht ↦ eq_on_Ioi_of_hasDerivAt_zero hh₁_d0 ht
    have hh_lin_d0 : ∀ t > 0, HasDerivAt (fun s ↦ h s - b * s) 0 t := fun t ht ↦ by
      refine ((hh_d1 ht).sub
        ((hasDerivAt_id t).const_mul b |>.congr_deriv (mul_one b))).congr_deriv ?_
      rw [hh₁_const ht, sub_self]
    set d : ℝ := h 1 - b * 1
    have hh_eq_lin : ∀ {t : ℝ}, 0 < t → h t = d + t * b := fun ht ↦ by
      have heq := eq_on_Ioi_of_hasDerivAt_zero hh_lin_d0 ht
      dsimp only [d] at *; linarith
    have hh_lim : Tendsto h (𝓝[>] 0) (𝓝 1) := by
      have hcont := (Real.continuousAt_rpow_const 1 (-1 / a) (Or.inl one_ne_zero)).tendsto.comp
        (tendsto_laplace_nhdsGT_zero (g := fun u ↦ u) measurable_id hμ_nn)
      simpa only [Function.comp_def, Real.one_rpow] using hcont
    have hlin_lim : Tendsto h (𝓝[>] 0) (𝓝 d) := by
      have hc : Continuous fun t : ℝ ↦ d + t * b := by fun_prop
      have ht0 : Tendsto (fun t : ℝ ↦ d + t * b) (𝓝[>] 0) (𝓝 d) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ht0.congr' (eventually_of_mem self_mem_nhdsWithin
        fun _ (ht : 0 < _) ↦ (hh_eq_lin ht).symm)
    have hd_eq_one : d = 1 := tendsto_nhds_unique hlin_lim hh_lim
    have hφ_closed : ∀ {t : ℝ}, 0 < t → φ t = (1 + t * b) ^ (-a) := fun {t} ht ↦ by
      have hht : (φ t) ^ (-1 / a) = 1 + t * b := by
        change h t = 1 + t * b; rw [hh_eq_lin ht, hd_eq_one]
      calc φ t = (φ t) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (φ t) ^ ((-1 / a) * (-a)) := by congr 1; field_simp [ha.ne']
        _ = ((φ t) ^ (-1 / a)) ^ (-a) := Real.rpow_mul (hφ_pos ht).le _ _
        _ = (1 + t * b) ^ (-a) := by rw [hht]
    let ν : Measure ℝ := gammaScaleMeasure a b
    let _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaScaleMeasure ha hb
    have hlap_eq : ∀ m : ℕ,
        ∫ u, Real.exp (-((m : ℝ) * u)) ∂μ = ∫ u, Real.exp (-((m : ℝ) * u)) ∂ν := fun m ↦ by
      rcases m with _ | k
      · simp
      · have hm_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hlhs : ∫ u, Real.exp (-((k + 1 : ℕ) * u)) ∂μ = (1 + (k + 1 : ℕ) * b) ^ (-a) := by
          simpa only [φ, neg_mul] using hφ_closed hm_pos
        rw [hlhs,
          laplace_gammaScaleMeasure ha hb (lam := (k + 1 : ℕ)) (by linarith [inv_pos.mpr hb])]
    exact ⟨a, ha, b, hb,
      eq_of_laplace_natCast_eq_of_Iic_zero hpos (gammaScaleMeasure_Iic_zero a b) hlap_eq⟩
  · intro hμ
    have hind_vec := indepFun_sampleMean_div_vec_of_isGammaLaw (by omega : 1 ≤ n) hμ
      (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw)
    refine (hind_vec.comp measurable_id measurable_unbiasedSampleStdDev).congr EventuallyEq.rfl ?_
    filter_upwards [hae_pos] with x hx
    have hm_pos : 0 < sampleMean x := sampleMean_pos_of_forall_pos (by omega) hx
    dsimp only [Function.comp_apply, id_eq]
    rw [show (fun i ↦ x i / sampleMean x) = fun i ↦ (sampleMean x)⁻¹ * x i from
        funext fun _ ↦ div_eq_inv_mul _ _,
      unbiasedSampleStdDev_const_mul, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_eq_div]

/-- **Lukacs--Hwang--Hu Gamma characterization (random-variable form)**: for `2 ≤ n`, any
non-degenerate probability measure `μ` supported on `(0, ∞)`, and mutually independent random
variables `X i` with law `μ`, independence of `sampleMean` and
`unbiasedSampleStdDev / sampleMean` holds if and only if `IsGammaLaw μ`. -/
theorem indepFun_sampleMean_unbiasedSampleStdDev_div_iff_isGammaLaw {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Iic 0) = 0)
    (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ unbiasedSampleStdDev (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω)) P ↔
      IsGammaLaw μ := by
  let _ : IsProbabilityMeasure P := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  have hm_mean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  rw [indepFun_comp_iff_of_hasLaw (Z := fun ω i ↦ X i ω) (f := sampleMean)
    (g := fun x ↦ unbiasedSampleStdDev x / sampleMean x) (hind.hasLaw_pi hlaw) hm_mean
    (measurable_unbiasedSampleStdDev.div hm_mean)]
  exact indepFun_sampleMean_unbiasedSampleStdDev_div_pi_iff_isGammaLaw hn hpos hnd

/-- **Two-sample smoothness-free range characterization**: for `n = 2` and any non-degenerate
probability measure `μ` supported on `(0, ∞)`, independence of `sampleMean` and
`sampleRange / sampleMean` holds if and only if `IsGammaLaw μ`. -/
theorem indepFun_sampleMean_sampleRange_div_fin_two_iff_isGammaLaw
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Iic 0) = 0)
    (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 2 → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ sampleRange (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω)) P ↔
      IsGammaLaw μ := by
  rw [← indepFun_sampleMean_unbiasedSampleStdDev_div_iff_isGammaLaw (le_rfl : 2 ≤ 2) hpos hnd hind
    hlaw]
  have hsqrt2_ne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  refine ⟨fun hR ↦ (hR.comp measurable_id (measurable_const_mul (√2)⁻¹)).congr EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ ?_),
    fun hS ↦ (hS.comp measurable_id (measurable_const_mul √2)).congr EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ ?_)⟩
  · dsimp only [Function.comp_apply, id_eq]
    rw [unbiasedSampleStdDev_fin_two_eq_sampleRange_div_sqrt_two]; ring
  · dsimp only [Function.comp_apply, id_eq]
    rw [unbiasedSampleStdDev_fin_two_eq_sampleRange_div_sqrt_two]; field_simp [hsqrt2_ne]

/-- **Two-sample smoothness-free Gini mean-difference characterization**: for `n = 2` and any
non-degenerate probability measure `μ` supported on `(0, ∞)`, independence of `sampleMean` and
`sampleGiniMeanDiff / sampleMean` holds if and only if `IsGammaLaw μ`. -/
theorem indepFun_sampleMean_sampleGiniMeanDiff_div_fin_two_iff_isGammaLaw
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Iic 0) = 0)
    (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 2 → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ sampleGiniMeanDiff (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω)) P ↔
      IsGammaLaw μ := by
  simp_rw [sampleGiniMeanDiff_fin_two_eq_sampleRange]
  exact indepFun_sampleMean_sampleRange_div_fin_two_iff_isGammaLaw hpos hnd hind hlaw

end LukacsHwangHu

/-! ### 5. Canonical Open Conjectures of Lin and Stoyanov (`3 ≤ n`) and Witnesses -/

section LinStoyanovConjecturesAndWitnesses

/-- **Lin--Stoyanov Sample-Range Gamma Characterization Conjecture** (G. D. Lin and
J. M. Stoyanov, 2022, Conjecture 1): for every sample size `3 ≤ n` and every non-degenerate
probability measure `μ` on `ℝ` supported on `(0, ∞)`, independence of `sampleMean` and
`sampleRange / sampleMean` under `Measure.pi (fun _ : Fin n ↦ μ)` implies `IsGammaLaw μ` without
smoothness or density assumptions. -/
def LinStoyanovRangeGammaConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Iic 0) = 0 →
    (∀ c : ℝ, μ ≠ Measure.dirac c) →
    IndepFun (sampleMean : (Fin n → ℝ) → ℝ) (fun x ↦ sampleRange x / sampleMean x)
      (Measure.pi fun _ : Fin n ↦ μ) →
    IsGammaLaw μ

/-- Definitional unfolding of `ProbabilityTheory.LinStoyanovRangeGammaConjecture`. -/
theorem linStoyanovRangeGammaConjecture_def :
    LinStoyanovRangeGammaConjecture =
      (∀ (n : ℕ), 3 ≤ n → ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Iic 0) = 0 →
        (∀ c : ℝ, μ ≠ Measure.dirac c) →
        IndepFun (sampleMean : (Fin n → ℝ) → ℝ) (fun x ↦ sampleRange x / sampleMean x)
          (Measure.pi fun _ : Fin n ↦ μ) →
        IsGammaLaw μ) := rfl

/-- Characterization of `ProbabilityTheory.LinStoyanovRangeGammaConjecture`. -/
@[simp, grind =]
theorem linStoyanovRangeGammaConjecture_iff :
    LinStoyanovRangeGammaConjecture ↔
      ∀ (n : ℕ), 3 ≤ n → ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Iic 0) = 0 →
        (∀ c : ℝ, μ ≠ Measure.dirac c) →
        IndepFun (sampleMean : (Fin n → ℝ) → ℝ) (fun x ↦ sampleRange x / sampleMean x)
          (Measure.pi fun _ : Fin n ↦ μ) →
        IsGammaLaw μ := Iff.rfl

/-- Universe-polymorphic random-variable transfer for `LinStoyanovRangeGammaConjecture`. -/
theorem LinStoyanovRangeGammaConjecture.isGammaLaw_of_iIndepFun
    (hconj : LinStoyanovRangeGammaConjecture) {n : ℕ} (hn : 3 ≤ n) {μ : Measure ℝ}
    [hprob : IsProbabilityMeasure μ] (hpos : μ (Iic 0) = 0) (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hR : IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ sampleRange (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω)) P) :
    IsGammaLaw μ := by
  let _ : IsProbabilityMeasure P := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  have hm_mean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hpi := (indepFun_comp_iff_of_hasLaw (Z := fun ω i ↦ X i ω) (f := sampleMean)
    (g := fun x ↦ sampleRange x / sampleMean x) (hind.hasLaw_pi hlaw) hm_mean
    (measurable_sampleRange.div hm_mean)).mp hR
  exact hconj n hn μ hprob hpos hnd hpi

/-- **Lin--Stoyanov Gini Mean-Difference Gamma Characterization Conjecture** (G. D. Lin and
J. M. Stoyanov, 2022, Conjecture 2): for every sample size `3 ≤ n` and every non-degenerate
probability measure `μ` on `ℝ` supported on `(0, ∞)`, independence of `sampleMean` and
`sampleGiniMeanDiff / sampleMean` under `Measure.pi (fun _ : Fin n ↦ μ)` implies `IsGammaLaw μ`
without smoothness or density assumptions. -/
def LinStoyanovGiniGammaConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Iic 0) = 0 →
    (∀ c : ℝ, μ ≠ Measure.dirac c) →
    IndepFun (sampleMean : (Fin n → ℝ) → ℝ) (fun x ↦ sampleGiniMeanDiff x / sampleMean x)
      (Measure.pi fun _ : Fin n ↦ μ) →
    IsGammaLaw μ

/-- Definitional unfolding of `ProbabilityTheory.LinStoyanovGiniGammaConjecture`. -/
theorem linStoyanovGiniGammaConjecture_def :
    LinStoyanovGiniGammaConjecture =
      (∀ (n : ℕ), 3 ≤ n → ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Iic 0) = 0 →
        (∀ c : ℝ, μ ≠ Measure.dirac c) →
        IndepFun (sampleMean : (Fin n → ℝ) → ℝ) (fun x ↦ sampleGiniMeanDiff x / sampleMean x)
          (Measure.pi fun _ : Fin n ↦ μ) →
        IsGammaLaw μ) := rfl

/-- Characterization of `ProbabilityTheory.LinStoyanovGiniGammaConjecture`. -/
@[simp, grind =]
theorem linStoyanovGiniGammaConjecture_iff :
    LinStoyanovGiniGammaConjecture ↔
      ∀ (n : ℕ), 3 ≤ n → ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Iic 0) = 0 →
        (∀ c : ℝ, μ ≠ Measure.dirac c) →
        IndepFun (sampleMean : (Fin n → ℝ) → ℝ) (fun x ↦ sampleGiniMeanDiff x / sampleMean x)
          (Measure.pi fun _ : Fin n ↦ μ) →
        IsGammaLaw μ := Iff.rfl

/-- Universe-polymorphic random-variable transfer for `LinStoyanovGiniGammaConjecture`. -/
theorem LinStoyanovGiniGammaConjecture.isGammaLaw_of_iIndepFun
    (hconj : LinStoyanovGiniGammaConjecture) {n : ℕ} (hn : 3 ≤ n) {μ : Measure ℝ}
    [hprob : IsProbabilityMeasure μ] (hpos : μ (Iic 0) = 0) (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hG : IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ sampleGiniMeanDiff (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω)) P) :
    IsGammaLaw μ := by
  let _ : IsProbabilityMeasure P := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  have hm_mean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hpi := (indepFun_comp_iff_of_hasLaw (Z := fun ω i ↦ X i ω) (f := sampleMean)
    (g := fun x ↦ sampleGiniMeanDiff x / sampleMean x) (hind.hasLaw_pi hlaw) hm_mean
    (measurable_sampleGiniMeanDiff.div hm_mean)).mp hG
  exact hconj n hn μ hprob hpos hnd hpi

/-- **Nontrivial positive witness**: `gammaScaleMeasure 2 3` satisfies all standing measure
hypotheses and achieves independence of `sampleMean` with `unbiasedSampleStdDev / sampleMean`,
`sampleRange / sampleMean`, and `sampleGiniMeanDiff / sampleMean` for `n = 3`. -/
theorem gammaScaleMeasure_two_three_witness :
    let μ := gammaScaleMeasure 2 3
    let ρ := Measure.pi fun _ : Fin 3 ↦ μ
    IsGammaLaw μ ∧ IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧ (∀ c : ℝ, μ ≠ Measure.dirac c) ∧
      IndepFun (sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ unbiasedSampleStdDev x / sampleMean x) ρ ∧
      IndepFun (sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ sampleRange x / sampleMean x) ρ ∧
      IndepFun (sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ sampleGiniMeanDiff x / sampleMean x) ρ := by
  intro μ ρ
  have hγ : IsGammaLaw μ := isGammaLaw_gammaScaleMeasure zero_lt_two (by norm_num)
  let _ : IsProbabilityMeasure μ := hγ.isProbabilityMeasure
  have hind_pi : iIndepFun (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) ρ :=
    iIndepFun_pi (μ := fun _ : Fin 3 ↦ μ) fun _ ↦ aemeasurable_id
  have hlaw_pi : ∀ i : Fin 3, HasLaw (fun x : Fin 3 → ℝ ↦ x i) μ ρ :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ μ) i).hasLaw
  exact ⟨hγ, inferInstance, hγ.measure_Iic_zero, hγ.ne_dirac,
    (indepFun_sampleMean_unbiasedSampleStdDev_div_pi_iff_isGammaLaw (by decide : 2 ≤ 3)
      hγ.measure_Iic_zero hγ.ne_dirac).mpr hγ,
    indepFun_sampleMean_sampleRange_div_of_isGammaLaw (by decide : 1 ≤ 3) hγ hind_pi hlaw_pi,
    indepFun_sampleMean_sampleGiniMeanDiff_div_of_isGammaLaw (by decide : 1 ≤ 3) hγ hind_pi hlaw_pi⟩

/-- **Sharpness witness for non-degeneracy (`∀ c, μ ≠ Measure.dirac c`)**: the degenerate positive
law `Measure.dirac 1` is a probability measure with `Measure.dirac 1 (Iic 0) = 0` whose sample mean
is almost surely equal to `1` and therefore independent of `unbiasedSampleStdDev / sampleMean`,
`sampleRange / sampleMean`, and `sampleGiniMeanDiff / sampleMean` for every `1 ≤ n`, yet
`¬ IsGammaLaw (Measure.dirac 1)`. -/
theorem dirac_one_indepFun_not_isGammaLaw_witness {n : ℕ} (hn : 1 ≤ n) :
    let μ : Measure ℝ := Measure.dirac 1
    let ρ := Measure.pi fun _ : Fin n ↦ μ
    IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧
      ((sampleMean : (Fin n → ℝ) → ℝ) =ᵐ[ρ] fun _ ↦ (1 : ℝ)) ∧
      IndepFun (sampleMean : (Fin n → ℝ) → ℝ)
        (fun x ↦ unbiasedSampleStdDev x / sampleMean x) ρ ∧
      IndepFun (sampleMean : (Fin n → ℝ) → ℝ)
        (fun x ↦ sampleRange x / sampleMean x) ρ ∧
      IndepFun (sampleMean : (Fin n → ℝ) → ℝ)
        (fun x ↦ sampleGiniMeanDiff x / sampleMean x) ρ ∧
      ¬ IsGammaLaw μ := by
  intro μ ρ
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hIic : μ (Iic 0) = 0 := by
    rw [Measure.dirac_apply' 1 measurableSet_Iic, Set.indicator_of_notMem]; simp
  have hae_coord : ∀ᵐ x ∂ρ, ∀ i : Fin n, x i = 1 :=
    ae_all_iff.mpr fun i ↦ ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw).ae_eq_of_dirac
  have hae_mean : (sampleMean : (Fin n → ℝ) → ℝ) =ᵐ[ρ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae_coord] with x hx
    rw [show x = fun _ ↦ (1 : ℝ) from funext hx, sampleMean_const]
  exact ⟨inferInstance, hIic, hae_mean,
    (indepFun_const_left (1 : ℝ) _).congr hae_mean.symm EventuallyEq.rfl,
    (indepFun_const_left (1 : ℝ) _).congr hae_mean.symm EventuallyEq.rfl,
    (indepFun_const_left (1 : ℝ) _).congr hae_mean.symm EventuallyEq.rfl,
    fun hγ ↦ hγ.ne_dirac 1 rfl⟩

end LinStoyanovConjecturesAndWitnesses

end ProbabilityTheory

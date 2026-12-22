module

public import PaperLib.Data.Fin.DescendingSort
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Asymptotic Expectations and Tail Averages of Descending Order Statistics

This module develops finite-sample and asymptotic expectation theory for descending order statistics
`Tuple.descendingSort` of independent identically distributed real random variables under standard
Lean axioms:

- **Beta–quantile and Binomial-tail representations**: pushes the product-measure law of the
  descending order statistic $X_{(h)}$ (indexed from $0$, so $h = 0$ is the sample maximum) to
  the pushforward of `betaMeasure ((h : ℝ) + 1) ((n : ℝ) - h)` under
  $u \mapsto \mu.\mathrm{quantile}(1 - u)$, establishes sharp $L^1$ integrability criteria via
  `Integrable id μ`, and derives the exact finite-$n$ identity equating the normalized tail average
  $n^{-1} \sum_{i \ge k} \mathbb{E}[X_{(i)}]$ to the `Bin(n - 1, u)` upper-tail integral against
  $\mu.\mathrm{quantile}(1 - u)$.
- **Pinsker–KL Beta concentration**: proves $2(u - p)^2 \le \mathrm{kl}(p \,\|\, u)$, deduces
  uniform exponential decay of `betaPDFReal ((k : ℝ) + 1) (((m - k : ℕ) : ℝ) + 1)` outside
  neighborhoods of $k / m$, and proves weak convergence of Beta expectations for $L^1((0, 1))$
  test functions continuous at $x \in (0, 1)$, specializing to
  $\mathbb{E}[X_{(h_n)}] \to \mu.\mathrm{quantile}(1 - x)$.
- **Binomial-tail $L^1$ integral limit**: combines Chebyshev's inequality for `Bin(n - 1, u)` with
  dominated convergence to prove that for every $\varphi \in L^1((0, 1))$,
  $\int_{(0, 1)} \varphi(u)\,\mathbb{P}[\mathrm{Bin}(n - 1, u) \ge h_n]\,du \to
  \int_{(x, 1)} \varphi(u)\,du$ whenever $h_n / n \to x \in (0, 1)$, yielding
  $n^{-1} \sum_{i \ge h_n} \mathbb{E}[X_{(i)}] \to \int_{(x, 1)} \mu.\mathrm{quantile}(1 - u)\,du$.
- **Concrete evaluations and sharpness witnesses**: verifies the exact expectations at $n = 2$ for
  the standard uniform law, and proves counterexamples showing that continuity at $x$, integrability
  on $(0, 1)$, and strict inequality $u \neq x$ cannot be dropped.

## Main declarations

- `ProbabilityTheory.map_descendingSort_eval_pi_eq_map_betaMeasure_quantile`,
  `ProbabilityTheory.hasLaw_descendingSort_eval_iid`,
  `ProbabilityTheory.integrableOn_quantile_one_sub_iff`,
  `ProbabilityTheory.integrable_quantile_one_sub_betaMeasure`,
  `ProbabilityTheory.integrable_descendingSort_eval_pi`,
  `ProbabilityTheory.integrable_descendingSort_eval_iid`,
  `ProbabilityTheory.integral_descendingSort_eval_pi`,
  `ProbabilityTheory.integral_descendingSort_eval_iid`: exact Beta–quantile law, integrability, and
  expectation identities for descending order statistics.
- `ProbabilityTheory.betaPDFReal_div_eq_choose_mul_pow`,
  `ProbabilityTheory.inv_mul_sum_betaPDFReal_eq_sum_Icc`,
  `ProbabilityTheory.inv_mul_sum_betaPDFReal_eq_binomial_tail`,
  `ProbabilityTheory.inv_mul_sum_integral_descendingSort_eq_binomial_tail`,
  `ProbabilityTheory.inv_mul_sum_integral_descendingSort_eq_binomial_tail_prob`,
  `ProbabilityTheory.inv_mul_sum_integral_descendingSort_eq_binomial_tail_iid`: finite-$n$
  Beta–Binomial density identity and exact Binomial-tail integral representation for normalized sums
  of descending order-statistic expectations.
- `ProbabilityTheory.two_mul_sq_le_binaryKL`,
  `ProbabilityTheory.betaPDFReal_le_add_one_mul_exp`,
  `ProbabilityTheory.tendsto_integral_betaMeasure_of_continuousAt`,
  `ProbabilityTheory.tendsto_integral_descendingSort_eval_pi`,
  `ProbabilityTheory.tendsto_integral_descendingSort_eval`: binary KL quadratic lower bound, uniform
  Beta PDF exponential tail bound, and asymptotic convergence of Beta and descending order-statistic
  expectations.
- `ProbabilityTheory.tendsto_binomial_tail_of_lt`,
  `ProbabilityTheory.tendsto_binomial_tail_of_gt`,
  `ProbabilityTheory.tendsto_setIntegral_mul_binomial_tail`,
  `ProbabilityTheory.tendsto_inv_mul_sum_integral_descendingSort`,
  `ProbabilityTheory.tendsto_inv_mul_sum_integral_descendingSort_iid`,
  `ProbabilityTheory.setIntegral_quantile_one_sub_Ioo_eq`: pointwise Chebyshev tail limits,
  dominated convergence $L^1$ integral limit, and asymptotic normalized tail-average limit.
- `ProbabilityTheory.integral_descendingSort_two_uniform`,
  `ProbabilityTheory.not_tendsto_integral_betaMeasure_step_witness`,
  `ProbabilityTheory.not_tendsto_binomial_tail_at_diagonal_witness`,
  `ProbabilityTheory.not_tendsto_integral_betaMeasure_not_integrableOn_witness`: concrete $n = 2$
  uniform evaluation and hypothesis-sharpness counterexamples.

## References

* Andrea Baiocchi, Asmad Razzaque, *Asymptotic analysis of sum-rate under SIC*, arXiv:2405.12937
  (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Finset
open scoped Topology ProbabilityTheory

namespace ProbabilityTheory

section BetaQuantileAndBinomialTail

private lemma fin_rev_cast_add_one {n : ℕ} (h : Fin n) :
    ((h.rev : ℕ) : ℝ) + 1 = (n : ℝ) - h := by
  rw [Fin.val_rev, Nat.cast_sub h.isLt]
  push_cast
  ring

private lemma nat_sub_fin_rev_cast {n : ℕ} (h : Fin n) :
    (n : ℝ) - (h.rev : ℝ) = (h : ℝ) + 1 := by
  linarith [fin_rev_cast_add_one h]

private lemma measurable_descendingSort_eval {n : ℕ} (h : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ Tuple.descendingSort x h) := by
  have heq : (fun x : Fin n → ℝ ↦ Tuple.descendingSort x h) = TauCeti.orderStatistic h.rev := by
    funext x
    exact Tuple.descendingSort_apply_eq_orderStatistic_rev x h
  rw [heq]
  exact TauCeti.measurable_orderStatistic h.rev

private lemma betaPDFReal_eq_zero_of_notMem {a b u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal a b u = 0 := by
  rw [betaPDFReal, ite_eq_right (show ¬ (0 < u ∧ u < 1) from hu)]

private lemma integral_betaPDFReal_mul_eq_setIntegral (a b : ℝ) (g : ℝ → ℝ) :
    ∫ u, betaPDFReal a b u * g u = ∫ u in Set.Ioo (0 : ℝ) 1, betaPDFReal a b u * g u := by
  have hind : (fun u ↦ betaPDFReal a b u * g u) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ betaPDFReal a b u * g u) := by
    funext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, betaPDFReal_eq_zero_of_notMem hu, zero_mul]
  conv_lhs => rw [hind]
  exact integral_indicator measurableSet_Ioo

/-- The law of the $h$-th descending order statistic of $n$ independent draws from $\mu$ is the
pushforward of $\mathrm{Beta}(h + 1, n - h)$ under $u \mapsto \mu.\mathrm{quantile}(1 - u)$. -/
theorem map_descendingSort_eval_pi_eq_map_betaMeasure_quantile {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : Fin n) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ Tuple.descendingSort x h) =
      (betaMeasure ((h : ℝ) + 1) ((n : ℝ) - h)).map (fun u ↦ μ.quantile (1 - u)) := by
  have heq : (fun x : Fin n → ℝ ↦ Tuple.descendingSort x h) = TauCeti.orderStatistic h.rev := by
    funext x
    exact Tuple.descendingSort_apply_eq_orderStatistic_rev x h
  have hsub : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  rw [heq, TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile h.rev,
    fin_rev_cast_add_one h, nat_sub_fin_rev_cast h,
    ← TauCeti.Probability.betaMeasure_map_one_sub ((h : ℝ) + 1) ((n : ℝ) - h),
    Measure.map_map μ.measurable_quantile hsub]
  rfl

/-- Random-variable `HasLaw` form of
`ProbabilityTheory.map_descendingSort_eval_pi_eq_map_betaMeasure_quantile`: for an independent
family $Y : \mathrm{Fin}\,n \to \Omega \to \mathbb{R}$ with common law $\mu$,
$\mathrm{descendingSort}(Y(\omega))_h$ has law $\mathrm{Beta}(h + 1, n - h)$ pushed forward by
$u \mapsto \mu.\mathrm{quantile}(1 - u)$. -/
theorem hasLaw_descendingSort_eval_iid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P)
    (h : Fin n) :
    HasLaw (fun ω ↦ Tuple.descendingSort (fun i ↦ Y i ω) h)
      ((betaMeasure ((h : ℝ) + 1) ((n : ℝ) - h)).map (fun u ↦ μ.quantile (1 - u))) P := by
  rw [← map_descendingSort_eval_pi_eq_map_betaMeasure_quantile h]
  exact (hasLaw_map (measurable_descendingSort_eval h).aemeasurable).comp (hindep.hasLaw_pi hlaw)

private lemma map_sub_left_volume_Ioo :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro hu <;> constructor <;> linarith
  have hmeas : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  conv_lhs => rw [← hpre, ← Measure.restrict_map hmeas measurableSet_Ioo]
  rw [Measure.map_sub_left_eq_self]

/-- The reflected quantile function $u \mapsto \mu.\mathrm{quantile}(1 - u)$ is integrable on
$(0, 1)$ with respect to Lebesgue measure if and only if $\mu$ has a finite first moment. -/
theorem integrableOn_quantile_one_sub_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IntegrableOn (fun u ↦ μ.quantile (1 - u)) (Set.Ioo (0 : ℝ) 1) ↔ Integrable id μ := by
  have hmeas : AEMeasurable (fun u : ℝ ↦ 1 - u) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (measurable_const.sub measurable_id).aemeasurable
  have hiff : IntegrableOn (fun u ↦ μ.quantile (1 - u)) (Set.Ioo (0 : ℝ) 1) ↔
      Integrable μ.quantile ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u ↦ 1 - u)) := by
    simpa only [IntegrableOn, Function.comp_def] using
      (integrable_map_measure μ.measurable_quantile.aestronglyMeasurable hmeas).symm
  rw [hiff, map_sub_left_volume_Ioo]
  exact μ.integrableOn_quantile_iff

private lemma betaPDFReal_le_inv_beta_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (u : ℝ) :
    betaPDFReal a b u ≤ 1 / beta a b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [betaPDFReal]
  split_ifs with hu
  · have h1 : u ^ (a - 1) ≤ 1 := Real.rpow_le_one hu.1.le hu.2.le (by linarith)
    have h2 : (1 - u) ^ (b - 1) ≤ 1 :=
      Real.rpow_le_one (by linarith [hu.2]) (by linarith [hu.1]) (by linarith)
    have hinv : 0 ≤ 1 / beta a b := one_div_nonneg.mpr (beta_pos ha0 hb0).le
    have h3 : 1 / beta a b * u ^ (a - 1) ≤ 1 / beta a b * 1 := mul_le_mul_of_nonneg_left h1 hinv
    calc
      1 / beta a b * u ^ (a - 1) * (1 - u) ^ (b - 1)
          ≤ (1 / beta a b * 1) * (1 - u) ^ (b - 1) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith [hu.2]) _)
      _ ≤ (1 / beta a b * 1) * 1 :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hinv zero_le_one)
      _ = 1 / beta a b := by ring
  · exact one_div_nonneg.mpr (beta_pos ha0 hb0).le

private lemma integrable_betaPDFReal_mul_of_integrableOn {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1)) :
    Integrable (fun u ↦ betaPDFReal a b u * g u) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hind : (fun u ↦ betaPDFReal a b u * g u) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ betaPDFReal a b u * g u) := by
    funext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, betaPDFReal_eq_zero_of_notMem hu, zero_mul]
  rw [hind, integrable_indicator_iff measurableSet_Ioo]
  refine (hg.abs.const_mul (1 / beta a b)).mono'
    ((measurable_betaPDFReal a b).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.Probability.betaPDFReal_nonneg ha0 hb0 u)]
  exact mul_le_mul_of_nonneg_right (betaPDFReal_le_inv_beta_of_one_le ha hb u) (abs_nonneg _)

/-- If $\mu$ has a finite first moment, then $u \mapsto \mu.\mathrm{quantile}(1 - u)$ is
integrable with respect to $\mathrm{Beta}(h + 1, n - h)$ for every $h \in \mathrm{Fin}\,n$. -/
theorem integrable_quantile_one_sub_betaMeasure {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (h : Fin n) :
    Integrable (fun u ↦ μ.quantile (1 - u)) (betaMeasure ((h : ℝ) + 1) ((n : ℝ) - h)) := by
  have ha : 1 ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hb : 1 ≤ (n : ℝ) - h := by
    have hcast : (h : ℝ) + 1 ≤ n := by exact_mod_cast h.isLt
    linarith
  rw [TauCeti.Probability.integrable_betaMeasure_iff (by linarith) (by linarith)]
  simp only [smul_eq_mul]
  exact integrable_betaPDFReal_mul_of_integrableOn ha hb
    ((integrableOn_quantile_one_sub_iff μ).mpr hμ)

/-- Every descending order statistic of $n$ independent $\mu$-distributed coordinates is integrable
under `Measure.pi` whenever $\mu$ has a finite first moment. -/
theorem integrable_descendingSort_eval_pi {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (h : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ Tuple.descendingSort x h) (Measure.pi fun _ ↦ μ) := by
  have hm : AEMeasurable (fun x : Fin n → ℝ ↦ Tuple.descendingSort x h) (Measure.pi fun _ ↦ μ) :=
    (measurable_descendingSort_eval h).aemeasurable
  have h1 : Integrable id ((Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ Tuple.descendingSort x h)) ↔
      Integrable (fun x : Fin n → ℝ ↦ Tuple.descendingSort x h) (Measure.pi fun _ ↦ μ) :=
    integrable_map_measure aestronglyMeasurable_id hm
  have h2 : Integrable id
      ((betaMeasure ((h : ℝ) + 1) ((n : ℝ) - h)).map (fun u ↦ μ.quantile (1 - u))) ↔
      Integrable (fun u ↦ μ.quantile (1 - u)) (betaMeasure ((h : ℝ) + 1) ((n : ℝ) - h)) :=
    integrable_map_measure aestronglyMeasurable_id
      (μ.measurable_quantile.comp (measurable_const.sub measurable_id)).aemeasurable
  rw [← h1, map_descendingSort_eval_pi_eq_map_betaMeasure_quantile h, h2]
  exact integrable_quantile_one_sub_betaMeasure hμ h

/-- Random-variable `HasLaw` integrability for descending order statistics of an i.i.d. sample
with finite first moment. -/
theorem integrable_descendingSort_eval_iid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P)
    (h : Fin n) :
    Integrable (fun ω ↦ Tuple.descendingSort (fun i ↦ Y i ω) h) P := by
  have hpi := integrable_descendingSort_eval_pi (n := n) hμ h
  simpa only [Function.comp_def] using (hindep.hasLaw_pi hlaw).integrable_comp hpi

/-- Exact Beta–quantile formula for the expectation of the $h$-th descending order statistic of
$n$ independent draws from $\mu$ under `Measure.pi`. -/
theorem integral_descendingSort_eval_pi {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : Fin n) :
    ∫ x : Fin n → ℝ, Tuple.descendingSort x h ∂(Measure.pi fun _ ↦ μ) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        betaPDFReal ((h : ℝ) + 1) ((n : ℝ) - h) u * μ.quantile (1 - u) := by
  have hmeas_q : Measurable (fun u : ℝ ↦ μ.quantile (1 - u)) :=
    μ.measurable_quantile.comp (measurable_const.sub measurable_id)
  have ha : 0 < (h : ℝ) + 1 := by positivity
  have hb : 0 < (n : ℝ) - h := by
    have hlt : (h : ℝ) < n := by exact_mod_cast h.isLt
    linarith
  calc
    ∫ x : Fin n → ℝ, Tuple.descendingSort x h ∂(Measure.pi fun _ ↦ μ)
        = ∫ y, y ∂((Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ Tuple.descendingSort x h)) := by
      symm
      exact integral_map (measurable_descendingSort_eval h).aemeasurable aestronglyMeasurable_id
    _ = ∫ y, y ∂((betaMeasure ((h : ℝ) + 1) ((n : ℝ) - h)).map
          (fun u ↦ μ.quantile (1 - u))) := by
      rw [map_descendingSort_eval_pi_eq_map_betaMeasure_quantile h]
    _ = ∫ u, μ.quantile (1 - u) ∂betaMeasure ((h : ℝ) + 1) ((n : ℝ) - h) :=
      integral_map hmeas_q.aemeasurable aestronglyMeasurable_id
    _ = ∫ u, betaPDFReal ((h : ℝ) + 1) ((n : ℝ) - h) u * μ.quantile (1 - u) := by
      simpa only [smul_eq_mul] using
        TauCeti.Probability.integral_betaMeasure_eq ha hb (fun u ↦ μ.quantile (1 - u))
    _ = ∫ u in Set.Ioo (0 : ℝ) 1,
          betaPDFReal ((h : ℝ) + 1) ((n : ℝ) - h) u * μ.quantile (1 - u) :=
      integral_betaPDFReal_mul_eq_setIntegral _ _ _

/-- Random-variable `HasLaw` form of `ProbabilityTheory.integral_descendingSort_eval_pi`. -/
theorem integral_descendingSort_eval_iid {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P)
    (h : Fin n) :
    ∫ ω, Tuple.descendingSort (fun i ↦ Y i ω) h ∂P =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        betaPDFReal ((h : ℝ) + 1) ((n : ℝ) - h) u * μ.quantile (1 - u) := by
  have hcomp := (hindep.hasLaw_pi hlaw).integral_comp
    (measurable_descendingSort_eval h).aestronglyMeasurable
  rw [← integral_descendingSort_eval_pi h]
  simpa only [Function.comp_def] using hcomp

/-- Pure Beta–Binomial density identity: for $0 < n$, $i \in \mathrm{Fin}\,n$, and $u \in (0, 1)$,
$\frac{1}{n} \mathrm{betaPDFReal}(i + 1, n - i; u) = \binom{n - 1}{i} u^i (1 - u)^{n - 1 - i}$. -/
theorem betaPDFReal_div_eq_choose_mul_pow {n : ℕ} (hn : 0 < n) (i : Fin n)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal ((i : ℝ) + 1) ((n : ℝ) - i) u / n =
      ((n - 1).choose i : ℝ) * u ^ (i : ℕ) * (1 - u) ^ (n - 1 - i) := by
  have hi : (i : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
  have hsub1 : ((n - 1 - (i : ℕ) : ℕ) : ℝ) + 1 = (n : ℝ) - i := by
    have h1 : n - 1 - (i : ℕ) + 1 = n - (i : ℕ) := by omega
    have hcast : ((n - (i : ℕ) : ℕ) : ℝ) = (n : ℝ) - i := by rw [Nat.cast_sub i.isLt.le]
    rw [← hcast, ← h1]
    push_cast
    ring
  have hsum : ((i : ℝ) + 1) + ((n : ℝ) - i) = (n : ℝ) + 1 := by ring
  have hbeta : beta ((i : ℝ) + 1) ((n : ℝ) - i) =
      ((i : ℕ).factorial : ℝ) * ((n - 1 - (i : ℕ)).factorial : ℝ) / (n.factorial : ℝ) := by
    rw [beta, hsum, ← hsub1, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial]
  have hchoose : ((n - 1).choose i : ℝ) * ((i : ℕ).factorial : ℝ) *
      ((n - 1 - (i : ℕ)).factorial : ℝ) = ((n - 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn.ne').symm
  have hchoose' : ((n - 1).choose i : ℝ) * ((i : ℕ).factorial : ℝ) *
      ((n - 1 - (i : ℕ)).factorial : ℝ) * (n : ℝ) = (n.factorial : ℝ) := by
    rw [hchoose, hfac]; ring
  rw [betaPDFReal, ite_eq_left (show 0 < u ∧ u < 1 from ⟨hu.1, hu.2⟩),
    add_sub_cancel_right, hbeta, ← hsub1, add_sub_cancel_right,
    Real.rpow_natCast, Real.rpow_natCast]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hi0 : ((i : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hni0 : ((n - 1 - (i : ℕ)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcoeff : 1 / (((i : ℕ).factorial : ℝ) * ((n - 1 - (i : ℕ)).factorial : ℝ) /
      (n.factorial : ℝ)) / (n : ℝ) = ((n - 1).choose i : ℝ) := by
    rw [one_div_div, div_div, div_eq_iff (mul_ne_zero (mul_ne_zero hi0 hni0) hn0)]
    linarith [hchoose']
  calc
    1 / (((i : ℕ).factorial : ℝ) * ((n - 1 - (i : ℕ)).factorial : ℝ) / (n.factorial : ℝ)) *
          u ^ (i : ℕ) * (1 - u) ^ (n - 1 - (i : ℕ)) / (n : ℝ)
        = (1 / (((i : ℕ).factorial : ℝ) * ((n - 1 - (i : ℕ)).factorial : ℝ) /
            (n.factorial : ℝ)) / (n : ℝ)) * (u ^ (i : ℕ) * (1 - u) ^ (n - 1 - (i : ℕ))) := by
      ring
    _ = ((n - 1).choose i : ℝ) * u ^ (i : ℕ) * (1 - u) ^ (n - 1 - (i : ℕ)) := by
      rw [hcoeff]; ring

/-- Finite-$n$ Beta–Binomial sum identity: for $0 < n$, $k \in \mathbb{N}$, and $u \in (0, 1)$,
the normalized sum of Beta densities equals the `Finset.Icc` Binomial upper tail sum. -/
theorem inv_mul_sum_betaPDFReal_eq_sum_Icc {n : ℕ} (hn : 0 < n) (k : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (n : ℝ)⁻¹ * ∑ i : Fin n with k ≤ i.val, betaPDFReal ((i : ℝ) + 1) ((n : ℝ) - i) u =
      ∑ j ∈ Finset.Icc k (n - 1), ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j) := by
  rw [Finset.mul_sum]
  have hterm : ∑ i : Fin n with k ≤ i.val,
      (n : ℝ)⁻¹ * betaPDFReal ((i : ℝ) + 1) ((n : ℝ) - i) u =
      ∑ i : Fin n with k ≤ i.val,
        ((n - 1).choose (i : ℕ) : ℝ) * u ^ (i : ℕ) * (1 - u) ^ (n - 1 - (i : ℕ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inv_mul_eq_div, betaPDFReal_div_eq_choose_mul_pow hn i hu]
  rw [hterm]
  refine Finset.sum_nbij (fun i : Fin n ↦ (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_Icc.mpr ⟨hi, Nat.le_sub_one_of_lt i.isLt⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    have hjn : j < n := Nat.lt_of_le_of_lt hj.2 (Nat.sub_lt hn zero_lt_one)
    refine ⟨⟨j, hjn⟩, ?_, rfl⟩
    simp [hj.1]
  · intro i _
    rfl

/-- Finite-$n$ Beta–Binomial tail probability identity: for $0 < n$, $k \in \mathbb{N}$, and
$u \in (0, 1)$, the normalized sum of Beta densities equals
`Bin(n - 1, ⟨u, ...⟩).real {j | k ≤ j}`. -/
theorem inv_mul_sum_betaPDFReal_eq_binomial_tail {n : ℕ} (hn : 0 < n) (k : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (n : ℝ)⁻¹ * ∑ i : Fin n with k ≤ i.val, betaPDFReal ((i : ℝ) + 1) ((n : ℝ) - i) u =
      Bin(n - 1, ⟨u, hu.1.le, hu.2.le⟩).real {j | k ≤ j} := by
  rw [inv_mul_sum_betaPDFReal_eq_sum_Icc hn k hu,
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
  exact TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
    ⟨u, hu.1.le, hu.2.le⟩

/-- Exact finite-$n$ Binomial-tail sum identity for descending order-statistic expectations under
`Measure.pi`. -/
theorem inv_mul_sum_integral_descendingSort_eq_binomial_tail {n : ℕ} (hn : 0 < n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) (k : ℕ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n with k ≤ i.val,
        ∫ x : Fin n → ℝ, Tuple.descendingSort x i ∂(Measure.pi fun _ ↦ μ) =
      ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile (1 - u) *
        (∑ j ∈ Finset.Icc k (n - 1),
          ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j)) := by
  have hpi (i : Fin n) :
      ∫ x : Fin n → ℝ, Tuple.descendingSort x i ∂(Measure.pi fun _ ↦ μ) =
        ∫ u in Set.Ioo (0 : ℝ) 1,
          betaPDFReal ((i : ℝ) + 1) ((n : ℝ) - i) u * μ.quantile (1 - u) :=
    integral_descendingSort_eval_pi i
  have hint (i : Fin n) :
      IntegrableOn (fun u ↦ betaPDFReal ((i : ℝ) + 1) ((n : ℝ) - i) u * μ.quantile (1 - u))
        (Set.Ioo (0 : ℝ) 1) := by
    have ha : 1 ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hb : 1 ≤ (n : ℝ) - i := by
      have hcast : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      linarith
    exact (integrable_betaPDFReal_mul_of_integrableOn ha hb
      ((integrableOn_quantile_one_sub_iff μ).mpr hμ)).integrableOn
  simp_rw [hpi]
  rw [← integral_finsetSum _ (fun i _ ↦ hint i), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n with k ≤ i.val,
          betaPDFReal ((i : ℝ) + 1) ((n : ℝ) - i) u * μ.quantile (1 - u)
        = μ.quantile (1 - u) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n with k ≤ i.val,
            betaPDFReal ((i : ℝ) + 1) ((n : ℝ) - i) u) := by
      rw [← Finset.sum_mul, mul_comm _ (μ.quantile (1 - u)), mul_left_comm]
    _ = μ.quantile (1 - u) *
          (∑ j ∈ Finset.Icc k (n - 1),
            ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j)) := by
      rw [inv_mul_sum_betaPDFReal_eq_sum_Icc hn k hu]

/-- Exact finite-$n$ Binomial-tail probability form of
`ProbabilityTheory.inv_mul_sum_integral_descendingSort_eq_binomial_tail`. -/
theorem inv_mul_sum_integral_descendingSort_eq_binomial_tail_prob {n : ℕ} (hn : 0 < n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) (k : ℕ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n with k ≤ i.val,
        ∫ x : Fin n → ℝ, Tuple.descendingSort x i ∂(Measure.pi fun _ ↦ μ) =
      ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile (1 - u) *
        Bin(n - 1, Set.projIcc 0 1 zero_le_one u).real {j | k ≤ j} := by
  rw [inv_mul_sum_integral_descendingSort_eq_binomial_tail hn hμ k]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hmem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  rw [Set.projIcc_of_mem zero_le_one hmem,
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta,
    TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta ⟨u, hmem⟩]

/-- Random-variable `HasLaw` form of
`ProbabilityTheory.inv_mul_sum_integral_descendingSort_eq_binomial_tail`. -/
theorem inv_mul_sum_integral_descendingSort_eq_binomial_tail_iid {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {Y : Fin n → Ω → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) μ P) (k : ℕ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n with k ≤ i.val,
        ∫ ω, Tuple.descendingSort (fun j ↦ Y j ω) i ∂P =
      ∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile (1 - u) *
        (∑ j ∈ Finset.Icc k (n - 1),
          ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j)) := by
  have hl := hindep.hasLaw_pi hlaw
  have heq (i : Fin n) :
      ∫ ω, Tuple.descendingSort (fun j ↦ Y j ω) i ∂P =
        ∫ x : Fin n → ℝ, Tuple.descendingSort x i ∂(Measure.pi fun _ ↦ μ) := by
    simpa only [Function.comp_def] using
      hl.integral_comp (measurable_descendingSort_eval i).aestronglyMeasurable
  simp_rw [heq]
  exact inv_mul_sum_integral_descendingSort_eq_binomial_tail hn hμ k

end BetaQuantileAndBinomialTail

section PinskerKLAndBetaConcentration

/-- Elementary Pinsker quadratic lower bound for the binary Kullback–Leibler divergence:
$2(u - p)^2 \le p \log(p / u) + (1 - p) \log((1 - p) / (1 - u))$ for $p, u \in (0, 1)$. -/
theorem two_mul_sq_le_binaryKL {p u : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (u - p) ^ 2 ≤ p * Real.log (p / u) + (1 - p) * Real.log ((1 - p) / (1 - u)) := by
  let f : ℝ → ℝ := fun t ↦
    p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)) - 2 * (t - p) ^ 2
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f ((t - p) * (1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have hpt : p / t ≠ 0 := div_ne_zero hp.1.ne' ht0
    have hq : (1 - p) / (1 - t) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp.2.ne') h1t
    have hd1 : HasDerivAt (fun s ↦ p / s) (p * -(t ^ 2)⁻¹) t :=
      ((hasDerivAt_inv ht0).const_mul p).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
    have hd2 : HasDerivAt (fun s ↦ Real.log (p / s)) ((p * -(t ^ 2)⁻¹) / (p / t)) t :=
      hd1.log hpt
    have hd3 : HasDerivAt (fun s ↦ (1 - p) / (1 - s))
        ((1 - p) * (-(-1) * ((1 - t) ^ 2)⁻¹)) t :=
      ((((hasDerivAt_id t).const_sub 1).inv h1t).const_mul (1 - p)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
    have hd4 : HasDerivAt (fun s ↦ Real.log ((1 - p) / (1 - s)))
        (((1 - p) * (-(-1) * ((1 - t) ^ 2)⁻¹)) / ((1 - p) / (1 - t))) t :=
      hd3.log hq
    have hd5 : HasDerivAt (fun s ↦ 2 * (s - p) ^ 2) (2 * (2 * (t - p) ^ 1 * 1)) t :=
      (((hasDerivAt_id t).sub_const p).pow 2).const_mul 2
    refine ((hd2.const_mul p).add (hd4.const_mul (1 - p))).sub hd5 |>.congr_deriv ?_
    field_simp
    ring
  have hfp : f p = 0 := by simp [f, hp.1.ne', (sub_pos.mpr hp.2).ne']
  suffices h : f p ≤ f u by linarith [hfp, h]
  rcases le_total u p with hup | hpu
  · have hsub : Set.Icc u p ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨hu.1.trans_le ht.1, ht.2.trans_lt hp.2⟩
    have hanti : AntitoneOn f (Set.Icc u p) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u p)
        (fun t ht ↦ (hderiv t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hmem := hsub (Set.Ioo_subset_Icc_self ht)
      rw [(hderiv t hmem).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le) (sq_nonneg _))
        (mul_pos hmem.1 (sub_pos.mpr hmem.2)).le
    exact hanti ⟨le_rfl, hup⟩ ⟨hup, le_rfl⟩ hup
  · have hsub : Set.Icc p u ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨hp.1.trans_le ht.1, ht.2.trans_lt hu.2⟩
    have hmono : MonotoneOn f (Set.Icc p u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p u)
        (fun t ht ↦ (hderiv t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hmem := hsub (Set.Ioo_subset_Icc_self ht)
      rw [(hderiv t hmem).deriv]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1.le) (sq_nonneg _))
        (mul_pos hmem.1 (sub_pos.mpr hmem.2)).le
    exact hmono ⟨le_rfl, hpu⟩ ⟨hpu, le_rfl⟩ hpu

/-- Uniform exponential tail bound for Beta densities: for $m \ge 1$, $0 < k < m$, and
$u \in \mathbb{R}$, $\mathrm{betaPDFReal}(k + 1, m - k + 1, u) \le
(m + 1) \exp(-2 m (u - k / m)^2)$. -/
theorem betaPDFReal_le_add_one_mul_exp {m k : ℕ} (hm : 1 ≤ m) (hk0 : 0 < k) (hkm : k < m)
    (u : ℝ) :
    betaPDFReal ((k : ℝ) + 1) (((m - k : ℕ) : ℝ) + 1) u ≤
      ((m : ℝ) + 1) * Real.exp (-2 * (m : ℝ) * (u - (k : ℝ) / m) ^ 2) := by
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  swap
  · rw [betaPDFReal_eq_zero_of_notMem hu]
    positivity
  let p : ℝ := (k : ℝ) / m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hk0) hm0, (div_lt_one hm0).mpr (by exact_mod_cast hkm)⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  let i : Fin (m + 1) := ⟨k, by omega⟩
  have hpdf := betaPDFReal_div_eq_choose_mul_pow (by omega : 0 < m + 1) i hu
  have hsub : ((m + 1 : ℕ) : ℝ) - (i : ℝ) = ((m - k : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hkm.le]
    simp only [i, Nat.cast_add, Nat.cast_one]
    ring
  have hsub_nat : m + 1 - 1 - (i : ℕ) = m - k := by simp [i]
  rw [hsub, hsub_nat] at hpdf
  have hpdf_eq : betaPDFReal ((k : ℝ) + 1) (((m - k : ℕ) : ℝ) + 1) u =
      ((m : ℝ) + 1) * ((m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k)) := by
    have hdiv := (div_eq_iff (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)).mp hpdf
    simpa [i, Nat.cast_add, Nat.cast_one, mul_comm] using hdiv
  have hpm : p * m = (k : ℝ) := div_mul_cancel₀ _ hm0.ne'
  have h1pm : (1 - p) * m = ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkm.le, sub_mul, one_mul, hpm]
  have hkl_alg : u ^ k * (1 - u) ^ (m - k) =
      p ^ k * (1 - p) ^ (m - k) * ((u / p) ^ p * ((1 - u) / (1 - p)) ^ (1 - p)) ^ m := by
    have ha : ((u / p) ^ p) ^ m = u ^ k / p ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hu.1 hp.1).le, hpm, Real.rpow_natCast,
        div_pow]
    have hb : (((1 - u) / (1 - p)) ^ (1 - p)) ^ m = (1 - u) ^ (m - k) / (1 - p) ^ (m - k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos h1u h1p).le, h1pm, Real.rpow_natCast,
        div_pow]
    rw [mul_pow, ha, hb]
    calc
      u ^ k * (1 - u) ^ (m - k)
          = (p ^ k / p ^ k) * ((1 - p) ^ (m - k) / (1 - p) ^ (m - k)) *
              (u ^ k * (1 - u) ^ (m - k)) := by
        rw [div_self (pow_ne_zero _ hp.1.ne'), div_self (pow_ne_zero _ h1p.ne'), one_mul, one_mul]
      _ = p ^ k * (1 - p) ^ (m - k) *
            (u ^ k / p ^ k * ((1 - u) ^ (m - k) / (1 - p) ^ (m - k))) := by ring
  have hbinom : (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) ≤ 1 := by
    rw [← binomial_real_singleton m k ⟨p, hp.1.le, hp.2.le⟩]
    exact measureReal_le_one
  have hexp_eq : ((u / p) ^ p * ((1 - u) / (1 - p)) ^ (1 - p)) ^ m =
      Real.exp (-((m : ℝ) * (p * Real.log (p / u) +
        (1 - p) * Real.log ((1 - p) / (1 - u))))) := by
    have hbase : (u / p) ^ p * ((1 - u) / (1 - p)) ^ (1 - p) =
        Real.exp (-(p * Real.log (p / u) + (1 - p) * Real.log ((1 - p) / (1 - u)))) := by
      rw [Real.rpow_def_of_pos (div_pos hu.1 hp.1),
        Real.rpow_def_of_pos (div_pos h1u h1p), ← Real.exp_add,
        show u / p = (p / u)⁻¹ by rw [inv_div],
        show (1 - u) / (1 - p) = ((1 - p) / (1 - u))⁻¹ by rw [inv_div],
        Real.log_inv, Real.log_inv]
      congr 1
      ring
    rw [hbase, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hkl : Real.exp (-((m : ℝ) * (p * Real.log (p / u) +
      (1 - p) * Real.log ((1 - p) / (1 - u))))) ≤
      Real.exp (-2 * (m : ℝ) * (u - p) ^ 2) := by
    rw [Real.exp_le_exp]
    nlinarith [two_mul_sq_le_binaryKL hp hu, hm0]
  have hbinom0 : 0 ≤ (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) := by positivity
  rw [hpdf_eq]
  have hprod_le : (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) ≤
      Real.exp (-2 * (m : ℝ) * (u - p) ^ 2) := by
    calc
      (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k)
          = ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)) *
            Real.exp (-((m : ℝ) * (p * Real.log (p / u) +
              (1 - p) * Real.log ((1 - p) / (1 - u))))) := by
        rw [← hexp_eq, mul_assoc, mul_assoc, hkl_alg]
        ring
      _ ≤ 1 * Real.exp (-2 * (m : ℝ) * (u - p) ^ 2) :=
        mul_le_mul hbinom hkl (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-2 * (m : ℝ) * (u - p) ^ 2) := one_mul _
  exact mul_le_mul_of_nonneg_left hprod_le (by positivity)

private lemma tendsto_nat_inv_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_nat_sub_one_div_atTop :
    Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_nat_inv_atTop
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Nat.cast_sub hn, Nat.cast_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Weak convergence of Beta expectations: if $\varphi \in L^1((0, 1))$ is continuous at
$x \in (0, 1)$ and $h_n < n$ satisfies $h_n / n \to x$, then
$\int \varphi \, d\mathrm{Beta}(h_n + 1, n - h_n) \to \varphi(x)$. -/
theorem tendsto_integral_betaMeasure_of_continuousAt {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Set.Ioo (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hcont : ContinuousAt φ x)
    {h : ℕ → ℕ} (hlt : ∀ᶠ n in Filter.atTop, h n < n)
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n ↦ ∫ u, φ u ∂betaMeasure ((h n : ℝ) + 1) ((n : ℝ) - h n))
      Filter.atTop (𝓝 (φ x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 3) (by positivity)
  let δ : ℝ := min δ₀ (min x (1 - x) / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos (lt_min hx.1 (sub_pos.mpr hx.2)))
  have hδx : δ < x :=
    (min_le_right _ _).trans_lt ((half_lt_self (lt_min hx.1 (sub_pos.mpr hx.2))).trans_le
      (min_le_left _ _))
  have hδ1x : δ < 1 - x :=
    (min_le_right _ _).trans_lt ((half_lt_self (lt_min hx.1 (sub_pos.mpr hx.2))).trans_le
      (min_le_right _ _))
  let B : Set ℝ := Set.Ioo (x - δ) (x + δ)
  let G : Set ℝ := Set.Ioo (0 : ℝ) 1 \ B
  have hBsub : B ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hBG_union : B ∪ G = Set.Ioo (0 : ℝ) 1 := Set.union_sdiff_cancel hBsub
  have hBG_disj : Disjoint B G := disjoint_sdiff_self_right
  let C : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, |φ u - φ x|
  have hC_int : IntegrableOn (fun u ↦ |φ u - φ x|) (Set.Ioo (0 : ℝ) 1) :=
    (hφ.sub (integrableOn_const (by simp))).abs
  have hM_tend : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * Real.exp (-(δ ^ 2 / 2) * (m : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.exp (-(δ ^ 2 / 2) * (m : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Real.rpow_one, Function.comp_def] using
        (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (δ ^ 2 / 2) (by positivity)).comp
          tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ ↦ Real.exp (-(δ ^ 2 / 2) * (m : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (by linarith [sq_pos_of_pos hδ])).mpr
          tendsto_natCast_atTop_atTop)
    simpa only [add_mul, one_mul, add_zero] using h1.add h2
  have hM_prod : Tendsto (fun n : ℕ ↦ (((n - 1 : ℕ) : ℝ) + 1) *
      Real.exp (-(δ ^ 2 / 2) * ((n - 1 : ℕ) : ℝ)) * C) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      (hM_tend.comp (tendsto_sub_atTop_nat 1)).mul_const C
  have hp_tend : Tendsto (fun n : ℕ ↦ (h n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 x) := by
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa only [inv_one] using tendsto_nat_sub_one_div_atTop.inv₀ one_ne_zero |>.congr' (by
        filter_upwards [eventually_ge_atTop 2] with n _
        rw [inv_div])
    simpa only [mul_one] using (htend.mul hratio).congr' (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp)
  have hev_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [htend.eventually (eventually_gt_nhds hx.1), eventually_ge_atTop 1] with n hn _
    by_contra h0
    have h0' : h n = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.cast_zero, zero_div] at hn
    linarith [hx.1]
  have hev_lt_sub : ∀ᶠ n in atTop, h n < n - 1 := by
    obtain ⟨c, hxc, hc1⟩ := exists_between hx.2
    have hev1 := htend.eventually (eventually_lt_nhds hxc)
    have hev2 : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ < 1 - c :=
      tendsto_nat_inv_atTop.eventually (eventually_lt_nhds (sub_pos.mpr hc1))
    filter_upwards [hev1, hev2, eventually_ge_atTop 2] with n hn1 hn2 hn2'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : (h n : ℝ) < c * n := (div_lt_iff₀ hn0).mp hn1
    have h2 : 1 < (1 - c) * n := by
      rw [inv_eq_one_div] at hn2
      exact (div_lt_iff₀ hn0).mp hn2
    have hlt_n : h n + 1 < n := by exact_mod_cast (by linarith : (h n : ℝ) + 1 < n)
    omega
  filter_upwards [hlt, eventually_ge_atTop 2, hev_pos, hev_lt_sub,
    hp_tend.eventually (Metric.ball_mem_nhds x (half_pos hδ)),
    hM_prod.eventually (eventually_lt_nhds (by positivity : 0 < ε / 3))]
    with n hn_lt hn2 hk0 hkm hp_ball hM_lt
  set a : ℝ := (h n : ℝ) + 1
  set b : ℝ := (n : ℝ) - h n
  have ha1 : 1 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) (h n)]
  have hb1 : 1 ≤ b := by
    have hcast : (h n : ℝ) + 1 ≤ n := by exact_mod_cast hn_lt
    linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha0 hb0
  have hint_φ : Integrable φ (betaMeasure a b) := by
    rw [TauCeti.Probability.integrable_betaMeasure_iff ha0 hb0]
    simp only [smul_eq_mul]
    exact integrable_betaPDFReal_mul_of_integrableOn ha1 hb1 hφ
  have hsub_int : ∫ u, φ u ∂betaMeasure a b - φ x = ∫ u, (φ u - φ x) ∂betaMeasure a b := by
    rw [integral_sub hint_φ (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hnorm_le : |∫ u, φ u ∂betaMeasure a b - φ x| ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, betaPDFReal a b u * |φ u - φ x| := by
    rw [hsub_int]
    calc
      |∫ u, (φ u - φ x) ∂betaMeasure a b|
          ≤ ∫ u, |φ u - φ x| ∂betaMeasure a b := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u ↦ φ u - φ x)
      _ = ∫ u, betaPDFReal a b u * |φ u - φ x| := by
        simpa only [smul_eq_mul] using
          TauCeti.Probability.integral_betaMeasure_eq ha0 hb0 (fun u ↦ |φ u - φ x|)
      _ = ∫ u in Set.Ioo (0 : ℝ) 1, betaPDFReal a b u * |φ u - φ x| :=
        integral_betaPDFReal_mul_eq_setIntegral a b (fun u ↦ |φ u - φ x|)
  have hIoo_int : IntegrableOn (fun u ↦ betaPDFReal a b u * |φ u - φ x|) (Set.Ioo (0 : ℝ) 1) :=
    (integrable_betaPDFReal_mul_of_integrableOn ha1 hb1 hC_int).integrableOn
  have hG_meas : MeasurableSet G := MeasurableSet.diff measurableSet_Ioo measurableSet_Ioo
  have hsplit : ∫ u in Set.Ioo (0 : ℝ) 1, betaPDFReal a b u * |φ u - φ x| =
      (∫ u in B, betaPDFReal a b u * |φ u - φ x|) +
        (∫ u in G, betaPDFReal a b u * |φ u - φ x|) := by
    rw [← hBG_union, setIntegral_union hBG_disj hG_meas
      (hIoo_int.mono_set hBsub) (hIoo_int.mono_set Set.sdiff_subset)]
  have hB_bound : ∫ u in B, betaPDFReal a b u * |φ u - φ x| ≤ ε / 3 := by
    have hle1 : ∫ u in B, betaPDFReal a b u * |φ u - φ x| ≤
        ∫ u in B, betaPDFReal a b u * (ε / 3) := by
      refine setIntegral_mono_on (hIoo_int.mono_set hBsub) ?_ measurableSet_Ioo fun u hu ↦ ?_
      · exact (integrable_betaPDFReal_mul_of_integrableOn ha1 hb1
          (integrableOn_const (by simp))).integrableOn.mono_set hBsub
      · have hud : dist u x < δ₀ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hu.1, min_le_left δ₀ (min x (1 - x) / 2)],
            by linarith [hu.2, min_le_left δ₀ (min x (1 - x) / 2)]⟩
        have hfx := (hball hud).le
        rw [Real.dist_eq] at hfx
        exact mul_le_mul_of_nonneg_left hfx (TauCeti.Probability.betaPDFReal_nonneg ha0 hb0 u)
    have hle2 : ∫ u in B, betaPDFReal a b u * (ε / 3) ≤
        ∫ u in Set.Ioo (0 : ℝ) 1, betaPDFReal a b u * (ε / 3) := by
      refine setIntegral_mono_set ?_ ?_ hBsub.eventuallySubset
      · exact (integrable_betaPDFReal_mul_of_integrableOn ha1 hb1
          (integrableOn_const (by simp))).integrableOn
      · exact ae_of_all _ fun u ↦
          mul_nonneg (TauCeti.Probability.betaPDFReal_nonneg ha0 hb0 u) (by positivity)
    have hmass : ∫ u in Set.Ioo (0 : ℝ) 1, betaPDFReal a b u * (ε / 3) = ε / 3 := by
      rw [← integral_betaPDFReal_mul_eq_setIntegral a b (fun _ ↦ ε / 3)]
      have hint1 : ∫ u, betaPDFReal a b u * (ε / 3) = ∫ u, (ε / 3) ∂betaMeasure a b := by
        simpa only [smul_eq_mul] using
          (TauCeti.Probability.integral_betaMeasure_eq ha0 hb0 (fun _ ↦ ε / 3)).symm
      rw [hint1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact hle1.trans (hle2.trans_eq hmass)
  have hG_bound : ∫ u in G, betaPDFReal a b u * |φ u - φ x| < ε / 3 := by
    let m : ℕ := n - 1
    have hm1 : 1 ≤ m := by omega
    have hb_eq : b = ((m - h n : ℕ) : ℝ) + 1 := by
      have hsub' : n - h n = m - h n + 1 := by omega
      have hcast : ((n - h n : ℕ) : ℝ) = b := Nat.cast_sub hn_lt.le
      rw [← hcast, hsub']; push_cast; ring
    let M : ℝ := ((m : ℝ) + 1) * Real.exp (-(δ ^ 2 / 2) * (m : ℝ))
    have hG_le : ∫ u in G, betaPDFReal a b u * |φ u - φ x| ≤
        ∫ u in G, M * |φ u - φ x| := by
      refine setIntegral_mono_on (hIoo_int.mono_set Set.sdiff_subset)
        ((hC_int.mono_set Set.sdiff_subset).const_mul M) hG_meas fun u hu ↦ ?_
      have hux_ge : δ ≤ |u - x| := by
        rcases le_or_gt u (x - δ) with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · have hge : x + δ ≤ u := by
            by_contra hlt'
            exact hu.2 ⟨hgt, not_le.mp hlt'⟩
          rw [abs_of_nonneg (by linarith)]; linarith
      have hp_dist : |(h n : ℝ) / m - x| < δ / 2 := by simpa only [Real.dist_eq] using hp_ball
      have hup_ge : δ / 2 ≤ |u - (h n : ℝ) / m| := by
        have htri : |u - x| ≤ |u - (h n : ℝ) / m| + |(h n : ℝ) / m - x| := by
          simpa [sub_add_sub_cancel] using abs_add_le (u - (h n : ℝ) / m) ((h n : ℝ) / m - x)
        linarith
      have hsq : (δ / 2) ^ 2 ≤ (u - (h n : ℝ) / m) ^ 2 := by
        nlinarith [sq_abs (u - (h n : ℝ) / m), abs_nonneg (u - (h n : ℝ) / m)]
      have hpdf_le := betaPDFReal_le_add_one_mul_exp hm1 hk0 hkm u
      rw [← hb_eq] at hpdf_le
      have hexp_le : ((m : ℝ) + 1) * Real.exp (-2 * (m : ℝ) * (u - (h n : ℝ) / m) ^ 2) ≤ M := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact mul_le_mul_of_nonneg_right (hpdf_le.trans hexp_le) (abs_nonneg _)
    have hGC : ∫ u in G, M * |φ u - φ x| ≤ M * C := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hC_int (ae_of_all _ fun _ ↦ abs_nonneg _)
          Set.sdiff_subset.eventuallySubset)
        (by positivity)
    exact (hG_le.trans hGC).trans_lt hM_lt
  rw [Real.dist_eq]
  linarith [hnorm_le, hsplit, hB_bound, hG_bound]

/-- Convergence of expectations of descending order statistics under `Measure.pi`: if $\mu$ has a
finite first moment, $x \in (0, 1)$, $u \mapsto \mu.\mathrm{quantile}(1 - u)$ is continuous at $x$,
and $h_n < n$ eventually with $h_n / n \to x$, then $\mathbb{E}[X_{(h_n)}] \to
\mu.\mathrm{quantile}(1 - x)$. -/
theorem tendsto_integral_descendingSort_eval_pi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt (fun u ↦ μ.quantile (1 - u)) x)
    {h : ℕ → ℕ} (hlt : ∀ᶠ n in Filter.atTop, h n < n)
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n ↦ if hn : h n < n then
        ∫ v : Fin n → ℝ, Tuple.descendingSort v ⟨h n, hn⟩ ∂(Measure.pi fun _ ↦ μ) else 0)
      Filter.atTop (𝓝 (μ.quantile (1 - x))) := by
  have hbeta := tendsto_integral_betaMeasure_of_continuousAt
    ((integrableOn_quantile_one_sub_iff μ).mpr hμ) hx hcont hlt htend
  refine hbeta.congr' ?_
  filter_upwards [hlt] with n hn
  rw [dite_eq_left hn, integral_descendingSort_eval_pi ⟨h n, hn⟩]
  have ha : 0 < ((h n : ℕ) : ℝ) + 1 := by positivity
  have hb : 0 < (n : ℝ) - h n := by
    have hlt' : (h n : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [TauCeti.Probability.integral_betaMeasure_eq ha hb (fun u ↦ μ.quantile (1 - u))]
  simp only [smul_eq_mul]
  exact integral_betaPDFReal_mul_eq_setIntegral _ _ _

/-- Random-variable `HasLaw` form of `ProbabilityTheory.tendsto_integral_descendingSort_eval_pi`
for sequences of i.i.d. samples $Y_n : \mathrm{Fin}\,n \to \Omega_n \to \mathbb{R}$. -/
theorem tendsto_integral_descendingSort_eval {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {Y : ∀ n, Fin n → Ω n → ℝ}
    (hindep : ∀ᶠ n in Filter.atTop, iIndepFun (Y n) (P n))
    (hlaw : ∀ᶠ n in Filter.atTop, ∀ i, HasLaw (Y n i) μ (P n))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt (fun u ↦ μ.quantile (1 - u)) x)
    {h : ℕ → ℕ} (hlt : ∀ᶠ n in Filter.atTop, h n < n)
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n ↦ if hn : h n < n then
        ∫ ω, Tuple.descendingSort (fun i : Fin n ↦ Y n i ω) ⟨h n, hn⟩ ∂P n else 0)
      Filter.atTop (𝓝 (μ.quantile (1 - x))) := by
  refine (tendsto_integral_descendingSort_eval_pi hμ hx hcont hlt htend).congr' ?_
  filter_upwards [hlt, hindep, hlaw] with n hn hind hl
  rw [dite_eq_left hn, dite_eq_left hn]
  exact (integral_descendingSort_eval_pi ⟨h n, hn⟩).trans
    (integral_descendingSort_eval_iid hind hl ⟨h n, hn⟩).symm

end PinskerKLAndBetaConcentration

section BinomialTailLimit

private lemma binomial_tail_chebyshev_le {u δ : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {n : ℕ} (hn1 : 1 ≤ n) {s : Set ℝ}
    (hsub : s ⊆ {y : ℝ | δ * n ≤ |y - u * ((n - 1 : ℕ) : ℝ)|}) :
    Bin(ℝ, n - 1, ⟨u, hu.1.le, hu.2.le⟩).real s ≤ u * (1 - u) / δ ^ 2 * (n : ℝ)⁻¹ := by
  set m : ℕ := n - 1
  let p : unitInterval := ⟨u, hu.1.le, hu.2.le⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc : 0 < δ * n := by positivity
  have hmean : Bin(ℝ, m, p)[id] = u * m :=
    integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, m, p)))
  have hvar : Var[id; Bin(ℝ, m, p)] = u * (1 - u) * m :=
    TauCeti.Probability.variance_id_map_cast_binomial m p
  have hmem : MemLp id 2 Bin(ℝ, m, p) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_map_cast_binomial _)
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  rw [hmean] at hcheb
  have hle_real : Bin(ℝ, m, p).real s ≤ Var[id; Bin(ℝ, m, p)] / (δ * n) ^ 2 := by
    rw [measureReal_def]
    calc
      (Bin(ℝ, m, p) s).toReal
          ≤ (ENNReal.ofReal (Var[id; Bin(ℝ, m, p)] / (δ * n) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hcheb)
      _ = Var[id; Bin(ℝ, m, p)] / (δ * n) ^ 2 :=
        ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  have hm_le : (m : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  calc
    Bin(ℝ, m, p).real s ≤ u * (1 - u) * m / (δ * n) ^ 2 := by rwa [hvar] at hle_real
    _ ≤ u * (1 - u) * n / (δ * n) ^ 2 := by
      gcongr
      exact mul_nonneg hu.1.le (by linarith [hu.2])
    _ = u * (1 - u) / δ ^ 2 * (n : ℝ)⁻¹ := by
      field_simp [hn0.ne']

/-- Pointwise Chebyshev lower-regime limit for the Binomial upper tail: if $u \in (0, 1)$,
$u < x$, and $h_n / n \to x$, then
$\sum_{j = h_n}^{n - 1} \binom{n - 1}{j} u^j (1 - u)^{n - 1 - j} \to 0$. -/
theorem tendsto_binomial_tail_of_lt {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hux : u < x) {h : ℕ → ℕ}
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n ↦ ∑ j ∈ Finset.Icc (h n) (n - 1),
        ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j))
      Filter.atTop (𝓝 0) := by
  let p : unitInterval := ⟨u, hu.1.le, hu.2.le⟩
  let δ : ℝ := (x - u) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdiff_tend : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n - u * ((n - 1 : ℕ) : ℝ) / n)
      atTop (𝓝 (x - u)) := by
    simpa [mul_div_assoc] using htend.sub (tendsto_const_nhds.mul tendsto_nat_sub_one_div_atTop)
  have hmaj : Tendsto (fun n : ℕ ↦ u * (1 - u) / δ ^ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := u * (1 - u) / δ ^ 2)).mul tendsto_nat_inv_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · exact Eventually.of_forall fun n ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg hu.1.le _)) (pow_nonneg (by linarith [hu.2]) _)
  · filter_upwards [eventually_ge_atTop 1,
      hdiff_tend.eventually (eventually_gt_nhds (show δ < x - u by dsimp [δ]; linarith))]
      with n hn1 hgap
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hgap' : δ * n ≤ (h n : ℝ) - u * ((n - 1 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hgap.le hn0.le
      calc
        δ * n ≤ ((h n : ℝ) / n - u * ((n - 1 : ℕ) : ℝ) / n) * n := hmul
        _ = (h n : ℝ) - u * ((n - 1 : ℕ) : ℝ) := by field_simp [hn0.ne']
    have hsub : Set.Ici (h n : ℝ) ⊆
        {y : ℝ | δ * n ≤ |y - u * ((n - 1 : ℕ) : ℝ)|} := fun y hy ↦
      (hgap'.trans (sub_le_sub_right hy _)).trans (le_abs_self _)
    have hreal : Bin(n - 1, p).real {j | h n ≤ j} =
        Bin(ℝ, n - 1, p).real (Set.Ici (h n : ℝ)) := by
      rw [map_measureReal_apply .of_discrete measurableSet_Ici]
      congr 1; ext j; exact Nat.cast_le.symm
    have hsum_eq : ∑ j ∈ Finset.Icc (h n) (n - 1),
        (((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j)) =
        Bin(n - 1, p).real {j | h n ≤ j} := by
      rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
      exact TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p
    rw [hsum_eq, hreal]
    exact binomial_tail_chebyshev_le hu hδ hn1 hsub

/-- Pointwise Chebyshev upper-regime limit for the Binomial upper tail: if $u \in (0, 1)$,
$x < u$, and $h_n / n \to x$, then
$\sum_{j = h_n}^{n - 1} \binom{n - 1}{j} u^j (1 - u)^{n - 1 - j} \to 1$. -/
theorem tendsto_binomial_tail_of_gt {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hxu : x < u) {h : ℕ → ℕ}
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n ↦ ∑ j ∈ Finset.Icc (h n) (n - 1),
        ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j))
      Filter.atTop (𝓝 1) := by
  let p : unitInterval := ⟨u, hu.1.le, hu.2.le⟩
  let δ : ℝ := (u - x) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdiff_tend : Tendsto (fun n : ℕ ↦ u * ((n - 1 : ℕ) : ℝ) / n - (h n : ℝ) / n)
      atTop (𝓝 (u - x)) := by
    simpa [mul_div_assoc] using (tendsto_const_nhds.mul tendsto_nat_sub_one_div_atTop).sub htend
  have hmaj : Tendsto (fun n : ℕ ↦ u * (1 - u) / δ ^ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := u * (1 - u) / δ ^ 2)).mul tendsto_nat_inv_atTop
  have hcomp_tend : Tendsto (fun n : ℕ ↦ Bin(n - 1, p).real {j | j < h n}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1,
      hdiff_tend.eventually (eventually_gt_nhds (show δ < u - x by dsimp [δ]; linarith))]
      with n hn1 hgap
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hgap' : δ * n ≤ u * ((n - 1 : ℕ) : ℝ) - (h n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hgap.le hn0.le
      calc
        δ * n ≤ (u * ((n - 1 : ℕ) : ℝ) / n - (h n : ℝ) / n) * n := hmul
        _ = u * ((n - 1 : ℕ) : ℝ) - (h n : ℝ) := by field_simp [hn0.ne']
    have hsub : Set.Iio (h n : ℝ) ⊆
        {y : ℝ | δ * n ≤ |y - u * ((n - 1 : ℕ) : ℝ)|} := by
      intro y hy
      have hy' : y < (h n : ℝ) := hy
      calc
        δ * n ≤ u * ((n - 1 : ℕ) : ℝ) - y := by linarith
        _ = -(y - u * ((n - 1 : ℕ) : ℝ)) := by ring
        _ ≤ |y - u * ((n - 1 : ℕ) : ℝ)| := neg_le_abs _
    have hreal : Bin(n - 1, p).real {j | j < h n} =
        Bin(ℝ, n - 1, p).real (Set.Iio (h n : ℝ)) := by
      rw [map_measureReal_apply .of_discrete measurableSet_Iio]
      congr 1; ext j; exact Nat.cast_lt.symm
    rw [hreal]
    exact binomial_tail_chebyshev_le hu hδ hn1 hsub
  have hcompl : ∀ n, ∑ j ∈ Finset.Icc (h n) (n - 1),
      ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j) =
      1 - Bin(n - 1, p).real {j | j < h n} := by
    intro n
    have hsum_eq : ∑ j ∈ Finset.Icc (h n) (n - 1),
        ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j) =
        Bin(n - 1, p).real {j | h n ≤ j} := by
      rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
      exact TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p
    have hset : {j : ℕ | h n ≤ j} = ({j : ℕ | j < h n})ᶜ := by
      ext j; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [hsum_eq, hset, measureReal_compl .of_discrete, probReal_univ]
  simp_rw [hcompl]
  simpa only [sub_zero] using tendsto_const_nhds.sub hcomp_tend

/-- Dominated-convergence $L^1$ Binomial-tail integral limit: for every $\varphi \in L^1((0, 1))$,
$x \in (0, 1)$, and $h_n / n \to x$,
$\int_{(0, 1)} \varphi(u) \sum_{j = h_n}^{n - 1} \binom{n - 1}{j} u^j (1 - u)^{n - 1 - j}\,du
\to \int_{(x, 1)} \varphi(u)\,du$. -/
theorem tendsto_setIntegral_mul_binomial_tail {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Set.Ioo (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {h : ℕ → ℕ} (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n ↦ ∫ u in Set.Ioo (0 : ℝ) 1, φ u *
        (∑ j ∈ Finset.Icc (h n) (n - 1),
          ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j)))
      Filter.atTop (𝓝 (∫ u in Set.Ioo x 1, φ u)) := by
  let S : ℕ → ℝ → ℝ := fun n u ↦
    ∑ j ∈ Finset.Icc (h n) (n - 1), ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - 1 - j)
  let F : ℕ → ℝ → ℝ := fun n u ↦ φ u * S n u
  let lim : ℝ → ℝ := (Set.Ioo x 1).indicator φ
  have hS_cont (n : ℕ) : Continuous (S n) :=
    continuous_finsetSum _ fun j _ ↦
      ((continuous_const.mul (continuous_pow j)).mul
        ((continuous_const.sub continuous_id).pow (n - 1 - j)))
  have hF_meas (n : ℕ) :
      AEStronglyMeasurable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hφ.aestronglyMeasurable.mul (hS_cont n).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ‖F n u‖ ≤ |φ u| := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hprob : S n u = Bin(n - 1, ⟨u, hu.1.le, hu.2.le⟩).real {j | h n ≤ j} := by
      dsimp [S]
      rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
      exact TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
        ⟨u, hu.1.le, hu.2.le⟩
    have h0 : 0 ≤ S n u := hprob ▸ measureReal_nonneg
    have h1 : S n u ≤ 1 := hprob ▸ measureReal_le_one
    calc
      ‖F n u‖ = |φ u| * |S n u| := by simp [F, Real.norm_eq_abs]
      _ = |φ u| * S n u := by rw [abs_of_nonneg h0]
      _ ≤ |φ u| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |φ u| := mul_one _
  have hlim : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      Tendsto (fun n ↦ F n u) atTop (𝓝 (lim u)) := by
    have hne : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), u ≠ x :=
      ae_restrict_of_ae (ae_iff.2 (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with u hu hux
    rcases lt_or_gt_of_ne hux with hlt | hgt
    · have hnot : u ∉ Set.Ioo x 1 := fun h' ↦ (hlt.trans h'.1).false
      dsimp only [lim]
      rw [Set.indicator_of_notMem hnot]
      simpa only [F, mul_zero] using
        tendsto_const_nhds.mul (tendsto_binomial_tail_of_lt hu hlt htend)
    · have hmem : u ∈ Set.Ioo x 1 := ⟨hgt, hu.2⟩
      dsimp only [lim]
      rw [Set.indicator_of_mem hmem]
      simpa only [F, mul_one] using
        tendsto_const_nhds.mul (tendsto_binomial_tail_of_gt hu hgt htend)
  have hdct := tendsto_integral_of_dominated_convergence (fun u ↦ |φ u|) hF_meas hφ.abs hbound hlim
  have hlim_eq : ∫ u in Set.Ioo (0 : ℝ) 1, lim u = ∫ u in Set.Ioo x 1, φ u := by
    rw [setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left hx.1.le)]
  simpa only [F, S, hlim_eq] using hdct

/-- Asymptotic expectation limit for normalized tail averages of descending order statistics under
`Measure.pi`: for $\mu$ with finite first moment, $x \in (0, 1)$, and $h_n / n \to x$,
$n^{-1} \sum_{i \ge h_n} \mathbb{E}[X_{(i)}] \to \int_{(x, 1)} \mu.\mathrm{quantile}(1 - u)\,du$. -/
theorem tendsto_inv_mul_sum_integral_descendingSort {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {h : ℕ → ℕ}
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n with h n ≤ i.val,
        ∫ v : Fin n → ℝ, Tuple.descendingSort v i ∂(Measure.pi fun _ ↦ μ))
      Filter.atTop (𝓝 (∫ u in Set.Ioo x 1, μ.quantile (1 - u))) := by
  have hdct := tendsto_setIntegral_mul_binomial_tail
    ((integrableOn_quantile_one_sub_iff μ).mpr hμ) hx htend
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (inv_mul_sum_integral_descendingSort_eq_binomial_tail hn hμ (h n)).symm

/-- Random-variable `HasLaw` form of
`ProbabilityTheory.tendsto_inv_mul_sum_integral_descendingSort`. -/
theorem tendsto_inv_mul_sum_integral_descendingSort_iid {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {Y : ∀ n, Fin n → Ω n → ℝ}
    (hindep : ∀ᶠ n in Filter.atTop, iIndepFun (Y n) (P n))
    (hlaw : ∀ᶠ n in Filter.atTop, ∀ i, HasLaw (Y n i) μ (P n))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {h : ℕ → ℕ}
    (htend : Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n with h n ≤ i.val,
        ∫ ω, Tuple.descendingSort (fun j : Fin n ↦ Y n j ω) i ∂P n)
      Filter.atTop (𝓝 (∫ u in Set.Ioo x 1, μ.quantile (1 - u))) := by
  refine (tendsto_inv_mul_sum_integral_descendingSort hμ hx htend).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hindep, hlaw] with n hn hind hl
  rw [inv_mul_sum_integral_descendingSort_eq_binomial_tail hn hμ (h n),
    inv_mul_sum_integral_descendingSort_eq_binomial_tail_iid hn hμ hind hl (h n)]

/-- Change of variables $v = 1 - u$ identifying the limiting reflected-quantile tail integral
$\int_{(x, 1)} \mu.\mathrm{quantile}(1 - u)\,du$ with
$\int_{(0, 1 - x)} \mu.\mathrm{quantile}(v)\,dv$ for $x \in (0, 1)$. -/
theorem setIntegral_quantile_one_sub_Ioo_eq (μ : Measure ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Ioo x 1, μ.quantile (1 - u) = ∫ v in Set.Ioo 0 (1 - x), μ.quantile v := by
  have h1 : (∫ u in Set.Ioo x 1, μ.quantile (1 - u)) =
      ∫ u in x..(1 : ℝ), μ.quantile (1 - u) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.2.le]
  have h2 : (∫ v in Set.Ioo 0 (1 - x), μ.quantile v) =
      ∫ v in (0 : ℝ)..(1 - x), μ.quantile v := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (sub_pos.mpr hx.2).le]
  rw [h1, h2, intervalIntegral.integral_comp_sub_left μ.quantile 1]
  simp

end BinomialTailLimit

section Witnesses

private lemma tendsto_sub_div_two_div_atTop (c : ℕ) :
    Tendsto (fun n : ℕ ↦ (((n - c) / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hlow : Tendsto (fun n : ℕ ↦ ((n : ℝ) - ((c : ℝ) + 1)) / (2 * n)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - ((c : ℝ) + 1) / 2 * (n : ℝ)⁻¹) atTop
        (𝓝 (1 / 2 - ((c : ℝ) + 1) / 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_nat_inv_atTop)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hupp : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * n)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop (c + 1)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnat : n - (c + 1) ≤ 2 * ((n - c) / 2) := by omega
    have hreal : (n : ℝ) - ((c : ℝ) + 1) ≤ 2 * (((n - c) / 2 : ℕ) : ℝ) := by
      have hcast : ((n - (c + 1) : ℕ) : ℝ) = (n : ℝ) - ((c : ℝ) + 1) := by
        rw [Nat.cast_sub hn]; push_cast; ring
      rw [← hcast]
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hreal : 2 * (((n - c) / 2 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (by omega : 2 * ((n - c) / 2) ≤ n)
    rw [div_le_div_iff₀ hn0 (by positivity)]
    nlinarith

/-- Concrete $n = 2$ finite-sample verification on the standard uniform law on $(0, 1]$:
$\mathbb{E}[Y_{(0)}] = 2/3$, $\mathbb{E}[Y_{(1)}] = 1/3$, and the normalized tail average
$\frac{1}{2} \mathbb{E}[Y_{(1)}] = 1/6$. -/
theorem integral_descendingSort_two_uniform :
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    (∫ x : Fin 2 → ℝ, Tuple.descendingSort x 0 ∂(Measure.pi fun _ ↦ μ)) = 2 / 3 ∧
      (∫ x : Fin 2 → ℝ, Tuple.descendingSort x 1 ∂(Measure.pi fun _ ↦ μ)) = 1 / 3 ∧
      (2 : ℝ)⁻¹ * ∑ i : Fin 2 with 1 ≤ i.val,
        ∫ x : Fin 2 → ℝ, Tuple.descendingSort x i ∂(Measure.pi fun _ ↦ μ) = 1 / 6 := by
  intro μ
  have hμ_eq : μ = TauCeti.Probability.uniformMeasure 0 1 := by
    dsimp [μ]; rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
  have hprob : IsProbabilityMeasure μ := by
    rw [hμ_eq]; exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hcdf_eq : ∀ x, cdf μ x = if x ≤ 0 then 0 else if 1 ≤ x then 1 else x := by
    intro x; rw [hμ_eq, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]; simp
  have hcdf_mem : ∀ z ∈ cdf μ ⁻¹' Set.Ioo (0 : ℝ) 1, z ∈ Set.Ioo (0 : ℝ) 1 ∧ cdf μ z = z := by
    intro z hz
    rw [Set.mem_preimage, hcdf_eq] at hz
    rw [hcdf_eq]
    split_ifs at hz ⊢ <;> simp_all
  have hq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, μ.quantile t = t := by
    intro t ht
    have hcdf_t : cdf μ t = t := by
      rw [hcdf_eq, ite_eq_right (not_le_of_gt ht.1), ite_eq_right (not_le_of_gt ht.2)]
    have hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1) := by
      intro a ha b hb hab
      rw [(hcdf_mem a ha).2, (hcdf_mem b hb).2]; exact hab
    exact Measure.quantile_eq_of_cdf_eq _ hmono hcdf_t ht
  have heval (k : Fin 2) :
      ∫ x : Fin 2 → ℝ, Tuple.descendingSort x k ∂(Measure.pi fun _ ↦ μ) =
        1 - ((k : ℝ) + 1) / 3 := by
    rw [integral_descendingSort_eval_pi k]
    norm_num only
    have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (2 : ℝ) - k := by
      have : (k : ℝ) < 2 := by exact_mod_cast k.isLt
      linarith
    have h1sub : ∫ u in Set.Ioo (0 : ℝ) 1,
        betaPDFReal ((k : ℝ) + 1) ((2 : ℝ) - k) u * μ.quantile (1 - u) =
        ∫ u, (1 - u) ∂betaMeasure ((k : ℝ) + 1) ((2 : ℝ) - k) := by
      have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1,
          betaPDFReal ((k : ℝ) + 1) ((2 : ℝ) - k) u * μ.quantile (1 - u) =
          ∫ u in Set.Ioo (0 : ℝ) 1,
            betaPDFReal ((k : ℝ) + 1) ((2 : ℝ) - k) u * (1 - u) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [hq (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      rw [hcongr, ← integral_betaPDFReal_mul_eq_setIntegral]
      simpa only [smul_eq_mul] using
        (TauCeti.Probability.integral_betaMeasure_eq ha hb (fun u ↦ 1 - u)).symm
    let _ : IsProbabilityMeasure (betaMeasure ((k : ℝ) + 1) ((2 : ℝ) - k)) :=
      isProbabilityMeasureBeta ha hb
    have hint_id : Integrable (fun u : ℝ ↦ u) (betaMeasure ((k : ℝ) + 1) ((2 : ℝ) - k)) := by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure ha hb 1
    rw [h1sub, integral_sub (integrable_const 1) hint_id, integral_const, probReal_univ,
      smul_eq_mul, one_mul, TauCeti.Probability.integral_id_betaMeasure ha hb]
    have hsum : ((k : ℝ) + 1) + ((2 : ℝ) - k) = 3 := by ring
    rw [hsum]
  have h0 : ∫ x : Fin 2 → ℝ, Tuple.descendingSort x 0 ∂(Measure.pi fun _ ↦ μ) = 2 / 3 := by
    rw [heval 0]; norm_num
  have h1 : ∫ x : Fin 2 → ℝ, Tuple.descendingSort x 1 ∂(Measure.pi fun _ ↦ μ) = 1 / 3 := by
    rw [heval 1]; norm_num
  refine ⟨h0, h1, ?_⟩
  have hfilt : (Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.val)) = {1} := by decide
  rw [hfilt, Finset.sum_singleton, h1]
  norm_num

/-- Sharpness witness for `ProbabilityTheory.tendsto_integral_betaMeasure_of_continuousAt`:
dropping `ContinuousAt φ x` at $x = 1/2$ fails for the step function
$\varphi(u) = \mathbf{1}_{[1/2, \infty)}(u)$ and $h_n = \lfloor(n - 1)/2\rfloor$, since the odd
subsequence $n = 2m + 1$ yields the symmetric law $\mathrm{Beta}(m + 1, m + 1)$ with expectation
identically $1/2 \neq 1 = \varphi(1/2)$. -/
theorem not_tendsto_integral_betaMeasure_step_witness :
    let φ : ℝ → ℝ := fun u ↦ if u < 1 / 2 then 0 else 1
    let h : ℕ → ℕ := fun n ↦ (n - 1) / 2
    IntegrableOn φ (Set.Ioo (0 : ℝ) 1) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ᶠ n in Filter.atTop, h n < n) ∧
      Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 (1 / 2)) ∧
      ¬ Filter.Tendsto
        (fun n ↦ ∫ u, φ u ∂betaMeasure ((h n : ℝ) + 1) ((n : ℝ) - h n))
        Filter.atTop (𝓝 (φ (1 / 2))) := by
  intro φ h
  have hφ_int : IntegrableOn φ (Set.Ioo (0 : ℝ) 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      ((measurable_const.ite measurableSet_Iio measurable_const).aestronglyMeasurable) ?_
    filter_upwards with u; dsimp [φ]; split_ifs <;> norm_num
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlt : ∀ᶠ n in Filter.atTop, h n < n := by
    filter_upwards [eventually_ge_atTop 1] with n hn; dsimp [h]; omega
  refine ⟨hφ_int, hx, hlt, tendsto_sub_div_two_div_atTop 1, ?_⟩
  intro hconv
  have hodd : ∀ m : ℕ,
      ∫ u, φ u ∂betaMeasure ((h (2 * m + 1) : ℝ) + 1) ((2 * m + 1 : ℕ) - h (2 * m + 1)) =
        1 / 2 := by
    intro m
    have hm_h : h (2 * m + 1) = m := by dsimp [h]; omega
    have hsub : ((2 * m + 1 : ℕ) : ℝ) - (m : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hm_h, hsub]
    set a : ℝ := (m : ℝ) + 1
    have ha : 0 < a := by positivity
    let _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
    have hφ_m : Measurable φ := measurable_const.ite measurableSet_Iio measurable_const
    have hφ_int_b : Integrable φ (betaMeasure a a) :=
      Integrable.of_bound hφ_m.aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by dsimp [φ]; split_ifs <;> norm_num)
    have hφ_int_refl : Integrable (fun u ↦ φ (1 - u)) (betaMeasure a a) :=
      Integrable.of_bound (hφ_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by dsimp [φ]; split_ifs <;> norm_num)
    have hrefl : ∫ u, φ (1 - u) ∂betaMeasure a a = ∫ u, φ u ∂betaMeasure a a := by
      have hsub_m : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
      have hmap := integral_map (μ := betaMeasure a a) hsub_m.aemeasurable hφ_m.aestronglyMeasurable
      rw [TauCeti.Probability.betaMeasure_map_one_sub a a] at hmap
      simpa only [Function.comp_def] using hmap.symm
    have hnull : (betaMeasure a a) {(1 / 2 : ℝ)} = 0 := by
      rw [betaMeasure, withDensity_apply _ (measurableSet_singleton _)]; simp
    have hne_set : {u : ℝ | ¬ u ≠ 1 / 2} = {(1 / 2 : ℝ)} := by ext; simp
    have hae : ∀ᵐ u ∂betaMeasure a a, φ u + φ (1 - u) = 1 := by
      filter_upwards [ae_iff.mpr (by rw [hne_set]; exact hnull)] with u hu
      dsimp [φ]
      rcases lt_or_gt_of_ne hu with h1 | h2
      · rw [ite_eq_left h1, ite_eq_right (by linarith), zero_add]
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), add_zero]
    have hsum_int : ∫ u, φ u ∂betaMeasure a a + ∫ u, φ (1 - u) ∂betaMeasure a a = 1 := by
      rw [← integral_add hφ_int_b hφ_int_refl, integral_congr_ae hae, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    linarith
  have hsubseq : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 (φ (1 / 2))) :=
    (hconv.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop)).congr fun m ↦ hodd m
  have hlim_eq : (1 / 2 : ℝ) = φ (1 / 2) := tendsto_nhds_unique tendsto_const_nhds hsubseq
  have hval : φ (1 / 2) = 1 := by dsimp [φ]; rw [ite_eq_right (lt_irrefl _)]
  linarith

/-- Sharpness witness for `ProbabilityTheory.tendsto_binomial_tail_of_lt` and
`ProbabilityTheory.tendsto_binomial_tail_of_gt`: along the diagonal $u = x = 1/2$ with
$h_n = \lfloor n / 2 \rfloor$, we have $h_n / n \to 1/2$, yet on $n = 2m + 2$ the Binomial tail sum
equals $1/2$ identically, converging to neither $0$ nor $1$. -/
theorem not_tendsto_binomial_tail_at_diagonal_witness :
    let h : ℕ → ℕ := fun n ↦ n / 2
    Filter.Tendsto (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 (1 / 2)) ∧
      ∀ m : ℕ, ∑ j ∈ Finset.Icc (h (2 * m + 2)) (2 * m + 2 - 1),
        (((2 * m + 2 - 1).choose j : ℝ) * (1 / 2 : ℝ) ^ j *
          (1 - 1 / 2 : ℝ) ^ (2 * m + 2 - 1 - j)) = 1 / 2 := by
  intro h
  refine ⟨by simpa only [Nat.sub_zero] using tendsto_sub_div_two_div_atTop 0, ?_⟩
  intro m
  have hval : h (2 * m + 2) = m + 1 := by dsimp [h]; omega
  have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  rw [hval, hsub]
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hS : ∀ s : Finset ℕ,
      ∑ j ∈ s, ((2 * m + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ j *
        (1 - 1 / 2 : ℝ) ^ (2 * m + 1 - j) =
      ∑ j ∈ s, ((2 * m + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) := by
    intro s
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j ≤ 2 * m + 1
    · rw [hhalf, mul_assoc, ← pow_add, Nat.add_sub_cancel' hjm]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjm)]
  have htot : ∑ j ∈ Finset.Icc 0 (2 * m + 1),
      ((2 * m + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) = 1 := by
    have hbin := add_pow (1 / 2 : ℝ) (1 / 2 : ℝ) (2 * m + 1)
    have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h12, one_pow, Nat.range_succ_eq_Icc_zero] at hbin
    calc
      ∑ j ∈ Finset.Icc 0 (2 * m + 1), ((2 * m + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1)
          = ∑ j ∈ Finset.Icc 0 (2 * m + 1),
              (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * m + 1 - j) *
                ((2 * m + 1).choose j : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ 2 * m + 1 := (Finset.mem_Icc.mp hj).2
        rw [mul_comm (((2 * m + 1).choose j : ℝ)), ← pow_add, Nat.add_sub_cancel' hjle]
      _ = 1 := hbin.symm
  have hsplit : Finset.Icc 0 (2 * m + 1) =
      Finset.Icc 0 m ∪ Finset.Icc (m + 1) (2 * m + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 0 m) (Finset.Icc (m + 1) (2 * m + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
  have hsymm : ∑ j ∈ Finset.Icc 0 m,
      ((2 * m + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) =
      ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
        ((2 * m + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1) := by
    refine Finset.sum_nbij (fun j ↦ 2 * m + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨2 * m + 1 - j, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; rw [Nat.choose_symm (by omega)]
  rw [hsplit, Finset.sum_union hdisj, hsymm] at htot
  rw [hS]
  linarith

/-- Sharpness witness for `ProbabilityTheory.tendsto_integral_betaMeasure_of_continuousAt`:
dropping `IntegrableOn φ (Set.Ioo 0 1)` fails for
$\varphi(u) = \exp(u^{-1}) \mathbf{1}_{(0,\infty)}(u)$ at $x = 1/2$, since $\varphi$ is continuous
at $1/2$ yet non-integrable against every $\mathrm{Beta}(h_n + 1, n - h_n)$ ($n \ge 1$), forcing
every Bochner integral to vanish while $\varphi(1/2) = e^2 \neq 0$. -/
theorem not_tendsto_integral_betaMeasure_not_integrableOn_witness :
    let φ : ℝ → ℝ := fun u ↦ if 0 < u then Real.exp u⁻¹ else 1
    let h : ℕ → ℕ := fun n ↦ n / 2
    ContinuousAt φ (1 / 2) ∧
      ¬ IntegrableOn φ (Set.Ioo (0 : ℝ) 1) ∧
      ¬ Filter.Tendsto
        (fun n ↦ ∫ u, φ u ∂betaMeasure ((h n : ℝ) + 1) ((n : ℝ) - h n))
        Filter.atTop (𝓝 (φ (1 / 2))) := by
  intro φ h
  have hcont : ContinuousAt φ (1 / 2) := by
    refine (Real.continuous_exp.continuousAt.comp (continuousAt_inv₀ (by norm_num))).congr ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    dsimp [φ]; rw [ite_eq_left (show 0 < u from hu)]
  have hnot_int_beta : ∀ n : ℕ, 1 ≤ n →
      ¬ Integrable φ (betaMeasure ((h n : ℝ) + 1) ((n : ℝ) - h n)) := by
    intro n hn1 hint
    set k : ℕ := h n
    have hlt : k < n := by dsimp [k, h]; omega
    have hkn : (k : ℝ) < n := by exact_mod_cast hlt
    have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (n : ℝ) - k := by linarith
    rw [TauCeti.Probability.integrable_betaMeasure_iff ha hb] at hint
    simp only [smul_eq_mul] at hint
    have hOn : IntegrableOn (fun u ↦ betaPDFReal ((k : ℝ) + 1) ((n : ℝ) - k) u * φ u)
        (Set.Ioo (0 : ℝ) (1 / 2)) := hint.integrableOn
    let c : ℝ := (1 / beta ((k : ℝ) + 1) ((n : ℝ) - k)) *
      (1 / 2 : ℝ) ^ ((n : ℝ) - k - 1) / ((k + 1).factorial : ℝ)
    have hc : 0 < c := by have := beta_pos ha hb; positivity
    have hinv_int : IntegrableOn (fun u : ℝ ↦ c * u⁻¹) (Set.Ioo (0 : ℝ) (1 / 2)) := by
      refine hOn.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have hkn1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      have hexp_ge := Real.pow_div_factorial_le_exp u⁻¹ (by positivity) (k + 1)
      have hb_ge : (1 / 2 : ℝ) ^ ((n : ℝ) - k - 1) ≤ (1 - u) ^ ((n : ℝ) - k - 1) :=
        Real.rpow_le_rpow (by norm_num) (by linarith [hu.2]) (by linarith)
      have hpdf_eq : betaPDFReal ((k : ℝ) + 1) ((n : ℝ) - k) u =
          1 / beta ((k : ℝ) + 1) ((n : ℝ) - k) * u ^ k * (1 - u) ^ ((n : ℝ) - k - 1) := by
        rw [betaPDFReal, ite_eq_left ⟨hu0, (by linarith [hu.2] : u < 1)⟩,
          add_sub_cancel_right, Real.rpow_natCast]
      have hφu : φ u = Real.exp u⁻¹ := by dsimp [φ]; rw [ite_eq_left hu0]
      have hpow_eq : u ^ k * ((u⁻¹) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          u⁻¹ / ((k + 1).factorial : ℝ) := by
        rw [pow_succ, inv_pow, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero k hu0.ne'), one_mul, div_eq_mul_inv]
      have hc0 : 0 ≤ 1 / beta ((k : ℝ) + 1) ((n : ℝ) - k) :=
        one_div_nonneg.mpr (beta_pos ha hb).le
      have hpow0 : 0 ≤ u ^ k := pow_nonneg hu0.le k
      have h1u_pow : 0 ≤ (1 - u) ^ ((n : ℝ) - k - 1) := Real.rpow_nonneg (by linarith [hu.2]) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hu0.le)), hpdf_eq, hφu]
      have hstep1 : (1 / beta ((k : ℝ) + 1) ((n : ℝ) - k)) * (1 / 2 : ℝ) ^ ((n : ℝ) - k - 1) *
          (u ^ k * ((u⁻¹) ^ (k + 1) / ((k + 1).factorial : ℝ))) ≤
          (1 / beta ((k : ℝ) + 1) ((n : ℝ) - k)) * (1 - u) ^ ((n : ℝ) - k - 1) *
            (u ^ k * Real.exp u⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb_ge hc0) (mul_le_mul_of_nonneg_left hexp_ge hpow0)
          (mul_nonneg hpow0 (by positivity)) (mul_nonneg hc0 h1u_pow)
      calc
        c * u⁻¹ = (1 / beta ((k : ℝ) + 1) ((n : ℝ) - k)) * (1 / 2 : ℝ) ^ ((n : ℝ) - k - 1) *
            (u ^ k * ((u⁻¹) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
          rw [hpow_eq]; dsimp [c]; ring
        _ ≤ (1 / beta ((k : ℝ) + 1) ((n : ℝ) - k)) * (1 - u) ^ ((n : ℝ) - k - 1) *
            (u ^ k * Real.exp u⁻¹) := hstep1
        _ = (1 / beta ((k : ℝ) + 1) ((n : ℝ) - k) * u ^ k *
            (1 - u) ^ ((n : ℝ) - k - 1)) * Real.exp u⁻¹ := by ring
    have hpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) (1 / 2)) := by
      have h1 : IntegrableOn (fun u : ℝ ↦ c⁻¹ * (c * u⁻¹)) (Set.Ioo (0 : ℝ) (1 / 2)) :=
        Integrable.const_mul hinv_int c⁻¹
      have h2 : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo (0 : ℝ) (1 / 2)) :=
        h1.congr_fun (fun u _ ↦ by simp [hc.ne']) measurableSet_Ioo
      exact h2.congr_fun (fun u _ ↦ by simp [Real.rpow_neg_one]) measurableSet_Ioo
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hpow_int
    linarith
  have hnot_int_Ioo : ¬ IntegrableOn φ (Set.Ioo (0 : ℝ) 1) := fun hφ_Ioo ↦
    hnot_int_beta 2 (by norm_num) (by
      rw [TauCeti.Probability.integrable_betaMeasure_iff (by norm_num) (by norm_num)]
      simpa only [smul_eq_mul] using
        integrable_betaPDFReal_mul_of_integrableOn (by norm_num) (by norm_num) hφ_Ioo)
  refine ⟨hcont, hnot_int_Ioo, ?_⟩
  intro hconv
  have hconv0 : Tendsto (fun n ↦ ∫ u, φ u ∂betaMeasure ((h n : ℝ) + 1) ((n : ℝ) - h n))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦
      (integral_undef (hnot_int_beta n hn)).symm)
  have hlim_eq : (0 : ℝ) = φ (1 / 2) := tendsto_nhds_unique hconv0 hconv
  have hval : φ (1 / 2) = Real.exp 2 := by dsimp [φ]; norm_num
  rw [hval] at hlim_eq
  exact (Real.exp_pos 2).ne hlim_eq

end Witnesses

end ProbabilityTheory

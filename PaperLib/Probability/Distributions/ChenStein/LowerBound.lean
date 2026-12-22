module

public import PaperLib.Probability.Distributions.ChenStein.Basic
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.Distributions.ChenStein.Approximation
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.PoissonBinomial.Moments

/-!
# Countable Total-Variation Bridges, Barbour–Hall, and Underdispersed Poisson Lower Bounds

This module consolidates quantitative total-variation lower bounds for Poisson approximation under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Countable total-variation bridges**: connects the normalized total-variation distance
   `ProbabilityTheory.probTvDist` on countable measurable spaces with measurable singletons to
   `(1 / 2) * ∑' x, |μ.real {x} - ν.real {x}|` and its Scheffé / Hahn-decomposition event identity,
   and transfers the Barbour–Eagleson Poisson–binomial upper bound into `probTvDist`.
2. **Barbour–Hall (1984) Poisson–binomial lower bound**: proves
   `(1 / 32) * min 1 r⁻¹ * ∑ i, (p i : ℝ) ^ 2 ≤ probTvDist (PB p) (Pois r)` and its witness-event
   formulation via the leave-one-out Chen–Stein identity.
3. **Barbour–Holst–Janson (1992) Theorem 3.A underdispersed lower bound**: proves that whenever an
   `ℕ`-valued random variable `W` with finite second moment is strictly underdispersed relative to
   its mean (`σ² = Var(W) < E[W] = λ`), the probability-scale total-variation distance
   `tvDist (P.map W) (poissonMeasure λ.toNNReal) / 2` (and equivalently `probTvDist`) satisfies
   `(1 / 1600) * ε * (1 + log ε⁻¹)⁻¹ * min 1 (max λ 1 * (1 + log ε⁻¹)⁻¹)`, where
   `ε := min 1 λ * |σ² / λ - 1| ∈ (0, 1]`.

## Main results

* `PaperLib.ProbabilityTheory.probTvDist_eq_half_tsum_abs_singleton`: `probTvDist` equals half the
  `ℓ¹` sum of singleton mass differences on any countable space with measurable singletons.
* `PaperLib.ProbabilityTheory.probTvDist_eq_measureReal_sub_scheffe`: Scheffé / Hahn-decomposition
  event identity for `probTvDist` on countable probability spaces.
* `PaperLib.ProbabilityTheory.probTvDist_poissonBinomialMeasure_poissonMeasure_le_barbourEagleson`:
  Barbour–Eagleson Poisson–binomial upper bound in `probTvDist`.
* `PaperLib.ProbabilityTheory.probTvDist_poissonBinomialMeasure_poissonMeasure_ge`,
  `PaperLib.ProbabilityTheory.exists_barbourHall_le_abs_poissonBinomialMeasure_sub`: Barbour–Hall
  (1984) Poisson–binomial lower bound and witness-event formulation.
* `PaperLib.ProbabilityTheory.eps_pos_of_variance_lt`,
  `PaperLib.ProbabilityTheory.eps_le_one_of_variance_lt`,
  `PaperLib.ProbabilityTheory.one_add_log_inv_ge_one_of_variance_lt`: domain guards for the
  dispersion parameter `ε` and logarithmic factor `1 + Real.log ε⁻¹`.
* `PaperLib.ProbabilityTheory.le_tvDist_map_poissonMeasure_div_two_of_variance_lt`,
  `PaperLib.ProbabilityTheory.le_probTvDist_map_poissonMeasure_of_variance_lt`,
  `PaperLib.ProbabilityTheory.exists_pos_le_tvDist_map_poissonMeasure_div_two_of_variance_lt`,
  `PaperLib.ProbabilityTheory.le_tvDist_map_poissonMeasure_of_variance_lt`: explicit (`1 / 1600`
  and `1 / 800`) and existential Barbour–Holst–Janson underdispersed lower bounds.
* `PaperLib.ProbabilityTheory.tvDist_dirac_one_poissonMeasure_div_two`,
  `PaperLib.ProbabilityTheory.poissonMeasure_one_sharpness`: concrete evaluations on
  `Measure.dirac 1` and `poissonMeasure 1`.

## References

* A. D. Barbour and G. K. Eagleson, *Poisson approximation for some statistics based on
  exchangeable trials*, Adv. in Appl. Probab. **15** (1983), 585–600,
  DOI `10.1017/s0001867800021418`.
* A. D. Barbour and P. Hall, *On the rate of Poisson convergence*, Math. Proc. Cambridge Philos.
  Soc. **95** (1984), 473–480, DOI `10.1017/s0305004100061806`.
* C. Stein, *Approximate Computation of Expectations*, IMS Lecture Notes–Monograph Series 7,
  Institute of Mathematical Statistics, 1986, DOI `10.1214/lnms/1215466568`.
* A. D. Barbour, L. Holst, and S. Janson, *Poisson Approximation*, Oxford Studies in Probability 2,
  Clarendon Press, Oxford, 1992, Theorem 3.A, DOI `10.1093/oso/9780198522355.001.0001`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, DOI `10.1093/acprof:oso/9780199535255.001.0001`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`.
* Thierry Huillet, Martin Möhle, *On Bernoulli trials with unequal harmonic success
  probabilities*, arXiv:2211.17044 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory _root_.ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat MeasureTheory ProbabilityTheory unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Countable Singleton Series and Scheffé Representation for `probTvDist` -/

/-- On a countable measurable space with measurable singletons, normalized total-variation
distance `ProbabilityTheory.probTvDist` equals half the `ℓ¹` sum of singleton mass differences. -/
theorem probTvDist_eq_half_tsum_abs_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist μ ν = (1 / 2 : ℝ) * ∑' x : α, |μ.real {x} - ν.real {x}| := by
  rw [probTvDist_def, MeasureTheory.tvDist_eq_tsum_abs_singleton]

private lemma hasSum_measureReal_indicator {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) :
    HasSum (fun x : α ↦ Set.indicator S (fun y ↦ μ.real {y}) x) (μ.real S) := by
  have hμ : Summable (fun x : α ↦ μ.real {x}) := by
    simpa only [norm_one, mul_one] using
      summable_measureReal_mul_norm_of_integrable (integrable_const (1 : ℝ) (μ := μ))
  have hsum_ind : Summable (fun x : α ↦ Set.indicator S (fun y ↦ μ.real {y}) x) :=
    hμ.of_nonneg_of_le (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) x)
      fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, measureReal_nonneg]
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hint : Integrable (Set.indicator S (1 : α → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hS
  have heq : (∑' x : α, Set.indicator S (fun y ↦ μ.real {y}) x) = μ.real S := by
    have hic := integral_countable hint
    rw [integral_indicator_one hS] at hic
    rw [hic]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]
  exact heq ▸ hsum_ind.hasSum

private lemma hasSum_signed_indicator_sub {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (A : Set α) :
    HasSum
      (fun x : α ↦
        Set.indicator A (fun y ↦ μ.real {y} - ν.real {y}) x -
          Set.indicator Aᶜ (fun y ↦ μ.real {y} - ν.real {y}) x)
      (2 * (μ.real A - ν.real A)) := by
  have hA : HasSum (fun x : α ↦ Set.indicator A (fun y ↦ μ.real {y} - ν.real {y}) x)
      (μ.real A - ν.real A) := by
    simpa only [Set.indicator_sub] using
      (hasSum_measureReal_indicator μ A).sub (hasSum_measureReal_indicator ν A)
  have hAc : HasSum (fun x : α ↦ Set.indicator Aᶜ (fun y ↦ μ.real {y} - ν.real {y}) x)
      (μ.real Aᶜ - ν.real Aᶜ) := by
    simpa only [Set.indicator_sub] using
      (hasSum_measureReal_indicator μ Aᶜ).sub (hasSum_measureReal_indicator ν Aᶜ)
  have hA_meas : MeasurableSet A := A.to_countable.measurableSet
  have hμc := measureReal_add_measureReal_compl (μ := μ) (s := A) hA_meas
  have hνc := measureReal_add_measureReal_compl (μ := ν) (s := A) hA_meas
  rw [probReal_univ] at hμc hνc
  have hsum_eq : (μ.real A - ν.real A) - (μ.real Aᶜ - ν.real Aᶜ) = 2 * (μ.real A - ν.real A) := by
    linarith
  exact hsum_eq ▸ hA.sub hAc

/-- Scheffé / Hahn-decomposition identity for normalized total-variation distance on a countable
measurable space with measurable singletons: for probability measures `μ, ν` and
`A := {x | ν.real {x} ≤ μ.real {x}}`, `probTvDist μ ν = μ.real A - ν.real A` and
`probTvDist μ ν = |μ.real A - ν.real A|`. -/
theorem probTvDist_eq_measureReal_sub_scheffe {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    probTvDist μ ν =
      μ.real {x : α | ν.real {x} ≤ μ.real {x}} -
        ν.real {x : α | ν.real {x} ≤ μ.real {x}} ∧
    probTvDist μ ν =
      |μ.real {x : α | ν.real {x} ≤ μ.real {x}} -
        ν.real {x : α | ν.real {x} ≤ μ.real {x}}| := by
  set A : Set α := {x : α | ν.real {x} ≤ μ.real {x}}
  have habs : HasSum (fun x : α ↦ |μ.real {x} - ν.real {x}|) (2 * (μ.real A - ν.real A)) := by
    refine (hasSum_signed_indicator_sub μ ν A).congr_fun fun x ↦ ?_
    by_cases hx : x ∈ A
    · have hx' : ν.real {x} ≤ μ.real {x} := hx
      have hnot : x ∉ Aᶜ := Set.notMem_compl_iff.mpr hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hnot, sub_zero,
        abs_of_nonneg (sub_nonneg.mpr hx')]
    · have hx' : μ.real {x} < ν.real {x} := lt_of_not_ge hx
      have hcomp : x ∈ Aᶜ := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hcomp, zero_sub,
        abs_of_neg (sub_neg.mpr hx')]
  have htv : probTvDist μ ν = μ.real A - ν.real A := by
    rw [probTvDist_eq_half_tsum_abs_singleton, habs.tsum_eq]
    ring
  refine ⟨htv, ?_⟩
  rw [htv, abs_of_nonneg (htv ▸ probTvDist_nonneg μ ν)]

/-- Barbour–Eagleson Poisson–binomial total-variation upper bound in `probTvDist`: for any finite
family `p : ι → unitInterval` with `r = ∑ i, (p i : ℝ)`,
`probTvDist (poissonBinomialMeasure p) (poissonMeasure r.toNNReal) ≤
  barbourEaglesonFactor r * ∑ i, (p i : ℝ) ^ 2`. -/
theorem probTvDist_poissonBinomialMeasure_poissonMeasure_le_barbourEagleson {ι : Type*}
    [Fintype ι] (p : ι → unitInterval) :
    probTvDist (TauCeti.Probability.poissonBinomialMeasure p)
        (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal) ≤
      barbourEaglesonFactor (∑ i : ι, (p i : ℝ)) * ∑ i : ι, (p i : ℝ) ^ 2 := by
  rw [(probTvDist_eq_measureReal_sub_scheffe _ _).2]
  exact abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_barbourEagleson p _

/-! ### 2. Barbour–Hall (1984) Poisson–Binomial Lower Bound -/

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∀ j ∈ s, a j ≤ 1) :
    1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 - a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hj0 : 0 ≤ a j := ha0 j (Finset.mem_insert_self j s)
    have hj1 : a j ≤ 1 := ha1 j (Finset.mem_insert_self j s)
    have hs0 : ∀ k ∈ s, 0 ≤ a k := fun k hk ↦ ha0 k (Finset.mem_insert_of_mem hk)
    have hs1 : ∀ k ∈ s, a k ≤ 1 := fun k hk ↦ ha1 k (Finset.mem_insert_of_mem hk)
    have hsum_nn : 0 ≤ ∑ k ∈ s, a k := Finset.sum_nonneg hs0
    have hmul := mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr hj1)
    have hquad : 1 - (a j + ∑ k ∈ s, a k) ≤ (1 - a j) * (1 - ∑ k ∈ s, a k) := by
      have hprod_nn : 0 ≤ a j * ∑ k ∈ s, a k := mul_nonneg hj0 hsum_nn
      linarith
    exact hquad.trans hmul

private lemma poissonBinomialMeasure_update_zero_singleton_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] (p : ι → unitInterval) (i : ι) :
    (TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)).real {0} =
      ∏ j ∈ Finset.univ.erase i, (1 - (p j : ℝ)) := by
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton, Finset.powersetCard_zero,
    Finset.sum_singleton, TauCeti.Probability.poissonBinomialWeight_def]
  simp only [Finset.prod_empty, Finset.compl_empty, one_mul, NNReal.coe_prod,
    unitInterval.coe_toNNReal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  simp only [unitInterval.symm_zero, Set.Icc.coe_one, one_mul]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), unitInterval.coe_symm_eq]

private lemma abs_chenSteinOp_barbourHallSmall_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) :
    |chenSteinOp r (fun j : ℕ ↦ if j = 1 then 1 else 0) k| ≤ 1 := by
  rw [chenSteinOp_apply]
  rcases k with _ | _ | m
  · simp [abs_of_nonneg hr0, hr1]
  · simp
  · simp

private noncomputable def barbourHallLargeTest (r : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - r - 3 / 2) / (((k : ℝ) - r - 3 / 2) ^ 2 + 6 * r)

private lemma abs_barbourHallLargeTest_le_one {r : ℝ} (hr : 1 / 2 ≤ r) (k : ℕ) :
    |barbourHallLargeTest r k| ≤ 1 := by
  rw [barbourHallLargeTest]
  set y : ℝ := (k : ℝ) - r - 3 / 2
  have hden : 0 < y ^ 2 + 6 * r := by positivity
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  constructor <;> nlinarith [sq_nonneg (y - 1 / 2), sq_nonneg (y + 1 / 2)]

private lemma barbourHallLarge_poly_upper (t x : ℝ) :
    4 * (26 * (t + 1 / 2) + 9 / 4) *
        ((((x + 1) ^ 2 + 6 * (t + 1 / 2)) * (x ^ 2 + 6 * (t + 1 / 2))) -
          2 * ((t + 1 / 2) * (x + 1) * (x ^ 2 + 6 * (t + 1 / 2)) -
            x * (x + (t + 1 / 2) + 3 / 2) * ((x + 1) ^ 2 + 6 * (t + 1 / 2)))) =
      12 * (26 * (t + 1 / 2) + 9 / 4) * x ^ 2 * (x + 3 / 2) ^ 2 +
        (2 * (26 * (t + 1 / 2) + 9 / 4) * x + (32 * (t + 1 / 2) + 3)) ^ 2 +
        (2496 * t ^ 3 + 3560 * t ^ 2 + 1550 * t + 188) := by
  ring

private lemma barbourHallLarge_poly_lower (t x : ℝ) :
    4 * (22 * (t + 1 / 2) - 21 / 4) *
        (2 * ((t + 1 / 2) * (x + 1) * (x ^ 2 + 6 * (t + 1 / 2)) -
            x * (x + (t + 1 / 2) + 3 / 2) * ((x + 1) ^ 2 + 6 * (t + 1 / 2))) +
          3 * (((x + 1) ^ 2 + 6 * (t + 1 / 2)) * (x ^ 2 + 6 * (t + 1 / 2)))) =
      4 * (22 * (t + 1 / 2) - 21 / 4) * x ^ 2 * (x - 1 / 2) ^ 2 +
        (2 * (22 * (t + 1 / 2) - 21 / 4) * x + (16 * (t + 1 / 2) - 3)) ^ 2 +
        (10560 * t ^ 3 + 14648 * t ^ 2 + 6446 * t + 872) := by
  ring

private lemma abs_chenSteinOp_barbourHallLarge_aux {r : ℝ} (hr : 1 / 2 ≤ r) (x : ℝ) :
    |(r * ((x + 1) / ((x + 1) ^ 2 + 6 * r)) -
        (x + r + 3 / 2) * (x / (x ^ 2 + 6 * r))) + 1 / 2| ≤ 1 := by
  have hd1 : 0 < (x + 1) ^ 2 + 6 * r := by positivity
  have hd0 : 0 < x ^ 2 + 6 * r := by positivity
  set D : ℝ := ((x + 1) ^ 2 + 6 * r) * (x ^ 2 + 6 * r)
  set N : ℝ :=
    r * (x + 1) * (x ^ 2 + 6 * r) - x * (x + r + 3 / 2) * ((x + 1) ^ 2 + 6 * r)
  have hratio :
      r * ((x + 1) / ((x + 1) ^ 2 + 6 * r)) -
          (x + r + 3 / 2) * (x / (x ^ 2 + 6 * r)) + 1 / 2 =
        (2 * N + D) / (2 * D) := by
    dsimp only [D, N]
    field_simp [hd1.ne', hd0.ne']
  set t : ℝ := r - 1 / 2
  have hr_eq : r = t + 1 / 2 := by dsimp only [t]; ring
  have hA1_pos : 0 < 4 * (26 * r + 9 / 4) := by linarith
  have hupper : 0 ≤ D - 2 * N := by
    rw [← mul_div_cancel_left₀ (D - 2 * N) hA1_pos.ne']
    refine div_nonneg ?_ hA1_pos.le
    dsimp only [D, N]
    rw [hr_eq, barbourHallLarge_poly_upper t x]
    have ht : 0 ≤ t := sub_nonneg.mpr hr
    have hA1' : 0 ≤ 26 * (t + 1 / 2) + 9 / 4 := by linarith
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA1')
      (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
      (by nlinarith [pow_nonneg ht 3, sq_nonneg t])
  have hA2_pos : 0 < 4 * (22 * r - 21 / 4) := by linarith
  have hlower : 0 ≤ 2 * N + 3 * D := by
    rw [← mul_div_cancel_left₀ (2 * N + 3 * D) hA2_pos.ne']
    refine div_nonneg ?_ hA2_pos.le
    dsimp only [D, N]
    rw [hr_eq, barbourHallLarge_poly_lower t x]
    have ht : 0 ≤ t := sub_nonneg.mpr hr
    have hA2' : 0 ≤ 22 * (t + 1 / 2) - 21 / 4 := by linarith
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA2')
      (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
      (by nlinarith [pow_nonneg ht 3, sq_nonneg t])
  rw [hratio, abs_div, abs_of_pos (by positivity : 0 < 2 * D), div_le_one (by positivity), abs_le]
  constructor <;> linarith

private lemma abs_chenSteinOp_barbourHallLarge_add_half_le_one {r : ℝ} (hr : 1 / 2 ≤ r) (k : ℕ) :
    |chenSteinOp r (barbourHallLargeTest r) k + 1 / 2| ≤ 1 := by
  rw [chenSteinOp_apply, barbourHallLargeTest, barbourHallLargeTest]
  convert abs_chenSteinOp_barbourHallLarge_aux hr ((k : ℝ) - r - 3 / 2) using 4 <;>
    (push_cast; ring)

private lemma barbourHallLargeTest_diff_ge {r : ℝ} (hr : 1 / 2 ≤ r) (k : ℕ) :
    1 / (6 * r + 1 / 4) - 3 * ((k : ℝ) - r) ^ 2 / (6 * r + 1 / 4) ^ 2 ≤
      barbourHallLargeTest r (k + 2) - barbourHallLargeTest r (k + 1) := by
  set u : ℝ := (k : ℝ) - r
  set B : ℝ := 6 * r + 1 / 4
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hk2 : ((k + 2 : ℕ) : ℝ) - r - 3 / 2 = u + 1 / 2 := by
    push_cast; dsimp only [u]; ring
  have hk1 : ((k + 1 : ℕ) : ℝ) - r - 3 / 2 = u - 1 / 2 := by
    push_cast; dsimp only [u]; ring
  have hd2 : 0 < (u + 1 / 2) ^ 2 + 6 * r := by positivity
  have hd1 : 0 < (u - 1 / 2) ^ 2 + 6 * r := by positivity
  have hdiff_eq :
      (barbourHallLargeTest r (k + 2) - barbourHallLargeTest r (k + 1)) -
        (1 / B - 3 * u ^ 2 / B ^ 2) =
      (B * u ^ 2 + (5 * B - 3) * u ^ 4 + 3 * u ^ 6) /
        (B ^ 2 * (((u + 1 / 2) ^ 2 + 6 * r) * ((u - 1 / 2) ^ 2 + 6 * r))) := by
    rw [barbourHallLargeTest, barbourHallLargeTest, hk2, hk1]
    dsimp only [B]
    field_simp [hB_pos.ne', hd2.ne', hd1.ne']
    ring
  have h5B : 0 ≤ 5 * B - 3 := by dsimp only [B]; linarith
  have hnonneg :
      0 ≤ (barbourHallLargeTest r (k + 2) - barbourHallLargeTest r (k + 1)) -
        (1 / B - 3 * u ^ 2 / B ^ 2) := by
    rw [hdiff_eq]
    positivity
  linarith

private lemma integral_sub_sq_poissonBinomialMeasure_update {ι : Type*}
    [Fintype ι] [DecidableEq ι] (p : ι → unitInterval) (i : ι) :
    ∫ k : ℕ, ((k : ℝ) - ∑ j : ι, (p j : ℝ)) ^ 2
        ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0) ≤
      ∑ j : ι, (p j : ℝ) := by
  set q : ι → unitInterval := Function.update p i 0
  set Pq : Measure ℕ := TauCeti.Probability.poissonBinomialMeasure q
  set r : ℝ := ∑ j : ι, (p j : ℝ)
  set rq : ℝ := ∑ j : ι, (q j : ℝ)
  have hr_eq : r = rq + (p i : ℝ) := by
    dsimp only [r, rq]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (p j : ℝ)) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (q j : ℝ)) (Finset.mem_univ i)]
    have hq_self : (q i : ℝ) = 0 := by simp [q]
    have hq_erase : ∑ j ∈ Finset.univ.erase i, (q j : ℝ) =
        ∑ j ∈ Finset.univ.erase i, (p j : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [q, Finset.ne_of_mem_erase hj]
    rw [hq_self, zero_add, hq_erase, add_comm]
  have hmean : ∫ k : ℕ, (k : ℝ) ∂Pq = rq := by
    have hm := TauCeti.Probability.integral_id_map_cast_poissonBinomialMeasure q
    rw [integral_map Measurable.of_discrete.aemeasurable
      (TauCeti.Probability.integrable_map_cast_poissonBinomialMeasure
        (fun x : ℝ ↦ x) q).aestronglyMeasurable] at hm
    exact hm
  have hvar : ∫ k : ℕ, ((k : ℝ) - rq) ^ 2 ∂Pq = ∑ j : ι, (q j : ℝ) * (1 - (q j : ℝ)) := by
    have hv := TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure q
    rw [variance_eq_integral aemeasurable_id] at hv
    simp only [id_eq] at hv
    rw [TauCeti.Probability.integral_id_map_cast_poissonBinomialMeasure q,
      integral_map Measurable.of_discrete.aemeasurable
        (TauCeti.Probability.integrable_map_cast_poissonBinomialMeasure
          (fun x : ℝ ↦ (x - rq) ^ 2) q).aestronglyMeasurable] at hv
    exact hv
  have hint_sq : Integrable (fun k : ℕ ↦ ((k : ℝ) - rq) ^ 2) Pq :=
    TauCeti.Probability.integrable_poissonBinomialMeasure _ q
  have hint_lin : Integrable (fun k : ℕ ↦ 2 * (p i : ℝ) * ((k : ℝ) - rq)) Pq :=
    TauCeti.Probability.integrable_poissonBinomialMeasure _ q
  have hint_sub : Integrable (fun k : ℕ ↦ ((k : ℝ) - rq) ^ 2 - 2 * (p i : ℝ) * ((k : ℝ) - rq))
      Pq := hint_sq.sub hint_lin
  have hlin_zero : ∫ k : ℕ, (2 * (p i : ℝ) * ((k : ℝ) - rq)) ∂Pq = 0 := by
    rw [integral_const_mul, integral_sub (TauCeti.Probability.integrable_poissonBinomialMeasure _ q)
      (integrable_const rq), hmean, integral_const]
    simp
  have hexpand :
      ∫ k : ℕ, ((k : ℝ) - r) ^ 2 ∂Pq =
        (∑ j : ι, (q j : ℝ) * (1 - (q j : ℝ))) + (p i : ℝ) ^ 2 := by
    have hfun : (fun k : ℕ ↦ ((k : ℝ) - r) ^ 2) =
        fun k : ℕ ↦ (((k : ℝ) - rq) ^ 2 - 2 * (p i : ℝ) * ((k : ℝ) - rq)) + (p i : ℝ) ^ 2 := by
      funext k; rw [hr_eq]; ring
    rw [hfun, integral_add hint_sub (integrable_const _), integral_sub hint_sq hint_lin, hvar,
      hlin_zero, sub_zero, integral_const]
    simp
  have hsum_q : ∑ j : ι, (q j : ℝ) * (1 - (q j : ℝ)) ≤ r - (p i : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (q j : ℝ) * (1 - (q j : ℝ)))
      (Finset.mem_univ i)]
    have h0 : (q i : ℝ) * (1 - (q i : ℝ)) = 0 := by simp [q]
    have hle : ∑ j ∈ Finset.univ.erase i, (q j : ℝ) * (1 - (q j : ℝ)) ≤
        ∑ j ∈ Finset.univ.erase i, (p j : ℝ) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [q, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      exact mul_le_of_le_one_right (p j).property.1 (sub_le_self 1 (p j).property.1)
    have her : ∑ j ∈ Finset.univ.erase i, (p j : ℝ) = r - (p i : ℝ) := by
      have htot := Finset.add_sum_erase Finset.univ (fun j ↦ (p j : ℝ)) (Finset.mem_univ i)
      dsimp only [r]; linarith
    linarith
  have hp_sq : (p i : ℝ) ^ 2 ≤ (p i : ℝ) := by
    simpa only [sq] using mul_le_of_le_one_right (p i).property.1 (p i).property.2
  linarith

private lemma integral_chenSteinOp_barbourHallLarge_ge {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (hr : 1 / 2 ≤ ∑ i : ι, (p i : ℝ)) :
    (12 / (169 * ∑ i : ι, (p i : ℝ))) * ∑ i : ι, (p i : ℝ) ^ 2 ≤
      ∫ k, chenSteinOp (∑ i : ι, (p i : ℝ)) (barbourHallLargeTest (∑ i : ι, (p i : ℝ))) k
        ∂TauCeti.Probability.poissonBinomialMeasure p := by
  classical
  set r : ℝ := ∑ i : ι, (p i : ℝ)
  set B : ℝ := 6 * r + 1 / 4
  have hr_pos : 0 < r := by linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  rw [integral_chenSteinOp_poissonBinomialMeasure p (barbourHallLargeTest r), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (12 / (169 * r)) ((p i : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set Pq : Measure ℕ := TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)
  have hmono :
      ∫ k : ℕ, (1 / B - 3 * ((k : ℝ) - r) ^ 2 / B ^ 2) ∂Pq ≤
        ∫ k : ℕ, (barbourHallLargeTest r (k + 2) - barbourHallLargeTest r (k + 1)) ∂Pq :=
    integral_mono (TauCeti.Probability.integrable_poissonBinomialMeasure _ _)
      (TauCeti.Probability.integrable_poissonBinomialMeasure _ _)
      (barbourHallLargeTest_diff_ge hr)
  have hlhs_int :
      ∫ k : ℕ, (1 / B - 3 * ((k : ℝ) - r) ^ 2 / B ^ 2) ∂Pq =
        1 / B - (3 / B ^ 2) * ∫ k : ℕ, ((k : ℝ) - r) ^ 2 ∂Pq := by
    have hfun : (fun k : ℕ ↦ 1 / B - 3 * ((k : ℝ) - r) ^ 2 / B ^ 2) =
        fun k : ℕ ↦ (1 / B) - (3 / B ^ 2) * ((k : ℝ) - r) ^ 2 := by
      funext k; ring
    rw [hfun, integral_sub (integrable_const _)
      (TauCeti.Probability.integrable_poissonBinomialMeasure _ _),
      integral_const, integral_const_mul]
    simp
  have hsub_r : 1 / B - (3 / B ^ 2) * r ≤ 1 / B - (3 / B ^ 2) * ∫ k : ℕ, ((k : ℝ) - r) ^ 2 ∂Pq :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left
      (integral_sub_sq_poissonBinomialMeasure_update p i) (by positivity)) (1 / B)
  have hrat_eq :
      (1 / B - (3 / B ^ 2) * r) - 12 / (169 * r) =
        (75 * (r - 1 / 2) ^ 2 + (325 / 4) * (r - 1 / 2) + 169 / 8) / (169 * r * B ^ 2) := by
    dsimp only [B]; field_simp [hr_pos.ne', hB_pos.ne']; ring
  have hrat : 12 / (169 * r) ≤ 1 / B - (3 / B ^ 2) * r := by
    have hnn : 0 ≤ (1 / B - (3 / B ^ 2) * r) - 12 / (169 * r) := by
      rw [hrat_eq]
      exact div_nonneg (by nlinarith [sub_nonneg.mpr hr, sq_nonneg (r - 1 / 2)]) (by positivity)
    linarith
  linarith

/-- Barbour–Hall (1984) lower bound on Poisson–binomial approximation in `probTvDist`:
for any finite family `p : ι → unitInterval` with `r = ∑ i, (p i : ℝ)`,
`(1 / 32 : ℝ) * min 1 r⁻¹ * ∑ i, (p i : ℝ) ^ 2 ≤
  probTvDist (poissonBinomialMeasure p) (poissonMeasure r.toNNReal)`. -/
theorem probTvDist_poissonBinomialMeasure_poissonMeasure_ge {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    (1 / 32 : ℝ) * min 1 (∑ i : ι, (p i : ℝ))⁻¹ * ∑ i : ι, (p i : ℝ) ^ 2 ≤
      probTvDist (TauCeti.Probability.poissonBinomialMeasure p)
        (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal) := by
  classical
  set r : ℝ := ∑ i : ι, (p i : ℝ)
  set P : Measure ℕ := TauCeti.Probability.poissonBinomialMeasure p
  set Q : Measure ℕ := poissonMeasure r.toNNReal
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun i _ ↦ (p i).property.1
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hp0 : ∀ i : ι, (p i : ℝ) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (p j).property.1)).mp hr0.symm i
          (Finset.mem_univ i)
    have hsq0 : ∑ i : ι, (p i : ℝ) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hp0 i]
    rw [hsq0, mul_zero]
    exact probTvDist_nonneg P Q
  · have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr_pos.le
    by_cases hsmall : r < 1 / 2
    · let g₀ : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
      have hg₀_bdd : ∀ k : ℕ, |g₀ k| ≤ 1 := fun k ↦ by
        by_cases hk : k = 1 <;> simp [g₀, hk]
      have hQ0 : ∫ k, chenSteinOp r g₀ k ∂Q = 0 := by
        have hchar := (eq_poissonMeasure_iff_forall_bounded_integral_chenSteinOp
          r.toNNReal).mp rfl
        simpa only [hr_coe] using hchar.2 g₀ ⟨1, hg₀_bdd⟩
      have hcs_bdd : ∀ k : ℕ, |chenSteinOp r g₀ k| ≤ 1 := fun k ↦
        abs_chenSteinOp_barbourHallSmall_le_one hr_pos.le (by linarith) k
      have hdual := abs_integral_sub_integral_le_two_mul_probTvDist P Q Measurable.of_discrete
        zero_le_one (ae_of_all _ hcs_bdd) (ae_of_all _ hcs_bdd)
      rw [hQ0, sub_zero, mul_one] at hdual
      have hP_eq : ∫ k, chenSteinOp r g₀ k ∂P =
          -∑ i : ι, (p i : ℝ) ^ 2 *
            (TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)).real {0} := by
        rw [integral_chenSteinOp_poissonBinomialMeasure p g₀, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiff : (fun k : ℕ ↦ g₀ (k + 2) - g₀ (k + 1)) =
            Set.indicator {0} (fun _ : ℕ ↦ (-1 : ℝ)) := by
          funext k; rcases k with _ | m <;> simp [g₀]
        rw [hdiff, integral_indicator_const _ (measurableSet_singleton 0), smul_eq_mul]
        ring
      have hterm_ge (i : ι) :
          (1 / 2 : ℝ) * (p i : ℝ) ^ 2 ≤
            (p i : ℝ) ^ 2 *
              (TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)).real {0} := by
        rw [poissonBinomialMeasure_update_zero_singleton_zero p i, mul_comm (1 / 2 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hprod := one_sub_sum_le_prod_one_sub (Finset.univ.erase i) (fun j ↦ (p j : ℝ))
          (fun j _ ↦ (p j).property.1) (fun j _ ↦ (p j).property.2)
        have hsum_le : ∑ j ∈ Finset.univ.erase i, (p j : ℝ) ≤ r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            fun j _ _ ↦ (p j).property.1
        linarith
      have hsum_ge : (1 / 2 : ℝ) * ∑ i : ι, (p i : ℝ) ^ 2 ≤ |∫ k, chenSteinOp r g₀ k ∂P| := by
        have hsum_le : (1 / 2 : ℝ) * ∑ i : ι, (p i : ℝ) ^ 2 ≤
            ∑ i : ι, (p i : ℝ) ^ 2 *
              (TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)).real {0} := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm_ge i
        have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : ι, (p i : ℝ) ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [hP_eq, abs_neg, abs_of_nonneg (hsum_nn.trans hsum_le)]
        exact hsum_le
      have hmin : min 1 r⁻¹ ≤ 1 := min_le_left 1 r⁻¹
      have hsq_nn : 0 ≤ ∑ i : ι, (p i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    · push Not at hsmall
      have hg₁_bdd : ∀ k : ℕ, |barbourHallLargeTest r k| ≤ 1 :=
        abs_barbourHallLargeTest_le_one hsmall
      have hQ0 : ∫ k, chenSteinOp r (barbourHallLargeTest r) k ∂Q = 0 := by
        have hchar := (eq_poissonMeasure_iff_forall_bounded_integral_chenSteinOp
          r.toNNReal).mp rfl
        simpa only [hr_coe] using hchar.2 (barbourHallLargeTest r) ⟨1, hg₁_bdd⟩
      have hcs_bdd : ∀ k : ℕ, |chenSteinOp r (barbourHallLargeTest r) k + 1 / 2| ≤ 1 :=
        abs_chenSteinOp_barbourHallLarge_add_half_le_one hsmall
      have hintP : Integrable (fun k : ℕ ↦ chenSteinOp r (barbourHallLargeTest r) k) P :=
        TauCeti.Probability.integrable_poissonBinomialMeasure _ p
      have hintQ : Integrable (fun k : ℕ ↦ chenSteinOp r (barbourHallLargeTest r) k) Q := by
        refine (integrable_const (3 / 2 : ℝ)).mono' AEStronglyMeasurable.of_discrete
          (ae_of_all _ fun k ↦ ?_)
        rw [Real.norm_eq_abs, abs_le]
        have hk := abs_le.mp (hcs_bdd k)
        constructor <;> linarith
      have hdual := abs_integral_sub_integral_le_two_mul_probTvDist P Q Measurable.of_discrete
        zero_le_one (ae_of_all _ hcs_bdd) (ae_of_all _ hcs_bdd)
      rw [integral_add hintP (integrable_const _), integral_add hintQ (integrable_const _)] at hdual
      simp only [integral_const, probReal_univ, one_smul, hQ0, zero_add, add_sub_cancel_right,
        mul_one] at hdual
      have hP_ge : (12 / (169 * r)) * ∑ i : ι, (p i : ℝ) ^ 2 ≤
          ∫ k, chenSteinOp r (barbourHallLargeTest r) k ∂P :=
        integral_chenSteinOp_barbourHallLarge_ge p hsmall
      have hsq_nn : 0 ≤ ∑ i : ι, (p i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hP_nn : 0 ≤ ∫ k, chenSteinOp r (barbourHallLargeTest r) k ∂P :=
        (mul_nonneg (by positivity) hsq_nn).trans hP_ge
      have htv_ge : (6 / (169 * r)) * ∑ i : ι, (p i : ℝ) ^ 2 ≤ probTvDist P Q := by
        have hhalf : (6 / (169 * r)) * ∑ i : ι, (p i : ℝ) ^ 2 =
            (1 / 2 : ℝ) * ((12 / (169 * r)) * ∑ i : ι, (p i : ℝ) ^ 2) := by ring
        rw [abs_of_nonneg hP_nn] at hdual
        linarith
      have hmin : min 1 r⁻¹ ≤ r⁻¹ := min_le_right 1 r⁻¹
      have hcoef : (1 / 32 : ℝ) * min 1 r⁻¹ ≤ 6 / (169 * r) := by
        have h1 : (1 / 32 : ℝ) * min 1 r⁻¹ ≤ (1 / 32 : ℝ) * r⁻¹ :=
          mul_le_mul_of_nonneg_left hmin (by norm_num)
        have h2 : (1 / 32 : ℝ) * r⁻¹ ≤ 6 / (169 * r) := by
          rw [show (6 / (169 * r) : ℝ) = (6 / 169 : ℝ) * r⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hr_pos.le)
        exact h1.trans h2
      exact (mul_le_mul_of_nonneg_right hcoef hsq_nn).trans htv_ge

/-- Witness-event form of the Barbour–Hall (1984) lower bound: for any finite family
`p : ι → unitInterval` with `r = ∑ i, (p i : ℝ)`, there exists `A : Set ℕ` such that
`(1 / 32 : ℝ) * min 1 r⁻¹ * ∑ i, (p i : ℝ) ^ 2 ≤
  |(poissonBinomialMeasure p).real A - (poissonMeasure r.toNNReal).real A|`. -/
theorem exists_barbourHall_le_abs_poissonBinomialMeasure_sub {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    ∃ A : Set ℕ,
      (1 / 32 : ℝ) * min 1 (∑ i : ι, (p i : ℝ))⁻¹ * ∑ i : ι, (p i : ℝ) ^ 2 ≤
        |(TauCeti.Probability.poissonBinomialMeasure p).real A -
          (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal).real A| := by
  refine ⟨{k : ℕ | (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal).real {k} ≤
    (TauCeti.Probability.poissonBinomialMeasure p).real {k}}, ?_⟩
  rw [← (probTvDist_eq_measureReal_sub_scheffe _ _).2]
  exact probTvDist_poissonBinomialMeasure_poissonMeasure_ge p

-- Concrete `Fin 2` non-vacuity witness showing strict positivity and simultaneous upper and lower
-- bounds.
example :
    ∃ p : Fin 2 → unitInterval,
      0 < (1 / 32 : ℝ) * min 1 (∑ i : Fin 2, (p i : ℝ))⁻¹ * ∑ i : Fin 2, (p i : ℝ) ^ 2 ∧
      (1 / 32 : ℝ) * min 1 (∑ i : Fin 2, (p i : ℝ))⁻¹ * ∑ i : Fin 2, (p i : ℝ) ^ 2 ≤
        probTvDist (TauCeti.Probability.poissonBinomialMeasure p)
          (poissonMeasure (∑ i : Fin 2, (p i : ℝ)).toNNReal) ∧
      probTvDist (TauCeti.Probability.poissonBinomialMeasure p)
          (poissonMeasure (∑ i : Fin 2, (p i : ℝ)).toNNReal) ≤
        barbourEaglesonFactor (∑ i : Fin 2, (p i : ℝ)) * ∑ i : Fin 2, (p i : ℝ) ^ 2 := by
  let p : Fin 2 → unitInterval := fun i ↦
    if i = 0 then ⟨1 / 2, by norm_num⟩ else ⟨1 / 4, by norm_num⟩
  refine ⟨p, ?_, probTvDist_poissonBinomialMeasure_poissonMeasure_ge p,
    probTvDist_poissonBinomialMeasure_poissonMeasure_le_barbourEagleson p⟩
  norm_num [p, Fin.sum_univ_two]

/-! ### 3. Underdispersed Poisson Lower Bound: Dispersion Guards and Quadratic Test Function -/

/-- When an `ℕ`-valued random variable has variance strictly smaller than its mean, the
dispersion parameter `ε = min 1 λ * |σ² / λ - 1|` is strictly positive. -/
theorem eps_pos_of_variance_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℕ}
    (hlt : variance (fun ω ↦ (W ω : ℝ)) P < ∫ ω, (W ω : ℝ) ∂P) :
    let lam : ℝ := ∫ ω, (W ω : ℝ) ∂P
    let sigSq : ℝ := variance (fun ω ↦ (W ω : ℝ)) P
    0 < min 1 lam * |sigSq / lam - 1| := by
  intro lam sigSq
  have hsig_nn : 0 ≤ sigSq := variance_nonneg _ P
  have hlam_pos : 0 < lam := hsig_nn.trans_lt hlt
  have hdiv_lt : sigSq / lam < 1 := (div_lt_one hlam_pos).mpr hlt
  have habs_pos : 0 < |sigSq / lam - 1| := by
    rw [abs_of_neg (sub_neg.mpr hdiv_lt)]; linarith
  exact mul_pos (lt_min zero_lt_one hlam_pos) habs_pos

/-- When an `ℕ`-valued random variable has variance strictly smaller than its mean, the
dispersion parameter `ε = min 1 λ * |σ² / λ - 1|` is at most `1`. -/
theorem eps_le_one_of_variance_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℕ}
    (hlt : variance (fun ω ↦ (W ω : ℝ)) P < ∫ ω, (W ω : ℝ) ∂P) :
    let lam : ℝ := ∫ ω, (W ω : ℝ) ∂P
    let sigSq : ℝ := variance (fun ω ↦ (W ω : ℝ)) P
    min 1 lam * |sigSq / lam - 1| ≤ 1 := by
  intro lam sigSq
  have hsig_nn : 0 ≤ sigSq := variance_nonneg _ P
  have hlam_pos : 0 < lam := hsig_nn.trans_lt hlt
  have hdiv_nn : 0 ≤ sigSq / lam := div_nonneg hsig_nn hlam_pos.le
  have hdiv_lt : sigSq / lam < 1 := (div_lt_one hlam_pos).mpr hlt
  have habs_le : |sigSq / lam - 1| ≤ 1 := by
    rw [abs_of_neg (sub_neg.mpr hdiv_lt)]; linarith
  exact (mul_le_mul (min_le_left 1 lam) habs_le (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- When an `ℕ`-valued random variable has variance strictly smaller than its mean, the
logarithmic factor `1 + Real.log ε⁻¹` is at least `1` (explicitly guarding `Real.log` at a
positive argument `ε⁻¹ ≥ 1`). -/
theorem one_add_log_inv_ge_one_of_variance_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℕ}
    (hlt : variance (fun ω ↦ (W ω : ℝ)) P < ∫ ω, (W ω : ℝ) ∂P) :
    let lam : ℝ := ∫ ω, (W ω : ℝ) ∂P
    let sigSq : ℝ := variance (fun ω ↦ (W ω : ℝ)) P
    let eps : ℝ := min 1 lam * |sigSq / lam - 1|
    1 ≤ 1 + Real.log eps⁻¹ := by
  intro lam sigSq eps
  have hpos : 0 < eps := eps_pos_of_variance_lt hlt
  have hle : eps ≤ 1 := eps_le_one_of_variance_lt hlt
  linarith [Real.log_nonneg ((one_le_inv₀ hpos).mpr hle)]

private lemma sq_le_eight_mul_exp_half {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 ≤ 8 * Real.exp (u / 2) := by
  have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hu zero_le_two) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  linarith

private lemma six_pow_le_factorial {k : ℕ} (hk : 14 ≤ k) : 6 ^ k ≤ k ! := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm (k + 1)]
    exact Nat.mul_le_mul ih (by omega)

private lemma sq_le_two_pow {k : ℕ} (hk : 14 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hsq
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private lemma exp_neg_inv_mul_eps {eps : ℝ} (heps : 0 < eps) :
    Real.exp (-(1 + Real.log eps⁻¹)) = Real.exp (-1) * eps := by
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log eps⁻¹), Real.exp_log (inv_pos.mpr heps),
    inv_inv]

private lemma exp_neg_twentySeven_div_four_le :
    Real.exp (-(27 / 4 : ℝ)) ≤ 1 / 128 := by
  have h1 : Real.exp (-6 : ℝ) ≤ 1 / 64 := by
    have hpow : Real.exp (-6 : ℝ) = (Real.exp (-1)) ^ 6 := by
      rw [← exp_natCast_mul]; norm_num
    rw [hpow]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le 6).trans_eq
      (by norm_num)
  have h2 : Real.exp (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  calc Real.exp (-(27 / 4 : ℝ))
    _ = Real.exp (-6 : ℝ) * Real.exp (-(3 / 4 : ℝ)) := by rw [← Real.exp_add]; norm_num
    _ ≤ (1 / 64) * (1 / 2) := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
    _ = 1 / 128 := by norm_num

private def quadTest (lam : ℝ) (k : ℕ) : ℝ := ((k : ℝ) - lam) ^ 2 - (k : ℝ)

private lemma neg_two_mul_le_quadTest {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    -(2 * lam) ≤ quadTest lam k := by
  dsimp only [quadTest]
  by_cases h1 : 1 ≤ lam
  · nlinarith [sq_nonneg ((k : ℝ) - (lam + 1 / 2))]
  · rcases k with _ | _ | _ | k
    · simp only [Nat.cast_zero, zero_sub, neg_sq, sub_zero]; nlinarith
    · push_cast; nlinarith
    · push_cast; nlinarith [sq_nonneg (lam - 1)]
    · have hk : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
      nlinarith

private lemma quadTest_le_sq {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) : quadTest lam k ≤ (k : ℝ) ^ 2 := by
  dsimp only [quadTest]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

private lemma integrable_quadTest_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℕ} (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) (lam : ℝ) :
    Integrable (fun ω ↦ quadTest lam (W ω)) P :=
  ((hW2.sub (memLp_const lam)).integrable_sq).sub (hW2.integrable one_le_two)

private lemma integral_quadTest_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℕ} (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) :
    ∫ ω, quadTest (∫ ω', (W ω' : ℝ) ∂P) (W ω) ∂P =
      variance (fun ω ↦ (W ω : ℝ)) P - ∫ ω, (W ω : ℝ) ∂P := by
  let lam : ℝ := ∫ ω', (W ω' : ℝ) ∂P
  have hint1 : Integrable (fun ω ↦ ((W ω : ℝ) - lam) ^ 2) P :=
    (hW2.sub (memLp_const lam)).integrable_sq
  have hint2 : Integrable (fun ω ↦ (W ω : ℝ)) P := hW2.integrable one_le_two
  simp only [quadTest]
  rw [integral_sub hint1 hint2, ← variance_eq_integral hW2.aemeasurable]

private lemma memLp_natCast_two_poissonMeasure (r : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure r) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 <| by
    simpa only [Real.rpow_two] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r 2

private lemma integrable_quadTest_poissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ quadTest (r : ℝ) k) (poissonMeasure r) :=
  integrable_quadTest_of_memLp (memLp_natCast_two_poissonMeasure r) (r : ℝ)

private lemma integral_quadTest_poissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, quadTest (r : ℝ) k ∂poissonMeasure r = 0 := by
  have heq := integral_quadTest_eq (memLp_natCast_two_poissonMeasure r)
  rw [TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.variance_natCast_poissonMeasure, sub_self] at heq
  exact heq

private lemma integrable_of_bounded_nat {μ : Measure ℕ} [IsFiniteMeasure μ]
    {g : ℕ → ℝ} {B : ℝ} (hg : ∀ k, |g k| ≤ B) : Integrable g μ :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun k ↦ by simpa only [Real.norm_eq_abs] using hg k)

private lemma integrable_min_quadTest_poissonMeasure {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 ≤ M) :
    Integrable (fun k : ℕ ↦ min (quadTest lam k) M) (poissonMeasure lam.toNNReal) :=
  integrable_of_bounded_nat (B := max (2 * lam) M) fun k ↦ abs_le.mpr
    ⟨le_trans (neg_le_neg (le_max_left (2 * lam) M))
        (le_min (neg_two_mul_le_quadTest hlam k) (by linarith)),
      le_trans (min_le_right _ _) (le_max_right (2 * lam) M)⟩

private lemma integrable_max_quadTest_sub_poissonMeasure {lam M : ℝ} (hlam : 0 ≤ lam)
    (hM : 0 ≤ M) :
    Integrable (fun k : ℕ ↦ max (quadTest lam k - M) 0) (poissonMeasure lam.toNNReal) := by
  have hr : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal lam hlam
  have hZ_int_q : Integrable (fun k : ℕ ↦ quadTest lam k) (poissonMeasure lam.toNNReal) := by
    simpa only [hr] using integrable_quadTest_poissonMeasure lam.toNNReal
  have hZ_int_qM := integrable_min_quadTest_poissonMeasure hlam hM
  have heq : (fun k : ℕ ↦ max (quadTest lam k - M) 0) =
      fun k ↦ quadTest lam k - min (quadTest lam k) M := by
    ext k
    rcases le_total (quadTest lam k) M with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  rw [heq]
  exact hZ_int_q.sub hZ_int_qM

/-! ### 4. Dual Total-Variation Truncation and Three-Regime Poisson Tail Bounds -/

private lemma hasSum_integral_nat {μ : Measure ℕ} {g : ℕ → ℝ} (hg : Integrable g μ) :
    HasSum (fun k : ℕ ↦ μ.real {k} * g k) (∫ k, g k ∂μ) := by
  rw [← Measure.sum_smul_dirac μ] at hg
  have hs := hasSum_integral_measure hg
  rw [Measure.sum_smul_dirac μ] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]

private lemma abs_integral_sub_integral_le_of_bounds
    {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℕ → ℝ} {a b : ℝ} (ha : ∀ k, a ≤ f k) (hb : ∀ k, f k ≤ b) :
    |∫ k, f k ∂ν - ∫ k, f k ∂μ| ≤ (b - a) * (tvDist μ ν / 2) := by
  let m : ℝ := (a + b) / 2
  let C : ℝ := (b - a) / 2
  have hg_abs (k : ℕ) : |f k - m| ≤ C := by
    rw [abs_le]; constructor <;> dsimp only [m, C] <;> linarith [ha k, hb k]
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hg_abs 0)
  have hf_le (k : ℕ) : |f k| ≤ max |a| |b| := abs_le_max_abs_abs (ha k) (hb k)
  have hsub : ∫ k, f k ∂ν - ∫ k, f k ∂μ = ∫ k, (f k - m) ∂ν - ∫ k, (f k - m) ∂μ := by
    rw [integral_sub (integrable_of_bounded_nat hf_le) (integrable_const m),
      integral_sub (integrable_of_bounded_nat hf_le) (integrable_const m)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  have hdual := abs_integral_sub_integral_le_two_mul_probTvDist ν μ Measurable.of_discrete hC_nn
    (ae_of_all _ hg_abs) (ae_of_all _ hg_abs)
  rw [probTvDist_def, tvDist_comm] at hdual
  rw [hsub]
  exact hdual.trans_eq (by dsimp only [C]; ring)

private lemma sub_tail_le_mul_tvDist_div_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℕ} (hW : Measurable W) (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P)
    (hlam_pos : 0 < ∫ ω, (W ω : ℝ) ∂P) {M : ℝ} (hM : 0 < M) :
    let lam : ℝ := ∫ ω, (W ω : ℝ) ∂P
    let sigSq : ℝ := variance (fun ω ↦ (W ω : ℝ)) P
    (lam - sigSq) - ∫ k : ℕ, max (quadTest lam k - M) 0 ∂poissonMeasure lam.toNNReal ≤
      (M + 2 * lam) * (tvDist (P.map W) (poissonMeasure lam.toNNReal) / 2) := by
  intro lam sigSq
  let r : ℝ≥0 := lam.toNNReal
  have hr : (r : ℝ) = lam := Real.coe_toNNReal lam hlam_pos.le
  let qM : ℕ → ℝ := fun k ↦ min (quadTest lam k) M
  have hprob : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have ha (k : ℕ) : -(2 * lam) ≤ qM k :=
    le_min (neg_two_mul_le_quadTest hlam_pos.le k) (by linarith)
  have hb (k : ℕ) : qM k ≤ M := min_le_right _ _
  have hdual := abs_integral_sub_integral_le_of_bounds (μ := P.map W) (ν := poissonMeasure r)
    ha hb
  have hdual' : ∫ k, qM k ∂poissonMeasure r - ∫ k, qM k ∂(P.map W) ≤
      (M + 2 * lam) * (tvDist (P.map W) (poissonMeasure r) / 2) :=
    (le_abs_self _).trans (hdual.trans_eq (by ring))
  have hmap : ∫ k, qM k ∂(P.map W) = ∫ ω, qM (W ω) ∂P :=
    integral_map hW.aemeasurable (Measurable.of_discrete (f := qM)).aestronglyMeasurable
  have hW_int_q : Integrable (fun ω ↦ quadTest lam (W ω)) P := integrable_quadTest_of_memLp hW2 lam
  have hW_int_qM : Integrable (fun ω ↦ qM (W ω)) P :=
    Integrable.of_bound ((Measurable.of_discrete : Measurable qM).comp hW).aestronglyMeasurable
      (max (2 * lam) M) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left (2 * lam) M)) (ha (W ω)),
          le_trans (hb (W ω)) (le_max_right (2 * lam) M)⟩)
  have hW_le : ∫ ω, qM (W ω) ∂P ≤ sigSq - lam := by
    calc ∫ ω, qM (W ω) ∂P
      _ ≤ ∫ ω, quadTest lam (W ω) ∂P := integral_mono hW_int_qM hW_int_q fun ω ↦ min_le_left _ _
      _ = sigSq - lam := integral_quadTest_eq hW2
  have hZ_int_q : Integrable (fun k : ℕ ↦ quadTest lam k) (poissonMeasure r) := by
    simpa only [hr] using integrable_quadTest_poissonMeasure r
  have hZ_int_qM : Integrable qM (poissonMeasure r) :=
    integrable_min_quadTest_poissonMeasure hlam_pos.le hM.le
  have htail_eq (k : ℕ) : max (quadTest lam k - M) 0 = quadTest lam k - qM k := by
    dsimp only [qM]
    rcases le_total (quadTest lam k) M with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hZ_eq : ∫ k, qM k ∂poissonMeasure r =
      -∫ k : ℕ, max (quadTest lam k - M) 0 ∂poissonMeasure r := by
    simp_rw [htail_eq]
    rw [integral_sub hZ_int_q hZ_int_qM]
    have hZ_zero : ∫ k : ℕ, quadTest lam k ∂poissonMeasure r = 0 := by
      simpa only [hr] using integral_quadTest_poissonMeasure r
    linarith
  rw [hmap, hZ_eq] at hdual'
  linarith

private lemma le_tvDist_div_two_of_osc_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℕ} (hW : Measurable W) (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P)
    (hlam_pos : 0 < ∫ ω, (W ω : ℝ) ∂P) {M B target rhs : ℝ} (hM : 0 < M)
    (htail : ∫ k : ℕ, max (quadTest (∫ ω, (W ω : ℝ) ∂P) k - M) 0
      ∂poissonMeasure (∫ ω, (W ω : ℝ) ∂P).toNNReal ≤ (1 / 2 : ℝ) * target)
    (hdiff : (∫ ω, (W ω : ℝ) ∂P) - variance (fun ω ↦ (W ω : ℝ)) P = target)
    (hosc : M + 2 * (∫ ω, (W ω : ℝ) ∂P) ≤ B)
    (hrhs : rhs * B ≤ (1 / 2 : ℝ) * target) (hrhs_nn : 0 ≤ rhs) :
    rhs ≤ tvDist (P.map W) (poissonMeasure (∫ ω, (W ω : ℝ) ∂P).toNNReal) / 2 := by
  have hsub := sub_tail_le_mul_tvDist_div_two hW hW2 hlam_pos hM
  dsimp only at hsub
  have hhalf : (1 / 2 : ℝ) * target ≤
      (M + 2 * ∫ ω, (W ω : ℝ) ∂P) *
        (tvDist (P.map W) (poissonMeasure (∫ ω, (W ω : ℝ) ∂P).toNNReal) / 2) := by
    linarith
  have hstep : rhs * (M + 2 * ∫ ω, (W ω : ℝ) ∂P) ≤ (1 / 2 : ℝ) * target :=
    (mul_le_mul_of_nonneg_left hosc hrhs_nn).trans hrhs
  exact le_of_mul_le_mul_right ((hstep.trans hhalf).trans_eq (mul_comm _ _)) (by positivity)

private lemma tail_bound_small_rate {lam eps : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    let L : ℝ := 1 + Real.log eps⁻¹
    let M : ℝ := (14 * L) ^ 2
    ∫ k : ℕ, max (quadTest lam k - M) 0 ∂poissonMeasure lam.toNNReal ≤ (1 / 2 : ℝ) * eps := by
  intro L M
  let r : ℝ≥0 := lam.toNNReal
  have hr : (r : ℝ) = lam := Real.coe_toNNReal lam hlam0.le
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg ((one_le_inv₀ heps0).mpr heps1)]
  have hM_pos : 0 < M := by positivity
  let K : ℕ := ⌊14 * L⌋₊ + 1
  have h14_lt_K : 14 ≤ K := by
    have h14_le_floor : 14 ≤ ⌊14 * L⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have h14L_lt_K : 14 * L < (K : ℝ) := by
    simpa only [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (14 * L)
  have hzero_of_lt {k : ℕ} (hk : k < K) : max (quadTest lam k - M) 0 = 0 := by
    rw [max_eq_right_iff, sub_nonpos]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · dsimp only [quadTest, M]
      simp only [Nat.cast_zero, zero_sub, neg_sq]
      nlinarith
    · have hk_le : (k : ℝ) ≤ 14 * L := by
        have hk_le_floor : k ≤ ⌊14 * L⌋₊ := by omega
        exact (Nat.le_floor_iff (by positivity)).mp hk_le_floor
      exact (quadTest_le_sq hlam0.le hlam1 hkpos).trans
        ((pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2).trans_eq rfl)
  have hpt (k : ℕ) : Po(r).real {k} * max (quadTest lam k - M) 0 ≤
      if k < K then 0 else (1 / 3 : ℝ) ^ k := by
    by_cases hk : k < K
    · simp [hk, hzero_of_lt hk]
    · simp only [hk, ↓reduceIte]
      have hk14 : 14 ≤ k := h14_lt_K.trans (Nat.le_of_not_lt hk)
      have hq_le : max (quadTest lam k - M) 0 ≤ (k : ℝ) ^ 2 :=
        max_le ((sub_le_self _ hM_pos.le).trans (quadTest_le_sq hlam0.le hlam1 (by omega)))
          (by positivity)
      have hexp_le : Real.exp (-(r : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg)
      have hpow_le : (r : ℝ) ^ k ≤ 1 := pow_le_one₀ r.coe_nonneg (hr.symm ▸ hlam1)
      have hk_sq : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast sq_le_two_pow hk14
      have hk_fac : (6 : ℝ) ^ k ≤ (k ! : ℝ) := by exact_mod_cast six_pow_le_factorial hk14
      have hnum_le : Real.exp (-(r : ℝ)) * (r : ℝ) ^ k ≤ 1 := by
        simpa only [mul_one] using mul_le_mul hexp_le hpow_le (by positivity) zero_le_one
      have hmass_le : Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) ≤ 1 / (6 : ℝ) ^ k :=
        div_le_div₀ zero_le_one hnum_le (by positivity) hk_fac
      rw [poissonMeasure_real_singleton]
      calc (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)) * max (quadTest lam k - M) 0
        _ ≤ (1 / (6 : ℝ) ^ k) * (2 : ℝ) ^ k :=
            mul_le_mul hmass_le (hq_le.trans hk_sq) (by positivity) (by positivity)
        _ = (1 / 3 : ℝ) ^ k := by
            rw [div_pow, one_pow]
            have h6 : (6 : ℝ) ^ k = (2 : ℝ) ^ k * (3 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            rw [h6]
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
  have htail_int : Integrable (fun k : ℕ ↦ max (quadTest lam k - M) 0) Po(r) :=
    integrable_max_quadTest_sub_poissonMeasure hlam0.le hM_pos.le
  have hs_tail := hasSum_integral_nat htail_int
  have hsum_geom : Summable (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_if : Summable (fun k : ℕ ↦ if k < K then (0 : ℝ) else (1 / 3 : ℝ) ^ k) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [positivity; exact le_rfl]) hsum_geom
  have htsum_shift : (∑' k : ℕ, if k < K then (0 : ℝ) else (1 / 3 : ℝ) ^ k) =
      (1 / 3 : ℝ) ^ K * (3 / 2) := by
    rw [← hsum_if.sum_add_tsum_nat_add K]
    have hfin : ∑ k ∈ Finset.range K, (if k < K then (0 : ℝ) else (1 / 3 : ℝ) ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rw [hfin, zero_add]
    have hshift : (fun m : ℕ ↦ if m + K < K then (0 : ℝ) else (1 / 3 : ℝ) ^ (m + K)) =
        fun m : ℕ ↦ (1 / 3 : ℝ) ^ K * (1 / 3 : ℝ) ^ m := by
      ext m
      have hm : ¬ m + K < K := by omega
      simp [hm, pow_add, mul_comm]
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hthird_le_exp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    norm_num
    exact Real.exp_one_lt_three.le
  have hexp_K : (1 / 3 : ℝ) ^ K ≤ Real.exp (-(14 * L)) := by
    calc (1 / 3 : ℝ) ^ K
      _ ≤ (Real.exp (-1)) ^ K := pow_le_pow_left₀ (by norm_num) hthird_le_exp K
      _ = Real.exp (-(K : ℝ)) := by rw [← exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(14 * L)) := Real.exp_le_exp.mpr (by linarith)
  have hexp_14L : Real.exp (-(14 * L)) ≤ (1 / 16384 : ℝ) * eps := by
    have hpow : Real.exp (-(14 * L)) = (Real.exp (-L)) ^ 14 := by
      rw [← exp_natCast_mul]; ring_nf
    rw [hpow, exp_neg_inv_mul_eps heps0, mul_pow]
    have h14 : (Real.exp (-1)) ^ 14 ≤ (1 / 2 : ℝ) ^ 14 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le 14
    have heps14 : eps ^ 14 ≤ eps := pow_le_of_le_one heps0.le heps1 (by norm_num)
    calc (Real.exp (-1)) ^ 14 * eps ^ 14
      _ ≤ (1 / 2 : ℝ) ^ 14 * eps := mul_le_mul h14 heps14 (by positivity) (by norm_num)
      _ = (1 / 16384 : ℝ) * eps := by norm_num
  calc ∫ k : ℕ, max (quadTest lam k - M) 0 ∂Po(r)
    _ = ∑' k : ℕ, Po(r).real {k} * max (quadTest lam k - M) 0 := hs_tail.tsum_eq.symm
    _ ≤ ∑' k : ℕ, if k < K then (0 : ℝ) else (1 / 3 : ℝ) ^ k :=
        hs_tail.summable.tsum_le_tsum hpt hsum_if
    _ = (1 / 3 : ℝ) ^ K * (3 / 2) := htsum_shift
    _ ≤ Real.exp (-(14 * L)) * (3 / 2) := mul_le_mul_of_nonneg_right hexp_K (by norm_num)
    _ ≤ ((1 / 16384 : ℝ) * eps) * (3 / 2) := mul_le_mul_of_nonneg_right hexp_14L (by norm_num)
    _ ≤ (1 / 2 : ℝ) * eps := by nlinarith

private lemma integral_exp_mul_sub_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    ∫ k : ℕ, Real.exp (t * ((k : ℝ) - (r : ℝ))) ∂poissonMeasure r =
      Real.exp ((r : ℝ) * (Real.exp t - 1 - t)) := by
  have hint_cast : Integrable (fun x : ℝ ↦ Real.exp (t * x)) Po(ℝ, r) :=
    TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r t
  have hmgf : ∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂poissonMeasure r =
      Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
    have h := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) t
    rw [mgf, integral_map (by fun_prop) hint_cast.aestronglyMeasurable] at h
    exact h
  have hsplit : (fun k : ℕ ↦ Real.exp (t * ((k : ℝ) - (r : ℝ)))) =
      fun k : ℕ ↦ Real.exp (-(t * (r : ℝ))) * Real.exp (t * (k : ℝ)) := by
    ext k; rw [← Real.exp_add]; ring_nf
  rw [hsplit, integral_const_mul, hmgf, ← Real.exp_add]
  ring_nf

private lemma integrable_exp_mul_sub_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * ((k : ℝ) - (r : ℝ)))) (poissonMeasure r) := by
  have hint_cast : Integrable (fun x : ℝ ↦ Real.exp (t * x)) Po(ℝ, r) :=
    TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r t
  have hint : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure r) :=
    (integrable_map_measure (f := (Nat.cast : ℕ → ℝ)) hint_cast.aestronglyMeasurable
      (by fun_prop)).1 hint_cast
  have hsplit : (fun k : ℕ ↦ Real.exp (t * ((k : ℝ) - (r : ℝ)))) =
      fun k : ℕ ↦ Real.exp (-(t * (r : ℝ))) * Real.exp (t * (k : ℝ)) := by
    ext k; rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  exact hint.const_mul _

private lemma tail_bound_mid_rate {lam eps : ℝ} (hlam1 : 1 < lam)
    (hlamL : lam < 1 + Real.log eps⁻¹) (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    let L : ℝ := 1 + Real.log eps⁻¹
    let M : ℝ := (14 * L) ^ 2
    ∫ k : ℕ, max (quadTest lam k - M) 0 ∂poissonMeasure lam.toNNReal ≤
      (1 / 2 : ℝ) * lam * eps := by
  intro L M
  let r : ℝ≥0 := lam.toNNReal
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  have hr : (r : ℝ) = lam := Real.coe_toNNReal lam hlam0.le
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg ((one_le_inv₀ heps0).mpr heps1)]
  have hM_pos : 0 < M := by positivity
  have hpt (k : ℕ) : max (quadTest lam k - M) 0 ≤
      8 * Real.exp (-(7 * L)) * Real.exp ((k : ℝ) - lam) := by
    by_cases hk : (k : ℝ) ≤ lam + 14 * L
    · have hq_le : quadTest lam k ≤ M := by
        have hdiff_le : ((k : ℝ) - lam) ^ 2 ≤ M := by
          rcases le_or_gt (k : ℝ) lam with hkle | hkgt
          · have habs : |(k : ℝ) - lam| ≤ L := by
              rw [abs_of_nonpos (sub_nonpos.mpr hkle)]
              linarith [Nat.cast_nonneg (α := ℝ) k]
            calc ((k : ℝ) - lam) ^ 2 = |(k : ℝ) - lam| ^ 2 := (sq_abs _).symm
              _ ≤ L ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
              _ ≤ (14 * L) ^ 2 := by nlinarith
          · exact pow_le_pow_left₀ (sub_nonneg.mpr hkgt.le) (by linarith) 2
        dsimp only [quadTest]; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [max_eq_right (sub_nonpos.mpr hq_le)]
      positivity
    · have hsq : ((k : ℝ) - lam) ^ 2 ≤ 8 * Real.exp (((k : ℝ) - lam) / 2) :=
        sq_le_eight_mul_exp_half (by linarith)
      have hexp_split : Real.exp (((k : ℝ) - lam) / 2) =
          Real.exp (-(((k : ℝ) - lam) / 2)) * Real.exp ((k : ℝ) - lam) := by
        rw [← Real.exp_add]; ring_nf
      have hexp_tail : Real.exp (-(((k : ℝ) - lam) / 2)) ≤ Real.exp (-(7 * L)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hq_le : max (quadTest lam k - M) 0 ≤ ((k : ℝ) - lam) ^ 2 := by
        refine max_le ?_ (sq_nonneg _)
        dsimp only [quadTest]; linarith [Nat.cast_nonneg (α := ℝ) k, hM_pos.le]
      calc max (quadTest lam k - M) 0
        _ ≤ ((k : ℝ) - lam) ^ 2 := hq_le
        _ ≤ 8 * (Real.exp (-(((k : ℝ) - lam) / 2)) * Real.exp ((k : ℝ) - lam)) := by
            rwa [← hexp_split]
        _ ≤ 8 * (Real.exp (-(7 * L)) * Real.exp ((k : ℝ) - lam)) := by gcongr
        _ = 8 * Real.exp (-(7 * L)) * Real.exp ((k : ℝ) - lam) := by ring
  have htail_int : Integrable (fun k : ℕ ↦ max (quadTest lam k - M) 0) Po(r) :=
    integrable_max_quadTest_sub_poissonMeasure hlam0.le hM_pos.le
  have hexp_int : Integrable (fun k : ℕ ↦ Real.exp ((k : ℝ) - lam)) Po(r) := by
    simpa only [hr, one_mul] using integrable_exp_mul_sub_poissonMeasure r 1
  have hexp_val : ∫ k : ℕ, Real.exp ((k : ℝ) - lam) ∂Po(r) ≤ Real.exp L := by
    have heq := integral_exp_mul_sub_poissonMeasure r 1
    simp only [one_mul, hr] at heq
    rw [heq]
    refine Real.exp_le_exp.mpr ?_
    have he2 : Real.exp 1 - 2 ≤ 1 := by linarith [Real.exp_one_lt_three]
    nlinarith
  have hexp_6L : 8 * Real.exp (-(6 * L)) ≤ (1 / 2 : ℝ) * eps := by
    have hpow : Real.exp (-(6 * L)) = (Real.exp (-L)) ^ 6 := by
      rw [← exp_natCast_mul]; ring_nf
    rw [hpow, exp_neg_inv_mul_eps heps0, mul_pow]
    have h6 : (Real.exp (-1)) ^ 6 ≤ (1 / 2 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le 6
    have heps6 : eps ^ 6 ≤ eps := pow_le_of_le_one heps0.le heps1 (by norm_num)
    calc 8 * ((Real.exp (-1)) ^ 6 * eps ^ 6)
      _ ≤ 8 * ((1 / 2 : ℝ) ^ 6 * eps) := mul_le_mul_of_nonneg_left
          (mul_le_mul h6 heps6 (by positivity) (by norm_num)) (by norm_num)
      _ = (1 / 8 : ℝ) * eps := by ring
      _ ≤ (1 / 2 : ℝ) * eps := by nlinarith
  calc ∫ k : ℕ, max (quadTest lam k - M) 0 ∂Po(r)
    _ ≤ ∫ k : ℕ, 8 * Real.exp (-(7 * L)) * Real.exp ((k : ℝ) - lam) ∂Po(r) :=
        integral_mono htail_int (hexp_int.const_mul _) hpt
    _ = 8 * Real.exp (-(7 * L)) * ∫ k : ℕ, Real.exp ((k : ℝ) - lam) ∂Po(r) :=
        integral_const_mul _ _
    _ ≤ 8 * Real.exp (-(7 * L)) * Real.exp L :=
        mul_le_mul_of_nonneg_left hexp_val (by positivity)
    _ = 8 * Real.exp (-(6 * L)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (1 / 2 : ℝ) * eps := hexp_6L
    _ ≤ (1 / 2 : ℝ) * lam * eps := by nlinarith

private lemma tail_bound_large_rate {lam eps : ℝ} (hlam1 : 1 < lam)
    (hL_le : 1 + Real.log eps⁻¹ ≤ lam) (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    let L : ℝ := 1 + Real.log eps⁻¹
    let M : ℝ := (28 * Real.sqrt (lam * L)) ^ 2
    ∫ k : ℕ, max (quadTest lam k - M) 0 ∂poissonMeasure lam.toNNReal ≤
      (1 / 2 : ℝ) * lam * eps := by
  intro L M
  let r : ℝ≥0 := lam.toNNReal
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  have hr : (r : ℝ) = lam := Real.coe_toNNReal lam hlam0.le
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg ((one_le_inv₀ heps0).mpr heps1)]
  have hL0 : 0 < L := by linarith
  have hM_pos : 0 < M := by positivity
  let R : ℝ := 28 * Real.sqrt (lam * L)
  let t : ℝ := (1 / 2 : ℝ) * Real.sqrt (L / lam)
  have ht0 : 0 < t := by positivity
  have ht_le : t ≤ 1 / 2 := by
    have hsqrt_le : Real.sqrt (L / lam) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hlam0).mpr hL_le)
    dsimp only [t]; linarith
  have ht_sq : t ^ 2 = L / (4 * lam) := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt (div_nonneg hL0.le hlam0.le)]; ring
  have htR : t * R = 14 * L := by
    dsimp only [t, R]
    calc (1 / 2 : ℝ) * Real.sqrt (L / lam) * (28 * Real.sqrt (lam * L))
      _ = 14 * (Real.sqrt (L / lam) * Real.sqrt (lam * L)) := by ring
      _ = 14 * Real.sqrt ((L / lam) * (lam * L)) := by
          rw [← Real.sqrt_mul (div_nonneg hL0.le hlam0.le)]
      _ = 14 * Real.sqrt (L ^ 2) := by congr 2; field_simp
      _ = 14 * L := by rw [Real.sqrt_sq hL0.le]
  have hpt (k : ℕ) : max (quadTest lam k - M) 0 ≤
      32 * lam * Real.exp (-(7 * L)) *
        (Real.exp (t * ((k : ℝ) - lam)) + Real.exp ((-t) * ((k : ℝ) - lam))) := by
    by_cases hk : |(k : ℝ) - lam| ≤ R
    · have hq_le : quadTest lam k ≤ M := by
        have hsq : ((k : ℝ) - lam) ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs ((k : ℝ) - lam)]
          exact pow_le_pow_left₀ (abs_nonneg _) hk 2
        dsimp only [quadTest, M, R] at *
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [max_eq_right (sub_nonpos.mpr hq_le)]
      positivity
    · have hkgt : R < |(k : ℝ) - lam| := lt_of_not_ge hk
      let u : ℝ := t * |(k : ℝ) - lam|
      have hu0 : 0 ≤ u := mul_nonneg ht0.le (abs_nonneg _)
      have hu_gt : 14 * L < u := by
        dsimp only [u]; rw [← htR]; exact mul_lt_mul_of_pos_left hkgt ht0
      have hsq_u : ((k : ℝ) - lam) ^ 2 = u ^ 2 / t ^ 2 := by
        dsimp only [u]; rw [mul_pow, sq_abs]
        have ht_ne : t ≠ 0 := ht0.ne'
        field_simp
      have hu_exp : u ^ 2 ≤ 8 * Real.exp (u / 2) := sq_le_eight_mul_exp_half hu0
      have hexp_split : Real.exp (u / 2) = Real.exp (-(u / 2)) * Real.exp u := by
        rw [← Real.exp_add]; ring_nf
      have hexp_tail : Real.exp (-(u / 2)) ≤ Real.exp (-(7 * L)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_abs : Real.exp u ≤
          Real.exp (t * ((k : ℝ) - lam)) + Real.exp ((-t) * ((k : ℝ) - lam)) := by
        dsimp only [u]
        rcases le_or_gt 0 ((k : ℝ) - lam) with hpos | hneg
        · rw [abs_of_nonneg hpos]; linarith [Real.exp_pos ((-t) * ((k : ℝ) - lam))]
        · rw [abs_of_neg hneg, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * ((k : ℝ) - lam))]
      have hcoeff : (8 : ℝ) / t ^ 2 ≤ 32 * lam := by
        rw [ht_sq, show (8 : ℝ) / (L / (4 * lam)) = 32 * lam / L by field_simp; ring]
        exact div_le_self (by positivity) hL
      have hq_le : max (quadTest lam k - M) 0 ≤ ((k : ℝ) - lam) ^ 2 := by
        refine max_le ?_ (sq_nonneg _)
        dsimp only [quadTest]; linarith [Nat.cast_nonneg (α := ℝ) k, hM_pos.le]
      calc max (quadTest lam k - M) 0
        _ ≤ ((k : ℝ) - lam) ^ 2 := hq_le
        _ = u ^ 2 / t ^ 2 := hsq_u
        _ ≤ (8 * Real.exp (u / 2)) / t ^ 2 := div_le_div_of_nonneg_right hu_exp (sq_nonneg t)
        _ = (8 / t ^ 2) * (Real.exp (-(u / 2)) * Real.exp u) := by rw [hexp_split]; ring
        _ ≤ (32 * lam) * (Real.exp (-(7 * L)) *
              (Real.exp (t * ((k : ℝ) - lam)) + Real.exp ((-t) * ((k : ℝ) - lam)))) :=
            mul_le_mul hcoeff (mul_le_mul hexp_tail hexp_abs (Real.exp_pos _).le
              (Real.exp_pos _).le) (by positivity) (by positivity)
        _ = 32 * lam * Real.exp (-(7 * L)) *
              (Real.exp (t * ((k : ℝ) - lam)) + Real.exp ((-t) * ((k : ℝ) - lam))) := by ring
  have htail_int : Integrable (fun k : ℕ ↦ max (quadTest lam k - M) 0) Po(r) :=
    integrable_max_quadTest_sub_poissonMeasure hlam0.le hM_pos.le
  have hint_pos : Integrable (fun k : ℕ ↦ Real.exp (t * ((k : ℝ) - lam))) Po(r) := by
    simpa only [hr] using integrable_exp_mul_sub_poissonMeasure r t
  have hint_neg : Integrable (fun k : ℕ ↦ Real.exp ((-t) * ((k : ℝ) - lam))) Po(r) := by
    simpa only [hr] using integrable_exp_mul_sub_poissonMeasure r (-t)
  have hmgf_bound (s : ℝ) (hs : |s| = t) :
      ∫ k : ℕ, Real.exp (s * ((k : ℝ) - lam)) ∂Po(r) ≤ Real.exp (L / 4) := by
    have heq := integral_exp_mul_sub_poissonMeasure r s
    rw [hr] at heq
    rw [heq]
    refine Real.exp_le_exp.mpr ?_
    have hrem : Real.exp s - 1 - s ≤ s ^ 2 :=
      (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by linarith))
    have hs2 : s ^ 2 = t ^ 2 := by rw [← sq_abs s, hs]
    calc lam * (Real.exp s - 1 - s)
      _ ≤ lam * s ^ 2 := mul_le_mul_of_nonneg_left hrem hlam0.le
      _ = lam * t ^ 2 := by rw [hs2]
      _ = L / 4 := by rw [ht_sq]; field_simp
  have hpos_val := hmgf_bound t (abs_of_pos ht0)
  have hneg_val := hmgf_bound (-t) (by rw [abs_neg, abs_of_pos ht0])
  have hexp_27_4 : Real.exp (-(27 / 4 : ℝ) * L) ≤ (1 / 128 : ℝ) * eps := by
    calc Real.exp (-(27 / 4 : ℝ) * L)
      _ ≤ Real.exp (-L + -(23 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-L) * Real.exp (-(23 / 4 : ℝ)) := Real.exp_add _ _
      _ = (Real.exp (-1) * eps) * Real.exp (-(23 / 4 : ℝ)) := by rw [exp_neg_inv_mul_eps heps0]
      _ = eps * (Real.exp (-1) * Real.exp (-(23 / 4 : ℝ))) := by ring
      _ = eps * Real.exp (-(27 / 4 : ℝ)) := by rw [← Real.exp_add]; norm_num
      _ ≤ eps * (1 / 128) := mul_le_mul_of_nonneg_left exp_neg_twentySeven_div_four_le heps0.le
      _ = (1 / 128 : ℝ) * eps := mul_comm _ _
  calc ∫ k : ℕ, max (quadTest lam k - M) 0 ∂Po(r)
    _ ≤ ∫ k : ℕ, 32 * lam * Real.exp (-(7 * L)) *
          (Real.exp (t * ((k : ℝ) - lam)) + Real.exp ((-t) * ((k : ℝ) - lam))) ∂Po(r) :=
        integral_mono htail_int ((hint_pos.add hint_neg).const_mul _) hpt
    _ = 32 * lam * Real.exp (-(7 * L)) *
          ((∫ k : ℕ, Real.exp (t * ((k : ℝ) - lam)) ∂Po(r)) +
            ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - lam)) ∂Po(r)) := by
        rw [integral_const_mul, integral_add hint_pos hint_neg]
    _ ≤ 32 * lam * Real.exp (-(7 * L)) * (2 * Real.exp (L / 4)) := by gcongr; linarith
    _ = 64 * lam * Real.exp (-(27 / 4 : ℝ) * L) := by
        have hexp_comb : Real.exp (-(7 * L)) * Real.exp (L / 4) = Real.exp (-(27 / 4 : ℝ) * L) := by
          rw [← Real.exp_add]; ring_nf
        calc 32 * lam * Real.exp (-(7 * L)) * (2 * Real.exp (L / 4))
          _ = 64 * lam * (Real.exp (-(7 * L)) * Real.exp (L / 4)) := by ring
          _ = 64 * lam * Real.exp (-(27 / 4 : ℝ) * L) := by rw [hexp_comb]
    _ ≤ 64 * lam * ((1 / 128 : ℝ) * eps) := mul_le_mul_of_nonneg_left hexp_27_4 (by positivity)
    _ = (1 / 2 : ℝ) * lam * eps := by ring

/-! ### 5. Barbour–Holst–Janson Underdispersed Lower Bound -/

/-- **Barbour–Holst–Janson (1992) Theorem 3.A**: for every `ℕ`-valued random variable `W` with
finite second moment satisfying `σ² = Var(W) < E[W] = λ`, setting `ε = min 1 λ * |σ² / λ - 1|`,
the probability-scale total variation distance satisfies
`(1 / 1600) * ε * (1 + Real.log ε⁻¹)⁻¹ * min 1 (max λ 1 * (1 + Real.log ε⁻¹)⁻¹) ≤
tvDist (P.map W) (poissonMeasure λ.toNNReal) / 2`. -/
theorem le_tvDist_map_poissonMeasure_div_two_of_variance_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℕ} (hW : Measurable W) (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P)
    (hlt : variance (fun ω ↦ (W ω : ℝ)) P < ∫ ω, (W ω : ℝ) ∂P) :
    let lam : ℝ := ∫ ω, (W ω : ℝ) ∂P
    let sigSq : ℝ := variance (fun ω ↦ (W ω : ℝ)) P
    let eps : ℝ := min 1 lam * |sigSq / lam - 1|
    (1 / 1600 : ℝ) * eps * (1 + Real.log eps⁻¹)⁻¹ *
      min 1 (max lam 1 * (1 + Real.log eps⁻¹)⁻¹) ≤
        tvDist (P.map W) (poissonMeasure lam.toNNReal) / 2 := by
  intro lam sigSq eps
  have hsig_nn : 0 ≤ sigSq := variance_nonneg _ P
  have hlam_pos : 0 < lam := hsig_nn.trans_lt hlt
  have heps0 : 0 < eps := eps_pos_of_variance_lt hlt
  have heps1 : eps ≤ 1 := eps_le_one_of_variance_lt hlt
  let L : ℝ := 1 + Real.log eps⁻¹
  have hL : 1 ≤ L := one_add_log_inv_ge_one_of_variance_lt hlt
  have hL_pos : 0 < L := by linarith
  have hdiv_lt : sigSq / lam < 1 := (div_lt_one hlam_pos).mpr hlt
  have habs_eq : |sigSq / lam - 1| = 1 - sigSq / lam := by
    rw [abs_of_neg (sub_neg.mpr hdiv_lt)]; ring
  by_cases hlam1 : lam ≤ 1
  · have hdiff : lam - sigSq = eps := by
      dsimp only [eps]; rw [min_eq_right hlam1, habs_eq]; field_simp
    let M : ℝ := (14 * L) ^ 2
    have hosc : M + 2 * lam ≤ 198 * L ^ 2 := by dsimp only [M]; nlinarith
    have hlhs : (1 / 1600 : ℝ) * eps * L⁻¹ * min 1 (max lam 1 * L⁻¹) ≤
        (1 / 1600 : ℝ) * eps * L⁻¹ * L⁻¹ := by
      rw [max_eq_right hlam1, one_mul, min_eq_right ((inv_le_one₀ hL_pos).mpr hL)]
    have hrhs : (1 / 1600 : ℝ) * eps * L⁻¹ * L⁻¹ * (198 * L ^ 2) ≤ (1 / 2 : ℝ) * eps := by
      have hL0 : L ≠ 0 := hL_pos.ne'
      calc (1 / 1600 : ℝ) * eps * L⁻¹ * L⁻¹ * (198 * L ^ 2)
        _ = (198 / 1600 : ℝ) * eps := by field_simp
        _ ≤ (1 / 2 : ℝ) * eps := by linarith
    refine hlhs.trans (le_tvDist_div_two_of_osc_bound hW hW2 hlam_pos (by positivity)
      (tail_bound_small_rate hlam_pos hlam1 heps0 heps1) hdiff hosc hrhs (by positivity))
  · have hlam_gt : 1 < lam := lt_of_not_ge hlam1
    have hdiff : lam - sigSq = lam * eps := by
      dsimp only [eps]; rw [min_eq_left hlam_gt.le, habs_eq]; field_simp
    by_cases hlamL : lam < L
    · let M : ℝ := (14 * L) ^ 2
      have hosc : M + 2 * lam ≤ 198 * L ^ 2 := by dsimp only [M]; nlinarith
      have htail : ∫ k : ℕ, max (quadTest lam k - M) 0 ∂Po(lam.toNNReal) ≤
          (1 / 2 : ℝ) * (lam * eps) := by
        simpa only [mul_assoc] using tail_bound_mid_rate hlam_gt hlamL heps0 heps1
      have hlhs : (1 / 1600 : ℝ) * eps * L⁻¹ * min 1 (max lam 1 * L⁻¹) ≤
          (1 / 1600 : ℝ) * eps * L⁻¹ * (lam * L⁻¹) := by
        rw [max_eq_left hlam_gt.le, min_eq_right
          (by rw [← div_eq_mul_inv]; exact (div_le_one hL_pos).mpr hlamL.le)]
      have hrhs : (1 / 1600 : ℝ) * eps * L⁻¹ * (lam * L⁻¹) * (198 * L ^ 2) ≤
          (1 / 2 : ℝ) * (lam * eps) := by
        have hL0 : L ≠ 0 := hL_pos.ne'
        calc (1 / 1600 : ℝ) * eps * L⁻¹ * (lam * L⁻¹) * (198 * L ^ 2)
          _ = (198 / 1600 : ℝ) * (lam * eps) := by field_simp
          _ ≤ (1 / 2 : ℝ) * (lam * eps) := by nlinarith
      refine hlhs.trans (le_tvDist_div_two_of_osc_bound hW hW2 hlam_pos (by positivity)
        htail hdiff hosc hrhs (by positivity))
    · have hL_le : L ≤ lam := le_of_not_gt hlamL
      let M : ℝ := (28 * Real.sqrt (lam * L)) ^ 2
      have hM_eq : M = 784 * lam * L := by
        dsimp only [M]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hosc : M + 2 * lam ≤ 786 * lam * L := by rw [hM_eq]; nlinarith
      have htail : ∫ k : ℕ, max (quadTest lam k - M) 0 ∂Po(lam.toNNReal) ≤
          (1 / 2 : ℝ) * (lam * eps) := by
        simpa only [mul_assoc] using tail_bound_large_rate hlam_gt hL_le heps0 heps1
      have hlhs : (1 / 1600 : ℝ) * eps * L⁻¹ * min 1 (max lam 1 * L⁻¹) ≤
          (1 / 1600 : ℝ) * eps * L⁻¹ := by
        rw [max_eq_left hlam_gt.le, min_eq_left
          (by rw [← div_eq_mul_inv]; exact (one_le_div hL_pos).mpr hL_le), mul_one]
      have hrhs : (1 / 1600 : ℝ) * eps * L⁻¹ * (786 * lam * L) ≤ (1 / 2 : ℝ) * (lam * eps) := by
        have hL0 : L ≠ 0 := hL_pos.ne'
        calc (1 / 1600 : ℝ) * eps * L⁻¹ * (786 * lam * L)
          _ = (786 / 1600 : ℝ) * (lam * eps) := by field_simp
          _ ≤ (1 / 2 : ℝ) * (lam * eps) := by nlinarith
      refine hlhs.trans (le_tvDist_div_two_of_osc_bound hW hW2 hlam_pos (by positivity)
        htail hdiff hosc hrhs (by positivity))

/-- Normalized total-variation (`probTvDist`) form of the Barbour–Holst–Janson (1992) Theorem 3.A
underdispersed lower bound. -/
theorem le_probTvDist_map_poissonMeasure_of_variance_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℕ} (hW : Measurable W) (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P)
    (hlt : variance (fun ω ↦ (W ω : ℝ)) P < ∫ ω, (W ω : ℝ) ∂P) :
    let lam : ℝ := ∫ ω, (W ω : ℝ) ∂P
    let sigSq : ℝ := variance (fun ω ↦ (W ω : ℝ)) P
    let eps : ℝ := min 1 lam * |sigSq / lam - 1|
    (1 / 1600 : ℝ) * eps * (1 + Real.log eps⁻¹)⁻¹ *
      min 1 (max lam 1 * (1 + Real.log eps⁻¹)⁻¹) ≤
        probTvDist (P.map W) (poissonMeasure lam.toNNReal) := by
  intro lam sigSq eps
  have h := le_tvDist_map_poissonMeasure_div_two_of_variance_lt hW hW2 hlt
  rw [probTvDist_def]
  linarith

/-- Existential universal-constant form of the Barbour–Holst–Janson underdispersed Poisson
approximation lower bound. -/
theorem exists_pos_le_tvDist_map_poissonMeasure_div_two_of_variance_lt :
    ∃ c > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℕ}, Measurable W → MemLp (fun ω ↦ (W ω : ℝ)) 2 P →
      variance (fun ω ↦ (W ω : ℝ)) P < ∫ ω, (W ω : ℝ) ∂P →
      let lam : ℝ := ∫ ω, (W ω : ℝ) ∂P
      let sigSq : ℝ := variance (fun ω ↦ (W ω : ℝ)) P
      let eps : ℝ := min 1 lam * |sigSq / lam - 1|
      c * eps * (1 + Real.log eps⁻¹)⁻¹ *
        min 1 (max lam 1 * (1 + Real.log eps⁻¹)⁻¹) ≤
          tvDist (P.map W) (poissonMeasure lam.toNNReal) / 2 :=
  ⟨1 / 1600, by norm_num, fun hW hW2 hlt ↦
    le_tvDist_map_poissonMeasure_div_two_of_variance_lt hW hW2 hlt⟩

/-- Unhalved total-variation form (`tvDist` normalized to `[0, 2]`) of the Barbour–Holst–Janson
underdispersed lower bound, with constant `1 / 800`. -/
theorem le_tvDist_map_poissonMeasure_of_variance_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℕ} (hW : Measurable W) (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P)
    (hlt : variance (fun ω ↦ (W ω : ℝ)) P < ∫ ω, (W ω : ℝ) ∂P) :
    let lam : ℝ := ∫ ω, (W ω : ℝ) ∂P
    let sigSq : ℝ := variance (fun ω ↦ (W ω : ℝ)) P
    let eps : ℝ := min 1 lam * |sigSq / lam - 1|
    (1 / 800 : ℝ) * eps * (1 + Real.log eps⁻¹)⁻¹ *
      min 1 (max lam 1 * (1 + Real.log eps⁻¹)⁻¹) ≤
        tvDist (P.map W) (poissonMeasure lam.toNNReal) := by
  have h := le_tvDist_map_poissonMeasure_div_two_of_variance_lt hW hW2 hlt
  linarith

/-! ### 6. Concrete Evaluations on `Measure.dirac 1` and `poissonMeasure 1` -/

/-- Exact evaluation on `Measure.dirac 1`: here `W = id` has `MemLp 2`, `σ² = 0 < 1 = λ`
(`ε = 1`), the underdispersed lower bound gives `1 / 1600`, and
`tvDist ((Measure.dirac 1).map id) (poissonMeasure 1) / 2 = 1 - Real.exp (-1) > 1 / 1600`. -/
theorem tvDist_dirac_one_poissonMeasure_div_two :
    let P : Measure ℕ := Measure.dirac 1
    let W : ℕ → ℕ := id
    let lam : ℝ := ∫ n, (W n : ℝ) ∂P
    let sigSq : ℝ := variance (fun n ↦ (W n : ℝ)) P
    let eps : ℝ := min 1 lam * |sigSq / lam - 1|
    MemLp (fun n ↦ (W n : ℝ)) 2 P ∧ sigSq = 0 ∧ lam = 1 ∧
      tvDist (P.map W) (poissonMeasure lam.toNNReal) / 2 = 1 - Real.exp (-1) ∧
      (1 / 1600 : ℝ) * eps * (1 + Real.log eps⁻¹)⁻¹ *
        min 1 (max lam 1 * (1 + Real.log eps⁻¹)⁻¹) <
          tvDist (P.map W) (poissonMeasure lam.toNNReal) / 2 := by
  have hsig : variance (fun n : ℕ ↦ (n : ℝ)) (Measure.dirac 1) = 0 := variance_dirac 1
  have hlam : ∫ n : ℕ, (n : ℝ) ∂(Measure.dirac 1) = 1 := by
    simp only [integral_dirac, Nat.cast_one]
  have hmem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (Measure.dirac 1) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
      (integrable_dirac (by simp))
  have htv : tvDist ((Measure.dirac 1).map id) (poissonMeasure (1 : ℝ).toNNReal) / 2 =
      1 - Real.exp (-1) := by
    rw [Measure.map_id, Real.toNNReal_one, tvDist_dirac_left, poissonMeasure_real_singleton]
    norm_num
  have hstrict : (1 / 1600 : ℝ) < 1 - Real.exp (-1) := by linarith [Real.exp_neg_one_lt_half]
  refine ⟨hmem, hsig, hlam, ?_, ?_⟩
  · simpa only [id_eq, hlam] using htv
  · have hbound : (1 / 1600 : ℝ) * (min 1 1 * |(0 : ℝ) / 1 - 1|) *
        (1 + Real.log (min 1 1 * |(0 : ℝ) / 1 - 1|)⁻¹)⁻¹ *
        min 1 (max 1 1 * (1 + Real.log (min 1 1 * |(0 : ℝ) / 1 - 1|)⁻¹)⁻¹) = 1 / 1600 := by
      norm_num
    simpa only [id_eq, hsig, hlam, htv, hbound] using hstrict

/-- Exact evaluation on `poissonMeasure 1`: here `σ² = λ = 1` (so strict underdispersion
`σ² < λ` fails), `ε = 0`, and `tvDist ((poissonMeasure 1).map id) (poissonMeasure 1) = 0`,
showing that the strict inequality `σ² < λ` is essential. -/
theorem poissonMeasure_one_sharpness :
    let P : Measure ℕ := poissonMeasure 1
    let W : ℕ → ℕ := id
    let lam : ℝ := ∫ n, (W n : ℝ) ∂P
    let sigSq : ℝ := variance (fun n ↦ (W n : ℝ)) P
    sigSq = 1 ∧ lam = 1 ∧ min 1 lam * |sigSq / lam - 1| = 0 ∧
      tvDist (P.map W) (poissonMeasure lam.toNNReal) = 0 := by
  have hsig : variance (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure 1) = 1 := by simp
  have hlam : ∫ n : ℕ, (n : ℝ) ∂(poissonMeasure 1) = 1 := by simp
  refine ⟨hsig, hlam, ?_, ?_⟩
  · simp [hsig, hlam]
  · simp [hlam]

end PaperLib.ProbabilityTheory

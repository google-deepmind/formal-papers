module

public import Mathlib.Data.Finsupp.Indicator
public import PaperLib.Probability.Distributions.PoissonOrder.Basic

import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Poisson Distribution of Order $k$ and Kwon–Philippou Polynomials (Compatibility Layer)

Factors `ProbabilityTheory.poissonOrderKMeasure` and `ProbabilityTheory.poissonOrderKPoly`
onto the canonical carriers `ProbabilityTheory.poissonOrderMeasure` and
`ProbabilityTheory.poissonOrderPoly` in `PaperLib.Probability.Distributions.PoissonOrder.Basic`
(which also provides `ProbabilityTheory.adelsonIntensity` and
`ProbabilityTheory.adelsonCompoundPoissonMeasure`), preserving all public compatibility aliases
and theorems.

## Main declarations

- **Poisson distribution of order $k$**: `ProbabilityTheory.poissonOrderKWeights`,
  `ProbabilityTheory.poissonOrderKMeasure`,
  `ProbabilityTheory.poissonOrderKMeasure_eq_poissonOrderMeasure`,
  `ProbabilityTheory.poissonOrderKMeasure_def`,
  `ProbabilityTheory.poissonOrderKMeasure_zero_order`,
  `ProbabilityTheory.poissonOrderKMeasure_zero_rate`, `ProbabilityTheory.poissonOrderKMeasure_one`,
  `ProbabilityTheory.pgf_poissonOrderKMeasure`.
- **Kwon–Philippou polynomials & PMF**: `ProbabilityTheory.poissonOrderKPoly`,
  `ProbabilityTheory.poissonOrderKPoly_eq_poissonOrderPoly`,
  `ProbabilityTheory.poissonOrderKPoly_def`, `ProbabilityTheory.poissonOrderKPoly_coeff`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_eq_generating`,
  `ProbabilityTheory.poissonOrderKPoly_zero`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_zero_of_pos`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_self`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_eq_zero_of_gt`,
  `ProbabilityTheory.poissonOrderKPoly_natDegree_le`,
  `ProbabilityTheory.poissonOrderKPoly_natDegree`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_eq_zero_of_lt`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_succ_pos`.
- **Sanity and non-vacuity checks**:
  `ProbabilityTheory.poissonOrderKMeasure_real_singleton_zero`,
  `ProbabilityTheory.poissonOrderKPoly_zero_order`, `ProbabilityTheory.poissonOrderKPoly_one_eq`,
  `ProbabilityTheory.poissonOrderKPoly_two_one`, `ProbabilityTheory.poissonOrderKPoly_two_two`,
  `ProbabilityTheory.poissonOrderKPoly_two_three`.

## References

* S. R. Mane, *Alternative combinatorial sum for the probability mass function of the Poisson
  distribution of order $k$*, arXiv:2310.08615 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Weight sequence and compatibility measure -/

/-- The finitely supported weight sequence `a^{(k, r)}` assigning `r` to every `j ∈ {1, ..., k}`
and `0` elsewhere. -/
@[expose]
def poissonOrderKWeights (k : ℕ) (r : ℝ≥0) : ℕ →₀ ℝ≥0 :=
  Finsupp.indicator (Finset.Icc 1 k) (fun _ _ => r)

/-- Pointwise evaluation of `ProbabilityTheory.poissonOrderKWeights`. -/
@[simp, grind =]
theorem poissonOrderKWeights_apply (k : ℕ) (r : ℝ≥0) (j : ℕ) :
    poissonOrderKWeights k r j = if 1 ≤ j ∧ j ≤ k then r else 0 := by
  rw [poissonOrderKWeights, Finsupp.indicator_apply]
  by_cases hj : j ∈ Finset.Icc 1 k
  · rw [dite_eq_left hj, ite_eq_left (Finset.mem_Icc.mp hj)]
  · rw [dite_eq_right hj, ite_eq_right (mt Finset.mem_Icc.mpr hj)]

/-- At order `k = 0`, `poissonOrderKWeights 0 r` is identically zero. -/
@[simp, grind =]
theorem poissonOrderKWeights_zero_order (r : ℝ≥0) : poissonOrderKWeights 0 r = 0 := by
  ext j
  simp only [poissonOrderKWeights_apply, FunLike.coe_zero, Pi.zero_apply]
  split_ifs with h
  · omega
  · rfl

/-- At rate `r = 0`, `poissonOrderKWeights k 0` is identically zero. -/
@[simp, grind =]
theorem poissonOrderKWeights_zero_rate (k : ℕ) : poissonOrderKWeights k 0 = 0 := by
  ext j
  simp

private lemma support_poissonOrderKWeights_of_ne_zero (k : ℕ) {r : ℝ≥0} (hr : r ≠ 0) :
    (poissonOrderKWeights k r).support = Finset.Icc 1 k := by
  ext j
  simp only [Finsupp.mem_support_iff, poissonOrderKWeights_apply, Finset.mem_Icc]
  split_ifs with h
  · exact iff_of_true hr h
  · exact iff_of_false (by simp) h

private lemma adelsonCompoundPoissonMeasure_poissonOrderKWeights (k : ℕ) (r : ℝ≥0) :
    adelsonCompoundPoissonMeasure (poissonOrderKWeights k r) = poissonOrderMeasure k r := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · by_cases hr : r = 0
    · subst hr
      simp
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      set ν := adelsonIntensity (poissonOrderKWeights k r)
      have hsupp : (poissonOrderKWeights k r).support = Finset.Icc 1 k :=
        support_poissonOrderKWeights_of_ne_zero k hr
      have huniv : ν Set.univ = (((k : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) := by
        rw [adelsonIntensity_univ, hsupp]
        have hsum : ∑ i ∈ Finset.Icc 1 k, (poissonOrderKWeights k r i : ℝ≥0∞) =
            ∑ _ ∈ Finset.Icc 1 k, (r : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [poissonOrderKWeights_apply, ite_eq_left (Finset.mem_Icc.mp hi)]
        rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ENNReal.coe_mul, ENNReal.coe_natCast]
      have huniv_ne : ν Set.univ ≠ 0 := by
        rw [huniv]
        exact ENNReal.coe_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hk0) hr)
      let _ : IsProbabilityMeasure (cond ν Set.univ) := cond_isProbabilityMeasure huniv_ne
      let _ : IsProbabilityMeasure (uniformOn (Set.Icc 1 k : Set ℕ)) :=
        isProbabilityMeasure_uniformOn (Set.finite_Icc 1 k) (Set.nonempty_Icc.mpr hk)
      have hcond : cond ν Set.univ = uniformOn (Set.Icc 1 k) := by
        refine Measure.ext_of_singleton fun j => ?_
        rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
        simp only [← measureReal_def]
        have hlhs : (cond ν Set.univ).real {j} =
            if j ∈ Finset.Icc 1 k then (k : ℝ)⁻¹ else 0 := by
          simp only [measureReal_def, ProbabilityTheory.cond, Measure.restrict_univ, smul_apply,
            smul_eq_mul, ENNReal.toReal_mul, huniv]
          dsimp only [ν]
          rw [adelsonIntensity_def, sum_apply]
          simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero,
            smul_eq_mul]
          rw [hsupp, Finset.sum_ite_eq']
          have hr_ne : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
          split_ifs with hj
          · rw [poissonOrderKWeights_apply, ite_eq_left (Finset.mem_Icc.mp hj), ENNReal.toReal_inv,
              ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_natCast]
            field_simp
          · simp
        have hrhs : (uniformOn (Set.Icc 1 k : Set ℕ)).real {j} =
            if j ∈ Finset.Icc 1 k then (k : ℝ)⁻¹ else 0 := by
          rw [measureReal_def, ← Finset.coe_Icc, Finset.uniformOn_coe_finset_apply_singleton]
          split_ifs with hj
          · have hcard : (Finset.Icc 1 k).card = k := by simp only [Nat.card_Icc]; omega
            simp [hcard]
          · simp
        rw [hlhs, hrhs]
      rw [adelsonCompoundPoissonMeasure_def, huniv, ENNReal.toNNReal_coe, hcond,
        poissonOrderMeasure_def]

/-- The Poisson distribution of order `k` with rate `r : ℝ≥0`, consolidated onto
`ProbabilityTheory.poissonOrderMeasure`. -/
@[expose]
def poissonOrderKMeasure (k : ℕ) (r : ℝ≥0) : Measure ℕ :=
  poissonOrderMeasure k r

/-- Exact equality between `ProbabilityTheory.poissonOrderKMeasure` and the canonical carrier
`ProbabilityTheory.poissonOrderMeasure`. -/
theorem poissonOrderKMeasure_eq_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    poissonOrderKMeasure k r = poissonOrderMeasure k r :=
  rfl

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderKMeasure` as an Adelson compound
Poisson law. -/
theorem poissonOrderKMeasure_def (k : ℕ) (r : ℝ≥0) :
    poissonOrderKMeasure k r = adelsonCompoundPoissonMeasure (poissonOrderKWeights k r) :=
  (adelsonCompoundPoissonMeasure_poissonOrderKWeights k r).symm

/-- Every Poisson distribution of order `k` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_poissonOrderKMeasure (k : ℕ) (r : ℝ≥0) :
    IsProbabilityMeasure (poissonOrderKMeasure k r) := by
  rw [poissonOrderKMeasure_eq_poissonOrderMeasure]
  infer_instance

/-- At order `k = 0`, the Poisson distribution of order `0` reduces to `Measure.dirac 0`. -/
@[simp, grind =]
theorem poissonOrderKMeasure_zero_order (r : ℝ≥0) :
    poissonOrderKMeasure 0 r = Measure.dirac 0 :=
  poissonOrderMeasure_zero_left r

/-- At rate `r = 0`, the Poisson distribution of order `k` reduces to `Measure.dirac 0`. -/
@[simp, grind =]
theorem poissonOrderKMeasure_zero_rate (k : ℕ) :
    poissonOrderKMeasure k 0 = Measure.dirac 0 :=
  poissonOrderMeasure_zero_right k

/-- At order `k = 1`, the Poisson distribution of order `1` coincides with the classical
Poisson distribution `poissonMeasure r`. -/
@[simp, grind =]
theorem poissonOrderKMeasure_one (r : ℝ≥0) :
    poissonOrderKMeasure 1 r = poissonMeasure r :=
  poissonOrderMeasure_one r

/-- Global probability-generating function of the Poisson distribution of order `k` at any real
`x : ℝ`. -/
theorem pgf_poissonOrderKMeasure (k : ℕ) (r : ℝ≥0) (x : ℝ) :
    TauCeti.Probability.pgf id (poissonOrderKMeasure k r) x =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * ∑ j ∈ Finset.Icc 1 k, x ^ j) := by
  rw [poissonOrderKMeasure_eq_poissonOrderMeasure, pgf_poissonOrderMeasure, ← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one]
  ring

/-! ### Kwon–Philippou polynomials, multinomial identity, and PMF formula -/

/-- The Kwon–Philippou polynomial `P_{k, n}(X) ∈ ℝ[X]` of order `k` and index `n`,
consolidated onto `ProbabilityTheory.poissonOrderPoly`. -/
@[expose]
def poissonOrderKPoly (k n : ℕ) : Polynomial ℝ :=
  poissonOrderPoly k n

/-- Exact equality between `ProbabilityTheory.poissonOrderKPoly` and the canonical carrier
`ProbabilityTheory.poissonOrderPoly`. -/
theorem poissonOrderKPoly_eq_poissonOrderPoly (k n : ℕ) :
    poissonOrderKPoly k n = poissonOrderPoly k n :=
  rfl

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderKPoly`. -/
theorem poissonOrderKPoly_def (k n : ℕ) :
    poissonOrderKPoly k n =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
          (fun m => ∑ j : Fin k, (j.val + 1) * m j = n),
        Polynomial.C ((1 : ℝ) / ∏ j : Fin k, ((m j).factorial : ℝ)) *
          Polynomial.X ^ (∑ j : Fin k, m j) := by
  rw [poissonOrderKPoly_eq_poissonOrderPoly, poissonOrderPoly_eq_partition_sum,
    poissonOrderPartitionFinset_def]

/-- Explicit coefficient formula for `ProbabilityTheory.poissonOrderKPoly`. -/
theorem poissonOrderKPoly_coeff (k n d : ℕ) :
    (poissonOrderKPoly k n).coeff d =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
          (fun m => ∑ j : Fin k, (j.val + 1) * m j = n ∧ ∑ j : Fin k, m j = d),
        (1 : ℝ) / ∏ j : Fin k, ((m j).factorial : ℝ) := by
  rw [poissonOrderKPoly_eq_poissonOrderPoly, coeff_poissonOrderPoly,
    poissonOrderPartitionFinset_def, Finset.filter_filter]

/-- Generating-polynomial coefficient identity:
`d! * [X^d] P_{k, n}(X) = [x^n] (∑ j ∈ Icc 1 k, x^j)^d`. -/
theorem poissonOrderKPoly_coeff_eq_generating (k n d : ℕ) :
    (d.factorial : ℝ) * (poissonOrderKPoly k n).coeff d =
      (((∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j) ^ d).coeff n : ℝ) :=
  factorial_mul_coeff_poissonOrderPoly k n d

/-- At `n = 0`, the Kwon–Philippou polynomial equals `1` for every order `k`. -/
@[simp, grind =]
theorem poissonOrderKPoly_zero (k : ℕ) : poissonOrderKPoly k 0 = 1 :=
  poissonOrderPoly_zero k

/-- For every `n > 0`, the constant term `[X^0] P_{k, n}(X)` vanishes. -/
theorem poissonOrderKPoly_coeff_zero_of_pos (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (poissonOrderKPoly k n).coeff 0 = 0 :=
  coeff_poissonOrderPoly_zero k n hn

/-- Every coefficient `[X^d] P_{k, n}(X)` with `d > n` vanishes. -/
theorem poissonOrderKPoly_coeff_eq_zero_of_gt {k n d : ℕ} (hd : n < d) :
    (poissonOrderKPoly k n).coeff d = 0 :=
  coeff_poissonOrderPoly_eq_zero_of_gt hd

/-- Degree upper bound: `(poissonOrderKPoly k n).natDegree ≤ n` for all `k, n`. -/
theorem poissonOrderKPoly_natDegree_le (k n : ℕ) : (poissonOrderKPoly k n).natDegree ≤ n :=
  natDegree_poissonOrderPoly_le k n

/-- At order `k = 0`, `poissonOrderKPoly 0 n` equals `1` if `n = 0` and `0` if `n > 0`. -/
theorem poissonOrderKPoly_zero_order (n : ℕ) :
    poissonOrderKPoly 0 n = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp [poissonOrderKPoly_zero]
  · simp [poissonOrderKPoly_eq_poissonOrderPoly, poissonOrderPoly_zero_order (Nat.succ_pos n)]

/-- Closed-form probability mass function for the Poisson distribution of order `k`:
`Pois_k(r)({n}) = exp(-k r) * P_{k, n}(r)`. -/
theorem poissonOrderKMeasure_real_singleton (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    (poissonOrderKMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * (r : ℝ)) * (poissonOrderKPoly k n).eval (r : ℝ) :=
  poissonOrderMeasure_real_singleton_eq_exp_neg_mul_eval k r n

/-! ### Degree, leading coefficient, and support bounds -/

/-- When `k ≥ 1`, `[X^n] P_{k, n}(X) = 1 / n!`. -/
theorem poissonOrderKPoly_coeff_self (k : ℕ) {n : ℕ} (hk : 1 ≤ k) :
    (poissonOrderKPoly k n).coeff n = 1 / (n.factorial : ℝ) := by
  rw [poissonOrderKPoly_eq_poissonOrderPoly, coeff_poissonOrderPoly_self hk n, one_div]

/-- When `k ≥ 1` and `n > 0`, `deg P_{k, n} = n`. -/
theorem poissonOrderKPoly_natDegree {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    (poissonOrderKPoly k n).natDegree = n := by
  let _ := hn
  exact natDegree_poissonOrderPoly hk n

/-- Lower coefficient vanishing: for `r * k + 1 ≤ n`, every coefficient `[X^d] P_{k, n}` with
`d < r + 1` vanishes. -/
theorem poissonOrderKPoly_coeff_eq_zero_of_lt {k n r d : ℕ}
    (hn_lo : r * k + 1 ≤ n) (hd : d < r + 1) :
    (poissonOrderKPoly k n).coeff d = 0 :=
  coeff_poissonOrderPoly_eq_zero_of_lt hn_lo hd

/-- Minimal-degree witness: for `k ≥ 1` and `r * k + 1 ≤ n ≤ (r + 1) * k`, the coefficient
`[X^{r + 1}] P_{k, n}(X)` is strictly positive. -/
theorem poissonOrderKPoly_coeff_succ_pos {k n r : ℕ} (hk : 1 ≤ k)
    (hn_lo : r * k + 1 ≤ n) (hn_hi : n ≤ (r + 1) * k) :
    0 < (poissonOrderKPoly k n).coeff (r + 1) :=
  coeff_poissonOrderPoly_succ_pos hk hn_lo hn_hi

/-! ### Concrete sanity and non-vacuity checks -/

/-- Probability mass at `0` for any order `k` and rate `r`. -/
theorem poissonOrderKMeasure_real_singleton_zero (k : ℕ) (r : ℝ≥0) :
    (poissonOrderKMeasure k r).real {0} = Real.exp (-(k : ℝ) * (r : ℝ)) :=
  poissonOrderMeasure_real_singleton_zero k r

/-- Explicit Kwon–Philippou polynomial for `k = 1`: `P_{1, n}(X) = (1 / n!) X^n`. -/
theorem poissonOrderKPoly_one_eq (n : ℕ) :
    poissonOrderKPoly 1 n = Polynomial.C (1 / (n.factorial : ℝ)) * Polynomial.X ^ n := by
  rw [poissonOrderKPoly_eq_poissonOrderPoly, poissonOrderPoly_one, one_div]

/-- Concrete check: `P_{2, 1}(X) = X`. -/
theorem poissonOrderKPoly_two_one : poissonOrderKPoly 2 1 = Polynomial.X :=
  poissonOrderPoly_two_one

/-- Concrete check: `P_{2, 2}(X) = (1 / 2) X^2 + X`. -/
theorem poissonOrderKPoly_two_two :
    poissonOrderKPoly 2 2 = Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 + Polynomial.X :=
  poissonOrderPoly_two_two

/-- Concrete check: `P_{2, 3}(X) = (1 / 6) X^3 + X^2`. -/
theorem poissonOrderKPoly_two_three :
    poissonOrderKPoly 2 3 = Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3 + Polynomial.X ^ 2 :=
  poissonOrderPoly_two_three

end ProbabilityTheory

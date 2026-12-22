module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.Probability.Distributions.HypergeometricBinomialTV
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Ehm–Künsch Lower Bound for Hypergeometric–Binomial Total Variation

This module proves, under standard Lean axioms, the matching order-`(k - 1) / (n - 1)` lower bound
on the total variation distance between the hypergeometric distribution
`TauCeti.Probability.hypergeometricMeasure n m k` (sampling `k` items without replacement from `n`
items containing `m` marked items) and the binomial distribution
`ProbabilityTheory.binomial k p` with matching success probability `p = m / n`, in the
non-degenerate sample-variance regime `1 ≤ k * p * (1 - p)`, together with the resulting two-sided
rate bounds and a counterexample demonstrating sharpness of the sample-variance threshold.

Rather than inverting the binomial Stein equation, the proof applies the binomial Stein operator
directly to a shifted piecewise-linear tent test function of half-width
`(5 / 2) * √(k * p * (1 - p))`, reduces its hypergeometric expectation via the hypergeometric
Pearson identity to a first-difference expectation under
`hypergeometricMeasure (n - 2) (m - 1) (k - 2)` bounded below via Chebyshev's inequality, and
controls its pointwise oscillation by `(201 / 16) * k * p * (1 - p)`.

## Main results

- `PaperLib.ProbabilityTheory.tvDist_hypergeometricMeasure_binomial_ge`: Ehm–Künsch total variation
  lower bound `(1 / 14) * (k - 1) / (n - 1) ≤ tvDist (hypergeometricMeasure n m k) (binomial k p)`
  under `1 ≤ k * p * (1 - p)`.
- `PaperLib.ProbabilityTheory.tvDist_hypergeometricMeasure_binomial_bounds`: two-sided Ehm–Künsch
  total variation bounds `[(1 / 14) * (k - 1) / (n - 1), 2 * (k - 1) / (n - 1)]`.
- `PaperLib.ProbabilityTheory.exists_hypergeometric_binomial_tv_lt_of_small_variance`: sharpness of
  the sample-variance condition `1 ≤ k * p * (1 - p)` against the population-variance condition
  `1 ≤ n * p * (1 - p)`.

## References

- W. Ehm, *Binomial approximation to the Poisson binomial distribution*,
  Statistics & Probability Letters **11** (1991), 7–16, doi:10.1016/0167-7152(91)90170-V.
- A. D. Barbour, L. Holst, and S. Janson, *Poisson Approximation*,
  Oxford Studies in Probability 2, Clarendon Press, Oxford, 1992, ISBN 978-0-19-852235-5.
- S. Y. T. Soon, *Binomial approximation for dependent indicators*,
  Statistica Sinica **6** (1996), 703–714.
* Vedat Levi Alev, Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior*,
  arXiv:2601.20039 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory _root_.ProbabilityTheory
open scoped unitInterval NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Variational TV bound, Stein operator image, and size-biased reduction -/

section SteinExpectation

private lemma choose_succ_mul_real (m j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) = ((m : ℝ) - (j : ℝ)) * (m.choose j : ℝ) := by
  by_cases hjm : j < m
  · have hnat : (j + 1) * m.choose (j + 1) = (m - j) * m.choose j := by
      simpa [mul_comm] using Nat.choose_succ_right_eq m j
    simpa [Nat.cast_sub (le_of_lt hjm)] using congrArg (Nat.cast : ℕ → ℝ) hnat
  · rcases eq_or_lt_of_le (not_lt.mp hjm) with rfl | hmj
    · simp
    · simp [Nat.choose_eq_zero_of_lt hmj, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hmj)]

private lemma sum_binomial_real_range (k : ℕ) (p : unitInterval) :
    ∑ j ∈ Finset.range (k + 1), (binomial k p).real {j} = 1 := by
  have h : ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (k - j) =
      ((p : ℝ) + (1 - (p : ℝ))) ^ k := by
    rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa [binomial_real_singleton] using h

private lemma sum_hypergeometric_real_range {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1), (TauCeti.Probability.hypergeometricMeasure n m k).real {j} = 1 := by
  have h2 := congrArg ENNReal.toReal (TauCeti.Probability.sum_hypergeometricWeight hmn hkn)
  rw [ENNReal.toReal_sum (fun j _ ↦ TauCeti.Probability.hypergeometricWeight_ne_top n m k j hkn),
    ENNReal.toReal_one] at h2
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h2
  rw [measureReal_def, TauCeti.Probability.hypergeometricMeasure_singleton hmn]

private lemma tvDist_hypergeometric_binomial_eq_sum_range {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n)
    (p : unitInterval) :
    tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) =
      ∑ j ∈ Finset.range (k + 1),
        |(TauCeti.Probability.hypergeometricMeasure n m k).real {j} - (binomial k p).real {j}| := by
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure n m k) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hmn hkn
  rw [tvDist_eq_tsum_abs_singleton]
  refine tsum_eq_sum fun j hj ↦ ?_
  have hkj : k < j := by rw [Finset.mem_range] at hj; omega
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hmn j,
    ite_eq_right (not_le.mpr hkj), binomial_real_singleton, Nat.choose_eq_zero_of_lt hkj]
  simp

private lemma binomial_ratio_real {k j : ℕ} (hjk : j < k) (p : unitInterval) :
    (p : ℝ) * ((k : ℝ) - (j : ℝ)) * (binomial k p).real {j} =
      (1 - (p : ℝ)) * ((j + 1 : ℕ) : ℝ) * (binomial k p).real {j + 1} := by
  rw [binomial_real_singleton, binomial_real_singleton,
    show k - j = (k - (j + 1)) + 1 by omega, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
  linear_combination -((p : ℝ) ^ j * (p : ℝ) * (1 - (p : ℝ)) ^ (k - (j + 1)) * (1 - (p : ℝ))) *
    choose_succ_mul_real k j

private lemma hypergeometric_ratio_real {n m k j : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) (hjk : j < k) :
    ((j + 1 : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) - (k : ℝ) + (j : ℝ) + 1) *
        (TauCeti.Probability.hypergeometricMeasure n m k).real {j + 1} =
      ((k : ℝ) - (j : ℝ)) * ((m : ℝ) - (j : ℝ)) *
        (TauCeti.Probability.hypergeometricMeasure n m k).real {j} := by
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hmn (j + 1),
    TauCeti.Probability.hypergeometricMeasure_real_singleton hmn j,
    ite_eq_left (by omega : j + 1 ≤ k), ite_eq_left (by omega : j ≤ k)]
  have h1 := choose_succ_mul_real m j
  have h2 := choose_succ_mul_real (n - m) (k - (j + 1))
  rw [show k - (j + 1) + 1 = k - j by omega, Nat.cast_sub (by omega : j ≤ k),
    Nat.cast_sub (by omega : j + 1 ≤ k)] at h2
  push_cast at h2
  have hmul :
      (((j + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ)) *
          ((((n - m : ℕ) : ℝ) - ((k : ℝ) - ((j : ℝ) + 1))) *
            ((n - m).choose (k - (j + 1)) : ℝ)) =
        (((m : ℝ) - (j : ℝ)) * (m.choose j : ℝ)) *
          (((k : ℝ) - (j : ℝ)) * ((n - m).choose (k - j) : ℝ)) := by
    rw [h1, ← h2]
  have hcnk : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'
  field_simp [hcnk]
  linarith

private def steinImage (k : ℕ) (p : unitInterval) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  (p : ℝ) * ((k : ℝ) - (j : ℝ)) * g (j + 1) - (1 - (p : ℝ)) * (j : ℝ) * g j

private lemma sum_binomial_mul_steinImage (k : ℕ) (p : unitInterval) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), (binomial k p).real {j} * steinImage k p g j = 0 := by
  let b : ℕ → ℝ := fun j ↦ (binomial k p).real {j}
  have hl : ∑ j ∈ Finset.range (k + 1), b j * ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * g (j + 1)) =
      ∑ j ∈ Finset.range k, ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * b j) * g (j + 1) := by
    rw [Finset.sum_range_succ]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr : ∑ j ∈ Finset.range (k + 1), b j * ((1 - (p : ℝ)) * (j : ℝ) * g j) =
      ∑ j ∈ Finset.range k, ((1 - (p : ℝ)) * ((j + 1 : ℕ) : ℝ) * b (j + 1)) * g (j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have heq :
      ∑ j ∈ Finset.range k, ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * b j) * g (j + 1) =
        ∑ j ∈ Finset.range k,
          ((1 - (p : ℝ)) * ((j + 1 : ℕ) : ℝ) * b (j + 1)) * g (j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [binomial_ratio_real (Finset.mem_range.mp hj) p]
  calc
    ∑ j ∈ Finset.range (k + 1), b j * steinImage k p g j
        = (∑ j ∈ Finset.range (k + 1), b j * ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * g (j + 1))) -
            ∑ j ∈ Finset.range (k + 1), b j * ((1 - (p : ℝ)) * (j : ℝ) * g j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [steinImage]; ring
    _ = 0 := by rw [hl, hr, heq, sub_self]

private lemma hypergeometric_pearson_identity {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) (hn : 1 ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1),
        (TauCeti.Probability.hypergeometricMeasure n m k).real {j} * steinImage k p g j =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.range (k + 1),
        (TauCeti.Probability.hypergeometricMeasure n m k).real {j} *
          ((j : ℝ) * ((k : ℝ) - (j : ℝ))) * (g (j + 1) - g j) := by
  let h : ℕ → ℝ := fun j ↦ (TauCeti.Probability.hypergeometricMeasure n m k).real {j}
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnp : (n : ℝ) * (p : ℝ) = (m : ℝ) := by rw [hp]; field_simp [hn_pos.ne']
  have hnq : (n : ℝ) * (1 - (p : ℝ)) = ((n - m : ℕ) : ℝ) := by rw [Nat.cast_sub hmn]; linarith
  have hstep : ∀ j ∈ Finset.range k,
      (n : ℝ) * ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g (j + 1) -
          (1 - (p : ℝ)) * ((j + 1 : ℕ) : ℝ) * h (j + 1) * g (j + 1)) =
        (j : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g (j + 1) -
          ((j + 1 : ℕ) : ℝ) * ((k : ℝ) - ((j + 1 : ℕ) : ℝ)) * h (j + 1) * g (j + 1) := by
    intro j hj
    have hrat := hypergeometric_ratio_real hmn hkn (Finset.mem_range.mp hj)
    change ((j + 1 : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) - (k : ℝ) + (j : ℝ) + 1) * h (j + 1) =
      ((k : ℝ) - (j : ℝ)) * ((m : ℝ) - (j : ℝ)) * h j at hrat
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    linear_combination
      g (j + 1) * (-hrat + ((k : ℝ) - (j : ℝ)) * h j * hnp -
        ((j + 1 : ℕ) : ℝ) * h (j + 1) * hnq -
        ((j + 1 : ℕ) : ℝ) * h (j + 1) * hcast)
  have hsum := Finset.sum_congr rfl hstep
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hl1 : ∑ j ∈ Finset.range k, (p : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g (j + 1) =
      ∑ j ∈ Finset.range (k + 1), (p : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g (j + 1) := by
    rw [Finset.sum_range_succ]; simp
  have hl2 : ∑ j ∈ Finset.range k, (1 - (p : ℝ)) * ((j + 1 : ℕ) : ℝ) * h (j + 1) * g (j + 1) =
      ∑ j ∈ Finset.range (k + 1), (1 - (p : ℝ)) * (j : ℝ) * h j * g j := by
    rw [Finset.sum_range_succ']; simp
  have hr1 : ∑ j ∈ Finset.range k, (j : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g (j + 1) =
      ∑ j ∈ Finset.range (k + 1), (j : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g (j + 1) := by
    rw [Finset.sum_range_succ]; simp
  have hr2 : ∑ j ∈ Finset.range k,
        ((j + 1 : ℕ) : ℝ) * ((k : ℝ) - ((j + 1 : ℕ) : ℝ)) * h (j + 1) * g (j + 1) =
      ∑ j ∈ Finset.range (k + 1), (j : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g j := by
    rw [Finset.sum_range_succ']; simp
  rw [hl1, hl2, hr1, hr2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_congr rfl fun (j : ℕ) _ ↦ show (p : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g (j + 1) -
        (1 - (p : ℝ)) * (j : ℝ) * h j * g j = h j * steinImage k p g j by
      dsimp only [steinImage]; ring,
    Finset.sum_congr rfl fun (j : ℕ) _ ↦ show (j : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g (j + 1) -
        (j : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g j =
      h j * ((j : ℝ) * ((k : ℝ) - (j : ℝ))) * (g (j + 1) - g j) by ring] at hsum
  simpa [← mul_assoc, hn_pos.ne'] using congrArg (fun x : ℝ ↦ (1 / (n : ℝ)) * x) hsum

private lemma two_mul_sum_sub_mul_le_osc_mul_tvDist {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n)
    (p : unitInterval) (f : ℕ → ℝ) {m_f M_f : ℝ}
    (hf : ∀ j ∈ Finset.range (k + 1), m_f ≤ f j ∧ f j ≤ M_f) :
    2 * ∑ j ∈ Finset.range (k + 1),
        ((TauCeti.Probability.hypergeometricMeasure n m k).real {j} - (binomial k p).real {j}) *
          f j ≤
      (M_f - m_f) * tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) := by
  let d : ℕ → ℝ := fun j ↦
    (TauCeti.Probability.hypergeometricMeasure n m k).real {j} - (binomial k p).real {j}
  let mid : ℝ := (m_f + M_f) / 2
  have hsum_d : ∑ j ∈ Finset.range (k + 1), d j = 0 := by
    simp only [d, Finset.sum_sub_distrib, sum_hypergeometric_real_range hmn hkn,
      sum_binomial_real_range, sub_self]
  have hshift :
      ∑ j ∈ Finset.range (k + 1), d j * f j =
        ∑ j ∈ Finset.range (k + 1), d j * (f j - mid) := by
    have hlin :
        ∑ j ∈ Finset.range (k + 1), d j * (f j - mid) =
          (∑ j ∈ Finset.range (k + 1), d j * f j) -
            (∑ j ∈ Finset.range (k + 1), d j) * mid := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hlin, hsum_d, zero_mul, sub_zero]
  rw [hshift, tvDist_hypergeometric_binomial_eq_sum_range hmn hkn p]
  calc
    2 * ∑ j ∈ Finset.range (k + 1), d j * (f j - mid)
        ≤ 2 * |∑ j ∈ Finset.range (k + 1), d j * (f j - mid)| := by
          linarith [le_abs_self (∑ j ∈ Finset.range (k + 1), d j * (f j - mid))]
    _ ≤ 2 * ∑ j ∈ Finset.range (k + 1), |d j * (f j - mid)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 2 * ∑ j ∈ Finset.range (k + 1), |d j| * ((M_f - m_f) / 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
          rw [abs_mul]
          have hfj := hf j hj
          have habs_f : |f j - mid| ≤ (M_f - m_f) / 2 := by
            rw [abs_le]; dsimp only [mid]; constructor <;> linarith
          exact mul_le_mul_of_nonneg_left habs_f (abs_nonneg _)
    _ = (M_f - m_f) * ∑ j ∈ Finset.range (k + 1), |d j| := by
          rw [← Finset.sum_mul]; ring

private lemma hypergeometric_factorial_weight_eq {n m k r : ℕ}
    (hk4 : 4 ≤ k) (hkn : k ≤ n) (hm2 : 2 ≤ m) (hmn2 : m + 2 ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) (hr : r ≤ k - 2) :
    (1 / (n : ℝ)) * (TauCeti.Probability.hypergeometricMeasure n m k).real {r + 1} *
        (((r + 1 : ℕ) : ℝ) * ((k : ℝ) - ((r + 1 : ℕ) : ℝ))) =
      (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) *
        (TauCeti.Probability.hypergeometricMeasure (n - 2) (m - 1) (k - 2)).real {r} := by
  have hmn : m ≤ n := by omega
  have hm1n2 : m - 1 ≤ n - 2 := by omega
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hmn (r + 1),
    TauCeti.Probability.hypergeometricMeasure_real_singleton hm1n2 r,
    ite_eq_left (by omega : r + 1 ≤ k), ite_eq_left hr]
  have h1_nat : (r + 1) * m.choose (r + 1) = m * (m - 1).choose r := by
    have := Nat.add_one_mul_choose_eq (m - 1) r
    rw [show m - 1 + 1 = m by omega] at this; linarith
  have hsub_k : k - (r + 1) = (k - 2 - r) + 1 := by omega
  have hsub_nm : (n - 2) - (m - 1) + 1 = n - m := by omega
  have h2_nat : (k - (r + 1)) * (n - m).choose (k - (r + 1)) =
      (n - m) * ((n - 2) - (m - 1)).choose (k - 2 - r) := by
    have := Nat.add_one_mul_choose_eq ((n - 2) - (m - 1)) (k - 2 - r)
    rw [hsub_nm, ← hsub_k] at this; linarith
  have hchoose_nat : n * (n - 1) * (n - 2).choose (k - 2) = k * (k - 1) * n.choose k := by
    have hc1 : n * (n - 1).choose (k - 1) = n.choose k * k := by
      have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rwa [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at this
    have hc2 : (n - 1) * (n - 2).choose (k - 2) = (n - 1).choose (k - 1) * (k - 1) := by
      have := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
      rwa [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
    calc
      n * (n - 1) * (n - 2).choose (k - 2) = n * ((n - 1) * (n - 2).choose (k - 2)) := by ring
      _ = (n * (n - 1).choose (k - 1)) * (k - 1) := by rw [hc2]; ring
      _ = k * (k - 1) * n.choose k := by rw [hc1]; ring
  have h1 : ((r + 1 : ℕ) : ℝ) * (m.choose (r + 1) : ℝ) =
      (m : ℝ) * ((m - 1).choose r : ℝ) := by exact_mod_cast h1_nat
  have h2 : ((k : ℝ) - ((r + 1 : ℕ) : ℝ)) * ((n - m).choose (k - (r + 1)) : ℝ) =
      ((n - m : ℕ) : ℝ) * (((n - 2) - (m - 1)).choose (k - 2 - r) : ℝ) := by
    rw [← Nat.cast_sub (by omega : r + 1 ≤ k)]
    exact_mod_cast h2_nat
  have hchoose : (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose (k - 2) : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * (n.choose k : ℝ) := by
    simpa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k)] using
      congrArg (Nat.cast : ℕ → ℝ) hchoose_nat
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    linarith
  have hcnk_ne : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'
  have hcn2_ne : ((n - 2).choose (k - 2) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega : k - 2 ≤ n - 2))).ne'
  have hnum :
      (m.choose (r + 1) : ℝ) * ((n - m).choose (k - (r + 1)) : ℝ) *
          ((r + 1 : ℕ) : ℝ) * ((k : ℝ) - ((r + 1 : ℕ) : ℝ)) =
        (m : ℝ) * ((n - m : ℕ) : ℝ) * ((m - 1).choose r : ℝ) *
          (((n - 2) - (m - 1)).choose (k - 2 - r) : ℝ) := by
    calc
      (m.choose (r + 1) : ℝ) * ((n - m).choose (k - (r + 1)) : ℝ) *
          ((r + 1 : ℕ) : ℝ) * ((k : ℝ) - ((r + 1 : ℕ) : ℝ))
          = (((r + 1 : ℕ) : ℝ) * (m.choose (r + 1) : ℝ)) *
              (((k : ℝ) - ((r + 1 : ℕ) : ℝ)) * ((n - m).choose (k - (r + 1)) : ℝ)) := by ring
      _ = ((m : ℝ) * ((m - 1).choose r : ℝ)) *
            (((n - m : ℕ) : ℝ) * (((n - 2) - (m - 1)).choose (k - 2 - r) : ℝ)) := by rw [h1, h2]
      _ = (m : ℝ) * ((n - m : ℕ) : ℝ) * ((m - 1).choose r : ℝ) *
            (((n - 2) - (m - 1)).choose (k - 2 - r) : ℝ) := by ring
  have h1mp : 1 - (p : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
    rw [hp, Nat.cast_sub hmn]; field_simp [hn_ne]
  rw [h1mp, hp]
  field_simp [hn_ne, hn1_ne, hcnk_ne, hcn2_ne]
  linear_combination
    (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose (k - 2) : ℝ) * hnum +
      (m : ℝ) * ((n - m : ℕ) : ℝ) * ((m - 1).choose r : ℝ) *
        (((n - 2) - (m - 1)).choose (k - 2 - r) : ℝ) * hchoose

private lemma sum_sub_mul_steinImage_eq_reduced {n m k : ℕ}
    (hk4 : 4 ≤ k) (hkn : k ≤ n) (hm2 : 2 ≤ m) (hmn2 : m + 2 ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1),
        ((TauCeti.Probability.hypergeometricMeasure n m k).real {j} - (binomial k p).real {j}) *
          steinImage k p g j =
      (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) *
        ∑ r ∈ Finset.range (k - 1),
          (TauCeti.Probability.hypergeometricMeasure (n - 2) (m - 1) (k - 2)).real {r} *
            (g (r + 2) - g (r + 1)) := by
  let h : ℕ → ℝ := fun j ↦ (TauCeti.Probability.hypergeometricMeasure n m k).real {j}
  have hmn : m ≤ n := by omega
  have hsub :
      ∑ j ∈ Finset.range (k + 1),
          (h j - (binomial k p).real {j}) * steinImage k p g j =
        ∑ j ∈ Finset.range (k + 1), h j * steinImage k p g j := by
    simp only [sub_mul, Finset.sum_sub_distrib, sum_binomial_mul_steinImage, sub_zero]
  rw [hsub, hypergeometric_pearson_identity hmn hkn (by omega) p hp g]
  have htrim :
      ∑ j ∈ Finset.range (k + 1), h j * ((j : ℝ) * ((k : ℝ) - (j : ℝ))) * (g (j + 1) - g j) =
        ∑ r ∈ Finset.range (k - 1),
          h (r + 1) * (((r + 1 : ℕ) : ℝ) * ((k : ℝ) - ((r + 1 : ℕ) : ℝ))) *
            (g (r + 2) - g (r + 1)) := by
    rw [Finset.sum_range_succ]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
    simp [show k - 1 + 1 = k by omega]
  rw [htrim, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ k - 2 := by have := Finset.mem_range.mp hr; omega
  have hw := hypergeometric_factorial_weight_eq hk4 hkn hm2 hmn2 p hp hr_le
  linear_combination (g (r + 2) - g (r + 1)) * hw

end SteinExpectation

/-! ### Piecewise-linear tent function and Stein oscillation bounds -/

section TentFunction

private noncomputable def tentFn (a u : ℝ) : ℝ :=
  if u ≤ -2 * a then 0
  else if u ≤ -a then -u - 2 * a
  else if u ≤ a then u
  else if u ≤ 2 * a then 2 * a - u
  else 0

private lemma tentFn_of_mem_Icc {a u : ℝ} (hu1 : -a ≤ u) (hu2 : u ≤ a) :
    tentFn a u = u := by
  unfold tentFn
  split_ifs <;> linarith

private lemma tentFn_add_one_sub_bounds {a u : ℝ} (ha : 1 ≤ a) :
    -1 ≤ tentFn a (u + 1) - tentFn a u ∧ tentFn a (u + 1) - tentFn a u ≤ 1 := by
  unfold tentFn
  split_ifs <;> constructor <;> linarith

private lemma sub_mul_tentFn_bounds {a δ u : ℝ} (ha : 2 ≤ a)
    (hδ1 : -(3 / 2 : ℝ) ≤ δ) (hδ2 : δ ≤ 3 / 2) :
    -a ^ 2 - (3 / 2) * a ≤ (δ - u) * tentFn a u ∧ (δ - u) * tentFn a u ≤ 9 / 16 := by
  unfold tentFn
  split_ifs with h1 h2 h3 h4
  · constructor <;> nlinarith
  · constructor
    · have hquad : 0 ≤ (3 / 2 - δ) * (u + 2 * a) + (-u - a) * (-u - a + 3 / 2) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith))
      nlinarith
    · have hpos : 0 ≤ δ - u := by linarith
      have hneg : -u - 2 * a ≤ 0 := by linarith
      have hprod : (δ - u) * (-u - 2 * a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos hneg
      linarith
  · constructor
    · have hlin : 0 ≤ ((3 / 2 + δ) / 2) * (a + u) + ((3 / 2 - δ) / 2) * (a - u) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith))
      have hsq : 0 ≤ (a - u) * (a + u) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    · nlinarith [sq_nonneg (u - δ / 2), show 0 ≤ (3 / 2 - δ) * (3 / 2 + δ) by nlinarith]
  · constructor
    · have hquad : 0 ≤ (δ + 3 / 2) * (2 * a - u) + (u - a) * (u - a + 3 / 2) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith))
      nlinarith
    · have hneg : δ - u ≤ 0 := by linarith
      have hpos : 0 ≤ 2 * a - u := by linarith
      have hprod : (δ - u) * (2 * a - u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpos
      linarith
  · constructor <;> nlinarith

private lemma steinImage_tent_bounds {k : ℕ} (p : unitInterval) {μ_Y : ℝ}
    (hvar : 1 ≤ (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
    (hshift : |(k : ℝ) * (p : ℝ) - μ_Y - 1| ≤ 1) (j : ℕ) :
    let σ2 := (k : ℝ) * (p : ℝ) * (1 - (p : ℝ));
    let a := (5 / 2 : ℝ) * Real.sqrt σ2;
    let g := fun r : ℕ ↦ tentFn a ((r : ℝ) - (μ_Y + 3 / 2));
    -11 * σ2 ≤ steinImage k p g j ∧ steinImage k p g j ≤ (25 / 16 : ℝ) * σ2 := by
  intro σ2 a g
  have hσ_ge_one : 1 ≤ Real.sqrt σ2 := Real.one_le_sqrt.mpr hvar
  have hσ_sq : Real.sqrt σ2 ^ 2 = σ2 := Real.sq_sqrt (by linarith)
  have ha2 : 2 ≤ a := by dsimp only [a]; linarith
  have ha_sq : a ^ 2 = (25 / 4 : ℝ) * σ2 := by
    dsimp only [a]; rw [mul_pow, hσ_sq]; norm_num
  have ha_le : a ≤ (5 / 2 : ℝ) * σ2 := by
    dsimp only [a]; nlinarith [hσ_sq]
  let c : ℝ := μ_Y + 3 / 2
  let u0 : ℝ := (j : ℝ) - c
  let u1 : ℝ := ((j + 1 : ℕ) : ℝ) - c
  let δ0 : ℝ := (k : ℝ) * (p : ℝ) - c
  let δ1 : ℝ := (k : ℝ) * (p : ℝ) + 1 - c
  have hu1_eq : u1 = u0 + 1 := by dsimp only [u1, u0]; push_cast; ring
  have hshift_bounds := abs_le.mp hshift
  have hδ0 : -(3 / 2 : ℝ) ≤ δ0 ∧ δ0 ≤ 3 / 2 := by
    dsimp only [δ0, c]; constructor <;> linarith
  have hδ1 : -(3 / 2 : ℝ) ≤ δ1 ∧ δ1 ≤ 3 / 2 := by
    dsimp only [δ1, c]; constructor <;> linarith
  have hdecomp :
      steinImage k p g j =
        σ2 * (tentFn a u1 - tentFn a u0) +
          (p : ℝ) * ((δ1 - u1) * tentFn a u1) +
          (1 - (p : ℝ)) * ((δ0 - u0) * tentFn a u0) := by
    dsimp only [steinImage, g, σ2, c, u0, u1, δ0, δ1]
    push_cast
    ring
  have hdiff := tentFn_add_one_sub_bounds (by linarith : 1 ≤ a) (u := u0)
  rw [← hu1_eq] at hdiff
  have hb0 := sub_mul_tentFn_bounds ha2 hδ0.1 hδ0.2 (u := u0)
  have hb1 := sub_mul_tentFn_bounds ha2 hδ1.1 hδ1.2 (u := u1)
  have hp_nn : 0 ≤ (p : ℝ) := p.property.1
  have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  rw [hdecomp]
  constructor <;> nlinarith

private lemma tent_diff_ge_chebyshev {a μ_Y : ℝ} (ha : 1 ≤ a) (r : ℕ) :
    1 - 2 * (((r : ℝ) - μ_Y) ^ 2 / (a - 1 / 2) ^ 2) ≤
      tentFn a (((r + 2 : ℕ) : ℝ) - (μ_Y + 3 / 2)) -
        tentFn a (((r + 1 : ℕ) : ℝ) - (μ_Y + 3 / 2)) := by
  let u : ℝ := ((r + 1 : ℕ) : ℝ) - (μ_Y + 3 / 2)
  have hu_eq : u = (r : ℝ) - μ_Y - 1 / 2 := by dsimp only [u]; push_cast; ring
  have hu1_eq : ((r + 2 : ℕ) : ℝ) - (μ_Y + 3 / 2) = u + 1 := by
    dsimp only [u]; push_cast; ring
  rw [hu1_eq]
  by_cases h_in : |(r : ℝ) - μ_Y| ≤ a - 1 / 2
  · have h_abs := abs_le.mp h_in
    have ht0 : tentFn a u = u := tentFn_of_mem_Icc (by linarith) (by linarith)
    have ht1 : tentFn a (u + 1) = u + 1 := tentFn_of_mem_Icc (by linarith) (by linarith)
    have hnonneg : 0 ≤ ((r : ℝ) - μ_Y) ^ 2 / (a - 1 / 2) ^ 2 := by positivity
    linarith
  · have hgt : a - 1 / 2 < |(r : ℝ) - μ_Y| := not_le.mp h_in
    have ha_pos : 0 < a - 1 / 2 := by linarith
    have hsq_le : (a - 1 / 2) ^ 2 ≤ ((r : ℝ) - μ_Y) ^ 2 := by
      have h := pow_le_pow_left₀ ha_pos.le hgt.le 2
      rwa [sq_abs] at h
    have hdiv_ge : 1 ≤ ((r : ℝ) - μ_Y) ^ 2 / (a - 1 / 2) ^ 2 :=
      (one_le_div (by positivity)).mpr hsq_le
    have hlip := (tentFn_add_one_sub_bounds ha (u := u)).1
    linarith

end TentFunction

/-! ### Parameter regimes and reduced hypergeometric second centered moment -/

section ReducedMoments

private lemma params_of_one_le_var {n m k : ℕ} (hkn : k ≤ n) (hmn : m ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ))
    (hvar : 1 ≤ (k : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :
    4 ≤ k ∧ 2 ≤ m ∧ m + 2 ≤ n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 := by
  have hpq_le : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by nlinarith
  have hk4 : 4 ≤ k := by exact_mod_cast hk4_real
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < (p : ℝ) := by
    rcases eq_or_lt_of_le p.property.1 with hp0 | hpos
    · exfalso; rw [← hp0] at hvar; norm_num at hvar
    · exact hpos
  have hp_lt_one : (p : ℝ) < 1 := by
    rcases eq_or_lt_of_le p.property.2 with hp1 | hlt
    · exfalso; rw [hp1] at hvar; norm_num at hvar
    · exact hlt
  have hkn_real : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have hm_eq : (m : ℝ) = (n : ℝ) * (p : ℝ) := by rw [hp]; field_simp [hn_pos.ne']
  have hnm_eq : ((n - m : ℕ) : ℝ) = (n : ℝ) * (1 - (p : ℝ)) := by
    rw [Nat.cast_sub hmn]; linarith
  have hm_gt_one : (1 : ℝ) < (m : ℝ) := by
    have hmq_ge : 1 ≤ (m : ℝ) * (1 - (p : ℝ)) := by
      have hle : (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
        have : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := by positivity
        nlinarith
      linarith [show (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) = (m : ℝ) * (1 - (p : ℝ)) by
        rw [hm_eq]]
    have : (0 : ℝ) < (m : ℝ) := by nlinarith
    nlinarith
  have hm2 : 2 ≤ m := by
    have : 1 < m := by exact_mod_cast hm_gt_one
    omega
  have hnm_gt_one : (1 : ℝ) < ((n - m : ℕ) : ℝ) := by
    have hnmp_ge : 1 ≤ ((n - m : ℕ) : ℝ) * (p : ℝ) := by
      have hle : (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ≤ (n : ℝ) * (1 - (p : ℝ)) * (p : ℝ) := by
        have : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := by positivity
        nlinarith
      linarith [show (n : ℝ) * (1 - (p : ℝ)) * (p : ℝ) = ((n - m : ℕ) : ℝ) * (p : ℝ) by
        rw [hnm_eq]]
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by nlinarith
    nlinarith
  have hmn2 : m + 2 ≤ n := by
    have : 1 < n - m := by exact_mod_cast hnm_gt_one
    omega
  exact ⟨hk4, hm2, hmn2, hp_pos, hp_lt_one⟩

private lemma abs_mean_sub_reduced_mean_sub_one_le_one {n m k : ℕ}
    (hk4 : 4 ≤ k) (hkn : k ≤ n) (hm2 : 2 ≤ m) (hmn2 : m + 2 ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    |(k : ℝ) * (p : ℝ) -
        ((k - 2 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) - 1| ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_eq : (m : ℝ) = (n : ℝ) * (p : ℝ) := by rw [hp]; field_simp [hn_pos.ne']
  have hident :
      (k : ℝ) * (p : ℝ) -
          ((k - 2 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) - 1 =
        ((n : ℝ) - (k : ℝ)) * (2 * (p : ℝ) - 1) / ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_sub (by omega : 2 ≤ n), hm_eq]
    push_cast
    have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      linarith
    field_simp [hn2_ne]
    ring
  rw [hident, abs_div, abs_mul, abs_of_pos hn2_pos, div_le_one hn2_pos]
  have hnk_nn : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
  have hnk_le : (n : ℝ) - (k : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  have hp_abs : |2 * (p : ℝ) - 1| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith [p.property.1], by linarith [p.property.2]⟩
  rw [abs_of_nonneg hnk_nn]
  nlinarith

private lemma sum_reduced_hypergeometric_centered_sq_le {n m k : ℕ}
    (hk4 : 4 ≤ k) (hkn : k ≤ n) (hm2 : 2 ≤ m) (hmn2 : m + 2 ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    let μ_Y := ((k - 2 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ);
    ∑ r ∈ Finset.range (k - 1),
        (TauCeti.Probability.hypergeometricMeasure (n - 2) (m - 1) (k - 2)).real {r} *
          ((r : ℝ) - μ_Y) ^ 2 ≤
      (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  intro μ_Y
  have hK' : m - 1 ≤ n - 2 := by omega
  have hn' : k - 2 ≤ n - 2 := by omega
  let ν :=
    (TauCeti.Probability.hypergeometricMeasure (n - 2) (m - 1) (k - 2)).map (Nat.cast : ℕ → ℝ)
  have hvar_eq :
      variance id ν =
        ∑ r ∈ Finset.range (k - 1),
          (TauCeti.Probability.hypergeometricMeasure (n - 2) (m - 1) (k - 2)).real {r} *
            ((r : ℝ) - μ_Y) ^ 2 := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq]
    rw [TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hK' hn',
      show ((k - 2 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) = μ_Y from rfl,
      TauCeti.Probability.integral_map_cast_hypergeometricMeasure (fun x : ℝ ↦ (x - μ_Y) ^ 2) hK',
      show k - 2 + 1 = k - 1 by omega]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_eq_mul, measureReal_def, TauCeti.Probability.hypergeometricMeasure_singleton hK']
  rw [← hvar_eq, TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hK' hn']
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    linarith
  rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  have hfacA :
      ((k : ℝ) - 2) * (((n : ℝ) - 2) - ((k : ℝ) - 2)) / (((n : ℝ) - 2) - 1) ≤ (k : ℝ) := by
    rw [show ((n : ℝ) - 2) - ((k : ℝ) - 2) = (n : ℝ) - (k : ℝ) by ring,
      show ((n : ℝ) - 2) - 1 = (n : ℝ) - 3 by ring, div_le_iff₀ hn3_pos]
    have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hkn_real : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    nlinarith
  have :
      0 ≤ ((k : ℝ) - 2) * (((n : ℝ) - 2) - ((k : ℝ) - 2)) / (((n : ℝ) - 2) - 1) := by
    rw [show ((n : ℝ) - 2) - ((k : ℝ) - 2) = (n : ℝ) - (k : ℝ) by ring,
      show ((n : ℝ) - 2) - 1 = (n : ℝ) - 3 by ring]
    have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hkn_real : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hn3_pos.le
  have hfacB :
      (((m : ℝ) - 1) / ((n : ℝ) - 2)) * (1 - ((m : ℝ) - 1) / ((n : ℝ) - 2)) ≤
        (p : ℝ) * (1 - (p : ℝ)) := by
    have h1mp : 1 - (p : ℝ) = ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by
      rw [hp]; field_simp [hn_pos.ne']
    have h1m' :
        1 - ((m : ℝ) - 1) / ((n : ℝ) - 2) = ((n : ℝ) - 1 - (m : ℝ)) / ((n : ℝ) - 2) := by
      field_simp [hn2_pos.ne']; ring
    rw [h1mp, hp, h1m', div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have :
        (m : ℝ) * ((n : ℝ) - (m : ℝ)) * (((n : ℝ) - 2) * ((n : ℝ) - 2)) -
            ((m : ℝ) - 1) * ((n : ℝ) - 1 - (m : ℝ)) * ((n : ℝ) * (n : ℝ)) =
          ((n : ℝ) - 1) * ((n : ℝ) - 2 * (m : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg ((n : ℝ) - 2 * (m : ℝ))]
  have hfacB_nn :
      0 ≤ (((m : ℝ) - 1) / ((n : ℝ) - 2)) * (1 - ((m : ℝ) - 1) / ((n : ℝ) - 2)) := by
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hmn2_real : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hmn2
    have hdiv_nn : 0 ≤ ((m : ℝ) - 1) / ((n : ℝ) - 2) := div_nonneg (by linarith) hn2_pos.le
    have hdiv_le : ((m : ℝ) - 1) / ((n : ℝ) - 2) ≤ 1 :=
      (div_le_one hn2_pos).mpr (by linarith)
    exact mul_nonneg hdiv_nn (sub_nonneg.mpr hdiv_le)
  calc
    ((k : ℝ) - 2) * (((m : ℝ) - 1) / ((n : ℝ) - 2)) *
        (1 - ((m : ℝ) - 1) / ((n : ℝ) - 2)) *
        ((((n : ℝ) - 2) - ((k : ℝ) - 2)) / (((n : ℝ) - 2) - 1))
        = (((k : ℝ) - 2) * (((n : ℝ) - 2) - ((k : ℝ) - 2)) / (((n : ℝ) - 2) - 1)) *
            ((((m : ℝ) - 1) / ((n : ℝ) - 2)) * (1 - ((m : ℝ) - 1) / ((n : ℝ) - 2))) := by
          ring
    _ ≤ (k : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) :=
          mul_le_mul hfacA hfacB hfacB_nn (Nat.cast_nonneg k)
    _ = (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by ring

private lemma sum_reduced_hypergeometric_tent_diff_ge_half {n m k : ℕ}
    (hk4 : 4 ≤ k) (hkn : k ≤ n) (hm2 : 2 ≤ m) (hmn2 : m + 2 ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ))
    (hvar : 1 ≤ (k : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :
    let σ2 := (k : ℝ) * (p : ℝ) * (1 - (p : ℝ))
    let a := (5 / 2 : ℝ) * Real.sqrt σ2
    let μ_Y := ((k - 2 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)
    let g := fun r : ℕ ↦ tentFn a ((r : ℝ) - (μ_Y + 3 / 2))
    (1 / 2 : ℝ) ≤
      ∑ r ∈ Finset.range (k - 1),
        (TauCeti.Probability.hypergeometricMeasure (n - 2) (m - 1) (k - 2)).real {r} *
          (g (r + 2) - g (r + 1)) := by
  intro σ2 a μ_Y g
  let hY : ℕ → ℝ := fun r ↦
    (TauCeti.Probability.hypergeometricMeasure (n - 2) (m - 1) (k - 2)).real {r}
  have hσ_ge_one : 1 ≤ Real.sqrt σ2 := Real.one_le_sqrt.mpr hvar
  have hσ_sq : Real.sqrt σ2 ^ 2 = σ2 := Real.sq_sqrt (by linarith)
  have ha1 : 1 ≤ a := by dsimp only [a]; linarith
  have ha_sub_ge : 2 * Real.sqrt σ2 ≤ a - 1 / 2 := by dsimp only [a]; linarith
  have ha_sq_ge : 4 * σ2 ≤ (a - 1 / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) ha_sub_ge 2
    nlinarith [hσ_sq]
  have hsum_hY : ∑ r ∈ Finset.range (k - 1), hY r = 1 := by
    rw [show k - 1 = (k - 2) + 1 by omega]
    exact sum_hypergeometric_real_range (by omega) (by omega)
  have hpt :
      ∑ r ∈ Finset.range (k - 1),
          hY r * (1 - 2 * (((r : ℝ) - μ_Y) ^ 2 / (a - 1 / 2) ^ 2)) ≤
        ∑ r ∈ Finset.range (k - 1), hY r * (g (r + 2) - g (r + 1)) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (tent_diff_ge_chebyshev ha1 r) measureReal_nonneg
  have hexpand :
      ∑ r ∈ Finset.range (k - 1),
          hY r * (1 - 2 * (((r : ℝ) - μ_Y) ^ 2 / (a - 1 / 2) ^ 2)) =
        1 - (2 / (a - 1 / 2) ^ 2) * ∑ r ∈ Finset.range (k - 1), hY r * ((r : ℝ) - μ_Y) ^ 2 := by
    have hrew :
        ∑ r ∈ Finset.range (k - 1),
            hY r * (1 - 2 * (((r : ℝ) - μ_Y) ^ 2 / (a - 1 / 2) ^ 2)) =
          (∑ r ∈ Finset.range (k - 1), hY r) -
            ∑ r ∈ Finset.range (k - 1),
              (2 / (a - 1 / 2) ^ 2) * (hY r * ((r : ℝ) - μ_Y) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hrew, hsum_hY, ← Finset.mul_sum]
  have hsec_le : ∑ r ∈ Finset.range (k - 1), hY r * ((r : ℝ) - μ_Y) ^ 2 ≤ σ2 :=
    sum_reduced_hypergeometric_centered_sq_le hk4 hkn hm2 hmn2 p hp
  have : 0 ≤ ∑ r ∈ Finset.range (k - 1), hY r * ((r : ℝ) - μ_Y) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
  have htail_le :
      (2 / (a - 1 / 2) ^ 2) * ∑ r ∈ Finset.range (k - 1), hY r * ((r : ℝ) - μ_Y) ^ 2 ≤
        1 / 2 := by
    have h1 :
        (2 / (a - 1 / 2) ^ 2) * ∑ r ∈ Finset.range (k - 1), hY r * ((r : ℝ) - μ_Y) ^ 2 ≤
          (2 / (a - 1 / 2) ^ 2) * σ2 :=
      mul_le_mul_of_nonneg_left hsec_le (by positivity)
    have h2 : (2 / (a - 1 / 2) ^ 2) * σ2 ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < (a - 1 / 2) ^ 2)]
      linarith
    exact h1.trans h2
  linarith

end ReducedMoments

/-! ### Main Ehm–Künsch total variation lower and two-sided bounds -/

section MainBounds

/-- **Ehm–Künsch total variation lower bound between hypergeometric and binomial laws**: under
Mathlib's `ℓ¹` normalization (`tvDist μ ν = ∑' j, |μ.real {j} - ν.real {j}|`), for all
`1 ≤ k ≤ n`, `m ≤ n`, `2 ≤ n`, and `p = m / n` satisfying the sample-variance condition
`1 ≤ k * p * (1 - p)`,
`(1 / 14) * (k - 1) / (n - 1) ≤ tvDist (hypergeometricMeasure n m k) (binomial k p)`. -/
theorem tvDist_hypergeometricMeasure_binomial_ge {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hmn : m ≤ n) (hn2 : 2 ≤ n) (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ))
    (hvar : 1 ≤ (k : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :
    (1 / 14 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤
      tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) := by
  obtain ⟨hk4, hm2, hmn2, -, -⟩ := params_of_one_le_var hkn hmn p hp hvar
  let σ2 : ℝ := (k : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  let a : ℝ := (5 / 2 : ℝ) * Real.sqrt σ2
  let μ_Y : ℝ := ((k - 2 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)
  let g : ℕ → ℝ := fun r ↦ tentFn a ((r : ℝ) - (μ_Y + 3 / 2))
  have hshift := abs_mean_sub_reduced_mean_sub_one_le_one hk4 hkn hm2 hmn2 p hp
  have hf_bounds :
      ∀ j ∈ Finset.range (k + 1),
        -11 * σ2 ≤ steinImage k p g j ∧ steinImage k p g j ≤ (25 / 16 : ℝ) * σ2 :=
    fun j _ ↦ steinImage_tent_bounds p hvar hshift j
  have hvar_tv := two_mul_sum_sub_mul_le_osc_mul_tvDist hmn hkn p (steinImage k p g) hf_bounds
  have hsum_eq := sum_sub_mul_steinImage_eq_reduced hk4 hkn hm2 hmn2 p hp g
  have hcheb : (1 / 2 : ℝ) ≤
      ∑ r ∈ Finset.range (k - 1),
        (TauCeti.Probability.hypergeometricMeasure (n - 2) (m - 1) (k - 2)).real {r} *
          (g (r + 2) - g (r + 1)) :=
    sum_reduced_hypergeometric_tent_diff_ge_half hk4 hkn hm2 hmn2 p hp hvar
  have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hcoef_nn : 0 ≤ σ2 * (((k : ℝ) - 1) / ((n : ℝ) - 1)) :=
    mul_nonneg (by dsimp only [σ2]; linarith) (div_nonneg hk1_nn hn1_pos.le)
  have hexp_ge :
      σ2 * (((k : ℝ) - 1) / ((n : ℝ) - 1)) * (1 / 2) ≤
        ∑ j ∈ Finset.range (k + 1),
          ((TauCeti.Probability.hypergeometricMeasure n m k).real {j} - (binomial k p).real {j}) *
            steinImage k p g j := by
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hcheb hcoef_nn
  have hosc_eq : (25 / 16 : ℝ) * σ2 - (-11 * σ2) = (201 / 16 : ℝ) * σ2 := by ring
  rw [hosc_eq] at hvar_tv
  have : 0 < σ2 := by dsimp only [σ2]; linarith
  have htv_tight :
      (16 / 201 : ℝ) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) ≤
        tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) := by
    have :
        σ2 * (((k : ℝ) - 1) / ((n : ℝ) - 1)) ≤
          (201 / 16 : ℝ) * σ2 *
            tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) := by
      linarith
    nlinarith
  have hfrac_nn : 0 ≤ ((k : ℝ) - 1) / ((n : ℝ) - 1) := div_nonneg hk1_nn hn1_pos.le
  calc
    (1 / 14 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1)
        = (1 / 14 : ℝ) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) := by ring
    _ ≤ (16 / 201 : ℝ) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) := by nlinarith
    _ ≤ tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) := htv_tight

/-- **Two-sided Ehm–Künsch total variation bounds between hypergeometric and binomial laws**: for
all `1 ≤ k ≤ n`, `m ≤ n`, `2 ≤ n`, and `p = m / n` satisfying `1 ≤ k * p * (1 - p)`, the `ℓ¹`
total variation distance between `hypergeometricMeasure n m k` and `binomial k p` lies in
`[(1 / 14) * (k - 1) / (n - 1), 2 * (k - 1) / (n - 1)]`. -/
theorem tvDist_hypergeometricMeasure_binomial_bounds {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hmn : m ≤ n) (hn2 : 2 ≤ n) (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ))
    (hvar : 1 ≤ (k : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :
    (1 / 14 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤
        tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) ∧
      tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) ≤
        2 * ((k : ℝ) - 1) / ((n : ℝ) - 1) :=
  ⟨tvDist_hypergeometricMeasure_binomial_ge hk hkn hmn hn2 p hp hvar,
    tvDist_hypergeometricMeasure_binomial_le hk hkn hmn hn2 p hp⟩

end MainBounds

/-! ### Non-vacuity and variance-threshold sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness for the two-sided Ehm–Künsch total variation bounds**: at
`(n, m, k, p) = (8, 4, 4, 1 / 2)`, the sample-variance threshold `1 ≤ k * p * (1 - p) = 1` holds
with equality and the `ℓ¹` total variation distance satisfies
`(1 / 14) * 3 / 7 ≤ tvDist (hypergeometricMeasure 8 4 4) (binomial 4 (1 / 2)) ≤ 2 * 3 / 7`. -/
private theorem exists_hypergeometric_binomial_tv_lower_witness :
    ∃ (n m k : ℕ) (p : unitInterval),
      1 ≤ k ∧ k ≤ n ∧ m ≤ n ∧ 2 ≤ n ∧
      (p : ℝ) = (m : ℝ) / (n : ℝ) ∧
      1 ≤ (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ∧
      (1 / 14 : ℝ) * 3 / 7 ≤
        tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) ∧
      tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) ≤
        2 * 3 / 7 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (half : ℝ) = (4 : ℝ) / (8 : ℝ) := by norm_num [half]
  have hvar : (1 : ℝ) ≤ (4 : ℝ) * (half : ℝ) * (1 - (half : ℝ)) := by norm_num [half]
  have hb := tvDist_hypergeometricMeasure_binomial_bounds
    (n := 8) (m := 4) (k := 4) (by omega) (by omega) (by omega) (by omega) half hp hvar
  refine ⟨8, 4, 4, half, by omega, by omega, by omega, by omega, hp, hvar, ?_, ?_⟩
  · linarith [hb.1]
  · linarith [hb.2]

/-- **Sharpness of the sample-variance threshold `1 ≤ k * p * (1 - p)`**: there exist parameters
`(n, m, k, p) = (120, 2, 2, 1 / 60)` satisfying `1 ≤ k`, `k ≤ m`, `m ≤ n`, `2 ≤ n`,
`p = m / n`, and the population-variance condition `1 ≤ n * p * (1 - p)` (`= 59 / 30`), for which
`tvDist (hypergeometricMeasure n m k) (binomial k p) < (1 / 14) * (k - 1) / (n - 1)`. -/
theorem exists_hypergeometric_binomial_tv_lt_of_small_variance :
    ∃ (n m k : ℕ) (p : unitInterval),
      1 ≤ k ∧ k ≤ m ∧ m ≤ n ∧ 2 ≤ n ∧
      (p : ℝ) = (m : ℝ) / (n : ℝ) ∧
      1 ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ∧
      tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) <
        (1 / 14 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
  let p0 : unitInterval := ⟨1 / 60, by norm_num, by norm_num⟩
  have hp : (p0 : ℝ) = (2 : ℝ) / (120 : ℝ) := by norm_num [p0]
  have hpop : (1 : ℝ) ≤ (120 : ℝ) * (p0 : ℝ) * (1 - (p0 : ℝ)) := by norm_num [p0]
  have htv :
      tvDist (TauCeti.Probability.hypergeometricMeasure 120 2 2) (binomial 2 p0) =
        59 / 107100 := by
    rw [tvDist_hypergeometric_binomial_eq_sum_range (by omega) (by omega) p0,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega : 2 ≤ 120),
      binomial_real_singleton]
    have h120 : Nat.choose 120 2 = 7140 := by norm_num [Nat.choose_two_right]
    have h118 : Nat.choose 118 2 = 6903 := by norm_num [Nat.choose_two_right]
    norm_num [p0, h120, h118]
  refine ⟨120, 2, 2, p0, by omega, by omega, by omega, by omega, hp, hpop, ?_⟩
  rw [htv]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory

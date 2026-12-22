module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry

/-!
# Hypergeometric–Binomial Total Variation and Additive Hoeffding Bounds

This module proves, under standard Lean axioms, quantitative comparison and concentration bounds
connecting the hypergeometric distribution `TauCeti.Probability.hypergeometricMeasure n m k`
(sampling `k` items without replacement from `n` items with `m` marked) and the binomial
distribution `ProbabilityTheory.binomial k p` with matching success probability `p = m / n`:

1. **Ehm–Künsch total variation upper bound**: under Mathlib's `ℓ¹` normalization
   (`MeasureTheory.tvDist μ ν = ∑' j, |μ.real {j} - ν.real {j}|`, taking values in `[0, 2]`), for
   all `1 ≤ k ≤ n`, `m ≤ n`, `2 ≤ n`, and `p = m / n`,
   `tvDist (hypergeometricMeasure n m k) (binomial k p) ≤ 2 * (k - 1) / (n - 1)`, proved via
   Stein's method for the binomial distribution and the hypergeometric Pearson identity.
2. **Hoeffding moment-generating function domination and two-sided additive Hoeffding bounds**:
   the uncentered MGF of `hypergeometricMeasure n m k` is dominated pointwise by that of
   `binomial k p` (`p = m / n`), so both centered laws are sub-Gaussian with variance proxy `k / 4`
   and satisfy the two-sided additive Hoeffding tail bound `2 * exp (-2 * k * η ^ 2)`.

## Main results

- `PaperLib.ProbabilityTheory.tvDist_hypergeometricMeasure_binomial_le`: Ehm–Künsch total variation
  bound `tvDist (hypergeometricMeasure n m k) (binomial k p) ≤ 2 * (k - 1) / (n - 1)`.
- `PaperLib.ProbabilityTheory.mgf_id_map_cast_hypergeometricMeasure_le_binomial`: Hoeffding MGF
  domination between `hypergeometricMeasure n m k` and `binomial k p` for `p = m / n`.
- `PaperLib.ProbabilityTheory.hasSubgaussianMGF_binomial`,
  `PaperLib.ProbabilityTheory.hasSubgaussianMGF_hypergeometricMeasure`: sub-Gaussian MGF bounds
  with variance proxy `k / 4` for centered binomial and hypergeometric counts.
- `PaperLib.ProbabilityTheory.binomial_real_abs_sub_ge_le_exp`,
  `PaperLib.ProbabilityTheory.binomial_real_abs_sub_gt_le_exp`,
  `PaperLib.ProbabilityTheory.hypergeometricMeasure_real_abs_sub_ge_le_exp`,
  `PaperLib.ProbabilityTheory.hypergeometricMeasure_real_abs_sub_gt_le_exp`: two-sided additive
  Hoeffding concentration bounds `2 * exp (-2 * k * η ^ 2)`.

## References

- W. Ehm, *Binomial approximation to the Poisson binomial distribution*,
  Statistics & Probability Letters **11** (1991), 7–16, doi:10.1016/0167-7152(91)90170-V.
- H. R. Künsch, *Almost sure entropy and the variational principle for random fields with
  unbounded state space*, Probability Theory and Related Fields **58** (1981), and *Approximate
  binomial sampling without replacement* (1994).
- S. Y. T. Soon, *Binomial approximation for dependent indicators*,
  Statistica Sinica **6** (1996), 703–714.
- W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association **58** (1963), 13–30, doi:10.1080/01621459.1963.10500830.
* Vedat Levi Alev, Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior*,
  arXiv:2601.20039 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory _root_.ProbabilityTheory
open scoped unitInterval NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Ehm–Künsch total variation bound via Stein's method -/

section EhmSteinTotalVariation

private lemma choose_succ_mul_real (m j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) = ((m : ℝ) - (j : ℝ)) * (m.choose j : ℝ) := by
  by_cases hjm : j < m
  · have hnat : (j + 1) * m.choose (j + 1) = (m - j) * m.choose j := by
      simpa [mul_comm] using Nat.choose_succ_right_eq m j
    simpa [Nat.cast_sub (le_of_lt hjm)] using congrArg (Nat.cast : ℕ → ℝ) hnat
  · rcases eq_or_lt_of_le (not_lt.mp hjm) with rfl | hmj
    · simp
    · simp [Nat.choose_eq_zero_of_lt hmj, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hmj)]

private lemma sum_Icc_succ_eq_sum_Ico (f : ℕ → ℝ) (a b : ℕ) :
    ∑ r ∈ Finset.Icc (a + 1) b, f r = ∑ r ∈ Finset.Ico a b, f (r + 1) := by
  have h : Finset.Icc (a + 1) b = Finset.Ico (a + 1) (b + 1) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, ← Finset.sum_Ico_add' f a b 1]

private lemma sum_range_split_Icc (f : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k + 1) :
    ∑ r ∈ Finset.range (k + 1), f r =
      (∑ r ∈ Finset.range j, f r) + ∑ r ∈ Finset.Icc j k, f r := by
  have hU : Finset.range (k + 1) = Finset.range j ∪ Finset.Icc j k := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hD : Disjoint (Finset.range j) (Finset.Icc j k) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  rw [hU, Finset.sum_union hD]

private lemma binomial_zero_eq_dirac (k : ℕ) : binomial k 0 = Measure.dirac 0 := by
  refine Measure.ext_of_measureReal_singleton fun j ↦ ?_
  rw [binomial_real_singleton, Measure.dirac_real_apply]
  cases j with
  | zero => simp
  | succ j => simp [zero_pow (Nat.succ_ne_zero j)]

private lemma binomial_one_eq_dirac (k : ℕ) : binomial k 1 = Measure.dirac k := by
  refine Measure.ext_of_measureReal_singleton fun j ↦ ?_
  rw [binomial_real_singleton, Measure.dirac_real_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · simp [hjk, zero_pow (by omega : k - j ≠ 0)]
    · simp [hjk, Nat.choose_eq_zero_of_lt hgt]

private lemma hypergeometricMeasure_one_eq_binomial {n m : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    TauCeti.Probability.hypergeometricMeasure n m 1 = binomial 1 p := by
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure n m 1) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hmn hn
  refine Measure.ext_of_measureReal_singleton fun j ↦ ?_
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hmn, binomial_real_singleton]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  match j with
  | 0 =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.sub_zero, Nat.choose_one_right,
      Nat.cast_one, one_mul, pow_zero, pow_one, hp]
    rw [Nat.cast_sub hmn]; field_simp [hn_ne]
  | 1 => simp [hp]
  | j + 2 =>
    have hgt : 1 < j + 2 := by omega
    simp [not_le.mpr hgt, Nat.choose_eq_zero_of_lt hgt]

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

private lemma hypergeometric_pearson_identity {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) (hn : 1 ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1),
        (TauCeti.Probability.hypergeometricMeasure n m k).real {j} *
          ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * g (j + 1) - (1 - (p : ℝ)) * (j : ℝ) * g j) =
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
        (1 - (p : ℝ)) * (j : ℝ) * h j * g j =
      h j * ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * g (j + 1) - (1 - (p : ℝ)) * (j : ℝ) * g j) by ring,
    Finset.sum_congr rfl fun (j : ℕ) _ ↦ show (j : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g (j + 1) -
        (j : ℝ) * ((k : ℝ) - (j : ℝ)) * h j * g j =
      h j * ((j : ℝ) * ((k : ℝ) - (j : ℝ))) * (g (j + 1) - g j) by ring] at hsum
  simpa [← mul_assoc, hn_pos.ne'] using congrArg (fun x : ℝ ↦ (1 / (n : ℝ)) * x) hsum

private lemma hypergeometric_second_factorial_moment {n m k : ℕ}
    (hm0 : 0 < m) (hmn : m < n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    (1 / (n : ℝ)) * ∑ j ∈ Finset.range (k + 1),
        (TauCeti.Probability.hypergeometricMeasure n m k).real {j} *
          ((j : ℝ) * ((k : ℝ) - (j : ℝ))) =
      (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (((k : ℝ) - 1) / ((n : ℝ) - 1)) := by
  have hsum_nat :
      ∑ j ∈ Finset.range (k + 1), j * (k - j) * (m.choose j * (n - m).choose (k - j)) =
        m * (n - m) * (n - 2).choose (k - 2) := by
    calc
      ∑ j ∈ Finset.range (k + 1), j * (k - j) * (m.choose j * (n - m).choose (k - j))
          = ∑ j ∈ Finset.range k, j * (k - j) * (m.choose j * (n - m).choose (k - j)) := by
            rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, zero_mul, add_zero]
      _ = ∑ r ∈ Finset.range (k - 1),
            (r + 1) * (k - (r + 1)) * (m.choose (r + 1) * (n - m).choose (k - (r + 1))) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
            simp [show k - 1 + 1 = k by omega]
      _ = ∑ r ∈ Finset.range (k - 1),
            m * (n - m) * ((m - 1).choose r * (n - m - 1).choose ((k - 2) - r)) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrk : r < k - 1 := Finset.mem_range.mp hr
            have h1 : (r + 1) * m.choose (r + 1) = m * (m - 1).choose r := by
              have := Nat.add_one_mul_choose_eq (m - 1) r
              rw [show m - 1 + 1 = m by omega] at this; linarith
            have hsub1 : k - (r + 1) = (k - 2 - r) + 1 := by omega
            have h2 : (k - 2 - r + 1) * (n - m).choose (k - 2 - r + 1) =
                (n - m) * (n - m - 1).choose (k - 2 - r) := by
              have := Nat.add_one_mul_choose_eq (n - m - 1) (k - 2 - r)
              rw [show n - m - 1 + 1 = n - m by omega] at this; linarith
            rw [hsub1]
            calc
              (r + 1) * (k - 2 - r + 1) * (m.choose (r + 1) * (n - m).choose (k - 2 - r + 1))
                  = ((r + 1) * m.choose (r + 1)) *
                      ((k - 2 - r + 1) * (n - m).choose (k - 2 - r + 1)) := by ring
              _ = (m * (m - 1).choose r) * ((n - m) * (n - m - 1).choose (k - 2 - r)) := by
                    rw [h1, h2]
              _ = m * (n - m) * ((m - 1).choose r * (n - m - 1).choose (k - 2 - r)) := by ring
      _ = m * (n - m) * (n - 2).choose (k - 2) := by
            rw [← Finset.mul_sum, show k - 1 = (k - 2) + 1 by omega,
              ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j ↦ (m - 1).choose i * (n - m - 1).choose j) (k - 2),
              ← Nat.add_choose_eq, show (m - 1) + (n - m - 1) = n - 2 by omega]
  have hchoose_nat : n * (n - 1) * (n - 2).choose (k - 2) = k * (k - 1) * n.choose k := by
    have h1 : n * (n - 1).choose (k - 1) = n.choose k * k := by
      have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rwa [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at this
    have h2 : (n - 1) * (n - 2).choose (k - 2) = (n - 1).choose (k - 1) * (k - 1) := by
      have := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
      rwa [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
    calc
      n * (n - 1) * (n - 2).choose (k - 2) = n * ((n - 1) * (n - 2).choose (k - 2)) := by ring
      _ = (n * (n - 1).choose (k - 1)) * (k - 1) := by rw [h2]; ring
      _ = k * (k - 1) * n.choose k := by rw [h1]; ring
  have hsum_real :
      ∑ j ∈ Finset.range (k + 1),
          (TauCeti.Probability.hypergeometricMeasure n m k).real {j} *
            ((j : ℝ) * ((k : ℝ) - (j : ℝ))) =
        (m : ℝ) * ((n - m : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) / (n.choose k : ℝ) := by
    have hcongr :
        ∑ j ∈ Finset.range (k + 1),
            (TauCeti.Probability.hypergeometricMeasure n m k).real {j} *
              ((j : ℝ) * ((k : ℝ) - (j : ℝ))) =
          (∑ j ∈ Finset.range (k + 1),
            ((j * (k - j) * (m.choose j * (n - m).choose (k - j)) : ℕ) : ℝ)) /
              (n.choose k : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [TauCeti.Probability.hypergeometricMeasure_real_singleton (le_of_lt hmn) j,
        ite_eq_left hjk]
      push_cast [Nat.cast_sub hjk]
      ring
    rw [hcongr, ← Nat.cast_sum, hsum_nat]
    push_cast
    rfl
  rw [hsum_real]
  have hchoose_real :
      (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose (k - 2) : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) * (n.choose k : ℝ) := by
    simpa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k)] using
      congrArg (Nat.cast : ℕ → ℝ) hchoose_nat
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hcnk_ne : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'
  rw [hp, Nat.cast_sub (le_of_lt hmn)]
  field_simp [hn_ne, hn1_ne, hcnk_ne]
  linear_combination ((n : ℝ) - (m : ℝ)) * hchoose_real

private lemma binomial_ratio_real {k j : ℕ} (hjk : j < k) (p : unitInterval) :
    (p : ℝ) * ((k : ℝ) - (j : ℝ)) * (binomial k p).real {j} =
      (1 - (p : ℝ)) * ((j + 1 : ℕ) : ℝ) * (binomial k p).real {j + 1} := by
  rw [binomial_real_singleton, binomial_real_singleton,
    show k - j = (k - (j + 1)) + 1 by omega, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
  linear_combination -((p : ℝ) ^ j * (p : ℝ) * (1 - (p : ℝ)) ^ (k - (j + 1)) * (1 - (p : ℝ))) *
    choose_succ_mul_real k j

private lemma binomial_real_singleton_pos {k j : ℕ} (hjk : j ≤ k) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < (binomial k p).real {j} := by
  rw [binomial_real_singleton]
  have : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hch : 0 < (k.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjk)
  positivity

private noncomputable def binomialSteinSol (k : ℕ) (p : unitInterval) (A : Finset ℕ)
    (j : ℕ) : ℝ :=
  if j = 0 ∨ k < j then 0
  else
    let νA : ℝ := ∑ r ∈ Finset.range (k + 1),
      (if r ∈ A then (1 : ℝ) else 0) * (binomial k p).real {r}
    (∑ r ∈ Finset.range j, ((if r ∈ A then (1 : ℝ) else 0) - νA) * (binomial k p).real {r}) /
      ((1 - (p : ℝ)) * (j : ℝ) * (binomial k p).real {j})

private lemma binomialSteinSol_mul_denom {k j : ℕ} (hjk : j ≤ k) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (A : Finset ℕ) :
    (1 - (p : ℝ)) * (j : ℝ) * (binomial k p).real {j} * binomialSteinSol k p A j =
      ∑ r ∈ Finset.range j,
        ((if r ∈ A then (1 : ℝ) else 0) -
          ∑ s ∈ Finset.range (k + 1), (if s ∈ A then (1 : ℝ) else 0) * (binomial k p).real {s}) *
          (binomial k p).real {r} := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [binomialSteinSol]
  · rw [binomialSteinSol, ite_eq_right (by omega : ¬ (j = 0 ∨ k < j))]
    have : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
    have hb_pos : 0 < (binomial k p).real {j} := binomial_real_singleton_pos hjk hp0 hp1
    exact mul_div_cancel₀ _ (by positivity)

private lemma binomialSteinSol_equation {k j : ℕ} (hjk : j ≤ k) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (A : Finset ℕ) :
    (p : ℝ) * ((k : ℝ) - (j : ℝ)) * binomialSteinSol k p A (j + 1) -
        (1 - (p : ℝ)) * (j : ℝ) * binomialSteinSol k p A j =
      (if j ∈ A then (1 : ℝ) else 0) -
        ∑ s ∈ Finset.range (k + 1), (if s ∈ A then (1 : ℝ) else 0) * (binomial k p).real {s} := by
  let b : ℕ → ℝ := fun r ↦ (binomial k p).real {r}
  let indA : ℕ → ℝ := fun r ↦ if r ∈ A then 1 else 0
  let νA : ℝ := ∑ s ∈ Finset.range (k + 1), indA s * b s
  have hb_pos : 0 < b j := binomial_real_singleton_pos hjk hp0 hp1
  suffices hmul :
      ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * binomialSteinSol k p A (j + 1) -
          (1 - (p : ℝ)) * (j : ℝ) * binomialSteinSol k p A j) * b j =
        (indA j - νA) * b j from
    mul_right_cancel₀ hb_pos.ne' hmul
  rcases eq_or_lt_of_le hjk with hjk_eq | hlt
  · subst j
    have htot : ∑ r ∈ Finset.range (k + 1), (indA r - νA) * b r = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ r ∈ Finset.range (k + 1), b r = 1 from sum_binomial_real_range k p]
      ring
    have hsplit := Finset.sum_range_succ (fun r ↦ (indA r - νA) * b r) k
    have hgj : (1 - (p : ℝ)) * (k : ℝ) * b k * binomialSteinSol k p A k =
        ∑ r ∈ Finset.range k, (indA r - νA) * b r :=
      binomialSteinSol_mul_denom (le_refl k) hp0 hp1 A
    have hsucc : binomialSteinSol k p A (k + 1) = 0 := by
      rw [binomialSteinSol, ite_eq_left (Or.inr (Nat.lt_succ_self k))]
    rw [hsucc]
    linarith
  · have hgj : (1 - (p : ℝ)) * (j : ℝ) * b j * binomialSteinSol k p A j =
        ∑ r ∈ Finset.range j, (indA r - νA) * b r :=
      binomialSteinSol_mul_denom hjk hp0 hp1 A
    have hgj1 : (p : ℝ) * ((k : ℝ) - (j : ℝ)) * b j * binomialSteinSol k p A (j + 1) =
        ∑ r ∈ Finset.range (j + 1), (indA r - νA) * b r := by
      rw [binomial_ratio_real hlt p]
      exact binomialSteinSol_mul_denom (Nat.succ_le_of_lt hlt) hp0 hp1 A
    have hsplit := Finset.sum_range_succ (fun r ↦ (indA r - νA) * b r) j
    linarith

private lemma binomial_tail_ineq_left {k j : ℕ} (hjk : j < k) (p : unitInterval) :
    (1 - (p : ℝ)) * (j : ℝ) * ∑ r ∈ Finset.Icc (j + 1) k, (binomial k p).real {r} ≤
      (p : ℝ) * ((k : ℝ) - (j : ℝ)) *
        (1 - ∑ r ∈ Finset.range j, (binomial k p).real {r}) := by
  let b : ℕ → ℝ := fun r ↦ (binomial k p).real {r}
  have h1sub : 1 - ∑ r ∈ Finset.range j, b r = ∑ r ∈ Finset.Icc j k, b r := by
    have htot := sum_binomial_real_range k p
    rw [sum_range_split_Icc b (by omega : j ≤ k + 1)] at htot
    linarith
  have hsub_ico : ∑ r ∈ Finset.Ico j k, b r ≤ ∑ r ∈ Finset.Icc j k, b r :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega)
      (fun _ _ _ ↦ measureReal_nonneg)
  have hp_nn : 0 ≤ (p : ℝ) := p.property.1
  have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  have hkj_nn : 0 ≤ (k : ℝ) - (j : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt hjk))
  calc
    (1 - (p : ℝ)) * (j : ℝ) * ∑ r ∈ Finset.Icc (j + 1) k, b r
        = ∑ r ∈ Finset.Ico j k, (1 - (p : ℝ)) * (j : ℝ) * b (r + 1) := by
          rw [sum_Icc_succ_eq_sum_Ico, Finset.mul_sum]
    _ ≤ ∑ r ∈ Finset.Ico j k, (1 - (p : ℝ)) * ((r + 1 : ℕ) : ℝ) * b (r + 1) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hle : (j : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
            have := (Finset.mem_Ico.mp hr).1; exact_mod_cast (by omega : j ≤ r + 1)
          have : 0 ≤ b (r + 1) := measureReal_nonneg
          gcongr
    _ = ∑ r ∈ Finset.Ico j k, (p : ℝ) * ((k : ℝ) - (r : ℝ)) * b r :=
          Finset.sum_congr rfl fun r hr ↦ (binomial_ratio_real (Finset.mem_Ico.mp hr).2 p).symm
    _ ≤ ∑ r ∈ Finset.Ico j k, (p : ℝ) * ((k : ℝ) - (j : ℝ)) * b r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hjr : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hr).1
          have : 0 ≤ b r := measureReal_nonneg
          gcongr
    _ = (p : ℝ) * ((k : ℝ) - (j : ℝ)) * ∑ r ∈ Finset.Ico j k, b r := (Finset.mul_sum ..).symm
    _ ≤ (p : ℝ) * ((k : ℝ) - (j : ℝ)) * (1 - ∑ r ∈ Finset.range j, b r) := by
          rw [h1sub]; gcongr

private lemma binomial_tail_ineq_right {k j : ℕ} (hjk : j < k) (p : unitInterval) :
    (p : ℝ) * ((k : ℝ) - (j : ℝ)) * ∑ r ∈ Finset.range j, (binomial k p).real {r} ≤
      (1 - (p : ℝ)) * (j : ℝ) *
        (1 - ∑ r ∈ Finset.Icc (j + 1) k, (binomial k p).real {r}) := by
  let b : ℕ → ℝ := fun r ↦ (binomial k p).real {r}
  have h1sub : 1 - ∑ r ∈ Finset.Icc (j + 1) k, b r = ∑ r ∈ Finset.range (j + 1), b r := by
    have htot := sum_binomial_real_range k p
    rw [sum_range_split_Icc b (by omega : j + 1 ≤ k + 1)] at htot
    linarith
  have hdrop0 : ∑ r ∈ Finset.range j, b (r + 1) ≤ ∑ r ∈ Finset.range (j + 1), b r := by
    rw [Finset.sum_range_succ']; linarith [show 0 ≤ b 0 from measureReal_nonneg]
  have hp_nn : 0 ≤ (p : ℝ) := p.property.1
  have hq_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  calc
    (p : ℝ) * ((k : ℝ) - (j : ℝ)) * ∑ r ∈ Finset.range j, b r
        = ∑ r ∈ Finset.range j, (p : ℝ) * ((k : ℝ) - (j : ℝ)) * b r := Finset.mul_sum ..
    _ ≤ ∑ r ∈ Finset.range j, (p : ℝ) * ((k : ℝ) - (r : ℝ)) * b r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrj : (r : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hr))
          have : 0 ≤ b r := measureReal_nonneg
          gcongr
    _ = ∑ r ∈ Finset.range j, (1 - (p : ℝ)) * ((r + 1 : ℕ) : ℝ) * b (r + 1) :=
          Finset.sum_congr rfl fun r hr ↦
            binomial_ratio_real (lt_trans (Finset.mem_range.mp hr) hjk) p
    _ ≤ ∑ r ∈ Finset.range j, (1 - (p : ℝ)) * (j : ℝ) * b (r + 1) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hle : ((r + 1 : ℕ) : ℝ) ≤ (j : ℝ) :=
            Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
          have : 0 ≤ b (r + 1) := measureReal_nonneg
          gcongr
    _ = (1 - (p : ℝ)) * (j : ℝ) * ∑ r ∈ Finset.range j, b (r + 1) := (Finset.mul_sum ..).symm
    _ ≤ (1 - (p : ℝ)) * (j : ℝ) * (1 - ∑ r ∈ Finset.Icc (j + 1) k, b r) := by
          rw [h1sub]; gcongr

private lemma binomial_stein_coeff_bound {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (∑ r ∈ Finset.range j, (binomial k p).real {r}) / ((1 - (p : ℝ)) * (j : ℝ)) +
        (∑ r ∈ Finset.Icc (j + 1) k, (binomial k p).real {r}) / ((p : ℝ) * ((k : ℝ) - (j : ℝ))) ≤
      1 / ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  let b : ℕ → ℝ := fun r ↦ (binomial k p).real {r}
  let b' : ℕ → ℝ := fun s ↦ (binomial (k + 1) p).real {s}
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkj_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjk)
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hleft :
      ((k : ℝ) / (j : ℝ)) * (p : ℝ) * ∑ r ∈ Finset.range j, b r ≤
        ∑ s ∈ Finset.Icc 1 j, b' s := by
    rw [show ∑ s ∈ Finset.Icc 1 j, b' s = ∑ r ∈ Finset.range j, b' (r + 1) by
      rw [sum_Icc_succ_eq_sum_Ico b' 0 j, Nat.Ico_zero_eq_range], Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hchoose : ((k + 1 : ℕ) : ℝ) * (k.choose r : ℝ) =
        ((k + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k r
    have hrel : ((k + 1 : ℕ) : ℝ) * (p : ℝ) * b r = ((r + 1 : ℕ) : ℝ) * b' (r + 1) := by
      simp only [b, b', binomial_real_singleton, Nat.succ_sub_succ_eq_sub, pow_succ]
      linear_combination ((p : ℝ) ^ r * (p : ℝ) * (1 - (p : ℝ)) ^ (k - r)) * hchoose
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (j : ℝ) :=
      Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
    have hpb_nn : 0 ≤ (p : ℝ) * b r := mul_nonneg p.property.1 measureReal_nonneg
    have hb'_nn : 0 ≤ b' (r + 1) := measureReal_nonneg
    have hstep : (k : ℝ) * (p : ℝ) * b r ≤ b' (r + 1) * (j : ℝ) := by
      calc
        (k : ℝ) * (p : ℝ) * b r ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) * b r := by nlinarith
        _ = ((r + 1 : ℕ) : ℝ) * b' (r + 1) := hrel
        _ ≤ b' (r + 1) * (j : ℝ) := by nlinarith
    simpa [div_mul_eq_mul_div, mul_assoc] using (div_le_iff₀ hj_pos).mpr hstep
  have hright :
      ((k : ℝ) / ((k : ℝ) - (j : ℝ))) * (1 - (p : ℝ)) * ∑ r ∈ Finset.Icc (j + 1) k, b r ≤
        ∑ s ∈ Finset.Icc (j + 1) k, b' s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_mem := Finset.mem_Icc.mp hr
    have hsub : k + 1 - r = (k - r) + 1 := by omega
    have hchoose : (k.choose r : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((k + 1).choose r : ℝ) * ((k - r + 1 : ℕ) : ℝ) := by
      have := Nat.choose_mul_succ_eq k r
      rw [hsub] at this; exact_mod_cast this
    have hrel : ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) * b r =
        ((k - r + 1 : ℕ) : ℝ) * b' r := by
      simp only [b, b', binomial_real_singleton, hsub, pow_succ]
      linear_combination ((p : ℝ) ^ r * ((1 - (p : ℝ)) ^ (k - r) * (1 - (p : ℝ)))) * hchoose
    have hsub_le : ((k - r + 1 : ℕ) : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
      rw [← hsub, Nat.cast_sub (by omega : r ≤ k + 1)]
      have : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr_mem.1
      push_cast; linarith
    have hqb_nn : 0 ≤ (1 - (p : ℝ)) * b r := mul_nonneg hq_pos.le measureReal_nonneg
    have hb'_nn : 0 ≤ b' r := measureReal_nonneg
    have hstep : (k : ℝ) * (1 - (p : ℝ)) * b r ≤ b' r * ((k : ℝ) - (j : ℝ)) := by
      calc
        (k : ℝ) * (1 - (p : ℝ)) * b r ≤ ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) * b r := by nlinarith
        _ = ((k - r + 1 : ℕ) : ℝ) * b' r := hrel
        _ ≤ b' r * ((k : ℝ) - (j : ℝ)) := by nlinarith
    simpa [div_mul_eq_mul_div, mul_assoc] using (div_le_iff₀ hkj_pos).mpr hstep
  have hsum_b' : (∑ s ∈ Finset.Icc 1 j, b' s) + (∑ s ∈ Finset.Icc (j + 1) k, b' s) ≤ 1 := by
    have hdisj : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) k) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← Finset.sum_union hdisj, ← sum_binomial_real_range (k + 1) p]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs ↦ by simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega)
      (fun _ _ _ ↦ measureReal_nonneg)
  have hprod_pos : 0 < (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by positivity
  rw [le_div_iff₀ hprod_pos]
  have hident :
      ((∑ r ∈ Finset.range j, b r) / ((1 - (p : ℝ)) * (j : ℝ)) +
          (∑ r ∈ Finset.Icc (j + 1) k, b r) / ((p : ℝ) * ((k : ℝ) - (j : ℝ)))) *
        ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ))) =
      ((k : ℝ) / (j : ℝ)) * (p : ℝ) * ∑ r ∈ Finset.range j, b r +
        ((k : ℝ) / ((k : ℝ) - (j : ℝ))) * (1 - (p : ℝ)) * ∑ r ∈ Finset.Icc (j + 1) k, b r := by
    field_simp [hp0.ne', hq_pos.ne', hj_pos.ne', hkj_pos.ne']
  rw [hident]
  linarith

private lemma abs_binomialSteinSol_succ_sub_le {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (A : Finset ℕ) :
    |binomialSteinSol k p A (j + 1) - binomialSteinSol k p A j| ≤
      1 / ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  let b : ℕ → ℝ := fun r ↦ (binomial k p).real {r}
  let indA : ℕ → ℝ := fun r ↦ if r ∈ A then 1 else 0
  let F_lt : ℝ := ∑ r ∈ Finset.range j, b r
  let F_gt : ℝ := ∑ r ∈ Finset.Icc (j + 1) k, b r
  let S_lt : ℝ := ∑ r ∈ Finset.range j, indA r * b r
  let S_eq : ℝ := indA j * b j
  let S_gt : ℝ := ∑ r ∈ Finset.Icc (j + 1) k, indA r * b r
  let νA : ℝ := ∑ r ∈ Finset.range (k + 1), indA r * b r
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkj_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjk)
  have hb_pos : 0 < b j := binomial_real_singleton_pos (le_of_lt hjk) hp0 hp1
  have hF_sum : F_lt + b j + F_gt = 1 := by
    have htot := sum_binomial_real_range k p
    rw [sum_range_split_Icc b (by omega : j + 1 ≤ k + 1), Finset.sum_range_succ] at htot
    exact htot
  have hν_sum : νA = S_lt + S_eq + S_gt := by
    dsimp only [νA]
    rw [sum_range_split_Icc (fun r ↦ indA r * b r) (by omega : j + 1 ≤ k + 1),
      Finset.sum_range_succ]
  have hgj_eq : binomialSteinSol k p A j =
      (S_lt - νA * F_lt) / ((1 - (p : ℝ)) * (j : ℝ) * b j) := by
    have h := binomialSteinSol_mul_denom (le_of_lt hjk) hp0 hp1 A
    have hnum : ∑ r ∈ Finset.range j, (indA r - νA) * b r = S_lt - νA * F_lt := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, S_lt, F_lt]
    rw [eq_div_iff (by positivity)]; linarith [h, hnum]
  have hgj1_eq : binomialSteinSol k p A (j + 1) =
      (-S_gt + νA * F_gt) / ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * b j) := by
    have h : (p : ℝ) * ((k : ℝ) - (j : ℝ)) * b j * binomialSteinSol k p A (j + 1) =
        ∑ r ∈ Finset.range (j + 1), (indA r - νA) * b r := by
      rw [binomial_ratio_real hjk p]
      exact binomialSteinSol_mul_denom (Nat.succ_le_of_lt hjk) hp0 hp1 A
    have htot : ∑ r ∈ Finset.range (k + 1), (indA r - νA) * b r = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ r ∈ Finset.range (k + 1), b r = 1 from sum_binomial_real_range k p]
      ring
    have hsplit := sum_range_split_Icc (fun r ↦ (indA r - νA) * b r) (by omega : j + 1 ≤ k + 1)
    have htail : ∑ r ∈ Finset.Icc (j + 1) k, (indA r - νA) * b r = S_gt - νA * F_gt := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, S_gt, F_gt]
    rw [eq_div_iff (by positivity)]; linarith
  let α : ℝ := 1 / ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * b j)
  let β : ℝ := 1 / ((1 - (p : ℝ)) * (j : ℝ) * b j)
  let c_eq : ℝ := α * F_gt + β * F_lt
  let c_lt : ℝ := α * F_gt - β * (1 - F_lt)
  let c_gt : ℝ := β * F_lt - α * (1 - F_gt)
  have hdiff : binomialSteinSol k p A (j + 1) - binomialSteinSol k p A j =
      S_eq * c_eq + S_lt * c_lt + S_gt * c_gt := by
    rw [hgj1_eq, hgj_eq, hν_sum]; dsimp only [α, β, c_eq, c_lt, c_gt]; ring
  have hc_eq_nn : 0 ≤ c_eq := by
    have hF_lt_nn : 0 ≤ F_lt := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hF_gt_nn : 0 ≤ F_gt := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
    have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
    nlinarith
  have hc_lt_np : c_lt ≤ 0 := by
    have hineq := binomial_tail_ineq_left hjk p
    dsimp only [c_lt, α, β]
    rw [sub_nonpos, one_div_mul_eq_div, one_div_mul_eq_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hc_gt_np : c_gt ≤ 0 := by
    have hineq := binomial_tail_ineq_right hjk p
    dsimp only [c_gt, α, β]
    rw [sub_nonpos, one_div_mul_eq_div, one_div_mul_eq_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hS_bounds (s : Finset ℕ) :
      0 ≤ ∑ r ∈ s, indA r * b r ∧ ∑ r ∈ s, indA r * b r ≤ ∑ r ∈ s, b r :=
    ⟨Finset.sum_nonneg fun r _ ↦ mul_nonneg (by dsimp only [indA]; split_ifs <;> norm_num)
        measureReal_nonneg,
      Finset.sum_le_sum fun r _ ↦ by
        dsimp only [indA]; split_ifs
        · linarith
        · rw [zero_mul]; exact measureReal_nonneg⟩
  have hS_lt := hS_bounds (Finset.range j)
  have hS_gt := hS_bounds (Finset.Icc (j + 1) k)
  have hS_eq : 0 ≤ S_eq ∧ S_eq ≤ b j := by
    dsimp only [S_eq, indA]; split_ifs <;> constructor <;> linarith [hb_pos]
  have hupper : binomialSteinSol k p A (j + 1) - binomialSteinSol k p A j ≤ b j * c_eq := by
    rw [hdiff]; nlinarith
  have hlower : -(b j * c_eq) ≤ binomialSteinSol k p A (j + 1) - binomialSteinSol k p A j := by
    have hident : F_lt * c_lt + F_gt * c_gt = -(b j * c_eq) := by
      dsimp only [c_eq, c_lt, c_gt]
      linear_combination (α * F_gt + β * F_lt) * hF_sum
    rw [hdiff]; nlinarith
  have habs_le : |binomialSteinSol k p A (j + 1) - binomialSteinSol k p A j| ≤ b j * c_eq :=
    abs_le.mpr ⟨hlower, hupper⟩
  have hceq_eq : b j * c_eq =
      F_lt / ((1 - (p : ℝ)) * (j : ℝ)) + F_gt / ((p : ℝ) * ((k : ℝ) - (j : ℝ))) := by
    dsimp only [c_eq, α, β]
    field_simp [hb_pos.ne', hp0.ne', hq_pos.ne', hj_pos.ne', hkj_pos.ne']
    ring
  rw [hceq_eq] at habs_le
  exact habs_le.trans (binomial_stein_coeff_bound hj1 hjk hp0 hp1)

private lemma abs_hypergeometric_sub_binomial_finset_le {n m k : ℕ}
    (hm0 : 0 < m) (hmn : m < n) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) (A : Finset ℕ) :
    |(∑ j ∈ Finset.range (k + 1),
          (TauCeti.Probability.hypergeometricMeasure n m k).real {j} *
            (if j ∈ A then (1 : ℝ) else 0)) -
        (∑ j ∈ Finset.range (k + 1),
          (binomial k p).real {j} * (if j ∈ A then (1 : ℝ) else 0))| ≤
      ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
  let h : ℕ → ℝ := fun j ↦ (TauCeti.Probability.hypergeometricMeasure n m k).real {j}
  let b : ℕ → ℝ := fun j ↦ (binomial k p).real {j}
  let indA : ℕ → ℝ := fun j ↦ if j ∈ A then 1 else 0
  let νA : ℝ := ∑ r ∈ Finset.range (k + 1), indA r * b r
  have hp0 : 0 < (p : ℝ) := by
    rw [hp]; exact div_pos (Nat.cast_pos.mpr hm0) (Nat.cast_pos.mpr (by omega))
  have hp1 : (p : ℝ) < 1 := by
    rw [hp, div_lt_one (Nat.cast_pos.mpr (by omega : 0 < n))]; exact Nat.cast_lt.mpr hmn
  have : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_eq :
      (∑ j ∈ Finset.range (k + 1), h j * indA j) - (∑ j ∈ Finset.range (k + 1), b j * indA j) =
        (1 / (n : ℝ)) * ∑ j ∈ Finset.range (k + 1),
          h j * ((j : ℝ) * ((k : ℝ) - (j : ℝ))) *
            (binomialSteinSol k p A (j + 1) - binomialSteinSol k p A j) := by
    rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (b j) (indA j),
      ← hypergeometric_pearson_identity (le_of_lt hmn) hkn (by omega : 1 ≤ n) p hp]
    calc
      (∑ j ∈ Finset.range (k + 1), h j * indA j) - νA
          = (∑ j ∈ Finset.range (k + 1), h j * indA j) -
              (∑ j ∈ Finset.range (k + 1), h j) * νA := by
            rw [sum_hypergeometric_real_range (le_of_lt hmn) hkn, one_mul]
      _ = ∑ j ∈ Finset.range (k + 1), h j * (indA j - νA) := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ j ∈ Finset.range (k + 1),
            h j * ((p : ℝ) * ((k : ℝ) - (j : ℝ)) * binomialSteinSol k p A (j + 1) -
              (1 - (p : ℝ)) * (j : ℝ) * binomialSteinSol k p A j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [binomialSteinSol_equation (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
                hp0 hp1 A]
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  have hC_pos : 0 < (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by positivity
  calc
    (1 / (n : ℝ)) *
        |∑ j ∈ Finset.range (k + 1),
          h j * ((j : ℝ) * ((k : ℝ) - (j : ℝ))) *
            (binomialSteinSol k p A (j + 1) - binomialSteinSol k p A j)|
        ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.range (k + 1),
            |h j * ((j : ℝ) * ((k : ℝ) - (j : ℝ))) *
              (binomialSteinSol k p A (j + 1) - binomialSteinSol k p A j)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.range (k + 1),
          h j * ((j : ℝ) * ((k : ℝ) - (j : ℝ))) * (1 / ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hw_nn : 0 ≤ h j * ((j : ℝ) * ((k : ℝ) - (j : ℝ))) :=
            mul_nonneg measureReal_nonneg
              (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr (Nat.cast_le.mpr hjk)))
          rw [abs_mul, abs_of_nonneg hw_nn]
          rcases eq_or_ne j 0 with rfl | hj0
          · simp
          · rcases eq_or_lt_of_le hjk with hjk_eq | hlt
            · subst hjk_eq; simp
            · exact mul_le_mul_of_nonneg_left
                (abs_binomialSteinSol_succ_sub_le (Nat.pos_of_ne_zero hj0) hlt hp0 hp1 A) hw_nn
    _ = ((1 / (n : ℝ)) * ∑ j ∈ Finset.range (k + 1),
            h j * ((j : ℝ) * ((k : ℝ) - (j : ℝ)))) *
          (1 / ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
          rw [← Finset.sum_mul, ← mul_assoc]
    _ = ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (((k : ℝ) - 1) / ((n : ℝ) - 1))) *
          (1 / ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
          rw [hypergeometric_second_factorial_moment hm0 hmn hk2 hkn p hp]
    _ = ((k : ℝ) - 1) / ((n : ℝ) - 1) := by field_simp [hC_pos.ne']

/-- **Ehm–Künsch total variation bound between hypergeometric and binomial laws**: under Mathlib's
`ℓ¹` normalization (`tvDist μ ν = ∑' j, |μ.real {j} - ν.real {j}|`), for all `1 ≤ k ≤ n`,
`m ≤ n`, `2 ≤ n`, and `p = m / n`,
`tvDist (hypergeometricMeasure n m k) (binomial k p) ≤ 2 * (k - 1) / (n - 1)`. -/
theorem tvDist_hypergeometricMeasure_binomial_le
    {n m k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hmn : m ≤ n) (hn : 2 ≤ n)
    (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) ≤
      2 * ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
  have hrhs_nn : 0 ≤ 2 * ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by linarith)
  rcases eq_or_ne m 0 with rfl | hm0
  · have hp0 : p = 0 := Subtype.ext (by simp [hp])
    subst hp0
    rw [TauCeti.Probability.hypergeometricMeasure_zero_marked hkn, binomial_zero_eq_dirac,
      tvDist_self]
    exact hrhs_nn
  rcases eq_or_lt_of_le hmn with hmn_eq | hmn_lt
  · subst m
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    have hp1 : p = 1 := Subtype.ext (by simp [hp, div_self hn_ne])
    subst hp1
    rw [TauCeti.Probability.hypergeometricMeasure_full_marked hkn, binomial_one_eq_dirac,
      tvDist_self]
    exact hrhs_nn
  rcases eq_or_lt_of_le hk1 with hk1_eq | hk2
  · subst hk1_eq
    rw [hypergeometricMeasure_one_eq_binomial hmn (by omega) p hp, tvDist_self]
    exact hrhs_nn
  let h : ℕ → ℝ := fun j ↦ (TauCeti.Probability.hypergeometricMeasure n m k).real {j}
  let b : ℕ → ℝ := fun j ↦ (binomial k p).real {j}
  let A : Finset ℕ := (Finset.range (k + 1)).filter fun j ↦ b j ≤ h j
  let B : Finset ℕ := (Finset.range (k + 1)).filter fun j ↦ ¬ b j ≤ h j
  have hsum_abs :
      ∑ j ∈ Finset.range (k + 1), |h j - b j| =
        2 * ((∑ j ∈ Finset.range (k + 1), h j * (if j ∈ A then (1 : ℝ) else 0)) -
          (∑ j ∈ Finset.range (k + 1), b j * (if j ∈ A then (1 : ℝ) else 0))) := by
    have hsplit : ∑ j ∈ Finset.range (k + 1), |h j - b j| =
        (∑ j ∈ A, |h j - b j|) + (∑ j ∈ B, |h j - b j|) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun j ↦ b j ≤ h j) _).symm
    have hA : ∑ j ∈ A, |h j - b j| = ∑ j ∈ A, (h j - b j) :=
      Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2)
    have hB : ∑ j ∈ B, |h j - b j| = -(∑ j ∈ B, (h j - b j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦
        abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hj).2))
    have hzero : (∑ j ∈ A, (h j - b j)) + (∑ j ∈ B, (h j - b j)) = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_sub_distrib,
        sum_hypergeometric_real_range hmn hkn, sum_binomial_real_range, sub_self]
    have hind (f : ℕ → ℝ) :
        ∑ j ∈ Finset.range (k + 1), f j * (if j ∈ A then (1 : ℝ) else 0) = ∑ j ∈ A, f j := by
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      congr 1; ext j; simp [A]
    rw [hsplit, hA, hB, hind h, hind b]
    rw [Finset.sum_sub_distrib] at hzero ⊢
    linarith
  rw [tvDist_hypergeometric_binomial_eq_sum_range hmn hkn p, hsum_abs]
  have hle := (le_abs_self _).trans
    (abs_hypergeometric_sub_binomial_finset_le (Nat.pos_of_ne_zero hm0) hmn_lt hk2 hkn p hp A)
  calc
    2 * ((∑ j ∈ Finset.range (k + 1), h j * (if j ∈ A then (1 : ℝ) else 0)) -
        (∑ j ∈ Finset.range (k + 1), b j * (if j ∈ A then (1 : ℝ) else 0)))
        ≤ 2 * (((k : ℝ) - 1) / ((n : ℝ) - 1)) := by linarith
    _ = 2 * ((k : ℝ) - 1) / ((n : ℝ) - 1) := by ring

end EhmSteinTotalVariation

/-! ### Sub-Gaussian MGF and additive Hoeffding bounds -/

section AdditiveHoeffdingBounds

private lemma mgf_sub_const_eq {ν : Measure ℕ} (c t : ℝ) :
    mgf (fun j : ℕ ↦ (j : ℝ) - c) ν t =
      Real.exp (-(t * c)) * mgf id (ν.map (Nat.cast : ℕ → ℝ)) t := by
  rw [mgf_id_map Measurable.of_discrete.aemeasurable, mgf, mgf, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun j ↦ ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private lemma measureReal_abs_sub_ge_le_two_mul_exp {ν : Measure ℕ}
    {k : ℕ} {μ_val η : ℝ} (hη : 0 ≤ η)
    (hsub : HasSubgaussianMGF (fun j : ℕ ↦ (j : ℝ) - μ_val) ((k : ℝ≥0) / 4) ν) :
    ν.real {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - μ_val|} ≤ 2 * Real.exp (-2 * (k : ℝ) * η ^ 2) := by
  have hε : 0 ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη
  have hset : {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - μ_val|} =
      {j : ℕ | (k : ℝ) * η ≤ (j : ℝ) - μ_val} ∪
        {j : ℕ | (k : ℝ) * η ≤ -((j : ℝ) - μ_val)} := by
    ext j; simp [le_abs]
  have hexp_eq : -((k : ℝ) * η) ^ 2 / (2 * (((k : ℝ≥0) / 4 : ℝ≥0) : ℝ)) =
      -2 * (k : ℝ) * η ^ 2 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat]
      field_simp [hk_ne]; ring
  have hpos := hsub.measure_ge_le hε
  have hneg := hsub.neg.measure_ge_le hε
  rw [hexp_eq] at hpos hneg
  rw [hset]
  calc
    ν.real ({j : ℕ | (k : ℝ) * η ≤ (j : ℝ) - μ_val} ∪
          {j : ℕ | (k : ℝ) * η ≤ -((j : ℝ) - μ_val)})
        ≤ ν.real {j : ℕ | (k : ℝ) * η ≤ (j : ℝ) - μ_val} +
            ν.real {j : ℕ | (k : ℝ) * η ≤ -((j : ℝ) - μ_val)} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (k : ℝ) * η ^ 2) + Real.exp (-2 * (k : ℝ) * η ^ 2) :=
          add_le_add hpos hneg
    _ = 2 * Real.exp (-2 * (k : ℝ) * η ^ 2) := by ring

/-- **Sub-Gaussian MGF bound for the binomial distribution**: for all `k : ℕ` and
`p : unitInterval`, the centered binomial count `j ↦ (j : ℝ) - k * p` has a sub-Gaussian
moment-generating function with variance proxy `k / 4` under `binomial k p`. -/
theorem hasSubgaussianMGF_binomial (k : ℕ) (p : unitInterval) :
    HasSubgaussianMGF (fun j : ℕ ↦ (j : ℝ) - (k : ℝ) * (p : ℝ)) ((k : ℝ≥0) / 4) (binomial k p) where
  integrable_exp_mul _ := integrable_binomial _
  mgf_le t := by
    have h1_ae : ∀ᵐ (j : ℕ) ∂binomial 1 p, (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial 1 p))] with j hj
      exact ⟨Nat.cast_nonneg j, by exact_mod_cast hj⟩
    have h1_sub := hasSubgaussianMGF_of_mem_Icc (μ := binomial 1 p)
      (X := fun j : ℕ ↦ (j : ℝ)) (a := 0) (b := 1) Measurable.of_discrete.aemeasurable h1_ae
    have h1_mean : ∫ j : ℕ, (j : ℝ) ∂binomial 1 p = (p : ℝ) := by
      have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, 1, p) (binomial 1 p) :=
        ⟨Measurable.of_discrete.aemeasurable, rfl⟩
      simpa using integral_of_hasLaw_binomial hcast
    have h1_mgf := h1_sub.mgf_le t
    rw [h1_mean, mgf_sub_const_eq, TauCeti.Probability.mgf_id_map_cast_binomial, pow_one] at h1_mgf
    have hbase_le :
        Real.exp (-(t * (p : ℝ))) * (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ≤
          Real.exp ((1 / 4 : ℝ) * t ^ 2 / 2) := by
      refine h1_mgf.trans_eq ?_
      congr 1; norm_num
    have hbase_nn : 0 ≤ Real.exp (-(t * (p : ℝ))) * (1 - (p : ℝ) + (p : ℝ) * Real.exp t) := by
      have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
      have hp_nn : 0 ≤ (p : ℝ) := p.property.1
      positivity
    rw [mgf_sub_const_eq, TauCeti.Probability.mgf_id_map_cast_binomial]
    calc
      Real.exp (-(t * ((k : ℝ) * (p : ℝ)))) * (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ k
          = (Real.exp (-(t * (p : ℝ))) * (1 - (p : ℝ) + (p : ℝ) * Real.exp t)) ^ k := by
            rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
      _ ≤ (Real.exp ((1 / 4 : ℝ) * t ^ 2 / 2)) ^ k := pow_le_pow_left₀ hbase_nn hbase_le k
      _ = Real.exp ((((k : ℝ≥0) / 4 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
            rw [← Real.exp_natCast_mul]; congr 1
            simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat]; ring

/-- **Two-sided additive Hoeffding bound for the binomial distribution (non-strict event)**: for all
`k : ℕ`, `p : unitInterval`, and `η ≥ 0`,
`(binomial k p).real {j | k * η ≤ |j - k * p|} ≤ 2 * exp (-2 * k * η ^ 2)`. -/
theorem binomial_real_abs_sub_ge_le_exp (k : ℕ) (p : unitInterval) {η : ℝ} (hη : 0 ≤ η) :
    (binomial k p).real {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - (k : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-2 * (k : ℝ) * η ^ 2) :=
  measureReal_abs_sub_ge_le_two_mul_exp hη (hasSubgaussianMGF_binomial k p)

/-- **Two-sided additive Hoeffding bound for the binomial distribution (strict event)**: for all
`k : ℕ`, `p : unitInterval`, and `η ≥ 0`,
`(binomial k p).real {j | k * η < |j - k * p|} ≤ 2 * exp (-2 * k * η ^ 2)`. -/
theorem binomial_real_abs_sub_gt_le_exp (k : ℕ) (p : unitInterval) {η : ℝ} (hη : 0 ≤ η) :
    (binomial k p).real {j : ℕ | (k : ℝ) * η < |(j : ℝ) - (k : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-2 * (k : ℝ) * η ^ 2) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hj ↦ le_of_lt hj)
    (measure_ne_top _ _)).trans (binomial_real_abs_sub_ge_le_exp k p hη)

private lemma choose_div_choose_le_pow {m n r : ℕ} (hmn : m ≤ n) (hrn : r ≤ n) :
    (m.choose r : ℝ) / (n.choose r : ℝ) ≤ ((m : ℝ) / (n : ℝ)) ^ r := by
  induction r with
  | zero => simp
  | succ i ih =>
    rcases lt_or_ge m (i + 1) with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
      positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hc1 : (0 : ℝ) < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hc2 : (0 : ℝ) < (n.choose (i + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrn)
      have hm_rec : (m.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          (m.choose i : ℝ) * ((m - i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m i
      have hn_rec : (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
          (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n i
      have hsplit : (m.choose (i + 1) : ℝ) / (n.choose (i + 1) : ℝ) =
          ((m.choose i : ℝ) / (n.choose i : ℝ)) * (((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, div_eq_div_iff hc2.ne' (mul_pos hc1 hni_pos).ne']
        have : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith [mul_comm (m.choose (i + 1) : ℝ) ((i + 1 : ℕ) : ℝ)]
      have hfac : ((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hni_pos hn_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        nlinarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn, Nat.cast_nonneg (α := ℝ) i]
      rw [hsplit, pow_succ]
      exact mul_le_mul (ih (by omega)) hfac (by positivity) (by positivity)

private lemma sum_hypergeometric_choose_eq {n m k r : ℕ} (hmn : m ≤ n) (hkn : k ≤ n)
    (hrk : r ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
        (TauCeti.Probability.hypergeometricMeasure n m k).real {j} * (j.choose r : ℝ) =
      (k.choose r : ℝ) * ((m.choose r : ℝ) / (n.choose r : ℝ)) := by
  have hsum_nat :
      ∑ j ∈ Finset.range (k + 1), m.choose j * (n - m).choose (k - j) * j.choose r =
        m.choose r * (n - r).choose (k - r) := by
    rcases lt_or_ge m r with hmr | hrm
    · rw [Nat.choose_eq_zero_of_lt hmr, zero_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases lt_or_ge j r with hjr | hrj
      · simp [Nat.choose_eq_zero_of_lt hjr]
      · simp [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hmr hrj)]
    · have hsplit : Finset.range (k + 1) = Finset.range r ∪ Finset.Ico r (k + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range r) (Finset.Ico r (k + 1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ j ∈ Finset.range r, m.choose j * (n - m).choose (k - j) * j.choose r = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
      rw [hzero, zero_add, show Finset.Ico r (k + 1) = Finset.Ico (0 + r) (k - r + 1 + r) by
          congr 1 <;> omega,
        ← Finset.sum_Ico_add' (fun j ↦ m.choose j * (n - m).choose (k - j) * j.choose r)
          0 (k - r + 1) r, Nat.Ico_zero_eq_range]
      calc
        ∑ s ∈ Finset.range (k - r + 1),
            m.choose (s + r) * (n - m).choose (k - (s + r)) * (s + r).choose r
            = ∑ s ∈ Finset.range (k - r + 1),
                m.choose r * ((m - r).choose s * (n - m).choose (k - r - s)) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hcm : m.choose (s + r) * (s + r).choose r =
                  m.choose r * (m - r).choose s := by
                simpa [Nat.add_sub_cancel] using Nat.choose_mul (Nat.le_add_left r s)
              rw [show k - (s + r) = k - r - s by omega]
              calc
                m.choose (s + r) * (n - m).choose (k - r - s) * (s + r).choose r
                    = (m.choose (s + r) * (s + r).choose r) * (n - m).choose (k - r - s) := by ring
                _ = m.choose r * ((m - r).choose s * (n - m).choose (k - r - s)) := by
                      rw [hcm]; ring
        _ = m.choose r * (n - r).choose (k - r) := by
              rw [← Finset.mul_sum,
                ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b ↦ (m - r).choose a * (n - m).choose b) (k - r),
                ← Nat.add_choose_eq, show m - r + (n - m) = n - r by omega]
  have hden_nat : n.choose k * k.choose r = n.choose r * (n - r).choose (k - r) :=
    Nat.choose_mul hrk
  have hcnk : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'
  have hcnr : (n.choose r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (hrk.trans hkn))).ne'
  have hrew :
      ∑ j ∈ Finset.range (k + 1),
          (TauCeti.Probability.hypergeometricMeasure n m k).real {j} * (j.choose r : ℝ) =
        ((∑ j ∈ Finset.range (k + 1),
          m.choose j * (n - m).choose (k - j) * j.choose r : ℕ) : ℝ) / (n.choose k : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hmn j,
      ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    push_cast
    ring
  rw [hrew, hsum_nat, Nat.cast_mul]
  have hden : (n.choose k : ℝ) * (k.choose r : ℝ) =
      (n.choose r : ℝ) * ((n - r).choose (k - r) : ℝ) := by exact_mod_cast hden_nat
  field_simp [hcnk, hcnr]
  linear_combination -(m.choose r : ℝ) * hden

private lemma mgf_hypergeometricMeasure_le_binomial_of_nonneg {n m k : ℕ}
    (hmn : m ≤ n) (hkn : k ≤ n) (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    mgf id ((TauCeti.Probability.hypergeometricMeasure n m k).map (Nat.cast : ℕ → ℝ)) t ≤
      mgf id Bin(ℝ, k, p) t := by
  let u : ℝ := Real.exp t - 1
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.one_le_exp ht)
  rw [TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure hmn t,
    TauCeti.Probability.mgf_id_map_cast_binomial]
  have hexp_expand : ∀ j ∈ Finset.range (k + 1),
      Real.exp (t * (j : ℝ)) = ∑ r ∈ Finset.range (k + 1), (j.choose r : ℝ) * u ^ r := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : Real.exp (t * (j : ℝ)) = (u + 1) ^ j := by
      dsimp only [u]; rw [sub_add_cancel, ← Real.exp_natCast_mul, mul_comm]
    rw [hpow, add_pow]
    have hsub : Finset.range (j + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (Nat.succ_le_succ hjk)
    rw [Finset.sum_subset hsub (fun r _ hr ↦ by
      have hjr : j < r := by rw [Finset.mem_range] at hr; omega
      simp [Nat.choose_eq_zero_of_lt hjr])]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  calc
    ∑ j ∈ Finset.range (k + 1),
        (TauCeti.Probability.hypergeometricWeight n m k j).toReal * Real.exp (t * (j : ℝ))
        = ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k + 1),
            ((TauCeti.Probability.hypergeometricMeasure n m k).real {j} * (j.choose r : ℝ)) *
              u ^ r := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hexp_expand j hj, measureReal_def,
            TauCeti.Probability.hypergeometricMeasure_singleton hmn, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ r ∈ Finset.range (k + 1),
          (∑ j ∈ Finset.range (k + 1),
            (TauCeti.Probability.hypergeometricMeasure n m k).real {j} * (j.choose r : ℝ)) *
            u ^ r := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
    _ ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (p : ℝ) ^ r * u ^ r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [sum_hypergeometric_choose_eq hmn hkn hrk, hp]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (choose_div_choose_le_pow hmn (hrk.trans hkn))
              (Nat.cast_nonneg _)) (pow_nonneg hu r)
    _ = (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ k := by
          have hbase : 1 - (p : ℝ) + (p : ℝ) * Real.exp t = (p : ℝ) * u + 1 := by
            dsimp only [u]; ring
          rw [hbase, add_pow]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, one_pow]; ring

/-- **Hoeffding moment-generating function domination for hypergeometric sampling**: for all
`m ≤ n`, `k ≤ n`, `p = m / n`, and `t : ℝ`, the moment-generating function of
`hypergeometricMeasure n m k` is bounded above by that of `binomial k p`. -/
theorem mgf_id_map_cast_hypergeometricMeasure_le_binomial {n m k : ℕ}
    (hmn : m ≤ n) (hkn : k ≤ n) {p : unitInterval} (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) (t : ℝ) :
    mgf id ((TauCeti.Probability.hypergeometricMeasure n m k).map (Nat.cast : ℕ → ℝ)) t ≤
      mgf id Bin(ℝ, k, p) t := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    rw [TauCeti.Probability.hypergeometricMeasure_zero_sample hmn,
      TauCeti.Probability.mgf_id_map_cast_binomial]
    simp [mgf]
  rcases le_or_gt 0 t with ht | ht
  · exact mgf_hypergeometricMeasure_le_binomial_of_nonneg hmn hkn p hp ht
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    let q : unitInterval := unitInterval.symm p
    have hq : (q : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
      change 1 - (p : ℝ) = _
      rw [hp, Nat.cast_sub hmn, sub_div, div_self hn_ne]
    have hpos := mgf_hypergeometricMeasure_le_binomial_of_nonneg (Nat.sub_le n m) hkn q hq
      (neg_nonneg.mpr ht.le)
    rw [TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure (Nat.sub_le n m),
      TauCeti.Probability.mgf_id_map_cast_binomial] at hpos
    rw [TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure hmn,
      TauCeti.Probability.mgf_id_map_cast_binomial]
    have hreflect :
        ∑ j ∈ Finset.range (k + 1),
            (TauCeti.Probability.hypergeometricWeight n m k j).toReal * Real.exp (t * (j : ℝ)) =
          Real.exp (t * (k : ℝ)) * ∑ i ∈ Finset.range (k + 1),
            (TauCeti.Probability.hypergeometricWeight n (n - m) k i).toReal *
              Real.exp (-t * (i : ℝ)) := by
      rw [← Finset.sum_range_reflect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : k + 1 - 1 - i = k - i := by omega
      have hw : (TauCeti.Probability.hypergeometricWeight n m k (k - i)).toReal =
          (TauCeti.Probability.hypergeometricWeight n (n - m) k i).toReal := by
        rw [← TauCeti.Probability.hypergeometricMeasure_singleton hmn,
          ← TauCeti.Probability.hypergeometricMeasure_singleton (Nat.sub_le n m),
          ← measureReal_def, ← measureReal_def,
          TauCeti.Probability.hypergeometricMeasure_real_singleton hmn,
          TauCeti.Probability.hypergeometricMeasure_real_singleton (Nat.sub_le n m),
          ite_eq_left (Nat.sub_le k i), ite_eq_left hik,
          show n - (n - m) = m by omega, show k - (k - i) = i by omega, mul_comm]
      rw [hsub, hw, Nat.cast_sub hik,
        show Real.exp (t * ((k : ℝ) - (i : ℝ))) =
          Real.exp (t * (k : ℝ)) * Real.exp (-t * (i : ℝ)) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
    rw [hreflect]
    calc
      Real.exp (t * (k : ℝ)) * ∑ i ∈ Finset.range (k + 1),
          (TauCeti.Probability.hypergeometricWeight n (n - m) k i).toReal *
            Real.exp (-t * (i : ℝ))
          ≤ Real.exp (t * (k : ℝ)) * (1 - (q : ℝ) + (q : ℝ) * Real.exp (-t)) ^ k :=
            mul_le_mul_of_nonneg_left hpos (Real.exp_nonneg _)
      _ = (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ k := by
            rw [show Real.exp (t * (k : ℝ)) = (Real.exp t) ^ k by
              rw [← Real.exp_natCast_mul, mul_comm], ← mul_pow]
            congr 1
            change Real.exp t * (1 - (1 - (p : ℝ)) + (1 - (p : ℝ)) * Real.exp (-t)) = _
            have hmul : Real.exp t * Real.exp (-t) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            linear_combination (1 - (p : ℝ)) * hmul

/-- **Sub-Gaussian MGF bound for the hypergeometric distribution**: for all `m ≤ n` and `k ≤ n`,
the centered hypergeometric count `j ↦ (j : ℝ) - k * (m / n)` has a sub-Gaussian moment-generating
function with variance proxy `k / 4` under `TauCeti.Probability.hypergeometricMeasure n m k`. -/
theorem hasSubgaussianMGF_hypergeometricMeasure {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) :
    HasSubgaussianMGF (fun j : ℕ ↦ (j : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))) ((k : ℝ≥0) / 4)
      (TauCeti.Probability.hypergeometricMeasure n m k) where
  integrable_exp_mul _ := TauCeti.Probability.integrable_hypergeometricMeasure _ n m k
  mgf_le t := by
    let p : unitInterval := ⟨(m : ℝ) / (n : ℝ),
      div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      div_le_one_of_le₀ (Nat.cast_le.mpr hmn) (Nat.cast_nonneg n)⟩
    have hbin := (hasSubgaussianMGF_binomial k p).mgf_le t
    have hdom := mgf_id_map_cast_hypergeometricMeasure_le_binomial hmn hkn (p := p) rfl t
    calc
      mgf (fun j : ℕ ↦ (j : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ)))
          (TauCeti.Probability.hypergeometricMeasure n m k) t
          = Real.exp (-(t * ((k : ℝ) * (p : ℝ)))) *
              mgf id ((TauCeti.Probability.hypergeometricMeasure n m k).map (Nat.cast : ℕ → ℝ))
                t := mgf_sub_const_eq _ t
      _ ≤ Real.exp (-(t * ((k : ℝ) * (p : ℝ)))) * mgf id Bin(ℝ, k, p) t :=
            mul_le_mul_of_nonneg_left hdom (Real.exp_nonneg _)
      _ = mgf (fun j : ℕ ↦ (j : ℝ) - (k : ℝ) * (p : ℝ)) (binomial k p) t :=
            (mgf_sub_const_eq _ t).symm
      _ ≤ Real.exp ((((k : ℝ≥0) / 4 : ℝ≥0) : ℝ) * t ^ 2 / 2) := hbin

/-- **Two-sided additive Hoeffding bound for the hypergeometric distribution (non-strict event)**:
for all `m ≤ n`, `k ≤ n`, and `η ≥ 0`,
`(hypergeometricMeasure n m k).real {j | k * η ≤ |j - k * (m / n)|} ≤ 2 * exp (-2 * k * η ^ 2)`. -/
theorem hypergeometricMeasure_real_abs_sub_ge_le_exp
    {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) {η : ℝ} (hη : 0 ≤ η) :
    (TauCeti.Probability.hypergeometricMeasure n m k).real
        {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))|} ≤
      2 * Real.exp (-2 * (k : ℝ) * η ^ 2) :=
  measureReal_abs_sub_ge_le_two_mul_exp hη (hasSubgaussianMGF_hypergeometricMeasure hmn hkn)

/-- **Two-sided additive Hoeffding bound for the hypergeometric distribution (strict event)**:
for all `m ≤ n`, `k ≤ n`, and `η ≥ 0`,
`(hypergeometricMeasure n m k).real {j | k * η < |j - k * (m / n)|} ≤ 2 * exp (-2 * k * η ^ 2)`. -/
theorem hypergeometricMeasure_real_abs_sub_gt_le_exp
    {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) {η : ℝ} (hη : 0 ≤ η) :
    (TauCeti.Probability.hypergeometricMeasure n m k).real
        {j : ℕ | (k : ℝ) * η < |(j : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))|} ≤
      2 * Real.exp (-2 * (k : ℝ) * η ^ 2) := by
  have : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure n m k) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hmn hkn
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hj ↦ le_of_lt hj)
    (measure_ne_top _ _)).trans (hypergeometricMeasure_real_abs_sub_ge_le_exp hmn hkn hη)

end AdditiveHoeffdingBounds

/-! ### Non-vacuity and sharpness witness -/

section Witnesses

/-- **Non-vacuity and sharpness witness for the Ehm–Künsch total variation bound**: at
`n = 4`, `m = 2`, `k = 2`, and `p = 1 / 2`, the hypergeometric masses `(1 / 6, 2 / 3, 1 / 6)` and
binomial masses `(1 / 4, 1 / 2, 1 / 4)` have exact `ℓ¹` total variation distance `1 / 3 > 0`,
bounded above by `2 * (2 - 1) / (4 - 1) = 2 / 3`. -/
private theorem exists_nontrivial_hypergeometric_binomial_tv_witness :
    ∃ (n m k : ℕ) (p : unitInterval),
      1 ≤ k ∧ k ≤ n ∧ m ≤ n ∧ 2 ≤ n ∧ (p : ℝ) = (m : ℝ) / (n : ℝ) ∧
      0 < tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) ∧
      tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) = 1 / 3 ∧
      tvDist (TauCeti.Probability.hypergeometricMeasure n m k) (binomial k p) ≤
        2 * ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (half : ℝ) = (2 : ℝ) / (4 : ℝ) := by norm_num [half]
  have htv :
      tvDist (TauCeti.Probability.hypergeometricMeasure 4 2 2) (binomial 2 half) = 1 / 3 := by
    rw [tvDist_hypergeometric_binomial_eq_sum_range (by omega) (by omega) half,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega : 2 ≤ 4),
      binomial_real_singleton]
    have h42 : Nat.choose 4 2 = 6 := by decide
    norm_num [half, h42]
  refine ⟨4, 2, 2, half, by omega, by omega, by omega, by omega, hp, ?_, htv,
    tvDist_hypergeometricMeasure_binomial_le (by omega) (by omega) (by omega) (by omega) half hp⟩
  rw [htv]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory

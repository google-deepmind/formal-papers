module

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.GeneratingSeries
public import PaperLib.NumberTheory.Additive.BinaryPartition.GeneratingAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Periodic Factor and Ratio Factorization for Divisor-Chain Generating Series

This module develops the exact infinite-product factorization relating `Nat.divisorChainGen` to
`PaperLib.Nat.binaryPartitionGen` and constructs the two-sided multiplicatively `2`-periodic
factor `Nat.divisorChainPeriodicFactor` together with its positivity, continuity, uniform bounds,
and two-sided comparability on `(0, 1]`.

## Main Definitions

* `Nat.divisorChainRatio`: analytic ratio series relating `z ^ 2 * divisorChainGen z` to
  `binaryPartitionGen z`.
* `Nat.divisorChainPeriodicTerm`: the `r`-th summand of the two-sided periodic factor.
* `Nat.divisorChainPeriodicFactor`: two-sided multiplicatively `2`-periodic positive factor on
  `(0, ∞)` capturing the oscillatory leading amplitude of `divisorChainGen (exp (-t))`.

## Main Results

* `Nat.binaryPartitionGen_ne_zero`, `Nat.divisorChainGen_unfold`,
  `Nat.binaryPartitionGen_eq_mul_prod`, `Nat.exists_norm_binaryPartitionGen_sub_one_le`,
  `Nat.summable_norm_divisorChainRatio_term`, and
  `Nat.divisorChainGen_eq_binaryPartitionGen_mul_ratio`: finite unfolding, convergence, and exact
  ratio factorization on `{z : ℂ | ‖z‖ < 1}`.
* `Nat.exists_divisorChainGen_mul_le_rpow_binaryPartitionGen` and
  `Nat.exists_divisorChainTailGen_mul_le`: general parameterized power-saving comparison bounds on
  `(0, 1]` for arbitrary scaling factors `α > 2` (resp. `2 / 3 < c ≤ 1`) and subcritical exponents
  `β`, together with their concrete instantiations `Nat.exists_divisorChainGen_three_mul_le`,
  `Nat.exists_divisorChainTailGen_le_binaryPartitionGen`,
  `Nat.exists_divisorChainTailGen_four_fifths_le`, `Nat.divisorChainTailGen_exp_neg_antitone`, and
  `Nat.exists_one_add_divisorChainTailGen_div_le`.
* `Nat.summable_divisorChainPeriodicTerm`, `Nat.divisorChainPeriodicFactor_two_mul`,
  `Nat.divisorChainPeriodicFactor_pos`, `Nat.continuousOn_divisorChainPeriodicFactor`,
  `Nat.exists_divisorChainPeriodicFactor_bounds`, `Nat.exists_divisorChainPeriodicTerm_neg_tail_le`,
  and `Nat.exists_divisorChainGen_asymp_binaryPartitionGen`: summability, multiplicative
  `2`-periodicity, positivity, continuity, uniform bounds, and two-sided comparability on `(0, 1]`.

All proofs use standard Lean axioms.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace Nat

open PaperLib.Nat

/-! ### Part 1: Finite Unfolding and Exact Ratio Factorization -/

/-- `binaryPartitionGen z` is nonvanishing throughout the open unit disk `{z : ℂ | ‖z‖ < 1}`. -/
theorem binaryPartitionGen_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : binaryPartitionGen z ≠ 0 := by
  by_cases h0 : z = 0
  · rw [h0, binaryPartitionGen_zero]; exact one_ne_zero
  · set w : ℂ := -Complex.log z
    have hw : 0 < w.re := by
      simp only [w, Complex.neg_re, Complex.log_re]
      linarith [Real.log_neg (norm_pos_iff.mpr h0) hz]
    rw [← show Complex.exp (-w) = z by simp only [w, neg_neg]; exact Complex.exp_log h0,
      ← exp_binaryPartitionLogGen hw]
    exact Complex.exp_ne_zero _

/-- Finite `m`-step unfolding of the functional equation for `divisorChainGen`. -/
theorem divisorChainGen_unfold {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    z ^ 2 * divisorChainGen z =
      (∑ r ∈ Finset.range m,
        z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
          ∏ j ∈ Finset.range (r + 1), (1 - z ^ (2 ^ j))) +
      z ^ (2 ^ (m + 1)) * divisorChainGen (z ^ (2 ^ m)) /
        ∏ j ∈ Finset.range m, (1 - z ^ (2 ^ j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hzm : ‖z ^ (2 ^ m)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by positivity)
    have h1sub : 1 - z ^ (2 ^ m) ≠ 0 := fun h ↦ by
      rw [(sub_eq_zero.mp h).symm, norm_one] at hzm; exact lt_irrefl 1 hzm
    have hsq : (z ^ (2 ^ m)) ^ 2 = z ^ (2 ^ (m + 1)) := by rw [← pow_mul, pow_succ]
    have hsq2 : z ^ (2 ^ (m + 1)) * (z ^ (2 ^ m)) ^ 2 = z ^ (2 ^ (m + 2)) := by
      rw [hsq, ← pow_add, show 2 ^ (m + 1) + 2 ^ (m + 1) = 2 ^ (m + 2) by ring]
    have hstep : z ^ (2 ^ (m + 1)) * divisorChainGen (z ^ (2 ^ m)) =
        (z ^ (2 ^ (m + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ m))) +
          z ^ (2 ^ (m + 2)) * divisorChainGen (z ^ (2 ^ (m + 1)))) / (1 - z ^ (2 ^ m)) := by
      rw [eq_div_iff h1sub]
      calc z ^ (2 ^ (m + 1)) * divisorChainGen (z ^ (2 ^ m)) * (1 - z ^ (2 ^ m))
          = z ^ (2 ^ (m + 1)) * ((1 - z ^ (2 ^ m)) * divisorChainGen (z ^ (2 ^ m))) := by ring
        _ = z ^ (2 ^ (m + 1)) * (1 + (z ^ (2 ^ m)) ^ 2 * divisorChainGen ((z ^ (2 ^ m)) ^ 2) +
              divisorChainTailGen (z ^ (2 ^ m))) := by rw [one_sub_mul_divisorChainGen hzm]
        _ = z ^ (2 ^ (m + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ m))) +
              (z ^ (2 ^ (m + 1)) * (z ^ (2 ^ m)) ^ 2) *
                divisorChainGen ((z ^ (2 ^ m)) ^ 2) := by ring
        _ = _ := by rw [hsq2, hsq]
    rw [ih, Finset.sum_range_succ, Finset.prod_range_succ, hstep, add_div, add_div, div_div,
      div_div, mul_comm (1 - z ^ (2 ^ m))]
    ring

/-- Finite `m`-step product identity for `binaryPartitionGen`. -/
theorem binaryPartitionGen_eq_mul_prod {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    (∏ j ∈ Finset.range m, (1 - z ^ (2 ^ j))) * binaryPartitionGen z =
      binaryPartitionGen (z ^ (2 ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hzm : ‖z ^ (2 ^ m)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by positivity)
    rw [Finset.prod_range_succ, mul_comm _ (1 - z ^ (2 ^ m)), mul_assoc, ih,
      one_sub_mul_binaryPartitionGen hzm, ← pow_mul, pow_succ]

/-- The ratio series `divisorChainRatio z` relating `z ^ 2 * divisorChainGen z` to
`binaryPartitionGen z`. -/
noncomputable def divisorChainRatio (z : ℂ) : ℂ :=
  ∑' r : ℕ,
    z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
      binaryPartitionGen (z ^ (2 ^ (r + 1)))

/-- Definitional unfolding of `divisorChainRatio`. -/
theorem divisorChainRatio_def (z : ℂ) :
    divisorChainRatio z =
      ∑' r : ℕ,
        z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
          binaryPartitionGen (z ^ (2 ^ (r + 1))) := by rfl

/-- Value of `divisorChainRatio` at the origin: `divisorChainRatio 0 = 0`. -/
@[simp] theorem divisorChainRatio_zero : divisorChainRatio 0 = 0 := by
  rw [divisorChainRatio_def]
  simp [zero_pow (pow_ne_zero _ two_ne_zero)]

private lemma exists_norm_tsum_sub_zero_le {a : ℕ → ℕ} {ρ R C : ℝ}
    (hρ0 : 0 ≤ ρ) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C) (hρR : ρ * R < 1)
    (ha : ∀ n : ℕ, (a n : ℝ) ≤ C * R ^ n) :
    ∃ K > (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ ρ →
      ‖(∑' n : ℕ, (a n : ℂ) * w ^ n) - (a 0 : ℂ)‖ ≤ K * ‖w‖ := by
  refine ⟨C * R / (1 - ρ * R) + 1, by positivity, fun w hw ↦ ?_⟩
  have hsum_norm : Summable fun n : ℕ ↦ ‖(a n : ℂ) * w ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      exact le_trans (mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg w) hw n) (by positivity)
        (by positivity)) (by rw [mul_pow]; linarith))
      ((summable_geometric_of_lt_one (mul_nonneg hρ0 hR0) hρR).mul_left C)
  rw [hsum_norm.of_norm.tsum_eq_zero_add]; simp only [pow_zero, mul_one, add_sub_cancel_left]
  have hshift := (summable_nat_add_iff 1).mpr hsum_norm
  have hgeom := (summable_geometric_of_lt_one (mul_nonneg hρ0 hR0) hρR).mul_left (C * R * ‖w‖)
  calc ‖∑' n : ℕ, (a (n + 1) : ℂ) * w ^ (n + 1)‖
      ≤ ∑' n : ℕ, ‖(a (n + 1) : ℂ) * w ^ (n + 1)‖ := norm_tsum_le_tsum_norm hshift
    _ ≤ ∑' n : ℕ, C * R * ‖w‖ * (ρ * R) ^ n := hshift.tsum_le_tsum (fun n ↦ by
        rw [norm_mul, Complex.norm_natCast, norm_pow, pow_succ]
        exact le_trans (mul_le_mul (ha (n + 1)) (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg w) hw n) (norm_nonneg w)) (by positivity) (by positivity))
          (by rw [pow_succ, mul_pow]; linarith)) hgeom
    _ = C * R / (1 - ρ * R) * ‖w‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hρ0 hR0) hρR]; ring
    _ ≤ (C * R / (1 - ρ * R) + 1) * ‖w‖ := by nlinarith [norm_nonneg w]

/-- Near the origin `‖w‖ ≤ 1 / 2`, `binaryPartitionGen w - 1` is Lipschitz-bounded by `K * ‖w‖`. -/
theorem exists_norm_binaryPartitionGen_sub_one_le :
    ∃ K > (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖binaryPartitionGen w - 1‖ ≤ K * ‖w‖ := by
  obtain ⟨C, hC, hb⟩ := binaryPartition_le_mul_pow (r := (3 / 2 : ℝ)) (by norm_num)
  obtain ⟨K, hK, hle⟩ := exists_norm_tsum_sub_zero_le (a := binaryPartition) (ρ := 1 / 2)
    (R := 3 / 2) (C := C) (by norm_num) (by norm_num) hC.le (by norm_num) hb
  exact ⟨K, hK, fun w hw ↦ by
    simpa [binaryPartitionGen_def, binaryPartition_zero] using hle w hw⟩

private lemma exists_norm_divisorChainGen_sub_one_le :
    ∃ K > (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖divisorChainGen w - 1‖ ≤ K * ‖w‖ := by
  obtain ⟨C, hC, hb⟩ := divisorChainCount_le_mul_pow (r := (3 / 2 : ℝ)) (by norm_num)
  obtain ⟨K, hK, hle⟩ := exists_norm_tsum_sub_zero_le (a := divisorChainCount) (ρ := 1 / 2)
    (R := 3 / 2) (C := C) (by norm_num) (by norm_num) hC.le (by norm_num) hb
  exact ⟨K, hK, fun w hw ↦ by
    simpa [divisorChainGen_def, divisorChainCount_zero] using hle w hw⟩

private lemma exists_norm_divisorChainTailGen_le :
    ∃ K > (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖divisorChainTailGen w‖ ≤ K * ‖w‖ := by
  obtain ⟨C, hC, hb⟩ := divisorChainCount_le_mul_pow (r := (3 / 2 : ℝ)) (by norm_num)
  obtain ⟨K, hK, hle⟩ := exists_norm_tsum_sub_zero_le (a := divisorChainTailCoeff) (ρ := 1 / 2)
    (R := 3 / 2) (C := C) (by norm_num) (by norm_num) hC.le (by norm_num) (fun n ↦
      le_trans (Nat.cast_le.mpr (by
        cases n with
        | zero => simp [divisorChainTailCoeff_zero]
        | succ m =>
          have := divisorChainCount_eq_prev_add_half_add_tail (n := m + 1) (Nat.succ_pos m); omega))
        (hb n))
  exact ⟨K, hK, fun w hw ↦ by
    simpa [divisorChainTailGen_def, divisorChainTailCoeff_zero] using hle w hw⟩

private lemma tendsto_pow_two_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun m : ℕ ↦ z ^ (2 ^ m)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg z) hz.le
      (Nat.le_of_lt Nat.lt_two_pow_self))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)

/-- Absolute summability of the terms defining `divisorChainRatio z` on `{z : ℂ | ‖z‖ < 1}`. -/
theorem summable_norm_divisorChainRatio_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun r : ℕ ↦
      ‖z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
        binaryPartitionGen (z ^ (2 ^ (r + 1)))‖ := by
  obtain ⟨Kb, hKb, hb⟩ := exists_norm_binaryPartitionGen_sub_one_le
  obtain ⟨Kt, hKt, ht⟩ := exists_norm_divisorChainTailGen_le
  have hlim := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_pow_two_pow hz)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < min (1 / 2) (1 / (2 * Kb))))).mono
      fun _ h ↦ h.le)
  rw [← summable_nat_add_iff R]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (2 * (1 + Kt)))
  set r := k + R
  have hr1 : ‖z ^ (2 ^ r)‖ ≤ 1 / 2 := le_trans (hR r (Nat.le_add_left R k)) (min_le_left _ _)
  have hr2 : ‖z ^ (2 ^ (r + 1))‖ ≤ min (1 / 2) (1 / (2 * Kb)) := hR (r + 1) (by omega)
  have hb_lo : (1 / 2 : ℝ) ≤ ‖binaryPartitionGen (z ^ (2 ^ (r + 1)))‖ := by
    have hdiff : ‖binaryPartitionGen (z ^ (2 ^ (r + 1))) - 1‖ ≤ 1 / 2 :=
      le_trans (hb _ (le_trans hr2 (min_le_left _ _)))
        (le_trans (mul_le_mul_of_nonneg_left (le_trans hr2 (min_le_right _ _)) hKb.le)
          (by field_simp; rfl))
    have htri := norm_sub_norm_le (1 : ℂ) (binaryPartitionGen (z ^ (2 ^ (r + 1))))
    rw [norm_one, norm_sub_rev] at htri; linarith
  have ht_hi : ‖1 + divisorChainTailGen (z ^ (2 ^ r))‖ ≤ 1 + Kt := by
    have := norm_add_le (1 : ℂ) (divisorChainTailGen (z ^ (2 ^ r)))
    rw [norm_one] at this; nlinarith [ht _ hr1, hKt.le]
  have hpow : ‖z ^ (2 ^ (r + 1))‖ ≤ ‖z‖ ^ k := by
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg z) hz.le
      (le_trans (by omega : k ≤ r + 1) (Nat.le_of_lt Nat.lt_two_pow_self))
  rw [norm_div, norm_mul]
  exact le_trans (div_le_div₀ (by positivity)
    (mul_le_mul hpow ht_hi (norm_nonneg _) (by positivity)) (by norm_num) hb_lo) (by ring_nf; rfl)

/-- Exact factorization `z ^ 2 * divisorChainGen z = binaryPartitionGen z * divisorChainRatio z`
for all `z` in the open unit disk `{z : ℂ | ‖z‖ < 1}`. -/
theorem divisorChainGen_eq_binaryPartitionGen_mul_ratio {z : ℂ} (hz : ‖z‖ < 1) :
    z ^ 2 * divisorChainGen z = binaryPartitionGen z * divisorChainRatio z := by
  have hFne : binaryPartitionGen z ≠ 0 := binaryPartitionGen_ne_zero hz
  have hsum := (summable_norm_divisorChainRatio_term hz).of_norm
  have hpartial : ∀ m : ℕ, (∑ r ∈ Finset.range m,
      z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
        binaryPartitionGen (z ^ (2 ^ (r + 1)))) =
      z ^ 2 * divisorChainGen z / binaryPartitionGen z -
        z ^ (2 ^ (m + 1)) * divisorChainGen (z ^ (2 ^ m)) / binaryPartitionGen (z ^ (2 ^ m)) := by
    intro m
    have hterm : ∀ r : ℕ, z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
        binaryPartitionGen (z ^ (2 ^ (r + 1))) =
        (z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
          ∏ j ∈ Finset.range (r + 1), (1 - z ^ (2 ^ j))) / binaryPartitionGen z :=
      fun r ↦ by rw [← binaryPartitionGen_eq_mul_prod hz (r + 1), div_div]
    simp_rw [hterm]
    rw [← Finset.sum_div, ← binaryPartitionGen_eq_mul_prod hz m, ← div_div, ← sub_div,
      divisorChainGen_unfold hz m, add_sub_cancel_right]
  have hrem_tendsto : Tendsto (fun m : ℕ ↦ z ^ (2 ^ (m + 1)) * divisorChainGen (z ^ (2 ^ m)) /
      binaryPartitionGen (z ^ (2 ^ m))) atTop (𝓝 0) := by
    obtain ⟨Kb, _, hb⟩ := exists_norm_binaryPartitionGen_sub_one_le
    obtain ⟨Kd, _, hd⟩ := exists_norm_divisorChainGen_sub_one_le
    have hzm := tendsto_pow_two_pow hz
    have hzn : Tendsto (fun m : ℕ ↦ ‖z ^ (2 ^ m)‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hzm
    have hbin : Tendsto (fun m : ℕ ↦ binaryPartitionGen (z ^ (2 ^ m))) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [norm_pow] using hzn.const_mul Kb)
      filter_upwards [hzn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
      simpa [norm_pow] using hb _ hm.le
    have hdiv : Tendsto (fun m : ℕ ↦ divisorChainGen (z ^ (2 ^ m))) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [norm_pow] using hzn.const_mul Kd)
      filter_upwards [hzn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
      simpa [norm_pow] using hd _ hm.le
    simpa [Pi.div_def, Pi.mul_def] using
      ((hzm.comp (tendsto_add_atTop_nat 1)).mul hdiv).div hbin one_ne_zero
  have htend : Tendsto (fun m : ℕ ↦ ∑ r ∈ Finset.range m,
      z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
        binaryPartitionGen (z ^ (2 ^ (r + 1))))
      atTop (𝓝 (z ^ 2 * divisorChainGen z / binaryPartitionGen z)) := by
    simp_rw [hpartial]; simpa using tendsto_const_nhds.sub hrem_tendsto
  rw [divisorChainRatio_def, (hsum.hasSum_iff_tendsto_nat.mpr htend).tsum_eq,
    mul_div_cancel₀ _ hFne]

/-! ### Part 2: Sharp `d ≥ 3` Tail Comparison Bounds on `(0, 1]` -/

private lemma binaryPartitionGen_exp_neg_re_eq_exp {t : ℝ} (ht : 0 < t) :
    (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re =
      Real.exp ((binaryPartitionLogGen (t : ℂ)).re) := by
  rw [← exp_binaryPartitionLogGen (by simpa using ht : (0 : ℝ) < (t : ℂ).re), Complex.exp_re,
    binaryPartitionLogGen_ofReal_im ht, Real.cos_zero, mul_one]

private lemma log_sq_le_linear {x η C : ℝ} (hx : 0 ≤ x) (hη : 0 < η) (hC : 0 < C) :
    C * (Real.log (x + 3)) ^ 2 ≤ η * x + (3 * η + 64 * C ^ 2 / η) := by
  have hx3 : 0 < x + 3 := by linarith
  set s : ℝ := (x + 3) ^ (1 / 2 : ℝ); set t : ℝ := (x + 3) ^ (1 / 4 : ℝ)
  have hts : t ^ 2 = s := by
    dsimp [t, s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx3.le]; norm_num
  have hs2 : s ^ 2 = x + 3 := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx3.le]; norm_num
  have hlog_le : Real.log (x + 3) ≤ 4 * t := by
    rw [show Real.log (x + 3) = 4 * Real.log t by dsimp [t]; rw [Real.log_rpow hx3]; ring]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx3 (1 / 4 : ℝ))]
  have hsq : (Real.log (x + 3)) ^ 2 ≤ 16 * s := by
    have : 0 ≤ Real.log (x + 3) := Real.log_nonneg (by linarith); nlinarith [hts]
  have hamgm : 16 * C * s ≤ η * s ^ 2 + 64 * C ^ 2 / η := by
    have h0 : 0 ≤ η * (s - 8 * C / η) ^ 2 := mul_nonneg hη.le (sq_nonneg _)
    have hne : η ≠ 0 := hη.ne'
    have hid : η * (s - 8 * C / η) ^ 2 = η * s ^ 2 + 64 * C ^ 2 / η - 16 * C * s := by
      field_simp; ring
    linarith
  nlinarith [hs2]

/-- General power-saving comparison between `divisorChainGen (exp (-α * u))` and
`binaryPartitionGen (exp (-2 * u))` on `(0, 1]` for arbitrary `α > 2` and
`0 < β < Real.log (α / 2) / Real.log 2`. -/
theorem exists_divisorChainGen_mul_le_rpow_binaryPartitionGen
    {α β : ℝ} (hα : 2 < α) (hβ : 0 < β) (hβ_lt : β < Real.log (α / 2) / Real.log 2) :
    ∃ C > (0 : ℝ), ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (divisorChainGen (Complex.exp (-((α * u : ℝ) : ℂ)))).re ≤
        C * u ^ β * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
  obtain ⟨Cd, hCd, hlog_d⟩ := exists_log_divisorChainGen_le
  obtain ⟨Ca, hCa, hasymp⟩ := exists_binaryPartitionLogGen_real_asymp
  obtain ⟨Cp, hCp, hper⟩ := exists_binaryPartitionPeriodic_bound
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set δ : ℝ := Real.log (α / 2)
  have hδ : 0 < δ := Real.log_pos (by rw [one_lt_div zero_lt_two]; exact hα)
  set η : ℝ := δ / Real.log 2 - β; have hη : 0 < η := sub_pos.mpr hβ_lt
  set u₀ : ℝ := 1 / (2 * α); have hu₀_pos : 0 < u₀ := by positivity
  set Kexp : ℝ := δ ^ 2 / (2 * Real.log 2) + (3 * η + 64 * Cd ^ 2 / η) + Cp + Ca + β * Real.log 2
  set C₁ : ℝ := Real.exp Kexp; have hC₁_pos : 0 < C₁ := Real.exp_pos Kexp
  set C₂ : ℝ := (divisorChainGen (Complex.exp (-((α * u₀ : ℝ) : ℂ)))).re / u₀ ^ β
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun u hu ↦ ?_⟩
  have h2u_pos : 0 < 2 * u := mul_pos zero_lt_two hu.1
  have hcast2 : ((2 : ℝ) * u : ℂ) = ((2 * u : ℝ) : ℂ) := by push_cast; ring
  have hb_ge1 := (binaryPartitionGen_exp_neg_ofReal h2u_pos).2
  have hb_pos : 0 < (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re := by linarith
  have huβ_pos : 0 < u ^ β := Real.rpow_pos_of_pos hu.1 β
  rcases lt_or_ge u u₀ with hlt | hge
  · have hαu_lt : α * u < 1 / 2 := by
      have : α * u < α * u₀ := mul_lt_mul_of_pos_left hlt (by linarith)
      have hαu₀ : α * u₀ = 1 / 2 := by dsimp [u₀]; field_simp
      linarith
    have hαu_pos : 0 < α * u := mul_pos (by linarith) hu.1
    have hd_pos : 0 < (divisorChainGen (Complex.exp (-((α * u : ℝ) : ℂ)))).re :=
      lt_of_lt_of_le zero_lt_one (divisorChainGen_exp_neg_ofReal hαu_pos).2
    have h1 := hlog_d (α * u) ⟨hαu_pos, hαu_lt⟩
    have h2 := hasymp (2 * u) ⟨h2u_pos, by nlinarith [hu.1]⟩
    have h3 : |(binaryPartitionPeriodic ((2 * u : ℝ) : ℂ)).re| ≤ Cp :=
      le_trans (Complex.abs_re_le_norm _)
        (hper ((2 * u : ℝ) : ℂ) (by simpa using h2u_pos) (by simp; linarith))
    set L : ℝ := Real.log (1 / (2 * u))
    have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div h2u_pos]; nlinarith [hu.1])
    have hlog_α : Real.log (1 / (α * u)) = L - δ := by
      rw [show 1 / (α * u) = (1 / (2 * u)) / (α / 2) by field_simp,
        Real.log_div (by positivity) (by positivity)]
    have hlog_u : Real.log u = -(L + Real.log 2) := by
      rw [show L = Real.log (1 / (2 * u)) from rfl, one_div, Real.log_inv,
        Real.log_mul two_ne_zero hu.1.ne']; ring
    have hlog_log : (Real.log (L - δ + 3)) ^ 2 ≤ (Real.log (L + 3)) ^ 2 := by
      have hinner : 0 < L - δ := by
        rw [← hlog_α]; exact Real.log_pos (by rw [one_lt_div hαu_pos]; linarith)
      have : 0 ≤ Real.log (L - δ + 3) := Real.log_nonneg (by linarith)
      nlinarith [Real.log_le_log (by linarith) (by linarith : L - δ + 3 ≤ L + 3)]
    have hbin_lo : L ^ 2 / (2 * Real.log 2) + (1 / 2) * L - Cp - Ca ≤
        Real.log (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re := by
      rw [binaryPartitionGen_exp_neg_re_eq_exp h2u_pos, Real.log_exp]
      nlinarith [(abs_le.mp h2).1, (abs_le.mp h3).1, hCa.le, hαu_lt, hu.1]
    have hdiff_log : Real.log (divisorChainGen (Complex.exp (-((α * u : ℝ) : ℂ)))).re -
        Real.log (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re -
        β * Real.log u ≤ Kexp := by
      have hquad : (L - δ) ^ 2 / (2 * Real.log 2) + (1 / 2) * (L - δ) -
          (L ^ 2 / (2 * Real.log 2) + (1 / 2) * L) =
          -(δ / Real.log 2) * L + δ ^ 2 / (2 * Real.log 2) - δ / 2 := by field_simp; ring
      rw [hlog_α] at h1
      have hlin := log_sq_le_linear hL_pos.le hη hCd
      dsimp only [Kexp, η] at hlin ⊢; rw [hlog_u]
      nlinarith [h1, hlog_log, hbin_lo, hquad, hlin, hδ, hCd.le]
    have hexp_le := Real.exp_le_exp.mpr hdiff_log
    rw [sub_sub, Real.exp_sub, Real.exp_log hd_pos, Real.exp_add, Real.exp_log hb_pos,
      mul_comm β (Real.log u), ← Real.rpow_def_of_pos hu.1, mul_comm _ (u ^ β),
      div_le_iff₀ (mul_pos huβ_pos hb_pos)] at hexp_le
    rw [hcast2, mul_assoc]
    exact le_trans hexp_le (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_pos huβ_pos hb_pos).le)
  · have hα_pos : 0 < α := by linarith
    have hant := divisorChainGen_exp_neg_antitone (mul_pos hα_pos hu₀_pos)
      (mul_pos hα_pos hu.1) (mul_le_mul_of_nonneg_left hge hα_pos.le)
    have hmax_nn : 0 ≤ max C₁ C₂ := le_trans hC₁_pos.le (le_max_left _ _)
    rw [hcast2]
    exact le_trans hant (le_trans (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu₀_pos β).ne').symm.le
      (le_trans (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hu₀_pos.le hge hβ.le)
        (Real.rpow_pos_of_pos hu₀_pos β).le hmax_nn)
        (le_mul_of_one_le_right (mul_nonneg hmax_nn huβ_pos.le) hb_ge1)))

/-- Specialization of `exists_divisorChainGen_mul_le_rpow_binaryPartitionGen` to `α = 3` and
`β = 1 / 2` on `(0, 1]`. -/
theorem exists_divisorChainGen_three_mul_le :
    ∃ C > (0 : ℝ), ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (divisorChainGen (Complex.exp (-((3 : ℝ) * u : ℂ)))).re ≤
        C * u ^ (1 / 2 : ℝ) * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
  have hlt : (1 / 2 : ℝ) < Real.log ((3 : ℝ) / 2) / Real.log 2 := by
    rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
    have h2 : (2 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    linarith [Real.log_lt_log zero_lt_two (by norm_num : (2 : ℝ) < (3 / 2 : ℝ) ^ (2 : ℕ))]
  obtain ⟨C, hC, hb⟩ := exists_divisorChainGen_mul_le_rpow_binaryPartitionGen
    (α := 3) (β := 1 / 2) (by norm_num) (by norm_num) hlt
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hcast : ((3 * u : ℝ) : ℂ) = (3 : ℝ) * (u : ℂ) := by push_cast; ring
  simpa [hcast] using hb u hu

/-- General power-saving comparison between `divisorChainTailGen (exp (-c * u))` and
`binaryPartitionGen (exp (-2 * u))` on `(0, 1]` for arbitrary `2 / 3 < c ≤ 1` and
`0 < β < Real.log (3 * c / 2) / Real.log 2`. -/
theorem exists_divisorChainTailGen_mul_le
    {c β : ℝ} (hc_lo : 2 / 3 < c) (hc_hi : c ≤ 1) (hβ : 0 < β)
    (hβ_lt : β < Real.log (3 * c / 2) / Real.log 2) :
    ∃ C > (0 : ℝ), ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (divisorChainTailGen (Complex.exp (-((c * u : ℝ) : ℂ)))).re ≤
        C * u ^ β * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
  have hc_pos : 0 < c := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hβ1_lt : β + 1 < Real.log (6 * c / 2) / Real.log 2 := by
    have hsplit : Real.log (6 * c / 2) = Real.log 2 + Real.log (3 * c / 2) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; ring
    rw [hsplit, add_div, div_self hl2.ne']; linarith
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_divisorChainGen_mul_le_rpow_binaryPartitionGen
    (α := 3 * c) (β := β) (by linarith) hβ hβ_lt
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_divisorChainGen_mul_le_rpow_binaryPartitionGen
    (α := 6 * c) (β := β + 1) (by linarith) (by linarith) hβ1_lt
  refine ⟨3 * C₁ + 2 * C₂ / c, by positivity, fun u hu ↦ ?_⟩
  have hcu_pos : 0 < c * u := mul_pos hc_pos hu.1
  have hcu_le1 : c * u ≤ 1 := by nlinarith [hu.1, hu.2]
  have h3cu_pos : 0 < 3 * c * u := by linarith
  have h6cu_pos : 0 < 6 * c * u := by linarith
  have hbn : 1 ≤ (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
    rw [show ((2 : ℝ) * u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring]
    exact (binaryPartitionGen_exp_neg_ofReal (mul_pos zero_lt_two hu.1)).2
  set z : ℂ := Complex.exp (-((c * u : ℝ) : ℂ))
  have hz_lt1 : ‖z‖ < 1 := by dsimp [z]; rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, hcu_pos]
  have hpos_d : ∀ d : ℕ, 0 < ((d : ℝ) + 3) * c * u := fun d ↦
    mul_pos (mul_pos (by positivity) hc_pos) hu.1
  have hterm_eq : ∀ d : ℕ, z ^ (d + 3) * divisorChainGen (z ^ (d + 3)) =
      ((Real.exp (-(((d : ℝ) + 3) * c * u)) *
        (divisorChainGen (Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ)))).re : ℝ) : ℂ) := by
    intro d
    rw [show z ^ (d + 3) = Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ)) by
      dsimp [z]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring]
    have hF : divisorChainGen (Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ))) =
        ((divisorChainGen (Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ)))).re : ℂ) :=
      Complex.ext rfl (by
        rw [Complex.ofReal_im]; exact (divisorChainGen_exp_neg_ofReal (hpos_d d)).1)
    rw [hF]; simp [Complex.ofReal_exp]
  have hexp_lt1 : Real.exp (-(c * u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hreal_sum : Summable fun d : ℕ ↦ Real.exp (-(((d : ℝ) + 3) * c * u)) *
      (divisorChainGen (Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ)))).re :=
    Summable.of_nonneg_of_le (fun d ↦ mul_nonneg (Real.exp_pos _).le
      (le_trans zero_le_one (divisorChainGen_exp_neg_ofReal (hpos_d d)).2))
      (fun d ↦ by
        have hexp_d : Real.exp (-(((d : ℝ) + 3) * c * u)) ≤ (Real.exp (-(c * u))) ^ d := by
          rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul hexp_d
          (divisorChainGen_exp_neg_antitone h3cu_pos (hpos_d d) (by nlinarith))
          (le_trans zero_le_one (divisorChainGen_exp_neg_ofReal (hpos_d d)).2) (by positivity))
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt1).mul_right _)
  have htail_re : (divisorChainTailGen z).re = ∑' d : ℕ, Real.exp (-(((d : ℝ) + 3) * c * u)) *
      (divisorChainGen (Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ)))).re := by
    rw [divisorChainTailGen_eq_tsum_divisors hz_lt1]; simp_rw [hterm_eq]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [htail_re, ← hreal_sum.sum_add_tsum_nat_add 3]
  have hhead : (∑ d ∈ Finset.range 3, Real.exp (-(((d : ℝ) + 3) * c * u)) *
      (divisorChainGen (Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ)))).re) ≤
      3 * C₁ * u ^ β * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
    have hterm : ∀ d ∈ Finset.range 3, Real.exp (-(((d : ℝ) + 3) * c * u)) *
        (divisorChainGen (Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ)))).re ≤
        C₁ * u ^ β * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := fun d _ ↦ by
      calc Real.exp (-(((d : ℝ) + 3) * c * u)) *
            (divisorChainGen (Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ)))).re
          ≤ 1 * (divisorChainGen (Complex.exp (-((3 * c * u : ℝ) : ℂ)))).re :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
              (divisorChainGen_exp_neg_antitone h3cu_pos (hpos_d d) (by nlinarith))
              (le_trans zero_le_one (divisorChainGen_exp_neg_ofReal (hpos_d d)).2) zero_le_one
        _ = (divisorChainGen (Complex.exp (-((3 * c * u : ℝ) : ℂ)))).re := one_mul _
        _ ≤ C₁ * u ^ β * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := hb₁ u hu
    calc (∑ d ∈ Finset.range 3, Real.exp (-(((d : ℝ) + 3) * c * u)) *
            (divisorChainGen (Complex.exp (-((((d : ℝ) + 3) * c * u : ℝ) : ℂ)))).re)
        ≤ ∑ _d ∈ Finset.range 3,
            C₁ * u ^ β * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re :=
          Finset.sum_le_sum hterm
      _ = 3 * C₁ * u ^ β * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
          simp [Finset.sum_const, Finset.card_range]; ring
  have htail_bound : (∑' k : ℕ, Real.exp (-((((k + 3 : ℕ) : ℝ) + 3) * c * u)) *
      (divisorChainGen (Complex.exp (-(((((k + 3 : ℕ) : ℝ) + 3) * c * u : ℝ) : ℂ)))).re) ≤
      (2 * C₂ / c) * u ^ β * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
    have hinv_le : (1 - Real.exp (-(c * u)))⁻¹ ≤ 2 / (c * u) := by
      have h1sub : c * u / 2 ≤ 1 - Real.exp (-(c * u)) := by
        have hinv : Real.exp (-(c * u)) ≤ (c * u + 1)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (Real.add_one_le_exp (c * u))
        have hstep : 1 - (c * u + 1)⁻¹ = c * u / (c * u + 1) := by field_simp; ring
        linarith [div_le_div_of_nonneg_left hcu_pos.le (by linarith : (0 : ℝ) < c * u + 1)
          (by linarith : c * u + 1 ≤ 2)]
      rw [show (2 : ℝ) / (c * u) = (c * u / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) h1sub
    calc (∑' k : ℕ, _)
        ≤ (1 - Real.exp (-(c * u)))⁻¹ *
            (C₂ * u ^ (β + 1) * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re) := by
          rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt1, ← tsum_mul_right]
          exact ((summable_nat_add_iff 3).mpr hreal_sum).tsum_le_tsum (fun k ↦ mul_le_mul
            (by rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by push_cast; nlinarith))
            (le_trans (divisorChainGen_exp_neg_antitone h6cu_pos (hpos_d (k + 3))
              (by push_cast; nlinarith)) (hb₂ u hu))
            (le_trans zero_le_one (divisorChainGen_exp_neg_ofReal (hpos_d (k + 3))).2)
            (pow_nonneg (Real.exp_pos _).le k))
            ((summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt1).mul_right _)
      _ ≤ (2 / (c * u)) *
            (C₂ * u ^ (β + 1) * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re) :=
          mul_le_mul_of_nonneg_right hinv_le
            (mul_nonneg (mul_nonneg hC₂.le (Real.rpow_pos_of_pos hu.1 _).le) (by linarith))
      _ = (2 * C₂ / c) * u ^ β * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
          rw [Real.rpow_add hu.1, Real.rpow_one]; have := hu.1.ne'; have := hc_pos.ne'; field_simp
  linarith

/-- Specialization of `exists_divisorChainTailGen_mul_le` to `c = 1` and `β = 1 / 2` on
`(0, 1]`. -/
theorem exists_divisorChainTailGen_le_binaryPartitionGen :
    ∃ C > (0 : ℝ), ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re ≤
        C * u ^ (1 / 2 : ℝ) * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
  have hlt : (1 / 2 : ℝ) < Real.log (3 * (1 : ℝ) / 2) / Real.log 2 := by
    rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
    have h2 : (2 : ℝ) * Real.log (3 * 1 / 2) = Real.log ((3 / 2 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    linarith [Real.log_lt_log zero_lt_two (by norm_num : (2 : ℝ) < (3 / 2 : ℝ) ^ (2 : ℕ))]
  obtain ⟨C, hC, hb⟩ := exists_divisorChainTailGen_mul_le (c := 1) (β := 1 / 2)
    (by norm_num) (le_refl 1) (by norm_num) hlt
  exact ⟨C, hC, fun u hu ↦ by simpa using hb u hu⟩

/-- Specialization of `exists_divisorChainTailGen_mul_le` to `c = 4 / 5` and `β = 1 / 5` on
`(0, 1]`. -/
theorem exists_divisorChainTailGen_four_fifths_le :
    ∃ C > (0 : ℝ), ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (divisorChainTailGen (Complex.exp (-(((4 / 5 : ℝ) * u : ℝ) : ℂ)))).re ≤
        C * u ^ (1 / 5 : ℝ) * (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
  have hlt : (1 / 5 : ℝ) < Real.log (3 * (4 / 5 : ℝ) / 2) / Real.log 2 := by
    rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
    have h5 : (5 : ℝ) * Real.log (3 * (4 / 5 : ℝ) / 2) = Real.log ((6 / 5 : ℝ) ^ (5 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    linarith [Real.log_lt_log zero_lt_two (by norm_num : (2 : ℝ) < (6 / 5 : ℝ) ^ (5 : ℕ))]
  exact exists_divisorChainTailGen_mul_le (c := 4 / 5) (β := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) hlt

/-! ### Part 3: Two-Sided Multiplicatively `2`-Periodic Factor -/

/-- The `r`-th summand of `divisorChainPeriodicFactor t`. -/
noncomputable def divisorChainPeriodicTerm (t : ℝ) (r : ℤ) : ℝ :=
  (Real.exp (-((2 : ℝ) ^ (r + 1) * t)) *
      (1 + (divisorChainTailGen (Complex.exp (-(((2 : ℝ) ^ r * t : ℝ) : ℂ)))).re)) /
    (binaryPartitionGen (Complex.exp (-(((2 : ℝ) ^ (r + 1) * t : ℝ) : ℂ)))).re

/-- Definitional unfolding of `divisorChainPeriodicTerm`. -/
theorem divisorChainPeriodicTerm_def (t : ℝ) (r : ℤ) :
    divisorChainPeriodicTerm t r =
      (Real.exp (-((2 : ℝ) ^ (r + 1) * t)) *
          (1 + (divisorChainTailGen (Complex.exp (-(((2 : ℝ) ^ r * t : ℝ) : ℂ)))).re)) /
        (binaryPartitionGen (Complex.exp (-(((2 : ℝ) ^ (r + 1) * t : ℝ) : ℂ)))).re := by rfl

/-- Two-sided multiplicatively `2`-periodic factor `divisorChainPeriodicFactor t` on `(0, ∞)`. -/
noncomputable def divisorChainPeriodicFactor (t : ℝ) : ℝ :=
  ∑' r : ℤ, divisorChainPeriodicTerm t r

/-- Definitional unfolding of `divisorChainPeriodicFactor`. -/
theorem divisorChainPeriodicFactor_def (t : ℝ) :
    divisorChainPeriodicFactor t =
      ∑' r : ℤ,
        (Real.exp (-((2 : ℝ) ^ (r + 1) * t)) *
            (1 + (divisorChainTailGen (Complex.exp (-(((2 : ℝ) ^ r * t : ℝ) : ℂ)))).re)) /
          (binaryPartitionGen (Complex.exp (-(((2 : ℝ) ^ (r + 1) * t : ℝ) : ℂ)))).re := by rfl

private noncomputable def realArcTerm (u : ℝ) : ℝ :=
  (Real.exp (-(2 * u)) * (1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re)) /
    (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re

private lemma divisorChainPeriodicTerm_eq_realArcTerm (t : ℝ) (r : ℤ) :
    divisorChainPeriodicTerm t r = realArcTerm ((2 : ℝ) ^ r * t) := by
  have h2u : (2 : ℝ) ^ (r + 1) * t = 2 * ((2 : ℝ) ^ r * t) := by
    rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
  simp only [divisorChainPeriodicTerm_def, realArcTerm, h2u]

private lemma realArcTerm_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ realArcTerm u := by
  have h1 := (divisorChainTailGen_exp_neg_ofReal hu).2
  have h2 := (binaryPartitionGen_exp_neg_ofReal (mul_pos zero_lt_two hu)).2
  dsimp [realArcTerm]; positivity

private lemma divisorChainPeriodicTerm_nonneg {t : ℝ} (ht : 0 < t) (r : ℤ) : 0 ≤
    divisorChainPeriodicTerm t r := by
  rw [divisorChainPeriodicTerm_eq_realArcTerm]
  exact realArcTerm_nonneg (mul_pos (zpow_pos zero_lt_two r) ht)

private lemma antitoneOn_tsum_nat_exp_neg {a : ℕ → ℕ} {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, f z = ∑' n : ℕ, (a n : ℂ) * z ^ n)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n) :
    AntitoneOn (fun t : ℝ ↦ (f (Complex.exp (-(t : ℂ)))).re) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hsum : ∀ t : ℝ, 0 < t → Summable fun n : ℕ ↦ (a n : ℝ) * (Real.exp (-t)) ^ n :=
    fun t ht ↦ (hs (Complex.exp (-(t : ℂ)))
      (by rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, ht])).norm.congr fun n ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp]; simp
  have hre : ∀ t : ℝ, 0 < t →
      (f (Complex.exp (-(t : ℂ)))).re = ∑' n : ℕ, (a n : ℝ) * (Real.exp (-t)) ^ n := fun t _ ↦ by
    rw [hf]
    have hc : ∀ n : ℕ, (a n : ℂ) * (Complex.exp (-(t : ℂ))) ^ n =
        (((a n : ℝ) * (Real.exp (-t)) ^ n : ℝ) : ℂ) := fun n ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_exp,
        Complex.ofReal_neg]
    simp_rw [hc]; rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  change (f (Complex.exp (-(y : ℂ)))).re ≤ (f (Complex.exp (-(x : ℂ)))).re
  rw [hre y hy, hre x hx]
  exact (hsum y hy).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hxy)) n)
    (Nat.cast_nonneg _)) (hsum x hx)

/-- Antitonicity of `t ↦ (divisorChainTailGen (exp (-t))).re` on `(0, ∞)`. -/
theorem divisorChainTailGen_exp_neg_antitone :
    AntitoneOn (fun t : ℝ ↦ (divisorChainTailGen (Complex.exp (-(t : ℂ)))).re) (Set.Ioi 0) :=
  antitoneOn_tsum_nat_exp_neg divisorChainTailGen_def fun _ hz ↦
    summable_divisorChainTailCoeff_mul_pow hz

private lemma binaryPartitionGen_exp_neg_antitone :
    AntitoneOn (fun t : ℝ ↦ (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re) (Set.Ioi 0) :=
  antitoneOn_tsum_nat_exp_neg binaryPartitionGen_def fun _ hz ↦
    summable_binaryPartition_mul_pow hz

private lemma exists_inv_binaryPartitionGen_two_mul_le :
    ∃ C > (0 : ℝ), ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      1 / (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re ≤ C * u ^ (1 / 2 : ℝ) := by
  obtain ⟨Ca, hCa, hasymp⟩ := exists_binaryPartitionLogGen_real_asymp
  obtain ⟨Cp, hCp, hper⟩ := exists_binaryPartitionPeriodic_bound
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₁ : ℝ := Real.exp (Cp + Ca + Real.log 2 / 2); have hC₁_pos : 0 < C₁ := Real.exp_pos _
  refine ⟨max C₁ 2, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun u hu ↦ ?_⟩
  have h2u_pos : 0 < 2 * u := mul_pos zero_lt_two hu.1
  have hcast : ((2 : ℝ) * u : ℂ) = ((2 * u : ℝ) : ℂ) := by push_cast; ring
  have hb_ge1 := (binaryPartitionGen_exp_neg_ofReal h2u_pos).2
  have hb_pos : 0 < (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re := by linarith
  have hu_pos : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu.1 _
  rcases lt_or_ge u (1 / 4 : ℝ) with hlt | hge
  · have h2 := hasymp (2 * u) ⟨h2u_pos, by linarith⟩
    have h3 : |(binaryPartitionPeriodic ((2 * u : ℝ) : ℂ)).re| ≤ Cp :=
      le_trans (Complex.abs_re_le_norm _)
        (hper ((2 * u : ℝ) : ℂ) (by simpa using h2u_pos) (by simp; linarith))
    have hL_eq : Real.log (1 / (2 * u)) = -Real.log 2 - Real.log u := by
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hu.1.ne']; ring
    have hsq : 0 ≤ (Real.log (1 / (2 * u))) ^ 2 / (2 * Real.log 2) := by positivity
    have hlo : -(1 / 2) * Real.log u - (Cp + Ca + Real.log 2 / 2) ≤
        Real.log (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re := by
      rw [binaryPartitionGen_exp_neg_re_eq_exp h2u_pos, Real.log_exp]
      nlinarith [(abs_le.mp h2).1, (abs_le.mp h3).1, hCa.le, hlt, hsq, hL_eq]
    have hexp_le : (C₁ * u ^ (1 / 2 : ℝ))⁻¹ ≤
        (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re := by
      have h := Real.exp_le_exp.mpr hlo; rw [Real.exp_log hb_pos] at h
      have hpow : Real.exp (-(1 / 2) * Real.log u - (Cp + Ca + Real.log 2 / 2)) =
          (C₁ * u ^ (1 / 2 : ℝ))⁻¹ := by
        dsimp [C₁]; rw [Real.rpow_def_of_pos hu.1, mul_inv, ← Real.exp_neg, ← Real.exp_neg,
          ← Real.exp_add]; congr 1; ring
      rwa [hpow] at h
    rw [hcast, div_le_iff₀ hb_pos]
    have hC₁u : 0 < C₁ * u ^ (1 / 2 : ℝ) := mul_pos hC₁_pos hu_pos
    exact le_trans (mul_inv_cancel₀ hC₁u.ne').symm.le
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hu_pos.le) hexp_le
        (inv_nonneg.mpr hC₁u.le) (mul_nonneg (le_trans hC₁_pos.le (le_max_left _ _)) hu_pos.le))
  · have hpow_ge : (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
      calc (1 / 2 : ℝ) = ((1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
        _ ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hge (by norm_num)
    rw [hcast]
    exact le_trans (div_le_one_of_le₀ hb_ge1 hb_pos.le)
      (le_trans (by linarith : (1 : ℝ) ≤ 2 * u ^ (1 / 2 : ℝ))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hu_pos.le))

/-- Power-saving bound `(1 + G(e^{-u})) / B(e^{-2u}) ≤ C * u ^ (1 / 2)` for `u ∈ (0, 1]`. -/
theorem exists_one_add_divisorChainTailGen_div_le :
    ∃ C > (0 : ℝ), ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re) /
        (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re ≤ C * u ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hinv⟩ := exists_inv_binaryPartitionGen_two_mul_le
  obtain ⟨C₂, hC₂, htail⟩ := exists_divisorChainTailGen_le_binaryPartitionGen
  refine ⟨C₁ + C₂, by positivity, fun u hu ↦ ?_⟩
  have hb_pos : 0 < (binaryPartitionGen (Complex.exp (-((2 : ℝ) * u : ℂ)))).re := by
    rw [show ((2 : ℝ) * u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring]
    exact lt_of_lt_of_le zero_lt_one
      (binaryPartitionGen_exp_neg_ofReal (mul_pos zero_lt_two hu.1)).2
  rw [add_div]; linarith [hinv u hu, (div_le_iff₀ hb_pos).mpr (htail u hu)]

private lemma exists_realArcTerm_uniform_bound :
    ∃ C > (0 : ℝ), ∀ u : ℝ, 0 < u → realArcTerm u ≤ C * u ^ (1 / 2 : ℝ) * Real.exp (-u) := by
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_one_add_divisorChainTailGen_div_le
  set C₂ : ℝ := 1 + (divisorChainTailGen (Complex.exp (-(1 : ℂ)))).re
  have hC₂ : 0 < C₂ := by
    have h1 := (divisorChainTailGen_exp_neg_ofReal zero_lt_one).2
    rw [Complex.ofReal_one] at h1; dsimp [C₂]; linarith
  refine ⟨max (C₁ * Real.exp 1) C₂, by positivity, fun u hu ↦ ?_⟩
  have htail_nn := (divisorChainTailGen_exp_neg_ofReal hu).2
  have hb_ge1 := (binaryPartitionGen_exp_neg_ofReal (mul_pos zero_lt_two hu)).2
  dsimp [realArcTerm]
  rcases le_or_gt u 1 with hle | hgt
  · have hs := hsmall u ⟨hu, hle⟩
    rw [show ((2 : ℝ) * u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring] at hs
    have hexp2 : 1 ≤ Real.exp 1 * Real.exp (-u) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    rw [mul_div_assoc]
    have h1 := le_trans (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith : -(2 * u) ≤ 0)) hs
      (div_nonneg (by linarith) (by linarith)) zero_le_one) (by rw [one_mul])
    have h2 : C₁ * u ^ (1 / 2 : ℝ) ≤ (C₁ * Real.exp 1) * u ^ (1 / 2 : ℝ) * Real.exp (-u) := by
      have := le_mul_of_one_le_right (by positivity : 0 ≤ C₁ * u ^ (1 / 2 : ℝ)) hexp2; linarith
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_pos _).le))
  · have hant : (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re ≤
        (divisorChainTailGen (Complex.exp (-(1 : ℂ)))).re := by
      simpa using divisorChainTailGen_exp_neg_antitone zero_lt_one hu hgt.le
    have hu_rpow : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hgt.le (by norm_num)
    have h1 : Real.exp (-(2 * u)) * (1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re) /
        (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re ≤
        Real.exp (-(2 * u)) * (1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re) :=
      _root_.div_le_self (mul_nonneg (Real.exp_pos _).le (by linarith)) hb_ge1
    have h2 : Real.exp (-(2 * u)) * (1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re) ≤
        Real.exp (-u) * C₂ :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by dsimp [C₂]; linarith) (by linarith)
        (Real.exp_pos _).le
    have h3 : Real.exp (-u) * C₂ ≤ C₂ * u ^ (1 / 2 : ℝ) * Real.exp (-u) := by
      have := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.exp_pos (-u)).le hu_rpow) hC₂.le
      linarith
    exact le_trans h1 (le_trans h2 (le_trans h3 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le)))

private lemma summable_zpow_rpow_exp_on_Icc {a b β c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hc : 0 < c) :
    ∃ M : ℤ → ℝ, Summable M ∧
      ∀ t ∈ Set.Icc a b, ∀ r : ℤ,
        ((2 : ℝ) ^ r * t) ^ β * Real.exp (-(c * ((2 : ℝ) ^ r * t))) ≤ M r := by
  have h2β : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h2β_pos : 0 < (2 : ℝ) ^ (-β) := Real.rpow_pos_of_pos zero_lt_two _
  obtain ⟨N, hN⟩ := exists_nat_gt β
  have h2N : (2 : ℝ) ^ (-((N : ℝ) - β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h2N_pos : 0 < (2 : ℝ) ^ (-((N : ℝ) - β)) := Real.rpow_pos_of_pos zero_lt_two _
  set K_pos : ℝ := b ^ β * (N.factorial : ℝ) / (c * a) ^ N
  set M : ℤ → ℝ := fun r ↦
    if 0 ≤ r then K_pos * ((2 : ℝ) ^ (-((N : ℝ) - β))) ^ r.toNat
    else b ^ β * ((2 : ℝ) ^ (-β)) ^ (-r).toNat
  have hsum : Summable M := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨((summable_geometric_of_lt_one h2N_pos.le h2N).mul_left K_pos).congr
      (fun n ↦ by simp [M]), ?_⟩
    rw [← summable_nat_add_iff 1]
    refine ((summable_nat_add_iff 1).mpr
      ((summable_geometric_of_lt_one h2β_pos.le h2β).mul_left (b ^ β))).congr fun n ↦ ?_
    have hneg : ¬ (0 : ℤ) ≤ -(((n + 1 : ℕ) : ℤ)) := by omega
    dsimp [M]; rw [show -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ)) by push_cast; ring,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), neg_neg, Int.toNat_natCast]
  refine ⟨M, hsum, fun t ht r ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have h2r_pos : 0 < (2 : ℝ) ^ r := zpow_pos zero_lt_two r
  have h2rβ_nn : 0 ≤ ((2 : ℝ) ^ r) ^ β := (Real.rpow_pos_of_pos h2r_pos _).le
  have hbβ_nn : 0 ≤ b ^ β := (Real.rpow_pos_of_pos (lt_of_lt_of_le ha hab) _).le
  by_cases hr : 0 ≤ r
  · lift r to ℕ using hr
    have hexp_bound : Real.exp (-(c * ((2 : ℝ) ^ (r : ℤ) * t))) ≤
        (N.factorial : ℝ) / (c * ((2 : ℝ) ^ (r : ℤ) * t)) ^ N := by
      have hx : 0 < c * ((2 : ℝ) ^ (r : ℤ) * t) := by positivity
      have h1 := (div_le_iff₀ (by positivity)).mp
        (Real.pow_div_factorial_le_exp (c * ((2 : ℝ) ^ (r : ℤ) * t)) hx.le N)
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hx N)]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos _).le))
        (by rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul])
    have hpow_eq : ((2 : ℝ) ^ (r : ℤ)) ^ β / ((2 : ℝ) ^ (r : ℤ)) ^ N =
        ((2 : ℝ) ^ (-((N : ℝ) - β))) ^ r := by
      rw [zpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ r) N, ← Real.rpow_natCast (2 : ℝ) r,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_sub zero_lt_two,
        ← Real.rpow_natCast _ r, ← Real.rpow_mul zero_le_two]; congr 1; ring
    rw [show M (r : ℤ) = K_pos * ((2 : ℝ) ^ (-((N : ℝ) - β))) ^ r by simp [M],
      Real.mul_rpow h2r_pos.le ht_pos.le]
    have hexp_a : Real.exp (-(c * ((2 : ℝ) ^ (r : ℤ) * t))) ≤
        (N.factorial : ℝ) / (c * ((2 : ℝ) ^ (r : ℤ) * a)) ^ N :=
      le_trans hexp_bound (div_le_div_of_nonneg_left (by positivity)
        (pow_pos (by positivity) N) (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.1 h2r_pos.le) hc.le) N))
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht.2 hβ.le)
      h2rβ_nn) hexp_a (Real.exp_pos _).le (mul_nonneg h2rβ_nn hbβ_nn)) (by
      rw [← hpow_eq]; dsimp [K_pos]
      rw [show c * ((2 : ℝ) ^ (r : ℤ) * a) = (c * a) * (2 : ℝ) ^ (r : ℤ) by ring, mul_pow]
      ring_nf; rfl)
  · rw [show M r = b ^ β * ((2 : ℝ) ^ (-β)) ^ (-r).toNat by
        dsimp [M]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hr,
      Real.mul_rpow h2r_pos.le ht_pos.le]
    have hpow_eq : ((2 : ℝ) ^ r) ^ β = ((2 : ℝ) ^ (-β)) ^ (-r).toNat := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast _ (-r).toNat,
        ← Real.rpow_mul zero_le_two]
      congr 1; have hto : ((-r).toNat : ℝ) = -(r : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hto]; ring
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht.2 hβ.le)
        h2rβ_nn) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le
        (mul_nonneg h2r_pos.le ht_pos.le)))) (Real.exp_pos _).le (mul_nonneg h2rβ_nn hbβ_nn))
      (by rw [hpow_eq]; linarith)

/-- Summability of the two-sided series `divisorChainPeriodicTerm t` for every `t > 0`. -/
theorem summable_divisorChainPeriodicTerm {t : ℝ} (ht : 0 < t) :
    Summable (divisorChainPeriodicTerm t) := by
  obtain ⟨C, hC, hbound⟩ := exists_realArcTerm_uniform_bound
  obtain ⟨M, hM_sum, hM⟩ := summable_zpow_rpow_exp_on_Icc (a := t) (b := t) (β := 1 / 2) (c := 1)
    ht (le_refl t) (by norm_num) zero_lt_one
  refine Summable.of_nonneg_of_le (divisorChainPeriodicTerm_nonneg ht) (fun r ↦ ?_)
    (hM_sum.mul_left C)
  rw [divisorChainPeriodicTerm_eq_realArcTerm]
  exact le_trans (hbound _ (mul_pos (zpow_pos zero_lt_two r) ht))
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hM t ⟨le_refl t, le_refl t⟩ r) hC.le)

/-- Multiplicative `2`-periodicity of `divisorChainPeriodicFactor` on `(0, ∞)`. -/
theorem divisorChainPeriodicFactor_two_mul {t : ℝ} (ht : 0 < t) :
    divisorChainPeriodicFactor (2 * t) = divisorChainPeriodicFactor t := by
  rw [divisorChainPeriodicFactor_def, divisorChainPeriodicFactor_def]
  have hsum := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr
    (summable_divisorChainPeriodicTerm ht).hasSum
  refine (hsum.congr_fun fun r ↦ ?_).tsum_eq
  have h1 : (2 : ℝ) ^ (r + 1) * t = (2 : ℝ) ^ r * (2 * t) := by
    rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
  have h2 : (2 : ℝ) ^ (r + 1 + 1) * t = (2 : ℝ) ^ (r + 1) * (2 * t) := by
    rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0) (r + 1)]; ring
  simp [Function.comp_apply, divisorChainPeriodicTerm_def, h1, h2]

/-- Positivity of `divisorChainPeriodicFactor` on `(0, ∞)`. -/
theorem divisorChainPeriodicFactor_pos {t : ℝ} (ht : 0 < t) :
    0 < divisorChainPeriodicFactor t := by
  rw [divisorChainPeriodicFactor_def]
  have h0_pos : 0 < divisorChainPeriodicTerm t 0 := by
    have ht_nn := (divisorChainTailGen_exp_neg_ofReal
      (mul_pos (zpow_pos zero_lt_two (0 : ℤ)) ht)).2
    have hb_ge := (binaryPartitionGen_exp_neg_ofReal
      (mul_pos (zpow_pos zero_lt_two ((0 : ℤ) + 1)) ht)).2
    rw [divisorChainPeriodicTerm_def]
    exact _root_.div_pos (mul_pos (Real.exp_pos _) (by linarith)) (by linarith)
  exact lt_of_lt_of_le h0_pos ((summable_divisorChainPeriodicTerm ht).le_tsum 0 fun r _ ↦
    divisorChainPeriodicTerm_nonneg ht r)

private lemma continuousOn_divisorChainTailGen_exp_neg :
    ContinuousOn (fun t : ℝ ↦ (divisorChainTailGen (Complex.exp (-(t : ℂ)))).re) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨t, ht⟩ ↦ ?_
  have hM : Summable fun n : ℕ ↦ (divisorChainTailCoeff n : ℝ) * (Real.exp (-(t / 2))) ^ n :=
    (summable_divisorChainTailCoeff_mul_pow (by rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff,
      half_pos ht] : ‖Complex.exp (-((t / 2 : ℝ) : ℂ))‖ < 1)).norm.congr fun n ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp]; simp
  have hcont_Icc : ContinuousOn (fun s : ℝ ↦ divisorChainTailGen (Complex.exp (-(s : ℂ))))
      (Set.Icc (t / 2) (t + 1)) := by
    rw [show (fun s : ℝ ↦ divisorChainTailGen (Complex.exp (-(s : ℂ)))) =
        fun s : ℝ ↦ ∑' n : ℕ, (divisorChainTailCoeff n : ℂ) * (Complex.exp (-(s : ℂ))) ^ n from
      funext fun _ ↦ divisorChainTailGen_def _]
    refine continuousOn_tsum (fun _ ↦ by fun_prop) hM fun n s hs ↦ ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (neg_le_neg hs.1)) n) (Nat.cast_nonneg _)
  have hcat : ContinuousAt (fun s : ℝ ↦ (divisorChainTailGen (Complex.exp (-(s : ℂ)))).re) t :=
    Complex.continuous_re.continuousAt.comp
      (hcont_Icc.continuousAt (Icc_mem_nhds (half_lt_self ht) (lt_add_one t)))
  exact ContinuousAt.comp (g := fun s : ℝ ↦ (divisorChainTailGen (Complex.exp (-(s : ℂ)))).re)
    hcat continuous_subtypeVal.continuousAt

private lemma continuousOn_binaryPartitionGen_exp_neg :
    ContinuousOn (fun t : ℝ ↦ (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re) (Set.Ioi 0) :=
  (Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn
    (differentiableOn_binaryPartitionLogGen.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun _ ht ↦ by simpa using ht))).congr fun _ ht ↦ binaryPartitionGen_exp_neg_re_eq_exp ht

/-- Continuity of `divisorChainPeriodicFactor` on `(0, ∞)`. -/
theorem continuousOn_divisorChainPeriodicFactor :
    ContinuousOn divisorChainPeriodicFactor (Set.Ioi 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_realArcTerm_uniform_bound
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨t, ht⟩ ↦ ?_
  have ha : 0 < t / 2 := half_pos ht
  obtain ⟨M, hM_sum, hM⟩ := summable_zpow_rpow_exp_on_Icc (a := t / 2) (b := t + 1)
    (β := 1 / 2) (c := 1) ha (by linarith) (by norm_num) zero_lt_one
  have hcont_Icc : ContinuousOn divisorChainPeriodicFactor (Set.Icc (t / 2) (t + 1)) := by
    rw [show divisorChainPeriodicFactor = fun s : ℝ ↦ ∑' r : ℤ, divisorChainPeriodicTerm s r from
      funext divisorChainPeriodicFactor_def]
    refine continuousOn_tsum (fun r ↦ ?_) (hM_sum.mul_left C) (fun r s hs ↦ ?_)
    · have hpos1 : ∀ s ∈ Set.Icc (t / 2) (t + 1), (0 : ℝ) < (2 : ℝ) ^ r * s := fun _ hs ↦
        mul_pos (zpow_pos zero_lt_two r) (lt_of_lt_of_le ha hs.1)
      have hpos2 : ∀ s ∈ Set.Icc (t / 2) (t + 1), (0 : ℝ) < (2 : ℝ) ^ (r + 1) * s := fun _ hs ↦
        mul_pos (zpow_pos zero_lt_two (r + 1)) (lt_of_lt_of_le ha hs.1)
      exact (ContinuousOn.mul (by fun_prop)
        (continuousOn_const.add (continuousOn_divisorChainTailGen_exp_neg.comp
          (continuousOn_const.mul continuousOn_id) hpos1))).div
        (continuousOn_binaryPartitionGen_exp_neg.comp
          (continuousOn_const.mul continuousOn_id) hpos2) fun s hs ↦
        (lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal (hpos2 s hs)).2).ne'
    · have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
      rw [Real.norm_eq_abs, abs_of_nonneg (divisorChainPeriodicTerm_nonneg hs_pos r),
        divisorChainPeriodicTerm_eq_realArcTerm]
      exact le_trans (hbound _ (mul_pos (zpow_pos zero_lt_two r) hs_pos))
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hM s hs r) hC.le)
  exact (hcont_Icc.continuousAt (Icc_mem_nhds (half_lt_self ht) (lt_add_one t))).comp
    continuous_subtypeVal.continuousAt

private lemma exists_shift_to_Icc_one_two {t : ℝ} (ht : 0 < t) :
    ∃ k : ℤ, (2 : ℝ) ^ (-k) * t ∈ Set.Icc (1 : ℝ) 2 := by
  refine ⟨⌊Real.log t / Real.log 2⌋, ?_⟩
  set k : ℤ := ⌊Real.log t / Real.log 2⌋
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (2 : ℝ) ^ k ≤ t := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log ht]
    have hk := Int.floor_le (Real.log t / Real.log 2); rw [le_div_iff₀ hl2] at hk
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 : t ≤ (2 : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log ht]
    have hk := Int.lt_floor_add_one (Real.log t / Real.log 2); rw [div_lt_iff₀ hl2] at hk
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  refine ⟨by rw [zpow_neg, inv_mul_eq_div, one_le_div (zpow_pos zero_lt_two k)]; exact h1, ?_⟩
  rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ (zpow_pos zero_lt_two k)]
  rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), mul_comm] at h2; exact h2

/-- Uniform positive lower and upper bounds for `divisorChainPeriodicFactor` on `(0, ∞)`. -/
theorem exists_divisorChainPeriodicFactor_bounds :
    ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ), ∀ t : ℝ, 0 < t →
      c_lo ≤ divisorChainPeriodicFactor t ∧ divisorChainPeriodicFactor t ≤ c_hi := by
  have hcont := continuousOn_divisorChainPeriodicFactor.mono
    (fun _ (ht : _ ∈ Set.Icc (1 : ℝ) 2) ↦ lt_of_lt_of_le zero_lt_one ht.1)
  obtain ⟨t_min, hmin_mem, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num⟩ hcont
  obtain ⟨t_max, hmax_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, by norm_num⟩ hcont
  have hshift : ∀ (k : ℤ) {s : ℝ}, 0 < s →
      divisorChainPeriodicFactor ((2 : ℝ) ^ k * s) = divisorChainPeriodicFactor s := by
    intro k; induction k using Int.induction_on with
    | zero => intro s _; simp
    | succ n ih =>
      intro s hs
      rw [show (2 : ℝ) ^ ((n : ℤ) + 1) * s = 2 * ((2 : ℝ) ^ (n : ℤ) * s) by
        rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring,
        divisorChainPeriodicFactor_two_mul (mul_pos (zpow_pos zero_lt_two _) hs), ih hs]
    | pred n ih =>
      intro s hs
      rw [← divisorChainPeriodicFactor_two_mul (mul_pos (zpow_pos zero_lt_two (-(n : ℤ) - 1)) hs),
        show 2 * ((2 : ℝ) ^ (-(n : ℤ) - 1) * s) = (2 : ℝ) ^ (-(n : ℤ)) * s by
          rw [sub_eq_add_neg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; norm_num; ring, ih hs]
  refine ⟨divisorChainPeriodicFactor t_min,
    divisorChainPeriodicFactor_pos (lt_of_lt_of_le zero_lt_one hmin_mem.1),
    divisorChainPeriodicFactor t_max,
    divisorChainPeriodicFactor_pos (lt_of_lt_of_le zero_lt_one hmax_mem.1), fun t ht ↦ ?_⟩
  obtain ⟨k, hs_mem⟩ := exists_shift_to_Icc_one_two ht
  rw [← hshift (-k) ht]; exact ⟨hmin hs_mem, hmax hs_mem⟩

/-- Power-saving bound on the negative-index tail of `divisorChainPeriodicTerm t` for
`t ∈ (0, 1]`. -/
theorem exists_divisorChainPeriodicTerm_neg_tail_le :
    ∃ C > (0 : ℝ), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ))) ≤ C * t ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hsmall⟩ := exists_one_add_divisorChainTailGen_div_le
  set r₂ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hr₂_lt1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine ⟨C₁ / (1 - r₂), by positivity, fun t ht ↦ ?_⟩
  have hsum_neg : Summable fun k : ℕ ↦ divisorChainPeriodicTerm t (-(k + 1 : ℤ)) :=
    ((summable_nat_add_iff 1).mpr
      (summable_int_iff_summable_nat_and_neg.mp (summable_divisorChainPeriodicTerm ht.1)).2).congr
      fun k ↦ by rw [Nat.cast_add, Nat.cast_one]
  have hgeom := (summable_geometric_of_lt_one hr₂_pos.le hr₂_lt1).mul_left (C₁ * t ^ (1 / 2 : ℝ))
  calc (∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ)))
      ≤ ∑' k : ℕ, C₁ * t ^ (1 / 2 : ℝ) * r₂ ^ k := hsum_neg.tsum_le_tsum (fun k ↦ by
        rw [divisorChainPeriodicTerm_eq_realArcTerm]
        set u : ℝ := (2 : ℝ) ^ (-(k + 1 : ℤ)) * t
        have hu_pos : 0 < u := mul_pos (zpow_pos zero_lt_two _) ht.1
        have hu_le1 : u ≤ 1 := by
          have : (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ 1 := by
            rw [zpow_neg, inv_le_one₀ (zpow_pos zero_lt_two _)]
            exact one_le_zpow₀ one_le_two (by omega)
          nlinarith [ht.1, ht.2]
        have hs := hsmall u ⟨hu_pos, hu_le1⟩
        rw [show ((2 : ℝ) * u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring] at hs
        have hterm_le : realArcTerm u ≤ C₁ * u ^ (1 / 2 : ℝ) := by
          dsimp [realArcTerm]; rw [mul_div_assoc]
          have h1 := (divisorChainTailGen_exp_neg_ofReal hu_pos).2
          have h2 := (binaryPartitionGen_exp_neg_ofReal (mul_pos zero_lt_two hu_pos)).2
          exact le_trans (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) hs (by positivity)
            zero_le_one) (by rw [one_mul])
        have hu_pow : u ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) * r₂ ^ k := by
          dsimp [u, r₂]; rw [Real.mul_rpow (zpow_pos zero_lt_two _).le ht.1.le, mul_comm _ (t ^ _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.1.le _)
          rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast _ k,
            ← Real.rpow_mul zero_le_two]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
        exact le_trans hterm_le (by nlinarith [hC₁.le])) hgeom
    _ = (C₁ / (1 - r₂)) * t ^ (1 / 2 : ℝ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr₂_pos.le hr₂_lt1]; ring

private lemma divisorChainRatio_exp_neg_eq {t : ℝ} (ht : 0 < t) :
    divisorChainRatio (Complex.exp (-(t : ℂ))) =
      ((∑' r : ℕ, divisorChainPeriodicTerm t r : ℝ) : ℂ) := by
  rw [divisorChainRatio_def, Complex.ofReal_tsum]; congr 1; ext r
  have h1 : (Complex.exp (-(t : ℂ))) ^ (2 ^ r) =
      Complex.exp (-(((2 : ℝ) ^ (r : ℤ) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_natCast_mul]; congr 1; rw [zpow_natCast]; push_cast; ring
  have h2 : (Complex.exp (-(t : ℂ))) ^ (2 ^ (r + 1)) =
      Complex.exp (-(((2 : ℝ) ^ ((r : ℤ) + 1) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_natCast_mul]; congr 1
    rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast]; push_cast; ring
  have hr1 : 0 < (2 : ℝ) ^ (r : ℤ) * t := mul_pos (zpow_pos zero_lt_two _) ht
  have hr2 : 0 < (2 : ℝ) ^ ((r : ℤ) + 1) * t := mul_pos (zpow_pos zero_lt_two _) ht
  rw [h1, h2]
  have htail : divisorChainTailGen (Complex.exp (-(((2 : ℝ) ^ (r : ℤ) * t : ℝ) : ℂ))) =
      ((divisorChainTailGen (Complex.exp (-(((2 : ℝ) ^ (r : ℤ) * t : ℝ) : ℂ)))).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (divisorChainTailGen_exp_neg_ofReal hr1).1)
  have hbin : binaryPartitionGen (Complex.exp (-(((2 : ℝ) ^ ((r : ℤ) + 1) * t : ℝ) : ℂ))) =
      ((binaryPartitionGen (Complex.exp (-(((2 : ℝ) ^ ((r : ℤ) + 1) * t : ℝ) : ℂ)))).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (binaryPartitionGen_exp_neg_ofReal hr2).1)
  rw [htail, hbin]; rw [divisorChainPeriodicTerm_def]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg]

private lemma tsum_int_split_nat_neg {f : ℤ → ℝ} (hf : Summable f) :
    (∑' r : ℤ, f r) = (∑' r : ℕ, f r) + ∑' k : ℕ, f (-(k + 1 : ℤ)) := by
  have h := summable_int_iff_summable_nat_and_neg.mp hf
  exact tsum_of_nat_of_neg_add_one h.1
    (((summable_nat_add_iff 1).mpr h.2).congr fun k ↦ by rw [Nat.cast_add, Nat.cast_one])

/-- Two-sided comparability between `divisorChainGen (exp (-t))` and
`binaryPartitionGen (exp (-t))` on `(0, 1]`. -/
theorem exists_divisorChainGen_asymp_binaryPartitionGen :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      c₁ * (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re ≤
        (divisorChainGen (Complex.exp (-(t : ℂ)))).re ∧
      (divisorChainGen (Complex.exp (-(t : ℂ)))).re ≤
        c₂ * (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re := by
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, hper_b⟩ := exists_divisorChainPeriodicFactor_bounds
  obtain ⟨C_neg, hC_neg, hneg_b⟩ := exists_divisorChainPeriodicTerm_neg_tail_le
  set t₁ : ℝ := min 1 ((c_lo / (2 * C_neg)) ^ 2); have ht₁_pos : 0 < t₁ := by positivity
  set c₁ : ℝ := min (c_lo / 2) (1 / (binaryPartitionGen (Complex.exp (-(t₁ : ℂ)))).re)
  have hc₁_pos : 0 < c₁ := by have := (binaryPartitionGen_exp_neg_ofReal ht₁_pos).2; positivity
  refine ⟨c₁, hc₁_pos, Real.exp 2 * c_hi, by positivity, fun t ht ↦ ?_⟩
  have hz : ‖Complex.exp (-(t : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, ht.1]
  have hB_ge1 := (binaryPartitionGen_exp_neg_ofReal ht.1).2
  have hF_ge1 := (divisorChainGen_exp_neg_ofReal ht.1).2
  have hF_eq : (divisorChainGen (Complex.exp (-(t : ℂ)))).re =
      Real.exp (2 * t) * (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re *
        (∑' r : ℕ, divisorChainPeriodicTerm t r) := by
    have h := congr_arg Complex.re (divisorChainGen_eq_binaryPartitionGen_mul_ratio hz)
    rw [divisorChainRatio_exp_neg_eq ht.1,
      show (Complex.exp (-(t : ℂ))) ^ 2 = ((Real.exp (-(2 * t)) : ℝ) : ℂ) by
        rw [← Complex.exp_natCast_mul, Complex.ofReal_exp]; congr 1; push_cast; ring,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, (divisorChainGen_exp_neg_ofReal ht.1).1,
      (binaryPartitionGen_exp_neg_ofReal ht.1).1] at h
    have hre : Real.exp (-(2 * t)) * (divisorChainGen (Complex.exp (-(t : ℂ)))).re =
        (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re * (∑' r : ℕ,
          divisorChainPeriodicTerm t r) := by
      simpa using h
    calc (divisorChainGen (Complex.exp (-(t : ℂ)))).re
        = Real.exp (2 * t) * (Real.exp (-(2 * t)) *
            (divisorChainGen (Complex.exp (-(t : ℂ)))).re) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ = _ := by rw [hre]; ring
  have hsplit := tsum_int_split_nat_neg (summable_divisorChainPeriodicTerm ht.1)
  have hneg_nn : 0 ≤ ∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ)) :=
    tsum_nonneg fun k ↦ divisorChainPeriodicTerm_nonneg ht.1 _
  have hper_eq : divisorChainPeriodicFactor t = ∑' r : ℤ, divisorChainPeriodicTerm t r :=
    divisorChainPeriodicFactor_def t
  constructor
  · rcases le_or_gt t t₁ with hle | hgt
    · have hrt : t ^ (1 / 2 : ℝ) ≤ c_lo / (2 * C_neg) :=
        le_trans (Real.rpow_le_rpow ht.1.le (le_trans hle (min_le_right _ _)) (by norm_num))
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
      have hneg_le : (∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ))) ≤ c_lo / 2 :=
        le_trans (hneg_b t ht) (by
          have := mul_le_mul_of_nonneg_left hrt hC_neg.le; field_simp at this ⊢; linarith)
      have hrat_ge : c_lo / 2 ≤ ∑' r : ℕ, divisorChainPeriodicTerm t r := by
        linarith [(hper_b t ht.1).1, hper_eq, hsplit, hneg_le]
      rw [hF_eq]
      calc c₁ * (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re
          ≤ 1 * (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re * (c_lo / 2) := by
            nlinarith [min_le_left (c_lo / 2)
              (1 / (binaryPartitionGen (Complex.exp (-(t₁ : ℂ)))).re)]
        _ ≤ Real.exp (2 * t) * (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re *
              (∑' r : ℕ, divisorChainPeriodicTerm t r) := by
                gcongr; exact Real.one_le_exp (by linarith [ht.1])
    · have hB_le := binaryPartitionGen_exp_neg_antitone ht₁_pos ht.1 hgt.le
      have hB1_pos : 0 < (binaryPartitionGen (Complex.exp (-(t₁ : ℂ)))).re :=
        lt_of_lt_of_le zero_lt_one (binaryPartitionGen_exp_neg_ofReal ht₁_pos).2
      exact le_trans (mul_le_mul (min_le_right _ _) hB_le (by linarith) (by positivity))
        (by rw [one_div_mul_cancel hB1_pos.ne']; exact hF_ge1)
  · have hrat_le : (∑' r : ℕ, divisorChainPeriodicTerm t r) ≤ c_hi := by
      linarith [(hper_b t ht.1).2, hper_eq, hsplit, hneg_nn]
    have hrat_nn : 0 ≤ ∑' r : ℕ, divisorChainPeriodicTerm t r :=
      tsum_nonneg fun r ↦ divisorChainPeriodicTerm_nonneg ht.1 _
    rw [hF_eq]
    calc Real.exp (2 * t) * (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re *
            (∑' r : ℕ, divisorChainPeriodicTerm t r)
        ≤ Real.exp 2 * (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re * c_hi := by
          gcongr; linarith [ht.2]
      _ = Real.exp 2 * c_hi * (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re := by ring

end Nat

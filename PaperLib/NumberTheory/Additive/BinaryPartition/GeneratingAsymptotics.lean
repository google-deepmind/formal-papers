module

public import PaperLib.NumberTheory.Additive.BinaryPartition.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analytic Generating Function and De Bruijn Decomposition for Binary Partitions

This module develops the analytic generating function `PaperLib.Nat.binaryPartitionGen` of the
binary partition function `PaperLib.Nat.binaryPartition`, its logarithmic generating function
`PaperLib.Nat.binaryPartitionLogGen`, and De Bruijn's periodic decomposition on the right
half-plane and angular sector `{z : ℂ | 0 < z.re ∧ |z.im| < z.re}`.

Using Cauchy integral estimates and elementary Taylor remainders, we establish real-axis
asymptotics, first and second derivative asymptotics, cubic Taylor remainder bounds, and sector
difference bounds for `PaperLib.Nat.binaryPartitionLogGen`. All results are proved from standard
Lean axioms.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat
open Complex Filter Topology Metric Set

/-! ### Section 1: Exponential bound and generating function -/

/-- The binary partition function grows slower than any exponential `r ^ n` with `r > 1`. -/
theorem binaryPartition_le_mul_pow {r : ℝ} (hr : 1 < r) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, (binaryPartition n : ℝ) ≤ C * r ^ n := by
  have hr_pos : 0 < r := by linarith
  have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
  have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hinv_pos.le hinv_lt).eventually
      (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 - r⁻¹)))
  set N : ℕ := max N0 1
  have hN_pow : r⁻¹ + (r⁻¹) ^ N ≤ 1 := by linarith [hN0 N (le_max_left _ _)]
  set C : ℝ := max 1 (∑ k ∈ Finset.range (2 * N + 2), (binaryPartition k : ℝ))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < 2 * N + 2
    · have hle_C : (binaryPartition n : ℝ) ≤ C :=
        le_trans (Finset.single_le_sum (f := fun k ↦ (binaryPartition k : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr hlt)) (le_max_right _ _)
      nlinarith [one_le_pow₀ hr.le (n := n)]
    · push Not at hlt
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have h1 := ih (2 * m + 1) (by omega)
        have h2 := ih (m + 1) (by omega)
        have hpow_le : (r⁻¹) ^ (m + 1) ≤ (r⁻¹) ^ N :=
          pow_le_pow_of_le_one hinv_pos.le hinv_lt.le (by omega)
        have hcomb : r⁻¹ + (r⁻¹) ^ (m + 1) ≤ 1 := by linarith
        have hsum_pow : r ^ (2 * m + 1) + r ^ (m + 1) ≤ r ^ (2 * (m + 1)) := by
          have hr_ne : r ≠ 0 := hr_pos.ne'
          have hmul := mul_le_mul_of_nonneg_right hcomb (pow_nonneg hr_pos.le (2 * (m + 1)))
          have hLHS : (r⁻¹ + (r⁻¹) ^ (m + 1)) * r ^ (2 * (m + 1)) =
              r ^ (2 * m + 1) + r ^ (m + 1) := by
            rw [add_mul, inv_pow, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
            have ha : r⁻¹ * (r ^ (2 * m + 1) * r) = r ^ (2 * m + 1) := by field_simp [hr_ne]
            have hb : (r ^ (m + 1))⁻¹ * (r ^ (2 * m + 1) * r) = r ^ (m + 1) := by
              rw [← pow_succ, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, pow_add]
              field_simp [pow_ne_zero _ hr_ne]; ring
            rw [ha, hb]
          linarith
        have hcast : (binaryPartition (m + 1 + (m + 1)) : ℝ) =
            (binaryPartition (2 * m + 1) : ℝ) + (binaryPartition (m + 1) : ℝ) := by
          rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega, binaryPartition_two_mul_add_two,
            Nat.cast_add]
        rw [hcast, show m + 1 + (m + 1) = 2 * (m + 1) by omega]
        nlinarith [lt_of_lt_of_le zero_lt_one (le_max_left 1
          (∑ k ∈ Finset.range (2 * N + 2), (binaryPartition k : ℝ)))]
      · have h1 := ih (2 * k) (by omega)
        have hpow : r ^ (2 * k) ≤ r ^ (2 * k + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hr_pos.le _) hr.le
        rw [binaryPartition_two_mul_add_one]
        nlinarith [lt_of_lt_of_le zero_lt_one (le_max_left 1
          (∑ k ∈ Finset.range (2 * N + 2), (binaryPartition k : ℝ)))]

/-- The binary partition power series is summable on the open unit disk `‖z‖ < 1`. -/
theorem summable_binaryPartition_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (binaryPartition n : ℂ) * z ^ n := by
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hden : 0 < 1 + ‖z‖ := by linarith
  set r : ℝ := 2 / (1 + ‖z‖)
  have hr : 1 < r := (one_lt_div hden).mpr (by linarith)
  have hrz_lt : r * ‖z‖ < 1 := by
    rw [show r * ‖z‖ = 2 * ‖z‖ / (1 + ‖z‖) by simp only [r]; ring, div_lt_one hden]; linarith
  obtain ⟨C, _, hbound⟩ := binaryPartition_le_mul_pow hr
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg (by linarith) hz0) hrz_lt).mul_left C) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg hz0 n)

/-- The analytic generating function `∑' n, b(n) z^n` of the binary partition function. -/
noncomputable def binaryPartitionGen (z : ℂ) : ℂ :=
  ∑' n : ℕ, (binaryPartition n : ℂ) * z ^ n

/-- Definitional unfolding of `PaperLib.Nat.binaryPartitionGen`. -/
theorem binaryPartitionGen_def (z : ℂ) :
    binaryPartitionGen z = ∑' n : ℕ, (binaryPartition n : ℂ) * z ^ n := by
  rw [binaryPartitionGen]

/-- At `z = 0`, the binary partition generating function equals `1`. -/
@[simp]
theorem binaryPartitionGen_zero : binaryPartitionGen 0 = 1 := by
  rw [binaryPartitionGen_def, tsum_eq_single 0]
  · simp [binaryPartition_zero]
  · intro n hn; simp [zero_pow hn]

/-- Functional equation `(1 - z) * F(z) = F(z ^ 2)` on the open unit disk. -/
theorem one_sub_mul_binaryPartitionGen {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) * binaryPartitionGen z = binaryPartitionGen (z ^ 2) := by
  have hsum := summable_binaryPartition_mul_pow hz
  have hsum_shift : Summable fun n : ℕ ↦ (binaryPartition (n + 1) : ℂ) * z ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum_mul : Summable fun n : ℕ ↦ (binaryPartition n : ℂ) * z ^ (n + 1) :=
    (hsum.mul_left z).congr fun n ↦ by ring
  have hsplit : binaryPartitionGen z =
      1 + ∑' n : ℕ, (binaryPartition (n + 1) : ℂ) * z ^ (n + 1) := by
    rw [binaryPartitionGen_def, hsum.tsum_eq_zero_add]; simp [binaryPartition_zero]
  have hmul : z * binaryPartitionGen z = ∑' n : ℕ, (binaryPartition n : ℂ) * z ^ (n + 1) := by
    rw [binaryPartitionGen_def, ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  have hsub : (1 - z) * binaryPartitionGen z =
      1 + ∑' n : ℕ, ((binaryPartition (n + 1) : ℂ) - (binaryPartition n : ℂ)) * z ^ (n + 1) := by
    rw [sub_mul, one_mul, hmul, hsplit, add_sub_assoc, ← hsum_shift.tsum_sub hsum_mul]
    congr 1; exact tsum_congr fun n ↦ by ring
  rw [hsub]
  let g : ℕ → ℂ := fun n ↦
    ((binaryPartition (n + 1) : ℂ) - (binaryPartition n : ℂ)) * z ^ (n + 1)
  have hodd : ∑' n : ℕ, g n = ∑' m : ℕ, g (2 * m + 1) := by
    symm
    refine Function.Injective.tsum_eq (fun a b h ↦ by omega) fun n hn ↦ ?_
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso; apply hn
      simp only [g, show m + m = 2 * m by omega, binaryPartition_two_mul_add_one, sub_self,
        zero_mul]
    · exact ⟨m, rfl⟩
  have hsum2 := summable_binaryPartition_mul_pow (z := z ^ 2) (by
    rw [norm_pow]; nlinarith [norm_nonneg z])
  rw [hodd, binaryPartitionGen_def, hsum2.tsum_eq_zero_add]
  simp only [binaryPartition_zero, Nat.cast_one, pow_zero, mul_one]
  congr 1
  refine tsum_congr fun m ↦ ?_
  simp only [g]
  have hcast : (binaryPartition (2 * m + 1 + 1) : ℂ) - (binaryPartition (2 * m + 1) : ℂ) =
      (binaryPartition (m + 1) : ℂ) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, binaryPartition_two_mul_add_two, Nat.cast_add]
    ring
  rw [hcast, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]

/-- For `t > 0`, `binaryPartitionGen (exp (-t))` is real and at least `1`. -/
theorem binaryPartitionGen_exp_neg_ofReal {t : ℝ} (ht : 0 < t) :
    (binaryPartitionGen (Complex.exp (-(t : ℂ)))).im = 0 ∧
    1 ≤ (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re := by
  have hexp : Complex.exp (-(t : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  have hx_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hx_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_c := summable_binaryPartition_mul_pow (z := ((Real.exp (-t) : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]; exact hx_lt)
  have hsum_r : Summable fun n : ℕ ↦ (binaryPartition n : ℝ) * (Real.exp (-t)) ^ n :=
    Summable.of_norm (hsum_c.norm.congr fun n ↦ by
      rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hx_pos.le, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg hx_pos.le _))])
  have hval : binaryPartitionGen (Complex.exp (-(t : ℂ))) =
      ((∑' n : ℕ, (binaryPartition n : ℝ) * (Real.exp (-t)) ^ n : ℝ) : ℂ) := by
    rw [hexp, binaryPartitionGen_def, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by simp
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  rw [show (1 : ℝ) = (binaryPartition 0 : ℝ) * (Real.exp (-t)) ^ 0 by simp [binaryPartition_zero]]
  exact hsum_r.le_tsum 0 fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx_pos.le _)

/-- Triangle-inequality domination `‖F(z)‖ ≤ Re(F(‖z‖))` on the open unit disk. -/
theorem norm_binaryPartitionGen_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖binaryPartitionGen z‖ ≤ (binaryPartitionGen (‖z‖ : ℂ)).re := by
  have hsum := summable_binaryPartition_mul_pow hz
  have hre : (binaryPartitionGen (‖z‖ : ℂ)).re = ∑' n : ℕ, (binaryPartition n : ℝ) * ‖z‖ ^ n := by
    have h : binaryPartitionGen (‖z‖ : ℂ) =
        ((∑' n : ℕ, (binaryPartition n : ℝ) * ‖z‖ ^ n : ℝ) : ℂ) := by
      rw [binaryPartitionGen_def, Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by simp
    rw [h, Complex.ofReal_re]
  rw [binaryPartitionGen_def, hre]
  calc ‖∑' n : ℕ, (binaryPartition n : ℂ) * z ^ n‖
      ≤ ∑' n : ℕ, ‖(binaryPartition n : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' n : ℕ, (binaryPartition n : ℝ) * ‖z‖ ^ n :=
        tsum_congr fun n ↦ by rw [norm_mul, norm_pow, Complex.norm_natCast]

/-! ### Section 2: Logarithmic generating function -/

/-- The logarithmic generating function `-∑' k, log (1 - exp (-2^k z))` on `Re z > 0`. -/
noncomputable def binaryPartitionLogGen (z : ℂ) : ℂ :=
  -∑' k : ℕ, Complex.log (1 - Complex.exp (-((2 : ℂ) ^ k * z)))

/-- Definitional unfolding of `PaperLib.Nat.binaryPartitionLogGen`. -/
theorem binaryPartitionLogGen_def (z : ℂ) :
    binaryPartitionLogGen z = -∑' k : ℕ, Complex.log (1 - Complex.exp (-((2 : ℂ) ^ k * z))) := by
  rw [binaryPartitionLogGen]

private lemma norm_exp_neg_two_pow_mul (k : ℕ) (z : ℂ) :
    ‖Complex.exp (-((2 : ℂ) ^ k * z))‖ = Real.exp (-((2 : ℝ) ^ k * z.re)) := by
  rw [Complex.norm_exp]; congr 1
  rw [show ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) by norm_cast, Complex.neg_re,
    Complex.re_ofReal_mul]

private lemma one_sub_exp_neg_re_pos {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    0 < (1 - Complex.exp (-((2 : ℂ) ^ k * z))).re := by
  have hlt : ‖Complex.exp (-((2 : ℂ) ^ k * z))‖ < 1 := by
    rw [norm_exp_neg_two_pow_mul, Real.exp_lt_one_iff]
    have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    nlinarith
  simp only [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm (Complex.exp (-((2 : ℂ) ^ k * z)))]

private lemma nat_add_one_le_two_pow (k : ℕ) : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]

private lemma norm_exp_neg_two_pow_le_pow {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) (k : ℕ) :
    ‖Complex.exp (-((2 : ℂ) ^ k * z))‖ ≤ (Real.exp (-δ)) ^ (k + 1) := by
  rw [norm_exp_neg_two_pow_mul, ← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have hk := nat_add_one_le_two_pow k
  push_cast; nlinarith

private lemma norm_log_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w)‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
  rw [show 1 - w = 1 + (-w) by ring]
  have h := Complex.norm_log_one_add_half_le_self (z := -w) (by rwa [norm_neg])
  rwa [norm_neg] at h

private lemma eventually_norm_log_term_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, δ ≤ z.re →
      ‖Complex.log (1 - Complex.exp (-((2 : ℂ) ^ k * z)))‖ ≤
        (3 / 2 : ℝ) * (Real.exp (-δ)) ^ (k + 1) := by
  have hlt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htend : Tendsto (fun k : ℕ ↦ (Real.exp (-δ)) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt).comp (tendsto_add_atTop_nat 1)
  filter_upwards [htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk z hz
  have hnorm := norm_exp_neg_two_pow_le_pow hδ hz k
  exact le_trans (norm_log_one_sub_le (le_trans hnorm hk)) (by gcongr)

private lemma summable_log_one_sub_exp {z : ℂ} (hz : 0 < z.re) :
    Summable fun k : ℕ ↦ Complex.log (1 - Complex.exp (-((2 : ℂ) ^ k * z))) := by
  have hlt : Real.exp (-z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun k : ℕ ↦ (3 / 2 : ℝ) * (Real.exp (-z.re)) ^ (k + 1) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
      ((3 / 2 : ℝ) * Real.exp (-z.re))).congr fun k ↦ by rw [pow_succ]; ring
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_norm_log_term_le hz] with k hk
  exact hk z le_rfl

/-- Functional equation `g(z) - g(2z) = -log(1 - exp(-z))` on `Re z > 0`. -/
theorem binaryPartitionLogGen_sub_two_mul {z : ℂ} (hz : 0 < z.re) :
    binaryPartitionLogGen z - binaryPartitionLogGen (2 * z) =
      -Complex.log (1 - Complex.exp (-z)) := by
  rw [binaryPartitionLogGen_def, binaryPartitionLogGen_def,
    (summable_log_one_sub_exp hz).tsum_eq_zero_add]
  have hshift :
      ∑' k : ℕ, Complex.log (1 - Complex.exp (-((2 : ℂ) ^ (k + 1) * z))) =
        ∑' k : ℕ, Complex.log (1 - Complex.exp (-((2 : ℂ) ^ k * (2 * z)))) :=
    tsum_congr fun k ↦ by congr 3; ring
  rw [hshift, pow_zero, one_mul]; ring

private lemma tendsto_binaryPartitionGen_zero :
    Tendsto (fun w : ℂ ↦ binaryPartitionGen w) (𝓝 0) (𝓝 1) := by
  have hsum : Summable fun n : ℕ ↦ (binaryPartition (n + 1) : ℝ) * (1 / 2 : ℝ) ^ n :=
    (((summable_nat_add_iff 1).mpr (summable_binaryPartition_mul_pow
      (z := ((1 / 2 : ℝ) : ℂ)) (by norm_num)).norm).mul_left 2).congr fun n ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ]; ring
  set M : ℝ := ∑' n : ℕ, (binaryPartition (n + 1) : ℝ) * (1 / 2 : ℝ) ^ n
  have hM : 0 ≤ M := tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hrad : 0 < min (1 / 2 : ℝ) (ε / (M + 1)) :=
    lt_min (by norm_num) (_root_.div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrad] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw_half : ‖w‖ < 1 / 2 := lt_of_lt_of_le hw (min_le_left _ _)
  have hw_eps : ‖w‖ < ε / (M + 1) := lt_of_lt_of_le hw (min_le_right _ _)
  have hsw := summable_binaryPartition_mul_pow (z := w) (by linarith)
  have hsw1 : Summable fun n : ℕ ↦ (binaryPartition (n + 1) : ℂ) * w ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hsw
  have hdiff : binaryPartitionGen w - 1 =
      ∑' n : ℕ, (binaryPartition (n + 1) : ℂ) * w ^ (n + 1) := by
    rw [binaryPartitionGen_def, hsw.tsum_eq_zero_add]; simp [binaryPartition_zero]
  rw [dist_eq_norm, hdiff]
  have hle : ‖∑' n : ℕ, (binaryPartition (n + 1) : ℂ) * w ^ (n + 1)‖ ≤ ‖w‖ * M :=
    calc ‖∑' n : ℕ, (binaryPartition (n + 1) : ℂ) * w ^ (n + 1)‖
        ≤ ∑' n : ℕ, ‖(binaryPartition (n + 1) : ℂ) * w ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm hsw1.norm
      _ ≤ ∑' n : ℕ, ‖w‖ * ((binaryPartition (n + 1) : ℝ) * (1 / 2 : ℝ) ^ n) :=
          hsw1.norm.tsum_le_tsum (fun n ↦ by
            rw [norm_mul, norm_pow, Complex.norm_natCast, pow_succ]
            have hpow := pow_le_pow_left₀ (norm_nonneg w) hw_half.le n
            rw [show (binaryPartition (n + 1) : ℝ) * (‖w‖ ^ n * ‖w‖) =
              ‖w‖ * ((binaryPartition (n + 1) : ℝ) * ‖w‖ ^ n) by ring]
            gcongr)
            (hsum.mul_left ‖w‖)
      _ = ‖w‖ * M := tsum_mul_left
  have h1 : ‖w‖ * (M + 1) < ε := (lt_div_iff₀ (by linarith)).mp hw_eps
  nlinarith [norm_nonneg w]

private lemma tendsto_binaryPartitionLogGen_two_pow_mul {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun k : ℕ ↦ binaryPartitionLogGen ((2 : ℂ) ^ k * z)) atTop (𝓝 0) := by
  have hlt : Real.exp (-z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun j : ℕ ↦ (3 / 2 : ℝ) * (Real.exp (-z.re)) ^ (j + 1) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
      ((3 / 2 : ℝ) * Real.exp (-z.re))).congr fun j ↦ by rw [pow_succ]; ring
  set M : ℝ := ∑' j : ℕ, (3 / 2 : ℝ) * (Real.exp (-z.re)) ^ (j + 1)
  refine squeeze_zero_norm' ?_
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt).mul_const M)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  have hk_re : 0 < ((2 : ℂ) ^ k * z).re := by
    rw [show ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
    positivity
  have hsum_k := summable_log_one_sub_exp hk_re
  rw [binaryPartitionLogGen_def, norm_neg]
  calc ‖∑' j : ℕ, Complex.log (1 - Complex.exp (-((2 : ℂ) ^ j * ((2 : ℂ) ^ k * z))))‖
      ≤ ∑' j : ℕ, ‖Complex.log (1 - Complex.exp (-((2 : ℂ) ^ j * ((2 : ℂ) ^ k * z))))‖ :=
        norm_tsum_le_tsum_norm hsum_k.norm
    _ ≤ ∑' j : ℕ, (Real.exp (-z.re)) ^ k * ((3 / 2 : ℝ) * (Real.exp (-z.re)) ^ (j + 1)) :=
        hsum_k.norm.tsum_le_tsum (fun j ↦ by
          rw [show (2 : ℂ) ^ j * ((2 : ℂ) ^ k * z) = (2 : ℂ) ^ (j + k) * z by rw [pow_add]; ring]
          have hnorm_e := norm_exp_neg_two_pow_le_pow hz le_rfl (j + k)
          have hle_half : (Real.exp (-z.re)) ^ (j + k + 1) ≤ 1 / 2 :=
            le_trans (pow_le_pow_of_le_one (Real.exp_pos _).le hlt.le (by omega)) (hK k hk)
          calc ‖Complex.log (1 - Complex.exp (-((2 : ℂ) ^ (j + k) * z)))‖
              ≤ (3 / 2 : ℝ) * ‖Complex.exp (-((2 : ℂ) ^ (j + k) * z))‖ :=
                norm_log_one_sub_le (le_trans hnorm_e hle_half)
            _ ≤ (3 / 2 : ℝ) * (Real.exp (-z.re)) ^ (j + k + 1) := by gcongr
            _ = (Real.exp (-z.re)) ^ k * ((3 / 2 : ℝ) * (Real.exp (-z.re)) ^ (j + 1)) := by
                rw [show j + k + 1 = k + (j + 1) by omega, pow_add]; ring)
          (hgeom.mul_left _)
    _ = (Real.exp (-z.re)) ^ k * M := tsum_mul_left

/-- Exponential identity `exp (binaryPartitionLogGen z) = binaryPartitionGen (exp (-z))`. -/
theorem exp_binaryPartitionLogGen {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (binaryPartitionLogGen z) = binaryPartitionGen (Complex.exp (-z)) := by
  let H : ℕ → ℂ := fun k ↦
    binaryPartitionGen (Complex.exp (-((2 : ℂ) ^ k * z))) /
      Complex.exp (binaryPartitionLogGen ((2 : ℂ) ^ k * z))
  have hstep : ∀ k : ℕ, H (k + 1) = H k := fun k ↦ by
    set w : ℂ := (2 : ℂ) ^ k * z
    have hw : 0 < w.re := by
      simp only [w, show ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) by norm_cast,
        Complex.re_ofReal_mul]
      positivity
    have hnorm : ‖Complex.exp (-w)‖ < 1 := by
      rw [show w = (2 : ℂ) ^ k * z from rfl, norm_exp_neg_two_pow_mul, Real.exp_lt_one_iff]
      have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      nlinarith
    have hne : 1 - Complex.exp (-w) ≠ 0 := fun h0 ↦ by
      have hre : 0 < (1 - Complex.exp (-w)).re := one_sub_exp_neg_re_pos hz k
      rw [h0, Complex.zero_re] at hre; linarith
    have hF : (1 - Complex.exp (-w)) * binaryPartitionGen (Complex.exp (-w)) =
        binaryPartitionGen (Complex.exp (-(2 * w))) := by
      have h1 := one_sub_mul_binaryPartitionGen hnorm
      rwa [show (Complex.exp (-w)) ^ 2 = Complex.exp (-(2 * w)) by
        rw [sq, ← Complex.exp_add]; congr 1; ring] at h1
    have hG : Complex.exp (binaryPartitionLogGen w) =
        Complex.exp (binaryPartitionLogGen (2 * w)) / (1 - Complex.exp (-w)) := by
      have h2 : binaryPartitionLogGen w =
          binaryPartitionLogGen (2 * w) - Complex.log (1 - Complex.exp (-w)) := by
        linear_combination binaryPartitionLogGen_sub_two_mul hw
      rw [h2, Complex.exp_sub, Complex.exp_log hne]
    have hw_next : (2 : ℂ) ^ (k + 1) * z = 2 * w := by simp only [w, pow_succ]; ring
    dsimp only [H]
    rw [hw_next, ← hF, show (2 : ℂ) ^ k * z = w from rfl, hG]
    field_simp [hne, Complex.exp_ne_zero (binaryPartitionLogGen (2 * w))]
  have hconst : ∀ k : ℕ, H k = H 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k, ih]
  have htend_exp : Tendsto (fun k : ℕ ↦ Complex.exp (-((2 : ℂ) ^ k * z))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ norm_exp_neg_two_pow_le_pow hz le_rfl k)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).comp (tendsto_add_atTop_nat 1))
  have htend_num :
      Tendsto (fun k : ℕ ↦ binaryPartitionGen (Complex.exp (-((2 : ℂ) ^ k * z)))) atTop (𝓝 1) :=
    tendsto_binaryPartitionGen_zero.comp htend_exp
  have htend_den :
      Tendsto (fun k : ℕ ↦ Complex.exp (binaryPartitionLogGen ((2 : ℂ) ^ k * z))) atTop (𝓝 1) := by
    have := (Complex.continuous_exp.tendsto 0).comp (tendsto_binaryPartitionLogGen_two_pow_mul hz)
    simpa [Function.comp_def, Complex.exp_zero] using this
  have htend_H : Tendsto H atTop (𝓝 1) := by
    have := htend_num.div htend_den one_ne_zero
    simpa [H, Pi.div_def, div_one] using this
  have hH0 : H 0 = 1 := tendsto_nhds_unique tendsto_const_nhds (htend_H.congr hconst)
  simp only [H, pow_zero, one_mul] at hH0
  exact ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hH0).symm

/-- On the positive real axis, `binaryPartitionLogGen t` is real-valued. -/
theorem binaryPartitionLogGen_ofReal_im {t : ℝ} (ht : 0 < t) :
    (binaryPartitionLogGen (t : ℂ)).im = 0 := by
  have heq :
      ∑' k : ℕ, Complex.log (1 - Complex.exp (-((2 : ℂ) ^ k * (t : ℂ)))) =
        ((∑' k : ℕ, Real.log (1 - Real.exp (-((2 : ℝ) ^ k * t))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    have hpos : 0 < 1 - Real.exp (-((2 : ℝ) ^ k * t)) := by
      have : 0 < (2 : ℝ) ^ k * t := by positivity
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr this)]
    have harg : 1 - Complex.exp (-((2 : ℂ) ^ k * (t : ℂ))) =
        ((1 - Real.exp (-((2 : ℝ) ^ k * t)) : ℝ) : ℂ) := by push_cast; rfl
    rw [harg, Complex.ofReal_log hpos.le]
  rw [binaryPartitionLogGen_def, heq, ← Complex.ofReal_neg, Complex.ofReal_im]

/-- `binaryPartitionLogGen` is holomorphic on the open right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_binaryPartitionLogGen :
    DifferentiableOn ℂ binaryPartitionLogGen {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let f : ℕ → ℂ → ℂ := fun k z ↦ -Complex.log (1 - Complex.exp (-((2 : ℂ) ^ k * z)))
  have hdiff_part : ∀ N : ℕ,
      DifferentiableOn ℂ (fun z ↦ ∑ k ∈ Finset.range N, f k z) {z : ℂ | 0 < z.re} := fun N ↦
    DifferentiableOn.fun_sum fun k _ z hz ↦ by
      have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - Complex.exp (-((2 : ℂ) ^ k * w))) z :=
        (differentiableAt_const _).sub
          (Complex.differentiableAt_exp.comp z
            ((differentiableAt_const _).mul differentiableAt_id).neg)
      exact ((Complex.differentiableAt_log (Or.inl (one_sub_exp_neg_re_pos hz k))).comp z h1).neg
        |>.differentiableWithinAt
  have hloc : TendstoLocallyUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, f k z)
      (fun z ↦ ∑' k : ℕ, f k z) atTop {z : ℂ | 0 < z.re} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
    intro K hKsub hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨z0, hz0K, hz0min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      have hδ : 0 < z0.re := hKsub hz0K
      have hlt : Real.exp (-z0.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom : Summable fun k : ℕ ↦ (3 / 2 : ℝ) * (Real.exp (-z0.re)) ^ (k + 1) :=
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
          ((3 / 2 : ℝ) * Real.exp (-z0.re))).congr fun k ↦ by rw [pow_succ]; ring
      refine tendstoUniformlyOn_tsum_nat_eventually hgeom ?_
      filter_upwards [eventually_norm_log_term_le hδ] with k hk z hzK
      simpa only [f, norm_neg] using hk z (hz0min hzK)
  exact (hloc.differentiableOn (Eventually.of_forall hdiff_part) hopen).congr fun z _ ↦ by
    simp only [f, binaryPartitionLogGen_def, tsum_neg]

/-! ### Section 3: De Bruijn periodic decomposition -/

/-- Main logarithmic asymptotic term `(-log z)^2 / (2 log 2) + (1/2) (-log z)`. -/
noncomputable def binaryPartitionLogMain (z : ℂ) : ℂ :=
  (-Complex.log z) ^ 2 / (2 * (Real.log 2 : ℂ)) + (1 / 2 : ℂ) * (-Complex.log z)

/-- Definitional unfolding of `PaperLib.Nat.binaryPartitionLogMain`. -/
theorem binaryPartitionLogMain_def (z : ℂ) :
    binaryPartitionLogMain z =
      (-Complex.log z) ^ 2 / (2 * (Real.log 2 : ℂ)) + (1 / 2 : ℂ) * (-Complex.log z) := by
  rw [binaryPartitionLogMain]

/-- Analytic remainder series in De Bruijn's decomposition. -/
noncomputable def binaryPartitionLogRem (z : ℂ) : ℂ :=
  ∑' k : ℕ, -Complex.log ((1 - Complex.exp (-(((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) * z))) /
    ((((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) * z)))

/-- Definitional unfolding of `PaperLib.Nat.binaryPartitionLogRem`. -/
theorem binaryPartitionLogRem_def (z : ℂ) :
    binaryPartitionLogRem z =
      ∑' k : ℕ, -Complex.log ((1 - Complex.exp (-(((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) * z))) /
        ((((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℂ) * z))) := by
  rw [binaryPartitionLogRem]

/-- The `2`-multiplicatively periodic oscillatory function in De Bruijn's decomposition. -/
noncomputable def binaryPartitionPeriodic (z : ℂ) : ℂ :=
  binaryPartitionLogGen z - binaryPartitionLogMain z + binaryPartitionLogRem z

/-- Definitional unfolding of `PaperLib.Nat.binaryPartitionPeriodic`. -/
theorem binaryPartitionPeriodic_def (z : ℂ) :
    binaryPartitionPeriodic z =
      binaryPartitionLogGen z - binaryPartitionLogMain z + binaryPartitionLogRem z := by
  rw [binaryPartitionPeriodic]

private lemma two_zpow_cast (n : ℤ) : ((2 : ℝ) : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) :=
  (Complex.ofReal_zpow 2 n).symm

private lemma two_zpow_neg_succ (k : ℕ) :
    (2 : ℝ) ^ (-((k : ℤ) + 1)) = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, ← inv_pow, one_div]

private lemma div_mem_slitPlane_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    a / b ∈ Complex.slitPlane := by
  by_contra h
  simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at h
  have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hb; linarith
  have hdiv_real : a / b = ((a / b).re : ℂ) := Complex.ext rfl (by simp [h.2])
  have ha_eq : a = ((a / b).re : ℂ) * b := by rw [← hdiv_real, div_mul_cancel₀ _ hb_ne]
  have hare : a.re = (a / b).re * b.re := by
    calc a.re = (((a / b).re : ℂ) * b).re := congrArg Complex.re ha_eq
      _ = (a / b).re * b.re := Complex.re_ofReal_mul _ _
  nlinarith [h.1]

private lemma log_div_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a / b) = Complex.log a - Complex.log b := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at ha; linarith
  have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hb; linarith
  have hbinv_re : 0 < b⁻¹.re := by
    rw [Complex.inv_re]; exact _root_.div_pos hb (Complex.normSq_pos.mpr hb_ne)
  have harg_a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have harg_binv := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hbinv_re))
  have harg_b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have hmul := (Complex.log_mul_eq_add_log_iff ha_ne (inv_ne_zero hb_ne)).mpr
    ⟨by linarith, by linarith⟩
  have hlog_inv : Complex.log b⁻¹ = -Complex.log b :=
    Complex.log_inv b (by linarith [Real.pi_pos])
  rw [div_eq_mul_inv, hmul, hlog_inv, sub_eq_add_neg]

private lemma norm_log_one_sub_exp_neg_div_le {w : ℂ} (hw_ne : w ≠ 0) (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log ((1 - Complex.exp (-w)) / w)‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
  have hdiff : ‖(1 - Complex.exp (-w)) / w - 1‖ ≤ ‖w‖ := by
    rw [show (1 - Complex.exp (-w)) / w - 1 = -(Complex.exp (-w) - 1 - (-w)) / w by
      field_simp [hw_ne]; ring, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.mpr hw_ne), ← sq]
    simpa [norm_neg] using Complex.norm_exp_sub_one_sub_id_le (x := -w) (by rw [norm_neg]; linarith)
  rw [show (1 - Complex.exp (-w)) / w = 1 + ((1 - Complex.exp (-w)) / w - 1) by ring]
  exact le_trans (Complex.norm_log_one_add_half_le_self (le_trans hdiff hw)) (by gcongr)

private lemma eventually_norm_logRem_term_le (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ R →
      ‖-Complex.log ((1 - Complex.exp (-(((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z))) /
        ((((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z)))‖ ≤
        (3 / 2 : ℝ) * R * (1 / 2 : ℝ) ^ (k + 1) := by
  have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * R) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).mul_const R
  filter_upwards [htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with k hk z hz hzr
  rw [two_zpow_cast, two_zpow_neg_succ]
  set w : ℂ := (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * z
  have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (fun h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith)
  have hw_norm : ‖w‖ = (1 / 2 : ℝ) ^ (k + 1) * ‖z‖ := by
    simp only [w, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
  have hw_le : ‖w‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * R := by rw [hw_norm]; gcongr
  rw [norm_neg]
  calc ‖Complex.log ((1 - Complex.exp (-w)) / w)‖
      ≤ (3 / 2 : ℝ) * ‖w‖ := norm_log_one_sub_exp_neg_div_le hw_ne (le_trans hw_le hk)
    _ ≤ (3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * R) := by gcongr
    _ = (3 / 2 : ℝ) * R * (1 / 2 : ℝ) ^ (k + 1) := by ring

private lemma summable_logRem_terms {z : ℂ} (hz : 0 < z.re) :
    Summable fun k : ℕ ↦
      -Complex.log ((1 - Complex.exp (-(((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z))) /
        ((((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z))) := by
  have hgeom : Summable fun k : ℕ ↦ (3 / 2 : ℝ) * ‖z‖ * (1 / 2 : ℝ) ^ (k + 1) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      ((3 / 2 : ℝ) * ‖z‖ * (1 / 2 : ℝ))).congr fun k ↦ by rw [pow_succ]; ring
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_norm_logRem_term_le ‖z‖] with k hk
  exact hk z hz le_rfl

private lemma binaryPartitionLogMain_sub_two_mul {z : ℂ} (hz : 0 < z.re) :
    binaryPartitionLogMain z - binaryPartitionLogMain (2 * z) = -Complex.log z := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith
  have hlog2 : Complex.log (2 * z) = (Real.log 2 : ℂ) + Complex.log z := by
    rw [mul_comm, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    exact Complex.log_mul_ofReal 2 (by norm_num) z hz_ne
  have hl2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  rw [binaryPartitionLogMain_def, binaryPartitionLogMain_def, hlog2]
  field_simp [hl2_ne]; ring

private lemma binaryPartitionLogRem_two_mul {z : ℂ} (hz : 0 < z.re) :
    binaryPartitionLogRem (2 * z) =
      -Complex.log ((1 - Complex.exp (-z)) / z) + binaryPartitionLogRem z := by
  have h2z : 0 < (2 * z).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; linarith
  rw [binaryPartitionLogRem_def, binaryPartitionLogRem_def,
    (summable_logRem_terms h2z).tsum_eq_zero_add]
  congr 1
  · have h0 : ((2 : ℝ) : ℂ) ^ (-(((0 : ℕ) : ℤ) + 1)) * (2 * z) = z := by
      rw [two_zpow_cast]; norm_num; ring
    rw [h0]
  · refine tsum_congr fun k ↦ ?_
    have hk : ((2 : ℝ) : ℂ) ^ (-(((k + 1 : ℕ) : ℤ) + 1)) * (2 * z) =
        ((2 : ℝ) : ℂ) ^ (-((k : ℤ) + 1)) * z := by
      rw [two_zpow_cast, two_zpow_cast, two_zpow_neg_succ (k + 1), two_zpow_neg_succ k]
      push_cast; rw [pow_succ]; ring
    rw [hk]

/-- Multiplicative `2`-periodicity `P(2z) = P(z)` on the open right half-plane `{0 < Re z}`. -/
theorem binaryPartitionPeriodic_two_mul {z : ℂ} (hz : 0 < z.re) :
    binaryPartitionPeriodic (2 * z) = binaryPartitionPeriodic z := by
  have h1 := binaryPartitionLogGen_sub_two_mul hz
  have h2 := binaryPartitionLogMain_sub_two_mul hz
  have h3 := binaryPartitionLogRem_two_mul hz
  have h4 := log_div_of_re_pos
    (by simpa only [pow_zero, one_mul] using one_sub_exp_neg_re_pos hz 0) hz
  rw [binaryPartitionPeriodic_def, binaryPartitionPeriodic_def]
  linear_combination -h1 + h2 + h3 - h4

private lemma binaryPartitionPeriodic_zpow_two_mul {z : ℂ} (hz : 0 < z.re) (k : ℤ) :
    binaryPartitionPeriodic ((((2 : ℝ) ^ k : ℝ) : ℂ) * z) = binaryPartitionPeriodic z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hre : 0 < ((((2 : ℝ) ^ (n : ℤ) : ℝ) : ℂ) * z).re := by
      rw [Complex.re_ofReal_mul]; positivity
    have hmul : ((((2 : ℝ) ^ ((n : ℤ) + 1) : ℝ) : ℂ) * z) =
        2 * ((((2 : ℝ) ^ (n : ℤ) : ℝ) : ℂ) * z) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
    rw [hmul, binaryPartitionPeriodic_two_mul hre, ih]
  | pred n ih =>
    have hre : 0 < ((((2 : ℝ) ^ (-(n : ℤ) - 1) : ℝ) : ℂ) * z).re := by
      rw [Complex.re_ofReal_mul]; positivity
    have hmul : 2 * ((((2 : ℝ) ^ (-(n : ℤ) - 1) : ℝ) : ℂ) * z) =
        ((((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) * z) := by
      have hr : (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n : ℤ) - 1) * 2 := by
        rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      rw [hr]; push_cast; ring
    rw [← binaryPartitionPeriodic_two_mul hre, hmul, ih]

private lemma differentiableOn_binaryPartitionLogMain_re_pos :
    DifferentiableOn ℂ binaryPartitionLogMain {z : ℂ | 0 < z.re} := by
  intro z hz
  have hlog := Complex.differentiableAt_log (Or.inl hz)
  have h1 : DifferentiableAt ℂ (fun w ↦ (-Complex.log w) ^ 2 / (2 * (Real.log 2 : ℂ)) +
      (1 / 2 : ℂ) * (-Complex.log w)) z :=
    ((hlog.neg.pow 2).div_const _).add ((differentiableAt_const _).mul hlog.neg)
  exact (h1.congr_of_eventuallyEq
    (Eventually.of_forall binaryPartitionLogMain_def)).differentiableWithinAt

private lemma differentiableOn_binaryPartitionLogRem_re_pos :
    DifferentiableOn ℂ binaryPartitionLogRem {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let f : ℕ → ℂ → ℂ := fun k z ↦
    -Complex.log ((1 - Complex.exp (-(((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z))) /
      ((((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z)))
  have hdiff_part : ∀ N : ℕ,
      DifferentiableOn ℂ (fun z ↦ ∑ k ∈ Finset.range N, f k z) {z : ℂ | 0 < z.re} := fun N ↦
    DifferentiableOn.fun_sum fun k _ z hz ↦ by
      have hz' : 0 < z.re := hz
      set c : ℝ := (1 / 2 : ℝ) ^ (k + 1)
      have hc_pos : 0 < c := by positivity
      have hw_re : 0 < ((c : ℂ) * z).re := by rw [Complex.re_ofReal_mul]; positivity
      have hw_ne : (c : ℂ) * z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; linarith
      have hslit := div_mem_slitPlane_of_re_pos
        (by simpa only [pow_zero, one_mul] using one_sub_exp_neg_re_pos hw_re 0) hw_re
      have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - Complex.exp (-((c : ℂ) * w))) z :=
        (differentiableAt_const _).sub
          (Complex.differentiableAt_exp.comp z
            ((differentiableAt_const _).mul differentiableAt_id).neg)
      have hd := ((Complex.differentiableAt_log hslit).comp z
        (hnum.div ((differentiableAt_const _).mul differentiableAt_id) hw_ne)).neg
      have hfk : f k = fun w ↦ -Complex.log ((1 - Complex.exp (-((c : ℂ) * w))) / ((c : ℂ) * w)) :=
        funext fun w ↦ by simp only [f, two_zpow_cast, two_zpow_neg_succ, c]
      rw [hfk]
      exact hd.differentiableWithinAt
  have hloc : TendstoLocallyUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, f k z)
      (fun z ↦ ∑' k : ℕ, f k z) atTop {z : ℂ | 0 < z.re} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
    intro K hKsub hKcomp
    obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
    set R' : ℝ := max 0 R
    have hgeom : Summable fun k : ℕ ↦ (3 / 2 : ℝ) * R' * (1 / 2 : ℝ) ^ (k + 1) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        ((3 / 2 : ℝ) * R' * (1 / 2 : ℝ))).congr fun k ↦ by rw [pow_succ]; ring
    refine tendstoUniformlyOn_tsum_nat_eventually hgeom ?_
    filter_upwards [eventually_norm_logRem_term_le R'] with k hk z hzK
    have hz_norm : ‖z‖ ≤ R' := le_trans (by simpa [Metric.mem_closedBall] using hR hzK)
      (le_max_right _ _)
    exact hk z (hKsub hzK) hz_norm
  exact (hloc.differentiableOn (Eventually.of_forall hdiff_part) hopen).congr fun z _ ↦
    (binaryPartitionLogRem_def z).symm

/-- `binaryPartitionPeriodic` is holomorphic on the open right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_binaryPartitionPeriodic :
    DifferentiableOn ℂ binaryPartitionPeriodic {z : ℂ | 0 < z.re} :=
  ((differentiableOn_binaryPartitionLogGen.sub differentiableOn_binaryPartitionLogMain_re_pos).add
    differentiableOn_binaryPartitionLogRem_re_pos).congr fun z _ ↦
      (binaryPartitionPeriodic_def z).symm

/-- On the positive real axis, `binaryPartitionPeriodic t` is real-valued. -/
theorem binaryPartitionPeriodic_ofReal_im {t : ℝ} (ht : 0 < t) :
    (binaryPartitionPeriodic (t : ℂ)).im = 0 := by
  have hmain_im : (binaryPartitionLogMain (t : ℂ)).im = 0 := by
    have hval : binaryPartitionLogMain (t : ℂ) =
        (((-Real.log t) ^ 2 / (2 * Real.log 2) + (1 / 2) * (-Real.log t) : ℝ) : ℂ) := by
      rw [binaryPartitionLogMain_def, ← Complex.ofReal_log ht.le]; push_cast; rfl
    rw [hval, Complex.ofReal_im]
  have hrem_im : (binaryPartitionLogRem (t : ℂ)).im = 0 := by
    have hval : binaryPartitionLogRem (t : ℂ) =
        ((∑' k : ℕ, -Real.log ((1 - Real.exp (-((1 / 2 : ℝ) ^ (k + 1) * t))) /
          ((1 / 2 : ℝ) ^ (k + 1) * t)) : ℝ) : ℂ) := by
      rw [binaryPartitionLogRem_def, Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      set x : ℝ := (1 / 2 : ℝ) ^ (k + 1) * t
      have hx_pos : 0 < x := by positivity
      have hdiv_pos : 0 < (1 - Real.exp (-x)) / x :=
        _root_.div_pos (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)]) hx_pos
      have harg : (1 - Complex.exp (-(((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * (t : ℂ)))) /
          ((((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * (t : ℂ))) = (((1 - Real.exp (-x)) / x : ℝ) : ℂ) := by
        rw [two_zpow_cast, two_zpow_neg_succ]
        simp only [x]; push_cast; rfl
      rw [harg, ← Complex.ofReal_log hdiv_pos.le, Complex.ofReal_neg]
    rw [hval, Complex.ofReal_im]
  rw [binaryPartitionPeriodic_def, Complex.add_im, Complex.sub_im,
    binaryPartitionLogGen_ofReal_im ht, hmain_im, hrem_im]
  ring

private lemma norm_binaryPartitionLogRem_le {z : ℂ} (hz : 0 < z.re) (hnorm : ‖z‖ ≤ 1) :
    ‖binaryPartitionLogRem z‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
  have hsum := summable_logRem_terms hz
  have hgeom : Summable fun k : ℕ ↦ (3 / 2 : ℝ) * ‖z‖ * (1 / 2 : ℝ) ^ (k + 1) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      ((3 / 2 : ℝ) * ‖z‖ * (1 / 2 : ℝ))).congr fun k ↦ by rw [pow_succ]; ring
  have htsum_half : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    have h1 : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ, mul_comm]
    rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]; norm_num
  rw [binaryPartitionLogRem_def]
  calc ‖∑' k : ℕ, -Complex.log ((1 - Complex.exp (-(((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z))) /
          ((((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z)))‖
      ≤ ∑' k : ℕ, ‖-Complex.log ((1 - Complex.exp (-(((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z))) /
          ((((2 : ℝ) ^ (-((k : ℤ) + 1)) : ℂ) * z)))‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' k : ℕ, (3 / 2 : ℝ) * ‖z‖ * (1 / 2 : ℝ) ^ (k + 1) :=
        hsum.norm.tsum_le_tsum (fun k ↦ by
          rw [two_zpow_cast, two_zpow_neg_succ, norm_neg]
          set w : ℂ := (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * z
          have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
            (fun h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith)
          have hw_norm : ‖w‖ = (1 / 2 : ℝ) ^ (k + 1) * ‖z‖ := by
            simp only [w, norm_mul, Complex.norm_real]
            rw [Real.norm_of_nonneg (by positivity)]
          have hw_half : ‖w‖ ≤ 1 / 2 := by
            have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
              pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
            rw [hw_norm]; nlinarith [norm_nonneg z]
          calc ‖Complex.log ((1 - Complex.exp (-w)) / w)‖
              ≤ (3 / 2 : ℝ) * ‖w‖ := norm_log_one_sub_exp_neg_div_le hw_ne hw_half
            _ = (3 / 2 : ℝ) * ‖z‖ * (1 / 2 : ℝ) ^ (k + 1) := by rw [hw_norm]; ring) hgeom
    _ = (3 / 2 : ℝ) * ‖z‖ * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := tsum_mul_left
    _ = (3 / 2 : ℝ) * ‖z‖ := by rw [htsum_half, mul_one]

/-- Linear bound `‖binaryPartitionLogRem z‖ ≤ C * ‖z‖` on the right half of the unit disk. -/
theorem exists_binaryPartitionLogRem_bound :
    ∃ C > (0 : ℝ), ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ 1 →
      ‖binaryPartitionLogRem z‖ ≤ C * ‖z‖ :=
  ⟨3 / 2, by norm_num, fun _ hz hnorm ↦ norm_binaryPartitionLogRem_le hz hnorm⟩

/-- Uniform bound on `binaryPartitionPeriodic` across the sector `|Im z| ≤ (3 / 4) Re z`. -/
theorem exists_binaryPartitionPeriodic_bound :
    ∃ C > (0 : ℝ), ∀ z : ℂ, 0 < z.re → |z.im| ≤ z.re * (3 / 4) →
      ‖binaryPartitionPeriodic z‖ ≤ C := by
  let K : Set ℂ := {w : ℂ | 1 ≤ w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ w.re * (3 / 4)}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs (Complex.continuous_re.mul continuous_const)))
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨4, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |w.re| = w.re := abs_of_nonneg (by linarith [hw.1])
    linarith [Complex.norm_le_abs_re_add_abs_im w, hw.2.1, hw.2.2]
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_sub : K ⊆ {w : ℂ | 0 < w.re} := fun w hw ↦ by
    change 1 ≤ w.re ∧ _ at hw; change 0 < w.re; linarith [hw.1]
  obtain ⟨C0, hC0⟩ := hK_compact.exists_bound_of_continuousOn
    (differentiableOn_binaryPartitionPeriodic.mono hK_sub).continuousOn
  refine ⟨max 1 C0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz him ↦ ?_⟩
  set m : ℤ := ⌊Real.log z.re / Real.log 2⌋
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_le : (2 : ℝ) ^ m ≤ z.re := by
    have h1 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp
      (Int.floor_le (Real.log z.re / Real.log 2)))
    rw [Real.exp_log hz, mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.rpow_intCast] at h1
    exact h1
  have h2m_lt : z.re < 2 * (2 : ℝ) ^ m := by
    have h1 := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2_pos).mp
      (Int.lt_floor_add_one (Real.log z.re / Real.log 2)))
    rw [Real.exp_log hz, add_mul, one_mul, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm (m : ℝ), Real.exp_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast, mul_comm] at h1
    exact h1
  set w : ℂ := (((2 : ℝ) ^ (-m) : ℝ) : ℂ) * z
  have h2nm_pos : (0 : ℝ) < (2 : ℝ) ^ (-m) := by positivity
  have hw_re : w.re = (2 : ℝ) ^ (-m) * z.re := Complex.re_ofReal_mul _ _
  have hw_im : w.im = (2 : ℝ) ^ (-m) * z.im := Complex.im_ofReal_mul _ _
  have hw_mem : w ∈ K := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hw_re, zpow_neg]; exact (one_le_inv_mul₀ h2m_pos).mpr h2m_le
    · rw [hw_re, zpow_neg]
      linarith [(inv_mul_lt_iff₀ h2m_pos).mpr (by linarith : z.re < (2 : ℝ) ^ m * 2)]
    · rw [hw_im, hw_re, abs_mul, abs_of_pos h2nm_pos]
      linarith [mul_le_mul_of_nonneg_left him h2nm_pos.le]
  rw [← binaryPartitionPeriodic_zpow_two_mul hz (-m)]
  exact le_trans (hC0 w hw_mem) (le_max_right _ _)

/-! ### Section 4: Derivative, real-axis, and sector Taylor bounds -/

/-- Real-axis asymptotic expansion of `binaryPartitionLogGen t` for `t ∈ (0, 1 / 2)`. -/
theorem exists_binaryPartitionLogGen_real_asymp :
    ∃ C > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      |(binaryPartitionLogGen (t : ℂ)).re -
        ((Real.log (1 / t)) ^ 2 / (2 * Real.log 2) + (1 / 2) * Real.log (1 / t) +
          (binaryPartitionPeriodic (t : ℂ)).re)| ≤ C * t := by
  refine ⟨3 / 2, by norm_num, fun t ht ↦ ?_⟩
  have hlog : -Complex.log (t : ℂ) = (Real.log (1 / t) : ℂ) := by
    rw [← Complex.ofReal_log ht.1.le, ← Complex.ofReal_neg, one_div, Real.log_inv]
  have hmain_re : (binaryPartitionLogMain (t : ℂ)).re =
      (Real.log (1 / t)) ^ 2 / (2 * Real.log 2) + (1 / 2) * Real.log (1 / t) := by
    have hval : binaryPartitionLogMain (t : ℂ) =
        (((Real.log (1 / t)) ^ 2 / (2 * Real.log 2) + (1 / 2) * Real.log (1 / t) : ℝ) : ℂ) := by
      rw [binaryPartitionLogMain_def, hlog]; push_cast; rfl
    rw [hval, Complex.ofReal_re]
  have hdiff : (binaryPartitionLogGen (t : ℂ)).re -
      ((Real.log (1 / t)) ^ 2 / (2 * Real.log 2) + (1 / 2) * Real.log (1 / t) +
        (binaryPartitionPeriodic (t : ℂ)).re) = -(binaryPartitionLogRem (t : ℂ)).re := by
    have hdec : binaryPartitionLogGen (t : ℂ) =
        binaryPartitionLogMain (t : ℂ) + binaryPartitionPeriodic (t : ℂ) -
          binaryPartitionLogRem (t : ℂ) := by rw [binaryPartitionPeriodic_def]; ring
    rw [hdec, Complex.sub_re, Complex.add_re, hmain_re]; ring
  have hnorm_t : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  rw [hdiff, abs_neg]
  calc |(binaryPartitionLogRem (t : ℂ)).re|
      ≤ ‖binaryPartitionLogRem (t : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ (3 / 2 : ℝ) * ‖(t : ℂ)‖ :=
        norm_binaryPartitionLogRem_le (by simpa using ht.1) (by rw [hnorm_t]; linarith [ht.2])
    _ = (3 / 2 : ℝ) * t := by rw [hnorm_t]

private lemma deriv_ofReal_im_eq_zero {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℂ f (t : ℂ)) (him : ∀ s : ℝ, 0 < s → (f (s : ℂ)).im = 0) :
    (deriv f (t : ℂ)).im = 0 := by
  have hd_im : HasDerivAt (fun s : ℝ ↦ (f (s : ℂ)).im) (deriv f (t : ℂ)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt.comp_ofReal
  have hzero : HasDerivAt (fun s : ℝ ↦ (f (s : ℂ)).im) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact him s hs)
  exact hd_im.unique hzero

private lemma hasDerivAt_binaryPartitionLogMain {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt binaryPartitionLogMain
      (Complex.log z / (z * (Real.log 2 : ℂ)) - 1 / (2 * z)) z := by
  have hlog := Complex.hasDerivAt_log (Or.inl hz)
  have hsum := ((hlog.neg.pow 2).div_const (2 * (Real.log 2 : ℂ))).add (hlog.neg.const_mul (1 / 2))
  have hl2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith
  have hfn : binaryPartitionLogMain =
      (fun w ↦ (-Complex.log w) ^ 2 / (2 * (Real.log 2 : ℂ))) +
        fun w ↦ (1 / 2 : ℂ) * (-Complex.log w) := funext binaryPartitionLogMain_def
  rw [hfn]
  convert hsum using 1
  simp only [Pi.neg_apply]
  field_simp [hl2_ne, hz_ne]; ring

private lemma hasDerivAt_deriv_binaryPartitionLogMain {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (deriv binaryPartitionLogMain)
      ((1 - Complex.log z) / (z ^ 2 * (Real.log 2 : ℂ)) + 1 / (2 * z ^ 2)) z := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith
  have hl2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have h1 := (Complex.hasDerivAt_log (Or.inl hz)).div
    ((hasDerivAt_id z).mul_const (Real.log 2 : ℂ)) (mul_ne_zero hz_ne hl2_ne)
  have h2 := (hasDerivAt_const z (1 : ℂ)).div
    ((hasDerivAt_id z).const_mul 2) (mul_ne_zero two_ne_zero hz_ne)
  have hdiff : HasDerivAt (fun w ↦ Complex.log w / (w * (Real.log 2 : ℂ)) - 1 / (2 * w))
      ((1 - Complex.log z) / (z ^ 2 * (Real.log 2 : ℂ)) + 1 / (2 * z ^ 2)) z := by
    have hsub := h1.sub h2
    have hfeq : (fun w ↦ Complex.log w / (w * (Real.log 2 : ℂ)) - 1 / (2 * w)) =
        (Complex.log / fun y ↦ id y * (Real.log 2 : ℂ)) - (fun _ ↦ 1) / fun y ↦ 2 * id y := rfl
    rw [hfeq]
    convert hsub using 1
    simp only [id_eq]
    field_simp [hl2_ne, hz_ne]; ring
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact (hasDerivAt_binaryPartitionLogMain hw).deriv

private lemma mem_sector_of_mem_closedBall_third {t : ℝ} (ht : 0 < t) (ht2 : t < 1 / 2)
    {w : ℂ} (hw : w ∈ Metric.closedBall (t : ℂ) (t / 3)) :
    0 < w.re ∧ 2 * t / 3 ≤ w.re ∧ |w.im| ≤ w.re * (3 / 4) ∧ ‖w‖ ≤ 4 * t / 3 ∧ ‖w‖ ≤ 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hre_diff : |w.re - t| ≤ t / 3 := by
    simpa using le_trans (Complex.abs_re_le_norm (w - (t : ℂ))) hw
  have him_le : |w.im| ≤ t / 3 := by
    simpa using le_trans (Complex.abs_im_le_norm (w - (t : ℂ))) hw
  have hre_ge : 2 * t / 3 ≤ w.re := by linarith [(abs_le.mp hre_diff).1]
  have hnorm_w : ‖w‖ ≤ 4 * t / 3 := by
    have h1 := norm_le_norm_sub_add w (t : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at h1; linarith
  exact ⟨by linarith, hre_ge, by linarith, hnorm_w, by linarith⟩

/-- Asymptotic bounds and reality of the first two derivatives of `binaryPartitionLogGen`. -/
theorem exists_binaryPartitionLogGen_deriv_bounds :
    ∃ C > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (deriv binaryPartitionLogGen (t : ℂ)).im = 0 ∧
      (deriv (deriv binaryPartitionLogGen) (t : ℂ)).im = 0 ∧
      ‖deriv binaryPartitionLogGen (t : ℂ) -
          ((-Real.log (1 / t) / (t * Real.log 2) : ℝ) : ℂ)‖ ≤ C / t ∧
      ‖deriv (deriv binaryPartitionLogGen) (t : ℂ) -
          ((Real.log (1 / t) / (t ^ 2 * Real.log 2) : ℝ) : ℂ)‖ ≤ C / t ^ 2 := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_binaryPartitionPeriodic_bound
  set M : ℝ := Cp + 2
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := max (1 / 2 + 3 * M) (1 / Real.log 2 + 1 / 2 + 18 * M)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let h : ℂ → ℂ := fun z ↦ binaryPartitionPeriodic z - binaryPartitionLogRem z
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | 0 < z.re} :=
    differentiableOn_binaryPartitionPeriodic.sub
      differentiableOn_binaryPartitionLogRem_re_pos
  have hderiv_diff := differentiableOn_binaryPartitionLogGen.deriv hopen
  have hderiv_im : ∀ s : ℝ, 0 < s → (deriv binaryPartitionLogGen (s : ℂ)).im = 0 := fun s hs ↦
    deriv_ofReal_im_eq_zero hs
      (differentiableOn_binaryPartitionLogGen.differentiableAt (hopen.mem_nhds (by simpa using hs)))
      (fun u hu ↦ binaryPartitionLogGen_ofReal_im hu)
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_re : (t : ℂ) ∈ {z : ℂ | 0 < z.re} := by simpa using ht_pos
  have hsub_ball : Metric.closedBall (t : ℂ) (t / 3) ⊆ {z : ℂ | 0 < z.re} := fun w hw ↦
    (mem_sector_of_mem_closedBall_third ht_pos ht.2 hw).1
  have hh_dc : DiffContOnCl ℂ h (Metric.ball (t : ℂ) (t / 3)) :=
    ⟨hh_diff.mono (Metric.ball_subset_closedBall.trans hsub_ball),
      hh_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub_ball)⟩
  have hh_bound : ∀ w ∈ Metric.sphere (t : ℂ) (t / 3), ‖h w‖ ≤ M := fun w hw ↦ by
    have hsec := mem_sector_of_mem_closedBall_third ht_pos ht.2 (Metric.sphere_subset_closedBall hw)
    have hrem := norm_binaryPartitionLogRem_le hsec.1 hsec.2.2.2.2
    linarith [norm_sub_le (binaryPartitionPeriodic w) (binaryPartitionLogRem w),
      hCp w hsec.1 hsec.2.2.1, hsec.2.2.2.2]
  have hh_d1 : ‖deriv h (t : ℂ)‖ ≤ 3 * M / t := by
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by linarith : 0 < t / 3) hh_dc hh_bound
    rwa [show M / (t / 3) = 3 * M / t by ring] at h1
  have hh_d2 : ‖deriv (deriv h) (t : ℂ)‖ ≤ 18 * M / t ^ 2 := by
    have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (by linarith : 0 < t / 3) hh_dc hh_bound
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    rwa [show (Nat.factorial 2 : ℝ) * M / (t / 3) ^ 2 = 18 * M / t ^ 2 by
      norm_num [Nat.factorial]; ring] at h2
  have heq_fn : binaryPartitionLogGen = fun z ↦ binaryPartitionLogMain z + h z :=
    funext fun z ↦ by simp only [h, binaryPartitionPeriodic_def]; ring
  have hsum_d1 : deriv binaryPartitionLogGen (t : ℂ) =
      deriv binaryPartitionLogMain (t : ℂ) + deriv h (t : ℂ) := by
    rw [heq_fn]
    exact deriv_add
      (differentiableOn_binaryPartitionLogMain_re_pos.differentiableAt (hopen.mem_nhds ht_re))
      (hh_diff.differentiableAt (hopen.mem_nhds ht_re))
  have hsum_d2 : deriv (deriv binaryPartitionLogGen) (t : ℂ) =
      deriv (deriv binaryPartitionLogMain) (t : ℂ) + deriv (deriv h) (t : ℂ) := by
    have hev : deriv binaryPartitionLogGen =ᶠ[𝓝 (t : ℂ)]
        fun z ↦ deriv binaryPartitionLogMain z + deriv h z := by
      filter_upwards [hopen.mem_nhds ht_re] with z hz
      rw [heq_fn]
      exact deriv_add
        (differentiableOn_binaryPartitionLogMain_re_pos.differentiableAt (hopen.mem_nhds hz))
        (hh_diff.differentiableAt (hopen.mem_nhds hz))
    rw [hev.deriv_eq]
    exact deriv_add
      ((differentiableOn_binaryPartitionLogMain_re_pos.deriv hopen).differentiableAt
        (hopen.mem_nhds ht_re))
      ((hh_diff.deriv hopen).differentiableAt (hopen.mem_nhds ht_re))
  have hlog_t : Complex.log (t : ℂ) = ((-Real.log (1 / t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log ht_pos.le, one_div, Real.log_inv, neg_neg]
  refine ⟨hderiv_im t ht_pos,
    deriv_ofReal_im_eq_zero ht_pos (hderiv_diff.differentiableAt (hopen.mem_nhds ht_re)) hderiv_im,
    ?_, ?_⟩
  · have hsplit : deriv binaryPartitionLogGen (t : ℂ) -
        ((-Real.log (1 / t) / (t * Real.log 2) : ℝ) : ℂ) =
        (-1 / (2 * (t : ℂ))) + deriv h (t : ℂ) := by
      rw [hsum_d1, (hasDerivAt_binaryPartitionLogMain ht_re).deriv, hlog_t]; push_cast; ring
    have hnorm1 : ‖(-1 : ℂ) / (2 * (t : ℂ))‖ = (1 / 2 : ℝ) / t := by
      rw [norm_div, norm_neg, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]; ring
    rw [hsplit]
    calc ‖-1 / (2 * (t : ℂ)) + deriv h (t : ℂ)‖
        ≤ (1 / 2 + 3 * M) / t := by
          linarith [norm_add_le ((-1 : ℂ) / (2 * (t : ℂ))) (deriv h (t : ℂ)), hnorm1, hh_d1,
            show (1 / 2 : ℝ) / t + 3 * M / t = (1 / 2 + 3 * M) / t by ring]
      _ ≤ C / t := by gcongr; exact le_max_left _ _
  · have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hl2_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl2_pos.ne'
    have hsplit : deriv (deriv binaryPartitionLogGen) (t : ℂ) -
        ((Real.log (1 / t) / (t ^ 2 * Real.log 2) : ℝ) : ℂ) =
        (((1 / Real.log 2 + 1 / 2) / t ^ 2 : ℝ) : ℂ) + deriv (deriv h) (t : ℂ) := by
      rw [hsum_d2, (hasDerivAt_deriv_binaryPartitionLogMain ht_re).deriv, hlog_t]
      push_cast; field_simp [ht_ne, hl2_ne]; ring
    have hnorm2 : ‖(((1 / Real.log 2 + 1 / 2) / t ^ 2 : ℝ) : ℂ)‖ =
        (1 / Real.log 2 + 1 / 2) / t ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hsplit]
    calc ‖(((1 / Real.log 2 + 1 / 2) / t ^ 2 : ℝ) : ℂ) + deriv (deriv h) (t : ℂ)‖
        ≤ (1 / Real.log 2 + 1 / 2 + 18 * M) / t ^ 2 := by
          linarith [norm_add_le ((((1 / Real.log 2 + 1 / 2) / t ^ 2 : ℝ) : ℂ))
            (deriv (deriv h) (t : ℂ)), hnorm2, hh_d2,
            show (1 / Real.log 2 + 1 / 2) / t ^ 2 + 18 * M / t ^ 2 =
              (1 / Real.log 2 + 1 / 2 + 18 * M) / t ^ 2 by ring]
      _ ≤ C / t ^ 2 := by gcongr; exact le_max_right _ _

private lemma complex_taylor2_remainder_bound {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z0 c : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, z0 + (u : ℂ) * c ∈ U)
    (hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv (deriv (deriv f)) (z0 + (u : ℂ) * c)‖ ≤ M) :
    ‖f (z0 + c) - (f z0 + c * deriv f z0 + c ^ 2 / 2 * deriv (deriv f) z0)‖ ≤ ‖c‖ ^ 3 * M := by
  have hf1 := hf.deriv hU
  have hf2 := hf1.deriv hU
  have hcomp_line : ∀ {F : ℂ → ℂ} {u : ℝ}, DifferentiableAt ℂ F (z0 + (u : ℂ) * c) →
      HasDerivAt (fun s : ℝ ↦ F (z0 + (s : ℂ) * c)) (c * deriv F (z0 + (u : ℂ) * c)) u := by
    intro F u hF
    have hlineC : HasDerivAt (fun w : ℂ ↦ z0 + w * c) c (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).mul_const c).const_add z0
    have hC : HasDerivAt (fun w : ℂ ↦ F (z0 + w * c)) (c * deriv F (z0 + (u : ℂ) * c)) (u : ℂ) := by
      simpa [Function.comp_def, mul_comm] using hF.hasDerivAt.comp (u : ℂ) hlineC
    exact hC.comp_ofReal
  let g2 : ℝ → ℂ := fun u ↦ deriv (deriv f) (z0 + (u : ℂ) * c)
  have hg2_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g2 u - g2 0‖ ≤ ‖c‖ * M := fun u hu ↦ by
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := g2)
      (fun s hs ↦ (hcomp_line (hf2.differentiableAt (hU.mem_nhds (hseg s hs)))).hasDerivWithinAt)
      (C := ‖c‖ * M) (fun s hs ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound s (Ico_subset_Icc_self hs)) (norm_nonneg c)) u hu
    calc ‖g2 u - g2 0‖ ≤ ‖c‖ * M * (u - 0) := h1
      _ ≤ ‖c‖ * M * 1 := by gcongr; linarith [hu.2]
      _ = ‖c‖ * M := mul_one _
  let g1 : ℝ → ℂ := fun u ↦
    deriv f (z0 + (u : ℂ) * c) - deriv f z0 - (u : ℂ) * c * deriv (deriv f) z0
  have hg1_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g1 u‖ ≤ ‖c‖ ^ 2 * M := fun u hu ↦ by
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g1 (c * (g2 s - g2 0)) (Set.Icc 0 1) s := fun s hs ↦ by
      have hlin := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const c).mul_const
        (deriv (deriv f) z0)
      have htot := ((hcomp_line (hf1.differentiableAt (hU.mem_nhds (hseg s hs)))).sub_const
        (deriv f z0)).sub hlin
      have h1 : HasDerivAt g1 _ s :=
        htot.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [g1])
      convert h1.hasDerivWithinAt using 1
      simp [g2]; ring
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' hdiff (C := ‖c‖ ^ 2 * M)
      (fun s hs ↦ by
        rw [norm_mul, sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hg2_bound s (Ico_subset_Icc_self hs)) (norm_nonneg c)) u hu
    rw [show g1 0 = 0 by simp [g1], sub_zero] at h1
    calc ‖g1 u‖ ≤ ‖c‖ ^ 2 * M * (u - 0) := h1
      _ ≤ ‖c‖ ^ 2 * M * 1 := by gcongr; linarith [hu.2]
      _ = ‖c‖ ^ 2 * M := mul_one _
  let g0 : ℝ → ℂ := fun u ↦ f (z0 + (u : ℂ) * c) -
    (f z0 + (u : ℂ) * c * deriv f z0 + (u : ℂ) ^ 2 * c ^ 2 / 2 * deriv (deriv f) z0)
  have hg0_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g0 (c * g1 s) (Set.Icc 0 1) s :=
    fun s hs ↦ by
      have hlin := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const c).mul_const (deriv f z0)
      have hquad := ((((Complex.ofRealCLM.hasDerivAt (x := s)).pow 2).mul_const
        (c ^ 2)).div_const 2).mul_const (deriv (deriv f) z0)
      have htot := (hcomp_line (hf.differentiableAt (hU.mem_nhds (hseg s hs)))).sub
        ((hlin.const_add (f z0)).add hquad)
      have h0 : HasDerivAt g0 _ s :=
        htot.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [g0])
      convert h0.hasDerivWithinAt using 1
      simp [g1]; ring
  have hfinal := norm_image_sub_le_of_norm_deriv_le_segment_01' hg0_diff (C := ‖c‖ ^ 3 * M)
    (fun s hs ↦ by
      rw [norm_mul, show ‖c‖ ^ 3 * M = ‖c‖ * (‖c‖ ^ 2 * M) by ring]
      exact mul_le_mul_of_nonneg_left (hg1_bound s (Ico_subset_Icc_self hs)) (norm_nonneg c))
  rw [show g0 0 = 0 by simp [g0], sub_zero] at hfinal
  simpa [g0] using hfinal

/-- Cubic Taylor remainder bound for `binaryPartitionLogGen` on the vertical segment `|θ| ≤ t/6`. -/
theorem exists_binaryPartitionLogGen_taylor_bound :
    ∃ C > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ θ : ℝ, |θ| ≤ t / 6 →
      ‖binaryPartitionLogGen ((t : ℂ) - Complex.I * θ) -
        (binaryPartitionLogGen (t : ℂ) - Complex.I * θ * deriv binaryPartitionLogGen (t : ℂ) -
          ((θ ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (t : ℂ))‖ ≤
        C * (Real.log (1 / t) + 1) / t ^ 3 * |θ| ^ 3 := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_binaryPartitionPeriodic_bound
  set M : ℝ := Cp + 2
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set A1 : ℝ := (3 / 2) * (1 / Real.log 2) * (1 + Real.log (3 / 2) + Real.pi) + 3 / 4
  have hA1_pos : 0 < A1 := by have := Real.pi_pos; positivity
  set C : ℝ := 72 * A1 + 1296 * M
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let h : ℂ → ℂ := fun z ↦ binaryPartitionPeriodic z - binaryPartitionLogRem z
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | 0 < z.re} :=
    differentiableOn_binaryPartitionPeriodic.sub
      differentiableOn_binaryPartitionLogRem_re_pos
  have hmain_d1_diff := differentiableOn_binaryPartitionLogMain_re_pos.deriv hopen
  refine ⟨C, by positivity, fun t ht θ hθ ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht_pos]; linarith [ht.2])
  set c : ℂ := -Complex.I * (θ : ℂ)
  have hc_norm : ‖c‖ = |θ| := by simp [c, Complex.norm_I, Complex.norm_real]
  have hsub_ball : Metric.closedBall (t : ℂ) (t / 3) ⊆ {z : ℂ | 0 < z.re} := fun w hw ↦
    (mem_sector_of_mem_closedBall_third ht_pos ht.2 hw).1
  have hseg_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Metric.closedBall ((t : ℂ) + (u : ℂ) * c) (t / 6) ⊆ Metric.closedBall (t : ℂ) (t / 3) := by
    intro u hu ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ ⊢
    have h1 : ‖(u : ℂ) * c‖ ≤ t / 6 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1, hc_norm]
      nlinarith [hu.2, abs_nonneg θ]
    calc ‖ζ - (t : ℂ)‖ = ‖(ζ - ((t : ℂ) + (u : ℂ) * c)) + (u : ℂ) * c‖ := by ring_nf
      _ ≤ ‖ζ - ((t : ℂ) + (u : ℂ) * c)‖ + ‖(u : ℂ) * c‖ := norm_add_le _ _
      _ ≤ t / 3 := by linarith
  have hseg_U : ∀ u ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) + (u : ℂ) * c ∈ {z : ℂ | 0 < z.re} :=
    fun u hu ↦ hsub_ball (hseg_ball u hu (Metric.mem_closedBall_self (by linarith)))
  have hmain_d1_bound : ∀ ζ ∈ Metric.closedBall (t : ℂ) (t / 3),
      ‖deriv binaryPartitionLogMain ζ‖ ≤ A1 * (Real.log (1 / t) + 1) / t := fun ζ hζ ↦ by
    have hsec := mem_sector_of_mem_closedBall_third ht_pos ht.2 hζ
    have hζ_norm_ge : 2 * t / 3 ≤ ‖ζ‖ := le_trans hsec.2.1 (Complex.re_le_norm ζ)
    have hlog_norm : ‖Complex.log ζ‖ ≤ Real.log (1 / t) + Real.log (3 / 2) + Real.pi := by
      have h1 : ‖Complex.log ζ‖ ≤ |Real.log ‖ζ‖| + |ζ.arg| := by
        simpa [Complex.log_re, Complex.log_im] using
          Complex.norm_le_abs_re_add_abs_im (Complex.log ζ)
      have hneg : Real.log ‖ζ‖ ≤ 0 := Real.log_nonpos (by linarith) hsec.2.2.2.2
      have hge := Real.log_le_log (by positivity) hζ_norm_ge
      have h2t3 : -Real.log (2 * t / 3) = Real.log (1 / t) + Real.log (3 / 2) := by
        rw [← Real.log_inv, ← Real.log_mul (by positivity) (by norm_num)]
        congr 1; field_simp
      rw [abs_of_nonpos hneg] at h1
      linarith [Complex.abs_arg_le_pi ζ]
    rw [(hasDerivAt_binaryPartitionLogMain hsec.1).deriv]
    have hterm1 : ‖Complex.log ζ / (ζ * (Real.log 2 : ℂ))‖ ≤
        (3 / 2) * (1 / Real.log 2) * (1 + Real.log (3 / 2) + Real.pi) *
          (Real.log (1 / t) + 1) / t := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl2_pos.le]
      have hnum : ‖Complex.log ζ‖ ≤ (1 + Real.log (3 / 2) + Real.pi) * (Real.log (1 / t) + 1) := by
        nlinarith [Real.pi_pos]
      calc ‖Complex.log ζ‖ / (‖ζ‖ * Real.log 2)
          ≤ ((1 + Real.log (3 / 2) + Real.pi) * (Real.log (1 / t) + 1)) /
              ((2 * t / 3) * Real.log 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) (by gcongr)
        _ = (3 / 2) * (1 / Real.log 2) * (1 + Real.log (3 / 2) + Real.pi) *
              (Real.log (1 / t) + 1) / t := by field_simp
    have hterm2 : ‖(1 : ℂ) / (2 * ζ)‖ ≤ (3 / 4) * (Real.log (1 / t) + 1) / t := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
      calc 1 / (2 * ‖ζ‖) ≤ 1 / (2 * (2 * t / 3)) := by gcongr
        _ = (3 / 4) / t := by ring
        _ ≤ (3 / 4) * (Real.log (1 / t) + 1) / t := by
            gcongr; linarith
    calc ‖Complex.log ζ / (ζ * (Real.log 2 : ℂ)) - 1 / (2 * ζ)‖
        ≤ ‖Complex.log ζ / (ζ * (Real.log 2 : ℂ))‖ + ‖(1 : ℂ) / (2 * ζ)‖ := norm_sub_le _ _
      _ ≤ A1 * (Real.log (1 / t) + 1) / t := by
          linarith [show (3 / 2) * (1 / Real.log 2) * (1 + Real.log (3 / 2) + Real.pi) *
            (Real.log (1 / t) + 1) / t + (3 / 4) * (Real.log (1 / t) + 1) / t =
            A1 * (Real.log (1 / t) + 1) / t by simp only [A1]; ring]
  have hh_bound : ∀ ζ ∈ Metric.closedBall (t : ℂ) (t / 3), ‖h ζ‖ ≤ M := fun ζ hζ ↦ by
    have hsec := mem_sector_of_mem_closedBall_third ht_pos ht.2 hζ
    have hrem := norm_binaryPartitionLogRem_le hsec.1 hsec.2.2.2.2
    linarith [norm_sub_le (binaryPartitionPeriodic ζ) (binaryPartitionLogRem ζ),
      hCp ζ hsec.1 hsec.2.2.1, hsec.2.2.2.2]
  have h3_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv (deriv (deriv binaryPartitionLogGen)) ((t : ℂ) + (u : ℂ) * c)‖ ≤
        C * (Real.log (1 / t) + 1) / t ^ 3 := by
    intro u hu
    set w : ℂ := (t : ℂ) + (u : ℂ) * c
    have hcl_sub := hseg_ball u hu
    have hmain_dc : DiffContOnCl ℂ (deriv binaryPartitionLogMain) (Metric.ball w (t / 6)) :=
      ⟨hmain_d1_diff.mono ((Metric.ball_subset_closedBall.trans hcl_sub).trans hsub_ball),
        hmain_d1_diff.continuousOn.mono
          ((closure_ball_subset_closedBall.trans hcl_sub).trans hsub_ball)⟩
    have hh_dc : DiffContOnCl ℂ h (Metric.ball w (t / 6)) :=
      ⟨hh_diff.mono ((Metric.ball_subset_closedBall.trans hcl_sub).trans hsub_ball),
        hh_diff.continuousOn.mono ((closure_ball_subset_closedBall.trans hcl_sub).trans hsub_ball)⟩
    have hmain_d3 : ‖deriv (deriv (deriv binaryPartitionLogMain)) w‖ ≤
        72 * A1 * (Real.log (1 / t) + 1) / t ^ 3 := by
      have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
        (by linarith : 0 < t / 6) hmain_dc
        (fun ζ hζ ↦ hmain_d1_bound ζ (hcl_sub (Metric.sphere_subset_closedBall hζ)))
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      rwa [show (Nat.factorial 2 : ℝ) * (A1 * (Real.log (1 / t) + 1) / t) / (t / 6) ^ 2 =
        72 * A1 * (Real.log (1 / t) + 1) / t ^ 3 by norm_num [Nat.factorial]; ring] at h2
    have hh_d3 : ‖deriv (deriv (deriv h)) w‖ ≤ 1296 * M * (Real.log (1 / t) + 1) / t ^ 3 := by
      have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3
        (by linarith : 0 < t / 6) hh_dc
        (fun ζ hζ ↦ hh_bound ζ (hcl_sub (Metric.sphere_subset_closedBall hζ)))
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h3
      rw [show (Nat.factorial 3 : ℝ) * M / (t / 6) ^ 3 = 1296 * M / t ^ 3 by
        norm_num [Nat.factorial]; ring] at h3
      have hge1 : 1296 * M / t ^ 3 ≤ 1296 * M * (Real.log (1 / t) + 1) / t ^ 3 := by
        have hM_nn : 0 ≤ 1296 * M := by positivity
        have hnum : 1296 * M ≤ 1296 * M * (Real.log (1 / t) + 1) := by nlinarith
        exact div_le_div_of_nonneg_right hnum (by positivity)
      exact le_trans h3 hge1
    have hsum_d3 : deriv (deriv (deriv binaryPartitionLogGen)) w =
        deriv (deriv (deriv binaryPartitionLogMain)) w + deriv (deriv (deriv h)) w := by
      have heq_fn : binaryPartitionLogGen = fun z ↦ binaryPartitionLogMain z + h z :=
        funext fun z ↦ by simp only [h, binaryPartitionPeriodic_def]; ring
      have hev1 : ∀ z ∈ {z : ℂ | 0 < z.re},
          deriv binaryPartitionLogGen z = deriv binaryPartitionLogMain z + deriv h z :=
        fun z hz ↦ by
          rw [heq_fn]
          exact deriv_add
            (differentiableOn_binaryPartitionLogMain_re_pos.differentiableAt (hopen.mem_nhds hz))
            (hh_diff.differentiableAt (hopen.mem_nhds hz))
      have hev2 : ∀ z ∈ {z : ℂ | 0 < z.re},
          deriv (deriv binaryPartitionLogGen) z =
            deriv (deriv binaryPartitionLogMain) z + deriv (deriv h) z := fun z hz ↦ by
        rw [(EventuallyEq.deriv_eq (by
          filter_upwards [hopen.mem_nhds hz] with ζ hζ; exact hev1 ζ hζ))]
        exact deriv_add (hmain_d1_diff.differentiableAt (hopen.mem_nhds hz))
          ((hh_diff.deriv hopen).differentiableAt (hopen.mem_nhds hz))
      have hw_U := hseg_U u hu
      rw [(EventuallyEq.deriv_eq (by
        filter_upwards [hopen.mem_nhds hw_U] with ζ hζ; exact hev2 ζ hζ))]
      exact deriv_add ((hmain_d1_diff.deriv hopen).differentiableAt (hopen.mem_nhds hw_U))
        (((hh_diff.deriv hopen).deriv hopen).differentiableAt (hopen.mem_nhds hw_U))
    rw [hsum_d3]
    linarith [norm_add_le (deriv (deriv (deriv binaryPartitionLogMain)) w)
      (deriv (deriv (deriv h)) w), hmain_d3, hh_d3,
      show 72 * A1 * (Real.log (1 / t) + 1) / t ^ 3 +
        1296 * M * (Real.log (1 / t) + 1) / t ^ 3 =
        C * (Real.log (1 / t) + 1) / t ^ 3 by simp only [C]; ring]
  have hstay := complex_taylor2_remainder_bound hopen differentiableOn_binaryPartitionLogGen
    (by positivity) hseg_U h3_bound
  have htc : (t : ℂ) + c = (t : ℂ) - Complex.I * (θ : ℂ) := by simp only [c]; ring
  have hc2 : c ^ 2 / 2 = -((θ ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [c]; push_cast; rw [mul_pow, neg_sq, Complex.I_sq]; ring
  have hrew :
      binaryPartitionLogGen ((t : ℂ) - Complex.I * (θ : ℂ)) -
        (binaryPartitionLogGen (t : ℂ) - Complex.I * (θ : ℂ) * deriv binaryPartitionLogGen (t : ℂ) -
          ((θ ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (t : ℂ)) =
      binaryPartitionLogGen ((t : ℂ) + c) -
        (binaryPartitionLogGen (t : ℂ) + c * deriv binaryPartitionLogGen (t : ℂ) +
          c ^ 2 / 2 * deriv (deriv binaryPartitionLogGen) (t : ℂ)) := by
    rw [htc, hc2]; simp only [c]; ring
  rw [hrew]
  have hfinal : ‖c‖ ^ 3 * (C * (Real.log (1 / t) + 1) / t ^ 3) =
      C * (Real.log (1 / t) + 1) / t ^ 3 * |θ| ^ 3 := by rw [hc_norm]; ring
  exact le_trans hstay hfinal.le

/-- Sector difference bounds for `binaryPartitionLogGen (u - I * v) - binaryPartitionLogGen u`. -/
theorem exists_binaryPartitionLogGen_sector_diff_bounds :
    ∃ C > (0 : ℝ), ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ v : ℝ, |v| ≤ u / 6 →
      ‖binaryPartitionLogGen ((u : ℂ) - Complex.I * v) - binaryPartitionLogGen (u : ℂ)‖ ≤
        C * (|v| / u) * (Real.log (1 / u) + 1) ∧
      |(binaryPartitionLogGen ((u : ℂ) - Complex.I * v) - binaryPartitionLogGen (u : ℂ)).re| ≤
        C * ((v / u) ^ 2 * (Real.log (1 / u) + 1) + |v| / u) := by
  obtain ⟨C1, hC1_pos, hderiv⟩ := exists_binaryPartitionLogGen_deriv_bounds
  obtain ⟨C2, hC2_pos, htaylor⟩ := exists_binaryPartitionLogGen_taylor_bound
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K1 : ℝ := max (1 / Real.log 2) C1
  have hK1_pos : 0 < K1 := lt_of_lt_of_le hC1_pos (le_max_right _ _)
  set C : ℝ := C2 + 2 * K1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun u hu v hv ↦ ?_⟩
  have hu_pos : 0 < u := hu.1
  have hlog_pos : 0 < Real.log (1 / u) := Real.log_pos (by rw [one_lt_div hu_pos]; linarith [hu.2])
  have hvu_le : |v| / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
  have hvu_nn : 0 ≤ |v| / u := div_nonneg (abs_nonneg v) hu_pos.le
  obtain ⟨h1_im, _, hd1_err, hd2_err⟩ := hderiv u hu
  set D : ℂ := binaryPartitionLogGen ((u : ℂ) - Complex.I * v) - binaryPartitionLogGen (u : ℂ)
  set R : ℂ := binaryPartitionLogGen ((u : ℂ) - Complex.I * v) -
    (binaryPartitionLogGen (u : ℂ) - Complex.I * v * deriv binaryPartitionLogGen (u : ℂ) -
      ((v ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (u : ℂ))
  have hD_eq : D = R - Complex.I * v * deriv binaryPartitionLogGen (u : ℂ) -
      ((v ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (u : ℂ) := by
    simp only [D, R]; ring
  have hd1_norm : ‖deriv binaryPartitionLogGen (u : ℂ)‖ ≤ K1 * (Real.log (1 / u) + 1) / u := by
    have hmain : ‖((-Real.log (1 / u) / (u * Real.log 2) : ℝ) : ℂ)‖ =
        Real.log (1 / u) / (u * Real.log 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    have hle1 : Real.log (1 / u) / (u * Real.log 2) ≤ K1 * Real.log (1 / u) / u := by
      rw [show Real.log (1 / u) / (u * Real.log 2) = (1 / Real.log 2) * Real.log (1 / u) / u by
        ring]
      gcongr; exact le_max_left _ _
    have hle2 : C1 / u ≤ K1 / u := by gcongr; exact le_max_right _ _
    linarith [norm_le_norm_sub_add (deriv binaryPartitionLogGen (u : ℂ))
      ((-Real.log (1 / u) / (u * Real.log 2) : ℝ) : ℂ), hmain, hd1_err,
      show K1 * Real.log (1 / u) / u + K1 / u = K1 * (Real.log (1 / u) + 1) / u by ring]
  have hd2_norm : ‖deriv (deriv binaryPartitionLogGen) (u : ℂ)‖ ≤
      K1 * (Real.log (1 / u) + 1) / u ^ 2 := by
    have hmain : ‖((Real.log (1 / u) / (u ^ 2 * Real.log 2) : ℝ) : ℂ)‖ =
        Real.log (1 / u) / (u ^ 2 * Real.log 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle1 : Real.log (1 / u) / (u ^ 2 * Real.log 2) ≤ K1 * Real.log (1 / u) / u ^ 2 := by
      rw [show Real.log (1 / u) / (u ^ 2 * Real.log 2) =
        (1 / Real.log 2) * Real.log (1 / u) / u ^ 2 by ring]
      gcongr; exact le_max_left _ _
    have hle2 : C1 / u ^ 2 ≤ K1 / u ^ 2 := by gcongr; exact le_max_right _ _
    linarith [norm_le_norm_sub_add (deriv (deriv binaryPartitionLogGen) (u : ℂ))
      ((Real.log (1 / u) / (u ^ 2 * Real.log 2) : ℝ) : ℂ), hmain, hd2_err,
      show K1 * Real.log (1 / u) / u ^ 2 + K1 / u ^ 2 =
        K1 * (Real.log (1 / u) + 1) / u ^ 2 by ring]
  have hR_bound : ‖R‖ ≤ C2 * (|v| / u) ^ 3 * (Real.log (1 / u) + 1) := by
    have htay := htaylor u hu v hv
    rwa [show C2 * (Real.log (1 / u) + 1) / u ^ 3 * |v| ^ 3 =
      C2 * (|v| / u) ^ 3 * (Real.log (1 / u) + 1) by rw [div_pow]; ring] at htay
  have hsq : (|v| / u) ^ 2 = (v / u) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  have hvu3_le2 : (|v| / u) ^ 3 ≤ (v / u) ^ 2 := by
    rw [pow_succ, hsq]; nlinarith [sq_nonneg (v / u)]
  have hvu2_le1 : (v / u) ^ 2 ≤ |v| / u := by rw [← hsq, sq]; nlinarith
  have hterm2_norm :
      ‖((v ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (u : ℂ)‖ ≤
        (K1 / 2) * (v / u) ^ 2 * (Real.log (1 / u) + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (v ^ 2 / 2) * ‖deriv (deriv binaryPartitionLogGen) (u : ℂ)‖
        ≤ (v ^ 2 / 2) * (K1 * (Real.log (1 / u) + 1) / u ^ 2) := by gcongr
      _ = (K1 / 2) * (v / u) ^ 2 * (Real.log (1 / u) + 1) := by rw [div_pow]; ring
  constructor
  · have hterm1_norm :
        ‖Complex.I * (v : ℂ) * deriv binaryPartitionLogGen (u : ℂ)‖ ≤
          K1 * (|v| / u) * (Real.log (1 / u) + 1) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |v| * ‖deriv binaryPartitionLogGen (u : ℂ)‖
          ≤ |v| * (K1 * (Real.log (1 / u) + 1) / u) := by gcongr
        _ = K1 * (|v| / u) * (Real.log (1 / u) + 1) := by ring
    have hD_le : ‖D‖ ≤ ‖R‖ + ‖Complex.I * (v : ℂ) * deriv binaryPartitionLogGen (u : ℂ)‖ +
        ‖((v ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (u : ℂ)‖ := by
      rw [hD_eq]
      linarith [norm_sub_le (R - Complex.I * v * deriv binaryPartitionLogGen (u : ℂ))
        (((v ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (u : ℂ)),
        norm_sub_le R (Complex.I * v * deriv binaryPartitionLogGen (u : ℂ))]
    have hR1 : C2 * (|v| / u) ^ 3 * (Real.log (1 / u) + 1) ≤
        C2 * (|v| / u) * (Real.log (1 / u) + 1) := by gcongr; exact le_trans hvu3_le2 hvu2_le1
    have hT21 : (K1 / 2) * (v / u) ^ 2 * (Real.log (1 / u) + 1) ≤
        K1 * (|v| / u) * (Real.log (1 / u) + 1) := by
      calc (K1 / 2) * (v / u) ^ 2 * (Real.log (1 / u) + 1)
          ≤ (K1 / 2) * (|v| / u) * (Real.log (1 / u) + 1) := by gcongr
        _ ≤ K1 * (|v| / u) * (Real.log (1 / u) + 1) := by gcongr; linarith
    linarith [show C2 * (|v| / u) * (Real.log (1 / u) + 1) +
      K1 * (|v| / u) * (Real.log (1 / u) + 1) + K1 * (|v| / u) * (Real.log (1 / u) + 1) =
      C * (|v| / u) * (Real.log (1 / u) + 1) by simp only [C]; ring]
  · have hre_imag : (Complex.I * (v : ℂ) * deriv binaryPartitionLogGen (u : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im, h1_im]
    have hDre : D.re = R.re -
        (((v ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (u : ℂ)).re := by
      rw [hD_eq, Complex.sub_re, Complex.sub_re, hre_imag, sub_zero]
    rw [hDre]
    have hR2 : C2 * (|v| / u) ^ 3 * (Real.log (1 / u) + 1) ≤
        C2 * (v / u) ^ 2 * (Real.log (1 / u) + 1) := by gcongr
    have hsum_le : |R.re -
        (((v ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (u : ℂ)).re| ≤
        (C2 + K1 / 2) * ((v / u) ^ 2 * (Real.log (1 / u) + 1)) := by
      have h1 := abs_sub R.re
        ((((v ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (u : ℂ)).re)
      have h2 := Complex.abs_re_le_norm R
      have h3 := Complex.abs_re_le_norm
        (((v ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv binaryPartitionLogGen) (u : ℂ))
      linarith [show C2 * (v / u) ^ 2 * (Real.log (1 / u) + 1) +
        (K1 / 2) * (v / u) ^ 2 * (Real.log (1 / u) + 1) =
        (C2 + K1 / 2) * ((v / u) ^ 2 * (Real.log (1 / u) + 1)) by ring]
    have hC_le1 : (C2 + K1 / 2) * ((v / u) ^ 2 * (Real.log (1 / u) + 1)) ≤
        C * ((v / u) ^ 2 * (Real.log (1 / u) + 1)) := by
      apply mul_le_mul_of_nonneg_right (by simp only [C]; linarith)
      exact mul_nonneg (sq_nonneg _) (by linarith)
    have hC_le2 : C * ((v / u) ^ 2 * (Real.log (1 / u) + 1)) ≤
        C * ((v / u) ^ 2 * (Real.log (1 / u) + 1) + |v| / u) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hvu_nn) hC_pos.le
    exact le_trans hsum_le (le_trans hC_le1 hC_le2)

end PaperLib.Nat

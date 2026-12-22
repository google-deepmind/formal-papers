module

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ChainGrowth
import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ChainMainTerm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generating Series for Divisor-Chain Integer Partitions

This module develops the analytic theory of the generating series
`F(z) = ∑' n, divisorChainCount n * z ^ n` of unrestricted divisor-chain integer partitions on the
open unit disk `{z : ℂ | ‖z‖ < 1}`.

## Main Definitions

* `Nat.divisorChainTailCoeff`: the tail divisor recurrence coefficient
  `∑ d ∈ n.divisors.filter (3 ≤ ·), divisorChainCount (n / d - 1)`.
* `Nat.divisorChainGen`: the complex generating series
  `∑' n, (divisorChainCount n : ℂ) * z ^ n`.
* `Nat.divisorChainTailGen`: the tail generating series
  `∑' n, (divisorChainTailCoeff n : ℂ) * z ^ n`.

## Main Results

* `Nat.divisorChainCount_eq_prev_add_half_add_tail`: splits the divisor recurrence into `d = 1`,
  `d = 2` (for even `n`), and `d ≥ 3`.
* `Nat.one_sub_mul_divisorChainGen`: exact functional equation
  `(1 - z) * F(z) = 1 + z ^ 2 * F(z ^ 2) + G(z)`.
* `Nat.divisorChainTailGen_eq_tsum_divisors`: exact series representation
  `G(z) = ∑' d, z ^ (d + 3) * F(z ^ (d + 3))`.
* `Nat.divisorChainCount_eq_fourier_integral`: Cauchy/Fourier coefficient extraction along a circle
  of radius `exp (-t)`.
* `Nat.norm_divisorChainTailGen_exp_sub_le`: complex phase perturbation estimate for `G`.
* `Nat.exists_log_divisorChainGen_le`: sharp Laplace upper bound for `log F(exp (-u))` on
  `(0, 1 / 2)`.

All proofs use standard Lean axioms.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace Nat

open PaperLib.NumberTheory.DivisorPartition

/-! ### 1. Tail divisor coefficients -/

/-- The `d ≥ 3` divisor tail coefficient in the divisor-chain recurrence. -/
def divisorChainTailCoeff (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (3 ≤ ·), divisorChainCount (n / d - 1)

/-- Defining formula for `divisorChainTailCoeff`. -/
theorem divisorChainTailCoeff_def (n : ℕ) :
    divisorChainTailCoeff n =
      ∑ d ∈ n.divisors.filter (3 ≤ ·), divisorChainCount (n / d - 1) := by rfl

/-- Evaluation `divisorChainTailCoeff 0 = 0`. -/
@[simp]
theorem divisorChainTailCoeff_zero : divisorChainTailCoeff 0 = 0 := by
  simp [divisorChainTailCoeff_def]

/-- Evaluation `divisorChainTailCoeff 1 = 0`. -/
@[simp]
theorem divisorChainTailCoeff_one : divisorChainTailCoeff 1 = 0 := by
  rw [divisorChainTailCoeff_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  have : d ≤ 1 := Nat.le_of_dvd one_pos hd.1.1; omega

/-- Evaluation `divisorChainTailCoeff 2 = 0`. -/
@[simp]
theorem divisorChainTailCoeff_two : divisorChainTailCoeff 2 = 0 := by
  rw [divisorChainTailCoeff_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  have : d ≤ 2 := Nat.le_of_dvd (by decide) hd.1.1; omega

/-- Splitting the divisor-chain recurrence into `d = 1`, `d = 2` (when `2 ∣ n`), and `d ≥ 3`. -/
theorem divisorChainCount_eq_prev_add_half_add_tail {n : ℕ} (hn : 1 ≤ n) :
    divisorChainCount n =
      divisorChainCount (n - 1) +
        (if 2 ∣ n then divisorChainCount (n / 2 - 1) else 0) +
        divisorChainTailCoeff n := by
  have hn0 : n ≠ 0 := by omega
  rw [divisorChainCount_eq_sum_divisors hn, divisorChainTailCoeff_def,
    ← Finset.sum_filter_add_sum_filter_not n.divisors (3 ≤ ·), add_comm]
  congr 1
  have hfilt : n.divisors.filter (fun d ↦ ¬ 3 ≤ d) = if 2 ∣ n then {1, 2} else {1} := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
    split_ifs with h2
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hdn, _⟩, _⟩ ↦ ?_, ?_⟩
      · have hd0 : d ≠ 0 := fun h0 ↦ hn0 (zero_dvd_iff.1 (h0 ▸ hdn)); omega
      · rintro (rfl | rfl)
        · exact ⟨⟨one_dvd n, hn0⟩, by omega⟩
        · exact ⟨⟨h2, hn0⟩, by omega⟩
    · simp only [Finset.mem_singleton]
      refine ⟨fun ⟨⟨hdn, _⟩, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨one_dvd n, hn0⟩, by omega⟩⟩
      have hd0 : d ≠ 0 := fun h0 ↦ hn0 (zero_dvd_iff.1 (h0 ▸ hdn))
      have hd2 : d ≠ 2 := fun h ↦ h2 (h ▸ hdn); omega
  rw [hfilt]; split_ifs
  · rw [Finset.sum_pair (by decide), Nat.div_one]
  · simp

private lemma divisorChainTailCoeff_le (n : ℕ) :
    divisorChainTailCoeff n ≤ divisorChainCount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := divisorChainCount_eq_prev_add_half_add_tail hn; omega

/-! ### 2. Subexponential growth and generating series -/

/-- For every `r > 1`, `divisorChainCount n` is bounded by `C * r ^ n` for some `C > 0`. -/
theorem divisorChainCount_le_mul_pow {r : ℝ} (hr : 1 < r) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, (divisorChainCount n : ℝ) ≤ C * r ^ n := by
  have hsq : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 := (h1.mul h1).comp tendsto_natCast_atTop_atTop
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hhalf : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    dsimp only [Function.comp_def]
    rw [← mul_div_mul_comm, ← sq, hhalf]
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (divisorChainCount n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    have hprod := tendsto_log_divisorChainCount_div_sq.mul (hsq.div_const (2 * Real.log 2))
    rw [zero_div, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hden : (Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2) ≠ 0 := by positivity
    field_simp [hden, h2]
  rcases eventually_atTop.1 (hlog_div.eventually (Iio_mem_nhds (Real.log_pos hr))) with ⟨N₀, hN₀⟩
  refine ⟨max 1 (divisorChainCount N₀ : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun n ↦ ?_⟩
  by_cases hlt : n < N₀
  · have hfn : (divisorChainCount n : ℝ) ≤ (divisorChainCount N₀ : ℝ) :=
      Nat.cast_le.2 (divisorChainCount_monotone hlt.le)
    exact (hfn.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) (one_le_pow₀ hr.le))
  · push Not at hlt
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hlog_le : Real.log (divisorChainCount n : ℝ) ≤ Real.log r * (n : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.2 hn_pos)).1 (hN₀ n hlt).le
      have hfn_pos : (0 : ℝ) < (divisorChainCount n : ℝ) :=
        Nat.cast_pos.2 (divisorChainCount_pos n)
      have hle_rn : (divisorChainCount n : ℝ) ≤ r ^ n := by
        rw [← Real.exp_log hfn_pos, ← Real.exp_log (pow_pos (by linarith) n)]
        exact Real.exp_le_exp.2 (by rw [Real.log_pow]; linarith)
      exact hle_rn.trans (le_mul_of_one_le_left (pow_nonneg (by linarith) n) (le_max_left _ _))

private lemma summable_real_divisorChainCount_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun n : ℕ ↦ (divisorChainCount n : ℝ) * x ^ n := by
  let r : ℝ := 2 / (x + 1)
  have hr : 1 < r := (one_lt_div (by linarith)).2 (by linarith)
  have hrx1 : r * x < 1 := by
    dsimp only [r]; rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  rcases divisorChainCount_le_mul_pow hr with ⟨C, _, hbound⟩
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hrx1).mul_left C)
  calc (divisorChainCount n : ℝ) * x ^ n ≤ (C * r ^ n) * x ^ n :=
        mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg hx0 n)
    _ = C * (r * x) ^ n := by rw [mul_pow]; ring

/-- Summability of the complex divisor-chain generating series on the open unit disk. -/
theorem summable_divisorChainCount_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (divisorChainCount n : ℂ) * z ^ n := by
  refine Summable.of_norm ?_
  simpa [norm_pow] using summable_real_divisorChainCount_mul_pow (norm_nonneg z) hz

/-- Complex generating series `F(z) = ∑' n, f(n) * z ^ n` of unrestricted divisor-chain
partitions. -/
noncomputable def divisorChainGen (z : ℂ) : ℂ :=
  ∑' n : ℕ, (divisorChainCount n : ℂ) * z ^ n

/-- Defining series formula for `divisorChainGen`. -/
theorem divisorChainGen_def (z : ℂ) :
    divisorChainGen z = ∑' n : ℕ, (divisorChainCount n : ℂ) * z ^ n := by rfl

/-- Evaluation `divisorChainGen 0 = 1`. -/
@[simp]
theorem divisorChainGen_zero : divisorChainGen 0 = 1 := by
  rw [divisorChainGen_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private lemma divisorChainGen_ofReal (x : ℝ) :
    divisorChainGen (x : ℂ) = ((∑' n : ℕ, (divisorChainCount n : ℝ) * x ^ n : ℝ) : ℂ) := by
  rw [divisorChainGen_def, Complex.ofReal_tsum]; simp

private lemma divisorChainGen_exp_neg_re (t : ℝ) :
    (divisorChainGen (Complex.exp (-(t : ℂ)))).re =
      ∑' n : ℕ, (divisorChainCount n : ℝ) * (Real.exp (-t)) ^ n := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, divisorChainGen_ofReal, Complex.ofReal_re]

/-- For `t > 0`, `divisorChainGen (exp (-t))` is real and at least `1`. -/
theorem divisorChainGen_exp_neg_ofReal {t : ℝ} (ht : 0 < t) :
    (divisorChainGen (Complex.exp (-(t : ℂ)))).im = 0 ∧
      1 ≤ (divisorChainGen (Complex.exp (-(t : ℂ)))).re := by
  have hsum := summable_real_divisorChainCount_mul_pow (Real.exp_nonneg (-t))
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  refine ⟨by rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, divisorChainGen_ofReal,
    Complex.ofReal_im], ?_⟩
  rw [divisorChainGen_exp_neg_re,
    show (1 : ℝ) = (divisorChainCount 0 : ℝ) * (Real.exp (-t)) ^ 0 by simp]
  exact hsum.le_tsum 0 (fun n _ ↦ by positivity)

/-- `t ↦ (divisorChainGen (exp (-t))).re` is antitone on `(0, ∞)`. -/
theorem divisorChainGen_exp_neg_antitone :
    AntitoneOn (fun t : ℝ ↦ (divisorChainGen (Complex.exp (-(t : ℂ)))).re) (Set.Ioi 0) := by
  intro s hs t ht hst
  dsimp only; rw [divisorChainGen_exp_neg_re, divisorChainGen_exp_neg_re]
  refine (summable_real_divisorChainCount_mul_pow (Real.exp_nonneg (-t))
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))).tsum_le_tsum (fun n ↦ ?_)
    (summable_real_divisorChainCount_mul_pow (Real.exp_nonneg (-s))
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hs)))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_nonneg (-t)) (Real.exp_le_exp.2 (neg_le_neg hst)) n)
    (Nat.cast_nonneg _)

/-- Triangle-inequality domination `‖F(z)‖ ≤ F(‖z‖).re` on the open unit disk. -/
theorem norm_divisorChainGen_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖divisorChainGen z‖ ≤ (divisorChainGen (‖z‖ : ℂ)).re := by
  rw [divisorChainGen_def, divisorChainGen_ofReal, Complex.ofReal_re]
  have hsum : Summable fun n : ℕ ↦ ‖(divisorChainCount n : ℂ) * z ^ n‖ := by
    simpa [norm_pow] using summable_real_divisorChainCount_mul_pow (norm_nonneg z) hz
  exact (norm_tsum_le_tsum_norm hsum).trans_eq (by simp [norm_pow])

private lemma summable_real_divisorChainTailCoeff_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun n : ℕ ↦ (divisorChainTailCoeff n : ℝ) * x ^ n :=
  Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (divisorChainTailCoeff_le n))
      (pow_nonneg hx0 n))
    (summable_real_divisorChainCount_mul_pow hx0 hx1)

/-- Summability of the complex tail generating series on the open unit disk. -/
theorem summable_divisorChainTailCoeff_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (divisorChainTailCoeff n : ℂ) * z ^ n := by
  refine Summable.of_norm ?_
  simpa [norm_pow] using summable_real_divisorChainTailCoeff_mul_pow (norm_nonneg z) hz

/-- Complex tail generating series `G(z) = ∑' n, divisorChainTailCoeff n * z ^ n`. -/
noncomputable def divisorChainTailGen (z : ℂ) : ℂ :=
  ∑' n : ℕ, (divisorChainTailCoeff n : ℂ) * z ^ n

/-- Defining series formula for `divisorChainTailGen`. -/
theorem divisorChainTailGen_def (z : ℂ) :
    divisorChainTailGen z = ∑' n : ℕ, (divisorChainTailCoeff n : ℂ) * z ^ n := by rfl

/-- Evaluation `divisorChainTailGen 0 = 0`. -/
@[simp]
theorem divisorChainTailGen_zero : divisorChainTailGen 0 = 0 := by
  rw [divisorChainTailGen_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private lemma divisorChainTailGen_ofReal (x : ℝ) :
    divisorChainTailGen (x : ℂ) =
      ((∑' n : ℕ, (divisorChainTailCoeff n : ℝ) * x ^ n : ℝ) : ℂ) := by
  rw [divisorChainTailGen_def, Complex.ofReal_tsum]; simp

private lemma divisorChainTailGen_exp_neg_re (t : ℝ) :
    (divisorChainTailGen (Complex.exp (-(t : ℂ)))).re =
      ∑' n : ℕ, (divisorChainTailCoeff n : ℝ) * (Real.exp (-t)) ^ n := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, divisorChainTailGen_ofReal, Complex.ofReal_re]

/-- For `t > 0`, `divisorChainTailGen (exp (-t))` is real and nonnegative. -/
theorem divisorChainTailGen_exp_neg_ofReal {t : ℝ} (ht : 0 < t) :
    (divisorChainTailGen (Complex.exp (-(t : ℂ)))).im = 0 ∧
      0 ≤ (divisorChainTailGen (Complex.exp (-(t : ℂ)))).re := by
  have hsum := summable_real_divisorChainTailCoeff_mul_pow (Real.exp_nonneg (-t))
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  refine ⟨by rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, divisorChainTailGen_ofReal,
    Complex.ofReal_im], ?_⟩
  rw [divisorChainTailGen_exp_neg_re,
    show (0 : ℝ) = (divisorChainTailCoeff 0 : ℝ) * (Real.exp (-t)) ^ 0 by simp]
  exact hsum.le_tsum 0 (fun n _ ↦ by positivity)

/-- Triangle-inequality domination `‖G(z)‖ ≤ G(‖z‖).re` on the open unit disk. -/
theorem norm_divisorChainTailGen_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖divisorChainTailGen z‖ ≤ (divisorChainTailGen (‖z‖ : ℂ)).re := by
  rw [divisorChainTailGen_def, divisorChainTailGen_ofReal, Complex.ofReal_re]
  have hsum : Summable fun n : ℕ ↦ ‖(divisorChainTailCoeff n : ℂ) * z ^ n‖ := by
    simpa [norm_pow] using summable_real_divisorChainTailCoeff_mul_pow (norm_nonneg z) hz
  exact (norm_tsum_le_tsum_norm hsum).trans_eq (by simp [norm_pow])

/-! ### 3. Exact functional equation and divisor series identity -/

private lemma divisorChainCount_succ_cast (n : ℕ) :
    (divisorChainCount (n + 1) : ℂ) - (divisorChainCount n : ℂ) =
      (if 2 ∣ (n + 1) then (divisorChainCount ((n + 1) / 2 - 1) : ℂ) else 0) +
        (divisorChainTailCoeff (n + 1) : ℂ) := by
  have hrec := divisorChainCount_eq_prev_add_half_add_tail (by omega : 1 ≤ n + 1)
  rw [Nat.add_sub_cancel] at hrec
  have hrecC : (divisorChainCount (n + 1) : ℂ) = (divisorChainCount n : ℂ) +
      (if 2 ∣ (n + 1) then (divisorChainCount ((n + 1) / 2 - 1) : ℂ) else 0) +
      (divisorChainTailCoeff (n + 1) : ℂ) := by
    split_ifs at hrec ⊢ <;> exact_mod_cast hrec
  rw [hrecC]; ring

/-- Exact functional equation `(1 - z) * F(z) = 1 + z ^ 2 * F(z ^ 2) + G(z)` on `‖z‖ < 1`. -/
theorem one_sub_mul_divisorChainGen {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) * divisorChainGen z =
      1 + z ^ 2 * divisorChainGen (z ^ 2) + divisorChainTailGen z := by
  have hF := summable_divisorChainCount_mul_pow hz
  have hG := summable_divisorChainTailCoeff_mul_pow hz
  have hF_shift : Summable fun n : ℕ ↦ (divisorChainCount (n + 1) : ℂ) * z ^ (n + 1) :=
    (summable_nat_add_iff 1).2 hF
  have hFz_shift : Summable fun n : ℕ ↦ (divisorChainCount n : ℂ) * z ^ (n + 1) :=
    (hF.mul_left z).congr fun n ↦ by rw [pow_succ]; ring
  have hG_shift : Summable fun n : ℕ ↦ (divisorChainTailCoeff (n + 1) : ℂ) * z ^ (n + 1) :=
    (summable_nat_add_iff 1).2 hG
  have hterm : ∀ n : ℕ,
      (divisorChainCount (n + 1) : ℂ) * z ^ (n + 1) - (divisorChainCount n : ℂ) * z ^ (n + 1) =
        (if 2 ∣ (n + 1) then (divisorChainCount ((n + 1) / 2 - 1) : ℂ) * z ^ (n + 1) else 0) +
          (divisorChainTailCoeff (n + 1) : ℂ) * z ^ (n + 1) := fun n ↦ by
    have h := congrArg (· * z ^ (n + 1)) (divisorChainCount_succ_cast n)
    split_ifs at h ⊢ <;> linear_combination h
  have heven_sum : Summable fun n : ℕ ↦
      if 2 ∣ (n + 1) then (divisorChainCount ((n + 1) / 2 - 1) : ℂ) * z ^ (n + 1) else 0 :=
    ((hF_shift.sub hFz_shift).sub hG_shift).congr fun n ↦ by rw [hterm n]; ring
  have hLHS : (1 - z) * divisorChainGen z =
      1 + ∑' n : ℕ, ((divisorChainCount (n + 1) : ℂ) * z ^ (n + 1) -
        (divisorChainCount n : ℂ) * z ^ (n + 1)) := by
    rw [sub_mul, one_mul, divisorChainGen_def]
    conv_lhs => arg 1; rw [hF.tsum_eq_zero_add]
    rw [← tsum_mul_left, show (divisorChainCount 0 : ℂ) * z ^ 0 = 1 by simp, add_sub_assoc]
    congr 1
    have hz_tsum : (∑' n : ℕ, z * ((divisorChainCount n : ℂ) * z ^ n)) =
        ∑' n : ℕ, (divisorChainCount n : ℂ) * z ^ (n + 1) :=
      tsum_congr fun n ↦ by rw [pow_succ]; ring
    rw [hz_tsum, ← hF_shift.tsum_sub hFz_shift]
  have heven_eq : (∑' n : ℕ,
      if 2 ∣ (n + 1) then (divisorChainCount ((n + 1) / 2 - 1) : ℂ) * z ^ (n + 1) else 0) =
      z ^ 2 * divisorChainGen (z ^ 2) := by
    rw [divisorChainGen_def, ← tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ 2 * m.val + 1)
      (fun a b hab ↦ Subtype.ext (by dsimp at hab; omega)) ?_ ?_
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have h2 : 2 ∣ (n + 1) := by
        by_contra h
        exact hn (ite_eq_right_iff.mpr fun hc ↦ (h hc).elim)
      rcases h2 with ⟨k, hk⟩
      refine ⟨⟨k - 1, ?_⟩, by dsimp; omega⟩
      simp only [Function.mem_support, ne_eq]
      have hpow : z ^ (n + 1) = z ^ 2 * (z ^ 2) ^ (k - 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hdiv : (n + 1) / 2 - 1 = k - 1 := by omega
      intro hz0
      apply hn
      rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨k, hk⟩).elim), hdiv, hpow]
      linear_combination hz0
    · intro m
      have h2 : 2 ∣ (2 * m.val + 1 + 1) := ⟨m.val + 1, by omega⟩
      have hdiv : (2 * m.val + 1 + 1) / 2 - 1 = m.val := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), hdiv,
        show z ^ (2 * m.val + 1 + 1) = z ^ 2 * (z ^ 2) ^ m.val by
          rw [← pow_mul, ← pow_add]; congr 1; omega]
      ring
  have hG_eq : (∑' n : ℕ, (divisorChainTailCoeff (n + 1) : ℂ) * z ^ (n + 1)) =
      divisorChainTailGen z := by
    rw [divisorChainTailGen_def, hG.tsum_eq_zero_add]; simp
  rw [hLHS, ← heven_eq, ← hG_eq, add_assoc]
  congr 1
  rw [← heven_sum.tsum_add hG_shift]
  exact tsum_congr hterm

/-- Exact divisor-series identity `G(z) = ∑' d, z ^ (d + 3) * F(z ^ (d + 3))` on `‖z‖ < 1`. -/
theorem divisorChainTailGen_eq_tsum_divisors {z : ℂ} (hz : ‖z‖ < 1) :
    divisorChainTailGen z = ∑' d : ℕ, z ^ (d + 3) * divisorChainGen (z ^ (d + 3)) := by
  let g : ℕ × ℕ → ℂ := fun p ↦ (divisorChainCount p.2 : ℂ) * z ^ ((p.1 + 3) * (p.2 + 1))
  have hzn0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hpow_lt : ∀ d : ℕ, ‖z‖ ^ (d + 3) < 1 := fun d ↦ pow_lt_one₀ hzn0 hz (by omega)
  have hg_row : ∀ d : ℕ, Summable fun m : ℕ ↦ ‖g (d, m)‖ := fun d ↦ by
    refine ((summable_real_divisorChainCount_mul_pow (pow_nonneg hzn0 (d + 3))
      (hpow_lt d)).mul_left (‖z‖ ^ (d + 3))).congr fun m ↦ ?_
    simp only [g, norm_mul, norm_pow, Complex.norm_natCast]
    rw [pow_mul, pow_succ]; ring
  have hg_norm : Summable fun p : ℕ × ℕ ↦ ‖g p‖ := by
    rw [summable_prod_of_nonneg (fun p ↦ norm_nonneg (g p))]
    refine ⟨hg_row, ?_⟩
    have hsum3 := summable_real_divisorChainCount_mul_pow (pow_nonneg hzn0 3) (hpow_lt 0)
    let M : ℝ := ∑' m : ℕ, (divisorChainCount m : ℝ) * (‖z‖ ^ 3) ^ m
    refine Summable.of_nonneg_of_le (fun d ↦ tsum_nonneg fun m ↦ norm_nonneg _) (fun d ↦ ?_)
      ((summable_geometric_of_lt_one hzn0 hz).mul_left (‖z‖ ^ 3 * M))
    have hinner : (∑' m : ℕ, ‖g (d, m)‖) =
        ‖z‖ ^ (d + 3) * ∑' m : ℕ, (divisorChainCount m : ℝ) * (‖z‖ ^ (d + 3)) ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      simp only [g, norm_mul, norm_pow, Complex.norm_natCast]
      rw [pow_mul, pow_succ]; ring
    rw [hinner]
    have hpow_le : ‖z‖ ^ (d + 3) ≤ ‖z‖ ^ 3 := pow_le_pow_of_le_one hzn0 hz.le (by omega)
    have htsum_le : (∑' m : ℕ, (divisorChainCount m : ℝ) * (‖z‖ ^ (d + 3)) ^ m) ≤ M :=
      (summable_real_divisorChainCount_mul_pow (pow_nonneg hzn0 (d + 3))
        (hpow_lt d)).tsum_le_tsum
        (fun m ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (pow_nonneg hzn0 (d + 3)) hpow_le m) (Nat.cast_nonneg _))
        hsum3
    calc ‖z‖ ^ (d + 3) * ∑' m : ℕ, (divisorChainCount m : ℝ) * (‖z‖ ^ (d + 3)) ^ m
          ≤ ‖z‖ ^ (d + 3) * M := mul_le_mul_of_nonneg_left htsum_le (pow_nonneg hzn0 _)
      _ = (‖z‖ ^ 3 * M) * ‖z‖ ^ d := by rw [pow_add]; ring
  have hg : Summable g := hg_norm.of_norm
  have hRHS : (∑' p : ℕ × ℕ, g p) = ∑' d : ℕ, z ^ (d + 3) * divisorChainGen (z ^ (d + 3)) := by
    rw [hg.tsum_prod' (fun d ↦ (hg_row d).of_norm)]
    refine tsum_congr fun d ↦ ?_
    rw [divisorChainGen_def, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by dsimp only [g]; rw [pow_mul, pow_succ]; ring
  let idx : ℕ × ℕ → ℕ := fun p ↦ (p.1 + 3) * (p.2 + 1)
  have hLHS : (∑' n : ℕ, ∑' p : {p : ℕ × ℕ // idx p = n}, g p.val) = divisorChainTailGen z := by
    rw [divisorChainTailGen_def]
    refine tsum_congr fun n ↦ ?_
    rw [divisorChainTailCoeff_def, Nat.cast_sum, Finset.sum_mul]
    let S : Finset ℕ := n.divisors.filter (3 ≤ ·)
    let e : {d // d ∈ S} ≃ {p : ℕ × ℕ // idx p = n} :=
      { toFun := fun d ↦ ⟨(d.val - 3, n / d.val - 1), by
          have hd := Finset.mem_filter.1 d.property
          have hdn := Nat.mem_divisors.1 hd.1
          have hpos : 1 ≤ n / d.val :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hdn.2) hdn.1) (by omega)
          change ((d.val - 3) + 3) * ((n / d.val - 1) + 1) = n
          rw [Nat.sub_add_cancel hd.2, Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hdn.1]⟩
        invFun := fun p ↦ ⟨p.val.1 + 3, by
          have hp : (p.val.1 + 3) * (p.val.2 + 1) = n := p.property
          have hn0 : n ≠ 0 := fun h0 ↦ mul_ne_zero (by omega) (Nat.succ_ne_zero _) (hp.trans h0)
          exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨⟨p.val.2 + 1, hp.symm⟩, hn0⟩, by omega⟩⟩
        left_inv := fun d ↦ Subtype.ext (Nat.sub_add_cancel (Finset.mem_filter.1 d.property).2)
        right_inv := fun ⟨⟨d, m⟩, hp⟩ ↦ by
          have hp' : (d + 3) * (m + 1) = n := hp
          ext
          · dsimp; omega
          · dsimp; rw [← hp', Nat.mul_div_cancel_left _ (by omega)]; omega }
    rw [← e.tsum_eq (fun p : {p : ℕ × ℕ // idx p = n} ↦ g p.val), tsum_fintype,
      ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd_eq : ((d.val - 3) + 3) * ((n / d.val - 1) + 1) = n := (e d).property
    change (divisorChainCount (n / d.val - 1) : ℂ) * z ^ (((d.val - 3) + 3) * ((n / d.val - 1) +
        1)) =
      (divisorChainCount (n / d.val - 1) : ℂ) * z ^ n
    rw [hd_eq]
  have hsig : Summable fun q : (n : ℕ) × {p : ℕ × ℕ // idx p = n} ↦ g q.2.val :=
    ((Equiv.sigmaFiberEquiv idx).summable_iff (f := g)).2 hg
  have hfib : (∑' n : ℕ, ∑' p : {p : ℕ × ℕ // idx p = n}, g p.val) = ∑' p : ℕ × ℕ, g p := by
    rw [← (Equiv.sigmaFiberEquiv idx).tsum_eq g]
    exact (hsig.tsum_sigma' (fun n ↦ hg.subtype (fun p ↦ idx p = n))).symm
  rw [← hLHS, hfib, hRHS]

/-! ### 4. Fourier coefficient extraction -/

private lemma integral_exp_I_int_mul (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hm)
    rw [integral_exp_mul_complex hc]
    have hdiff : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
        Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- Fourier coefficient extraction for `divisorChainCount n` along the circle of radius
`exp (-t)`. -/
theorem divisorChainCount_eq_fourier_integral {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (divisorChainCount n : ℂ) =
      (Complex.exp ((n : ℂ) * t) / (2 * (Real.pi : ℂ))) *
        ∫ θ in (-Real.pi)..Real.pi,
          divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) *
            Complex.exp (-Complex.I * (n : ℂ) * θ) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    (divisorChainCount k : ℂ) * (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) ^ k *
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ (divisorChainCount k : ℝ) * (Real.exp (-t)) ^ k
  have hsum_real := summable_real_divisorChainCount_mul_pow (Real.exp_nonneg (-t))
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  have hhasSum : HasSum
      (fun k : ℕ ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, F k θ)
      (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) *
          Complex.exp (-Complex.I * (n : ℂ) * θ)) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence bound
      (fun k ↦ Continuous.aestronglyMeasurable (by fun_prop)) (fun k ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ hsum_real)
      (MeasureTheory.integrable_const (∑' k : ℕ, (divisorChainCount k : ℝ) * (Real.exp (-t)) ^ k))
      ?_
    · refine Filter.Eventually.of_forall fun θ ↦ ?_
      have h1 : ‖Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))‖ = Real.exp (-t) := by
        rw [Complex.norm_exp]; simp
      have h2 : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      simp only [F, bound, norm_mul, norm_pow, Complex.norm_natCast, h1, h2, mul_one, le_rfl]
    · refine Filter.Eventually.of_forall fun θ ↦ ?_
      rw [divisorChainGen_def]
      have hlt : ‖Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))‖ < 1 := by
        rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, ht]
      exact (summable_divisorChainCount_mul_pow hlt).hasSum.mul_right _
  have hint_eq : ∫ θ in (-Real.pi)..Real.pi,
      divisorChainGen (Complex.exp (-(t : ℂ) + Complex.I * θ)) *
        Complex.exp (-Complex.I * (n : ℂ) * θ) =
      ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, F k θ := by
    rw [intervalIntegral.integral_of_le hle, ← hhasSum.tsum_eq]
    exact tsum_congr fun k ↦ (intervalIntegral.integral_of_le hle).symm
  have hterm_int : ∀ k : ℕ, ∫ θ in (-Real.pi)..Real.pi, F k θ =
      if k = n then (divisorChainCount n : ℂ) * Complex.exp (-((n : ℂ) * t)) *
        (2 * (Real.pi : ℂ)) else 0 := fun k ↦ by
    have hF_rw : ∀ θ : ℝ, F k θ =
        ((divisorChainCount k : ℂ) * Complex.exp (-((k : ℂ) * t))) *
          Complex.exp (Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
      dsimp only [F]
      rw [← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add,
        mul_assoc (divisorChainCount k : ℂ), ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hF_rw, intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
    by_cases hkn : k = n
    · subst hkn; simp
    · have hsub : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hkn, hsub]
  rw [hint_eq]; simp_rw [hterm_int]; rw [tsum_ite_eq]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  have hexp_cancel : Complex.exp ((n : ℂ) * t) * Complex.exp (-((n : ℂ) * t)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc (divisorChainCount n : ℂ)
      = (divisorChainCount n : ℂ) * (Complex.exp ((n : ℂ) * t) * Complex.exp (-((n : ℂ) * t))) :=
        by rw [hexp_cancel, mul_one]
    _ = (Complex.exp ((n : ℂ) * t) / (2 * (Real.pi : ℂ))) *
          ((divisorChainCount n : ℂ) * Complex.exp (-((n : ℂ) * t)) * (2 * (Real.pi : ℂ))) := by
        field_simp [h2pi]

/-! ### 5. Complex phase perturbation bound for `divisorChainTailGen` -/

private lemma norm_exp_I_mul_sub_one_le (psi : ℝ) :
    ‖Complex.exp (Complex.I * (psi : ℂ)) - 1‖ ≤ |psi| := by
  have hsq : ‖Complex.exp (Complex.I * (psi : ℂ)) - 1‖ ^ 2 ≤ |psi| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * (psi : ℂ)) - 1).re = Real.cos psi - 1 := by
      simp [mul_comm Complex.I]
    have him : (Complex.exp (Complex.I * (psi : ℂ)) - 1).im = Real.sin psi := by
      simp [mul_comm Complex.I]
    rw [hre, him]
    have hcos : Real.cos psi = 1 - 2 * (Real.sin (psi / 2)) ^ 2 := by
      have h := Real.cos_two_mul' (psi / 2)
      rw [show 2 * (psi / 2) = psi by ring, Real.cos_sq'] at h; linarith
    have hsin : Real.sin psi = 2 * Real.sin (psi / 2) * Real.cos (psi / 2) := by
      have h := Real.sin_two_mul (psi / 2); rwa [show 2 * (psi / 2) = psi by ring] at h
    have htrig : (Real.cos psi - 1) * (Real.cos psi - 1) + Real.sin psi * Real.sin psi =
        4 * (Real.sin (psi / 2)) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq (psi / 2)
      rw [hcos, hsin]; nlinarith [sq_nonneg (Real.sin (psi / 2)), sq_nonneg (Real.cos (psi / 2))]
    rw [htrig]
    have hsin_sq : (Real.sin (psi / 2)) ^ 2 ≤ (psi / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (psi / 2)), ← sq_abs (psi / 2)]
      exact sq_le_sq.2 (by simpa [abs_abs] using Real.abs_sin_le_abs (x := psi / 2))
    rw [sq_abs]; linarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (psi : ℂ)) - 1), abs_nonneg psi]

/-- Complex phase perturbation bound for `divisorChainTailGen` along `z = exp (-u + I * θ)`. -/
theorem norm_divisorChainTailGen_exp_sub_le {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    ‖divisorChainTailGen (Complex.exp (-(u : ℂ) + Complex.I * θ)) -
        divisorChainTailGen (Complex.exp (-(u : ℂ)))‖ ≤
      5 * (|θ| / u) * (divisorChainTailGen (Complex.exp (-(((4 / 5 : ℝ) * u : ℝ) : ℂ)))).re := by
  have hz1 : ‖Complex.exp (-(u : ℂ) + Complex.I * (θ : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, hu]
  have hz2 : ‖Complex.exp (-(u : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, hu]
  have hS45 : Summable fun n : ℕ ↦
      (divisorChainTailCoeff n : ℝ) * (Real.exp (-((4 / 5 : ℝ) * u))) ^ n :=
    summable_real_divisorChainTailCoeff_mul_pow (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.2 (by linarith))
  rw [divisorChainTailGen_def, divisorChainTailGen_def,
    ← (summable_divisorChainTailCoeff_mul_pow hz1).tsum_sub
      (summable_divisorChainTailCoeff_mul_pow hz2),
    divisorChainTailGen_exp_neg_re, ← tsum_mul_left]
  have hterm : ∀ n : ℕ,
      ‖(divisorChainTailCoeff n : ℂ) * (Complex.exp (-(u : ℂ) + Complex.I * θ)) ^ n -
          (divisorChainTailCoeff n : ℂ) * (Complex.exp (-(u : ℂ))) ^ n‖ ≤
        5 * (|θ| / u) * ((divisorChainTailCoeff n : ℝ) * (Real.exp (-((4 / 5 : ℝ) * u))) ^ n) := by
    intro n
    have hfac : (divisorChainTailCoeff n : ℂ) * (Complex.exp (-(u : ℂ) + Complex.I * θ)) ^ n -
        (divisorChainTailCoeff n : ℂ) * (Complex.exp (-(u : ℂ))) ^ n =
        (divisorChainTailCoeff n : ℂ) * Complex.exp (-((n : ℂ) * u)) *
          (Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) - 1) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, mul_sub, mul_one, mul_assoc,
        ← Complex.exp_add]; push_cast; ring_nf
    rw [hfac, norm_mul, norm_mul, Complex.norm_natCast,
      show ‖Complex.exp (-((n : ℂ) * (u : ℂ)))‖ = Real.exp (-(n : ℝ) * u) by
        rw [Complex.norm_exp]; simp]
    have hph : ‖Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) - 1‖ ≤ (n : ℝ) * |θ| := by
      simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
        norm_exp_I_mul_sub_one_le ((n : ℝ) * θ)
    have hexp_dom : (n : ℝ) * u * Real.exp (-(n : ℝ) * u) ≤
        5 * Real.exp (-(n : ℝ) * ((4 / 5 : ℝ) * u)) := by
      have h2 : (n : ℝ) * u ≤ 5 * Real.exp ((n : ℝ) * u / 5) := by
        linarith [Real.add_one_le_exp ((n : ℝ) * u / 5)]
      calc (n : ℝ) * u * Real.exp (-(n : ℝ) * u)
            ≤ 5 * Real.exp ((n : ℝ) * u / 5) * Real.exp (-(n : ℝ) * u) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
        _ = 5 * Real.exp (-(n : ℝ) * ((4 / 5 : ℝ) * u)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [show (Real.exp (-((4 / 5 : ℝ) * u))) ^ n = Real.exp (-(n : ℝ) * ((4 / 5 : ℝ) * u)) by
      rw [← Real.exp_natCast_mul]; congr 1; ring]
    calc (divisorChainTailCoeff n : ℝ) * Real.exp (-(n : ℝ) * u) *
            ‖Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) - 1‖
          ≤ (divisorChainTailCoeff n : ℝ) * Real.exp (-(n : ℝ) * u) * ((n : ℝ) * |θ|) :=
        mul_le_mul_of_nonneg_left hph (by positivity)
      _ = (divisorChainTailCoeff n : ℝ) * (|θ| / u) * ((n : ℝ) * u * Real.exp (-(n : ℝ) * u)) := by
        field_simp [hu.ne']
      _ ≤ (divisorChainTailCoeff n : ℝ) * (|θ| / u) *
            (5 * Real.exp (-(n : ℝ) * ((4 / 5 : ℝ) * u))) :=
        mul_le_mul_of_nonneg_left hexp_dom (by positivity)
      _ = 5 * (|θ| / u) *
            ((divisorChainTailCoeff n : ℝ) * Real.exp (-(n : ℝ) * ((4 / 5 : ℝ) * u))) := by ring
  have hsum_norm : Summable fun n : ℕ ↦
      ‖(divisorChainTailCoeff n : ℂ) * (Complex.exp (-(u : ℂ) + Complex.I * θ)) ^ n -
          (divisorChainTailCoeff n : ℂ) * (Complex.exp (-(u : ℂ))) ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hS45.mul_left (5 * (|θ| / u)))
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (hsum_norm.tsum_le_tsum hterm (hS45.mul_left (5 * (|θ| / u))))

/-! ### 6. Sharp Laplace upper bound for `divisorChainGen (exp (-u))` -/

private lemma mainTerm_tangent_le {B₀ : ℝ}
    (hderiv_pos : ∀ {x : ℝ}, B₀ ≤ x → 1 < x ∧ 0 < divisorChainMainTermDeriv x)
    (hderiv2_neg : ∀ {x : ℝ}, B₀ ≤ x → 1 < x ∧ divisorChainMainTermDeriv2 x < 0)
    {x₀ x : ℝ} (hx₀ : B₀ ≤ x₀) (hx : B₀ ≤ x) :
    divisorChainMainTerm x ≤
      divisorChainMainTerm x₀ + (x - x₀) * divisorChainMainTermDeriv x₀ := by
  rcases le_total x x₀ with hle | hge
  · linarith [divisorChainMainTerm_concave_on_ge hderiv2_neg hx hle]
  · rcases eq_or_lt_of_le hge with rfl | hlt
    · simp
    · rcases exists_hasDerivAt_eq_slope divisorChainMainTerm divisorChainMainTermDeriv hlt
        (fun y hy ↦ (hasDerivAt_divisorChainMainTerm
          (lt_of_lt_of_le (hderiv_pos hx₀).1 hy.1)).continuousAt.continuousWithinAt)
        (fun y hy ↦ hasDerivAt_divisorChainMainTerm (lt_of_lt_of_le (hderiv_pos hx₀).1 hy.1.le))
        with ⟨ξ, hξ, hslope⟩
      have hderiv_anti : divisorChainMainTermDeriv ξ ≤ divisorChainMainTermDeriv x₀ := by
        rcases exists_hasDerivAt_eq_slope divisorChainMainTermDeriv divisorChainMainTermDeriv2
          hξ.1
          (fun y hy ↦ (hasDerivAt_divisorChainMainTermDeriv
            (lt_of_lt_of_le (hderiv2_neg hx₀).1 hy.1)).continuousAt.continuousWithinAt)
          (fun y hy ↦ hasDerivAt_divisorChainMainTermDeriv
            (lt_of_lt_of_le (hderiv2_neg hx₀).1 hy.1.le)) with ⟨η, hη, hslope'⟩
        have hneg := (hderiv2_neg (hx₀.trans hη.1.le)).2
        rw [eq_div_iff (sub_ne_zero.2 hξ.1.ne')] at hslope'
        nlinarith [sub_pos.2 hξ.1]
      rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope
      nlinarith [sub_pos.2 hlt]

private lemma exists_saddle_point {J₀ : ℕ}
    (hJ₀_ge : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → (100 : ℝ) ≤ x)
    {u : ℝ} (hu0 : 0 < u) (hu_lt : u < divisorChainMainTermDeriv (J₀ : ℝ)) :
    ∃ x₀ : ℝ, (J₀ : ℝ) ≤ x₀ ∧ divisorChainMainTermDeriv x₀ = u := by
  rcases eventually_atTop.1 (tendsto_divisorChainMainTermDeriv_zero.eventually
    (Iio_mem_nhds hu0)) with ⟨Y, hY⟩
  let B := max (J₀ : ℝ) Y
  have hcont : ContinuousOn divisorChainMainTermDeriv (Set.Icc (J₀ : ℝ) B) := fun x hx ↦
    (hasDerivAt_divisorChainMainTermDeriv
      (by linarith [hJ₀_ge hx.1])).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc' (le_max_left (J₀ : ℝ) Y) hcont
    ⟨(hY B (le_max_right _ _)).le, hu_lt.le⟩ with ⟨x₀, hx₀, hEq⟩
  exact ⟨x₀, hx₀.1, hEq⟩

private lemma log_log_sq_sub_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    (Real.log (Real.log b)) ^ 2 - (Real.log (Real.log a)) ^ 2 ≤ (2 / a) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun x ↦ (Real.log (Real.log x)) ^ 2
    let g' : ℝ → ℝ := fun x ↦ 2 * Real.log (Real.log x) / (x * Real.log x)
    have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x := fun x hx ↦ by
      have hxe : Real.exp 1 ≤ x := ha.trans hx.1
      have hx0 : x ≠ 0 := by linarith [Real.exp_pos 1]
      have hlogx : 1 ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
      have hlogx0 : Real.log x ≠ 0 := by linarith
      have h1 : HasDerivAt (fun t ↦ Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x :=
        (Real.hasDerivAt_log hlogx0).comp x (Real.hasDerivAt_log hx0)
      convert h1.pow 2 using 1
      dsimp only [g']
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, div_eq_mul_inv, mul_inv]
      ring
    rcases exists_hasDerivAt_eq_slope g g' hlt
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨ξ, hξ, hslope⟩
    have hξe : Real.exp 1 ≤ ξ := ha.trans hξ.1.le
    have hξpos : 0 < ξ := lt_of_lt_of_le (Real.exp_pos 1) hξe
    have hlogξ : 1 ≤ Real.log ξ := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hξe
    have hll_le : Real.log (Real.log ξ) ≤ Real.log ξ :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hg'_le : g' ξ ≤ 2 / a := by
      have h1 : 2 * Real.log (Real.log ξ) / (ξ * Real.log ξ) ≤ 2 / ξ := by
        rw [div_le_div_iff₀ (mul_pos hξpos (by linarith)) hξpos]; nlinarith
      exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le (Real.exp_pos 1) ha)
        hξ.1.le)
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope
    exact hslope.symm.le.trans (mul_le_mul_of_nonneg_right hg'_le (sub_nonneg.2 hlt.le))

private lemma saddle_mainTerm_sub_le {x₀ : ℝ}
    (hx₀_ge : (100 : ℝ) ≤ x₀)
    (hD_ge : Real.log x₀ ≤ x₀ * divisorChainMainTermDeriv x₀) :
    let u := divisorChainMainTermDeriv x₀
    let L := Real.log (1 / u)
    let c := Real.log 2
    let k := Real.log (Real.log 2)
    divisorChainMainTerm x₀ - x₀ * u ≤
      L ^ 2 / (2 * c) - (1 / 2) * L +
        (k ^ 2 / (2 * c) - k / c + 1 / 2 + ((1 - k) / c) * c) +
        ((1 - k) / c) * Real.log (L + 3) := by
  intro u L c k
  have hc_pos : 0 < c := Real.log_pos one_lt_two
  have hc_lt1 : c < 1 :=
    (Real.log_lt_log zero_lt_two Real.exp_one_gt_two).trans_eq (Real.log_exp 1)
  have hc_gt_half : (1 / 2 : ℝ) < c := by
    have hlog := Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (2 : ℝ) ^ 2)
    rw [Real.log_exp, Real.log_pow] at hlog; simp only [Nat.cast_ofNat] at hlog; linarith
  have hk_neg : k < 0 := Real.log_neg hc_pos hc_lt1
  have hk_gt_neg1 : -1 < k := by
    have h1 := Real.log_lt_log (by norm_num) hc_gt_half
    rw [one_div, Real.log_inv] at h1; linarith
  have hx₀_pos : 0 < x₀ := by linarith
  let X := Real.log x₀; let Y := Real.log X; let D := x₀ * u
  have hX_gt4 : 4 < X := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    have h4 : Real.exp 4 < (100 : ℝ) := by
      rw [show Real.exp 4 =
          (Real.exp 1 ^ 2) ^ 2 by rw [← pow_mul, ← Real.exp_natCast_mul]; norm_num]
      nlinarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) (lt_of_lt_of_le h4 hx₀_ge)
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := Real.log_pos (by linarith)
  have hD_pos : 0 < D := lt_of_lt_of_le hX_pos hD_ge
  have hu_pos : 0 < u := pos_of_mul_pos_right hD_pos hx₀_pos.le
  have hL_eq : L = X - Real.log D := by
    have hu_eq : u = D / x₀ := by dsimp only [D]; field_simp [hx₀_pos.ne']
    dsimp only [L]; rw [hu_eq, one_div_div, Real.log_div hx₀_pos.ne' hD_pos.ne']
  have hX_ge_L : L ≤ X := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ D)]
  have hD_def : D = (X - Y + k) / c - 1 / 2 + (Y - k) / (X * c) := by
    dsimp only [D, u, X, Y, c, k]; rw [divisorChainMainTermDeriv_def, mul_div_cancel₀ _ hx₀_pos.ne']
  have hD_lt : D < X / c := by
    have hdiff : X / c - D = ((Y - k) / c) * (1 - 1 / X) + 1 / 2 := by
      rw [hD_def]; field_simp [hc_pos.ne', hX_pos.ne']; ring
    have h1 : 0 < (Y - k) / c := _root_.div_pos (by linarith) hc_pos
    have h2 : 0 < 1 - 1 / X := by rw [sub_pos, div_lt_one hX_pos]; linarith
    linarith [mul_pos h1 h2]
  have hlogD_lt : Real.log D < Y - k := by
    have h := Real.log_lt_log hD_pos hD_lt
    rwa [Real.log_div hX_pos.ne' hc_pos.ne'] at h
  have hY_le_half : Y ≤ X / 2 := by
    have h1 : Real.log (X / 2) ≤ X / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : Y = c + Real.log (X / 2) := by
      dsimp only [Y, c]
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : X / 2 ≠ 0)]; ring_nf
    linarith
  have hsq_le : (X - Y) ^ 2 / (2 * c) ≤ L ^ 2 / (2 * c) - (k / c) * L + k ^ 2 / (2 * c) := by
    have hsq : (X - Y) ^ 2 ≤ (L - k) ^ 2 := by nlinarith
    calc (X - Y) ^ 2 / (2 * c) ≤ (L - k) ^ 2 / (2 * c) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = L ^ 2 / (2 * c) - (k / c) * L + k ^ 2 / (2 * c) := by ring
  have hM_sub : divisorChainMainTerm x₀ - D =
      (X - Y) ^ 2 / (2 * c) + (-(1 / 2) + k / c) * X + ((1 - k) / c) * Y -
        k / c + 1 / 2 - (Y - k) / (X * c) := by
    rw [divisorChainMainTerm_def, hD_def]; dsimp only [X, Y, c, k]
    field_simp [hc_pos.ne', hX_pos.ne']; ring
  have hlin_le : (-(1 / 2 : ℝ) + k / c) * X ≤ (-(1 / 2 : ℝ) + k / c) * L :=
    mul_le_mul_of_nonpos_left hX_ge_L (by linarith [div_neg_of_neg_of_pos hk_neg hc_pos])
  have hrem_nonneg : 0 ≤ (Y - k) / (X * c) := div_nonneg (by linarith) (mul_pos hX_pos hc_pos).le
  have hY_bound : Y ≤ c + Real.log (L + 3) := by
    have h := Real.log_le_log hX_pos (by linarith : X ≤ 2 * (L + 3))
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : L + 3 ≠ 0)] at h
  have h1k_pos : 0 < (1 - k) / c := _root_.div_pos (by linarith) hc_pos
  have hY_mul : ((1 - k) / c) * Y ≤ ((1 - k) / c) * c + ((1 - k) / c) * Real.log (L + 3) :=
    (mul_le_mul_of_nonneg_left hY_bound h1k_pos.le).trans_eq (by ring)
  dsimp only [D] at hM_sub; linarith

private lemma laplace_tail_sum_le {C₀ : ℝ} {J₀ N : ℕ} {u S₀ : ℝ}
    (hC₀_pos : 0 < C₀) (hC₀ : ∀ n : ℕ, 3 ≤ n →
      |Real.log (divisorChainCount n : ℝ) - divisorChainMainTerm (n : ℝ)| ≤
        C₀ * (Real.log (Real.log (n : ℝ))) ^ 2)
    (hJ₀_ge : 100 ≤ J₀) (hJ₀_le_N : J₀ ≤ N)
    (hderiv_pos : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ 0 < divisorChainMainTermDeriv x)
    (hderiv2_neg : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ divisorChainMainTermDeriv2 x < 0)
    (hu0 : 0 < u) (hu14 : u < 1 / 4)
    (hMN : divisorChainMainTerm (N : ℝ) - (N : ℝ) * u ≤ S₀)
    (hM'N : divisorChainMainTermDeriv (N : ℝ) ≤ u / 4)
    (hC₀N : C₀ * (2 / (N : ℝ)) ≤ u / 4) :
    (∑' k : ℕ, (divisorChainCount (N + k) : ℝ) * (Real.exp (-u)) ^ (N + k)) ≤
      (4 / u) * Real.exp (S₀ + C₀ * (Real.log (Real.log (N : ℝ))) ^ 2) := by
  let E₀ : ℝ := Real.exp (S₀ + C₀ * (Real.log (Real.log (N : ℝ))) ^ 2)
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hNe : Real.exp 1 ≤ (N : ℝ) := by
    have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hJ₀_ge hJ₀_le_N
    linarith [Real.exp_one_lt_d9]
  have htail_bound : ∀ k : ℕ,
      (divisorChainCount (N + k) : ℝ) * (Real.exp (-u)) ^ (N + k) ≤
        E₀ * (Real.exp (-(u / 2))) ^ k := fun k ↦ by
    have hfn : (divisorChainCount (N + k) : ℝ) ≤
        Real.exp (divisorChainMainTerm ((N + k : ℕ) : ℝ) +
          C₀ * (Real.log (Real.log ((N + k : ℕ) : ℝ))) ^ 2) := by
      rw [← Real.exp_log (Nat.cast_pos.2 (divisorChainCount_pos (N + k)))]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hC₀ (N + k) (by omega))).2])
    have hM_step : divisorChainMainTerm ((N + k : ℕ) : ℝ) ≤
        divisorChainMainTerm (N : ℝ) + (k : ℝ) * divisorChainMainTermDeriv (N : ℝ) := by
      have h := mainTerm_tangent_le hderiv_pos hderiv2_neg
        (Nat.cast_le.2 hJ₀_le_N) (Nat.cast_le.2 (hJ₀_le_N.trans (Nat.le_add_right N k)))
      push_cast at h ⊢; linarith
    have hll_step : C₀ * (Real.log (Real.log ((N + k : ℕ) : ℝ))) ^ 2 -
        C₀ * (Real.log (Real.log (N : ℝ))) ^ 2 ≤ (u / 4) * (k : ℝ) := by
      have hdiff := log_log_sq_sub_le hNe (Nat.cast_le.2 (Nat.le_add_right N k))
      rw [show ((N + k : ℕ) : ℝ) - (N : ℝ) = (k : ℝ) by push_cast; ring] at hdiff
      calc C₀ * (Real.log (Real.log ((N + k : ℕ) : ℝ))) ^ 2 -
              C₀ * (Real.log (Real.log (N : ℝ))) ^ 2
            = C₀ * ((Real.log (Real.log ((N + k : ℕ) : ℝ))) ^ 2 -
                (Real.log (Real.log (N : ℝ))) ^ 2) := by ring
        _ ≤ C₀ * ((2 / (N : ℝ)) * (k : ℝ)) := mul_le_mul_of_nonneg_left hdiff hC₀_pos.le
        _ = (C₀ * (2 / (N : ℝ))) * (k : ℝ) := by ring
        _ ≤ (u / 4) * (k : ℝ) := mul_le_mul_of_nonneg_right hC₀N (Nat.cast_nonneg k)
    rw [show (Real.exp (-u)) ^ (N + k) = Real.exp (-(((N + k : ℕ) : ℝ) * u)) by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring,
        show (Real.exp (-(u / 2))) ^ k = Real.exp (-((k : ℝ) * (u / 2))) by
          rw [← Real.exp_natCast_mul]; congr 1; ring]
    calc (divisorChainCount (N + k) : ℝ) * Real.exp (-(((N + k : ℕ) : ℝ) * u))
          ≤ Real.exp (divisorChainMainTerm ((N + k : ℕ) : ℝ) +
              C₀ * (Real.log (Real.log ((N + k : ℕ) : ℝ))) ^ 2) *
              Real.exp (-(((N + k : ℕ) : ℝ) * u)) :=
        mul_le_mul_of_nonneg_right hfn (Real.exp_nonneg _)
      _ = Real.exp ((divisorChainMainTerm ((N + k : ℕ) : ℝ) - ((N + k : ℕ) : ℝ) * u) +
            C₀ * (Real.log (Real.log ((N + k : ℕ) : ℝ))) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((S₀ + C₀ * (Real.log (Real.log (N : ℝ))) ^ 2) + (-((k : ℝ) * (u / 2)))) := by
        apply Real.exp_le_exp.2
        have hk_mul : (k : ℝ) * divisorChainMainTermDeriv (N : ℝ) ≤ (k : ℝ) * (u / 4) :=
          mul_le_mul_of_nonneg_left hM'N (Nat.cast_nonneg k)
        push_cast at hM_step hll_step ⊢; linarith
      _ = E₀ * Real.exp (-((k : ℝ) * (u / 2))) := Real.exp_add _ _
  have hsum_real := summable_real_divisorChainCount_mul_pow (Real.exp_nonneg (-u))
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu0))
  have hsum_tail : Summable fun k : ℕ ↦
      (divisorChainCount (N + k) : ℝ) * (Real.exp (-u)) ^ (N + k) :=
    ((summable_nat_add_iff N).2 hsum_real).congr fun k ↦ by rw [add_comm]
  have hgeom : Summable fun k : ℕ ↦ E₀ * (Real.exp (-(u / 2))) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left E₀
  have hts : (∑' k : ℕ, (divisorChainCount (N + k) : ℝ) * (Real.exp (-u)) ^ (N + k)) ≤
      E₀ * (1 - Real.exp (-(u / 2)))⁻¹ :=
    (hsum_tail.tsum_le_tsum htail_bound hgeom).trans_eq <| by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.2 (by linarith))]
  have hden : u / 4 ≤ 1 - Real.exp (-(u / 2)) := by
    have h2 : Real.exp (-(u / 2)) ≤ (1 + u / 2)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (u / 2)])
    have h3 : (1 + u / 2)⁻¹ ≤ 1 - u / 4 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have hinv : (1 - Real.exp (-(u / 2)))⁻¹ ≤ 4 / u := by
    rw [show (4 / u : ℝ) = (u / 4)⁻¹ by field_simp [hu0.ne']]
    exact inv_anti₀ (by linarith) hden
  calc _ ≤ E₀ * (1 - Real.exp (-(u / 2)))⁻¹ := hts
    _ ≤ E₀ * (4 / u) := mul_le_mul_of_nonneg_left hinv hE₀_pos.le
    _ = (4 / u) * E₀ := by ring

private lemma laplace_cutoff_log_lt {L u : ℝ} (hL_pos : 0 < L) (hu0 : 0 < u)
    (hL_def : L = Real.log (1 / u)) {N : ℕ}
    (hN_le : (N : ℝ) ≤ 2 * ((16 / Real.log 2) * (L + 10) / u)) (hN_pos : (0 : ℝ) < (N : ℝ)) :
    Real.log (N : ℝ) < 2 * (L + 10) := by
  have hc_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_log zero_lt_two Real.exp_one_gt_two).trans_eq (Real.log_exp 1)
  have hc_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have hlog := Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (2 : ℝ) ^ 2)
    rw [Real.log_exp, Real.log_pow] at hlog; simp only [Nat.cast_ofNat] at hlog; linarith
  have h16c_lt : 16 / Real.log 2 < Real.exp 4 := by
    have h1 : 16 / Real.log 2 < 32 := by rw [div_lt_iff₀ hc_pos]; linarith
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (7.29 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    have h4 : (32 : ℝ) < Real.exp 4 := by
      rw [show Real.exp 4 =
          (Real.exp 1 ^ 2) ^ 2 by rw [← pow_mul, ← Real.exp_natCast_mul]; norm_num]
      nlinarith
    linarith
  have hlog16c : Real.log (16 / Real.log 2) < 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) h16c_lt
  have hlogL10 : Real.log (L + 10) ≤ L + 9 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L + 10)]
  have h2A : 2 * ((16 / Real.log 2) * (L + 10) / u) =
      2 * ((16 / Real.log 2) * (L + 10)) * (1 / u) := by ring
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (2 * ((16 / Real.log 2) * (L + 10) / u)) :=
    Real.log_le_log hN_pos hN_le
  rw [h2A, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
    Real.log_mul (by positivity) (by positivity), ← hL_def] at hlog_le
  linarith

private lemma laplace_log_combine {C₀ K_pref u S₀ Fval : ℝ} {N : ℕ}
    (hC₀_pos : 0 < C₀) (hK_pos : 0 < K_pref) (hu0 : 0 < u) (hF_pos : 0 < Fval)
    (hL_pos : 0 < Real.log (1 / u)) (hN_ge : (100 : ℝ) ≤ (N : ℝ))
    (hlogN_lt : Real.log (N : ℝ) < 2 * (Real.log (1 / u) + 10))
    (hF_le : Fval ≤ K_pref * ((Real.log (1 / u) + 10) / u) *
      Real.exp (S₀ + C₀ * (Real.log (Real.log (N : ℝ))) ^ 2))
    (hS₀_le : S₀ ≤ (Real.log (1 / u)) ^ 2 / (2 * Real.log 2) - (1 / 2) * Real.log (1 / u) +
      ((Real.log (Real.log 2)) ^ 2 / (2 * Real.log 2) - Real.log (Real.log 2) / Real.log 2 +
        1 / 2 + ((1 - Real.log (Real.log 2)) / Real.log 2) * Real.log 2) +
      ((1 - Real.log (Real.log 2)) / Real.log 2) * Real.log (Real.log (1 / u) + 3)) :
    let c := Real.log 2
    let k := Real.log (Real.log 2)
    let C_sad := |k ^ 2 / (2 * c) - k / c + 1 / 2 + ((1 - k) / c) * c| +
      |(1 - k) / c| + |Real.log K_pref| + 16 * C₀ + 3
    Real.log Fval ≤ (Real.log (1 / u)) ^ 2 / (2 * c) + (1 / 2) * Real.log (1 / u) +
      C_sad * (Real.log (Real.log (1 / u) + 3)) ^ 2 := by
  intro c k C_sad
  let L := Real.log (1 / u)
  have hLL_gt1 : 1 < Real.log (L + 3) := by
    have h3 : 1 < Real.log 3 := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)
    exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) (by linarith))
  have hLL_sq_ge1 : 1 ≤ (Real.log (L + 3)) ^ 2 := by nlinarith
  have hLL_le_sq : Real.log (L + 3) ≤ (Real.log (L + 3)) ^ 2 := by nlinarith
  have hlog_F : Real.log Fval ≤ Real.log K_pref + Real.log (L + 10) + L + S₀ +
      C₀ * (Real.log (Real.log (N : ℝ))) ^ 2 := by
    have h1 := Real.log_le_log hF_pos hF_le
    have h2 : Real.log (K_pref * ((L + 10) / u) *
        Real.exp (S₀ + C₀ * (Real.log (Real.log (N : ℝ))) ^ 2)) =
        Real.log K_pref + Real.log (L + 10) + L + S₀ +
          C₀ * (Real.log (Real.log (N : ℝ))) ^ 2 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul hK_pos.ne' (by positivity),
        show (L + 10) / u = (L + 10) * (1 / u) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_exp]
      dsimp only [L]; ring
    linarith
  have hllN_sq : (Real.log (Real.log (N : ℝ))) ^ 2 ≤ 16 * (Real.log (L + 3)) ^ 2 := by
    have hNe : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hNe
    have hlog8 : Real.log 8 < 3 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      have h3 : (8 : ℝ) < Real.exp 3 := by
        rw [show Real.exp 3 = Real.exp 1 ^ 2 * Real.exp 1 by
          rw [← pow_succ, ← Real.exp_natCast_mul]; norm_num]
        nlinarith
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h3
    have hllN_le : Real.log (Real.log (N : ℝ)) ≤ 4 * Real.log (L + 3) := by
      calc Real.log (Real.log (N : ℝ)) ≤ Real.log (8 * (L + 3)) :=
            Real.log_le_log (by linarith) (by linarith [hlogN_lt])
        _ = Real.log 8 + Real.log (L + 3) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 4 * Real.log (L + 3) := by linarith [hLL_gt1]
    nlinarith [Real.log_nonneg hlogN_ge1]
  have hlogL10_le : Real.log (L + 10) ≤ 3 * Real.log (L + 3) := by
    have hlog4 : Real.log 4 < 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (4 : ℝ) < Real.exp 2 := by
        rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_natCast_mul]; norm_num]; nlinarith
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h2
    calc Real.log (L + 10) ≤ Real.log (4 * (L + 3)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 4 + Real.log (L + 3) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 3 * Real.log (L + 3) := by linarith [hLL_gt1]
  have ht1 := (le_abs_self (k ^ 2 / (2 * c) - k / c + 1 / 2 + ((1 - k) / c) * c)).trans
    (le_mul_of_one_le_right (abs_nonneg _) hLL_sq_ge1)
  have ht2 : ((1 - k) / c) * Real.log (L + 3) ≤ |(1 - k) / c| * (Real.log (L + 3)) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hLL_le_sq (abs_nonneg _))
  have ht3 := (le_abs_self (Real.log K_pref)).trans
    (le_mul_of_one_le_right (abs_nonneg _) hLL_sq_ge1)
  dsimp only [C_sad, L, c, k] at ht1 ht2 ht3 hlog_F hS₀_le hllN_sq hlogL10_le ⊢
  nlinarith

private lemma laplace_small_u_F_le {C₀ : ℝ} {J₀ N : ℕ} {u S₀ : ℝ}
    (hC₀_pos : 0 < C₀) (hC₀ : ∀ n : ℕ, 3 ≤ n →
      |Real.log (divisorChainCount n : ℝ) - divisorChainMainTerm (n : ℝ)| ≤
        C₀ * (Real.log (Real.log (n : ℝ))) ^ 2)
    (hJ₀_ge : 100 ≤ J₀) (hJ₀_le_N : J₀ ≤ N)
    (hderiv_pos : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ 0 < divisorChainMainTermDeriv x)
    (hderiv2_neg : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ divisorChainMainTermDeriv2 x < 0)
    (hconc : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → divisorChainMainTerm x - x * u ≤ S₀)
    (hu0 : 0 < u) (hu14 : u < 1 / 4) (hL_pos : 0 < Real.log (1 / u))
    (hN_le : (N : ℝ) ≤ (32 / Real.log 2) * ((Real.log (1 / u) + 10) / u))
    (hM'N : divisorChainMainTermDeriv (N : ℝ) ≤ u / 4)
    (hC₀N : C₀ * (2 / (N : ℝ)) ≤ u / 4) :
    let B_small := ∑ n ∈ Finset.range J₀, (divisorChainCount n : ℝ)
    let K_pref := B_small * Real.exp (J₀ : ℝ) + 32 / Real.log 2 + 4
    (divisorChainGen (Complex.exp (-(u : ℂ)))).re ≤
      K_pref * ((Real.log (1 / u) + 10) / u) *
        Real.exp (S₀ + C₀ * (Real.log (Real.log (N : ℝ))) ^ 2) := by
  intro B_small K_pref
  let L := Real.log (1 / u)
  let E₀ : ℝ := Real.exp (S₀ + C₀ * (Real.log (Real.log (N : ℝ))) ^ 2)
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hB_nn : 0 ≤ B_small := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hmid_bound : ∀ n : ℕ, J₀ ≤ n → n ≤ N →
      (divisorChainCount n : ℝ) * (Real.exp (-u)) ^ n ≤ E₀ := fun n hJn hnN ↦ by
    have hJe : Real.exp 1 ≤ (n : ℝ) := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hJ₀_ge hJn
      linarith [Real.exp_one_lt_d9]
    have hlogn : 1 ≤ Real.log (n : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hJe
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hJe
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log (by linarith) (Real.log_le_log hn_pos (Nat.cast_le.2 hnN))
    have hll_sq : (Real.log (Real.log (n : ℝ))) ^ 2 ≤ (Real.log (Real.log (N : ℝ))) ^ 2 := by
      nlinarith [Real.log_nonneg hlogn]
    have hfn : (divisorChainCount n : ℝ) ≤
        Real.exp (divisorChainMainTerm (n : ℝ) + C₀ * (Real.log (Real.log (n : ℝ))) ^ 2) := by
      rw [← Real.exp_log (Nat.cast_pos.2 (divisorChainCount_pos n))]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hC₀ n (by omega))).2])
    rw [show (Real.exp (-u)) ^ n = Real.exp (-((n : ℝ) * u)) by
      rw [← Real.exp_natCast_mul]; congr 1; ring]
    calc (divisorChainCount n : ℝ) * Real.exp (-((n : ℝ) * u))
          ≤ Real.exp (divisorChainMainTerm (n : ℝ) + C₀ * (Real.log (Real.log (n : ℝ))) ^ 2) *
              Real.exp (-((n : ℝ) * u)) :=
        mul_le_mul_of_nonneg_right hfn (Real.exp_nonneg _)
      _ = Real.exp ((divisorChainMainTerm (n : ℝ) - (n : ℝ) * u) +
            C₀ * (Real.log (Real.log (n : ℝ))) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ E₀ := Real.exp_le_exp.2 (by nlinarith [hconc (Nat.cast_le.2 hJn)])
  have hpart3 := laplace_tail_sum_le hC₀_pos hC₀ hJ₀_ge hJ₀_le_N hderiv_pos hderiv2_neg
    hu0 hu14 (hconc (Nat.cast_le.2 hJ₀_le_N)) hM'N hC₀N
  have hsum_real := summable_real_divisorChainCount_mul_pow (Real.exp_nonneg (-u))
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu0))
  have hsplit : (divisorChainGen (Complex.exp (-(u : ℂ)))).re =
      (∑ n ∈ Finset.range N, (divisorChainCount n : ℝ) * (Real.exp (-u)) ^ n) +
      ∑' k : ℕ, (divisorChainCount (N + k) : ℝ) * (Real.exp (-u)) ^ (N + k) := by
    rw [divisorChainGen_exp_neg_re, ← hsum_real.sum_add_tsum_nat_add N]
    congr 1; exact tsum_congr fun k ↦ by rw [add_comm]
  have hpart12 : (∑ n ∈ Finset.range N, (divisorChainCount n : ℝ) * (Real.exp (-u)) ^ n) ≤
      B_small + (N : ℝ) * E₀ := by
    rw [← Finset.sum_sdiff (Finset.range_mono hJ₀_le_N)]
    have h1 : (∑ n ∈ Finset.range J₀, (divisorChainCount n : ℝ) * (Real.exp (-u)) ^ n) ≤
        B_small := Finset.sum_le_sum fun n _ ↦ by
      simpa using mul_le_mul_of_nonneg_left
        (pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by linarith))) (Nat.cast_nonneg _)
    have h2 : (∑ n ∈ Finset.range N \ Finset.range J₀,
        (divisorChainCount n : ℝ) * (Real.exp (-u)) ^ n) ≤ (N : ℝ) * E₀ := by
      have hcard : (Finset.range N \ Finset.range J₀).card ≤ N :=
        (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      calc _ ≤ ∑ _n ∈ Finset.range N \ Finset.range J₀, E₀ := Finset.sum_le_sum fun n hn ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_range] at hn
            exact hmid_bound n (by omega) (by omega)
        _ = ((Finset.range N \ Finset.range J₀).card : ℝ) * E₀ := by simp
        _ ≤ (N : ℝ) * E₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hE₀_pos.le
    linarith
  have hB_le : B_small ≤ (B_small * Real.exp (J₀ : ℝ)) * E₀ := by
    have hE₀_ge : Real.exp (-(J₀ : ℝ)) ≤ E₀ := by
      have h1 := hmid_bound J₀ le_rfl hJ₀_le_N
      have hfJ : (1 : ℝ) ≤ (divisorChainCount J₀ : ℝ) :=
        Nat.one_le_cast.2 (divisorChainCount_pos J₀)
      have hpow : Real.exp (-(J₀ : ℝ)) ≤ (Real.exp (-u)) ^ J₀ := by
        rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by nlinarith)
      have hprod : Real.exp (-(J₀ : ℝ)) ≤ (divisorChainCount J₀ : ℝ) * (Real.exp (-u)) ^ J₀ := by
        nlinarith [Real.exp_pos (-(J₀ : ℝ))]
      exact hprod.trans h1
    have h1 : 1 ≤ Real.exp (J₀ : ℝ) * E₀ := by
      have := mul_le_mul_of_nonneg_left hE₀_ge (Real.exp_nonneg (J₀ : ℝ))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    calc B_small = B_small * 1 := (mul_one _).symm
      _ ≤ B_small * (Real.exp (J₀ : ℝ) * E₀) := mul_le_mul_of_nonneg_left h1 hB_nn
      _ = (B_small * Real.exp (J₀ : ℝ)) * E₀ := by ring
  have hL10_u : 1 ≤ (L + 10) / u := by rw [one_le_div hu0]; linarith
  have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ B_small * Real.exp (J₀ : ℝ)) hL10_u
  have h3 : 4 / u ≤ 4 * ((L + 10) / u) :=
    (div_le_div_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4 * (L + 10)) hu0.le).trans_eq
      (mul_div_assoc 4 (L + 10) u)
  have hcoef : B_small * Real.exp (J₀ : ℝ) + (N : ℝ) + 4 / u ≤ K_pref * ((L + 10) / u) := by
    dsimp only [K_pref, L] at hN_le ⊢; linarith
  calc (divisorChainGen (Complex.exp (-(u : ℂ)))).re
        ≤ B_small + (N : ℝ) * E₀ + (4 / u) * E₀ := by linarith [hsplit, hpart12, hpart3]
    _ ≤ (B_small * Real.exp (J₀ : ℝ) + (N : ℝ) + 4 / u) * E₀ := by linarith [hB_le]
    _ ≤ K_pref * ((L + 10) / u) * E₀ := mul_le_mul_of_nonneg_right hcoef hE₀_pos.le

/-- Sharp Laplace upper bound for `log (divisorChainGen (exp (-u))).re` on `(0, 1 / 2)`. -/
theorem exists_log_divisorChainGen_le :
    ∃ C > (0 : ℝ), ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Real.log (divisorChainGen (Complex.exp (-(u : ℂ)))).re ≤
        (Real.log (1 / u)) ^ 2 / (2 * Real.log 2) +
          (1 / 2) * Real.log (1 / u) +
          C * (Real.log (Real.log (1 / u) + 3)) ^ 2 := by
  rcases exists_abs_log_divisorChainCount_sub_le with ⟨C₀, hC₀_pos, hC₀⟩
  have hc_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_log zero_lt_two Real.exp_one_gt_two).trans_eq (Real.log_exp 1)
  have hEv : ∀ᶠ x : ℝ in atTop, (100 : ℝ) ≤ x ∧ 0 < divisorChainMainTermDeriv x ∧
      Real.log x ≤ x * divisorChainMainTermDeriv x ∧
      x * divisorChainMainTermDeriv x ≤ (2 / Real.log 2) * Real.log x ∧
      divisorChainMainTermDeriv2 x < 0 := by
    filter_upwards [Filter.eventually_ge_atTop (100 : ℝ),
      eventually_divisorChainMainTermDeriv_pos,
      eventually_le_mul_divisorChainMainTermDeriv ((one_lt_div hc_pos).2 hc_lt1),
      eventually_mul_divisorChainMainTermDeriv_le (div_lt_div_of_pos_right one_lt_two hc_pos),
      eventually_divisorChainMainTermDeriv2_neg] with x hx100 hdp hdl hdu hd2n
    exact ⟨hx100, hdp, by rwa [one_mul] at hdl, hdu, hd2n⟩
  rcases eventually_atTop.1 hEv with ⟨B₀, hB₀⟩
  let J₀ : ℕ := max 100 ⌈B₀⌉₊
  have hJ₀_ge : 100 ≤ J₀ := le_max_left 100 ⌈B₀⌉₊
  have hJ₀ : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → (100 : ℝ) ≤ x ∧ 0 < divisorChainMainTermDeriv x ∧
      Real.log x ≤ x * divisorChainMainTermDeriv x ∧
      x * divisorChainMainTermDeriv x ≤ (2 / Real.log 2) * Real.log x ∧
      divisorChainMainTermDeriv2 x < 0 :=
    fun hx ↦ hB₀ _ ((Nat.le_ceil B₀).trans ((Nat.cast_le.2 (le_max_right 100 ⌈B₀⌉₊)).trans hx))
  let c := Real.log 2; let k := Real.log (Real.log 2)
  let u₀ : ℝ := min (1 / 4) (min (divisorChainMainTermDeriv (J₀ : ℝ) / 2)
    (min (160 / (c * ((J₀ : ℝ) + 1))) (Real.exp (-C₀))))
  have hu₀_pos : 0 < u₀ := lt_min (by norm_num) (lt_min
    (half_pos (hJ₀ le_rfl).2.1) (lt_min (by positivity) (Real.exp_pos _)))
  let B_small : ℝ := ∑ n ∈ Finset.range J₀, (divisorChainCount n : ℝ)
  have hB_nn : 0 ≤ B_small := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let K_pref : ℝ := B_small * Real.exp (J₀ : ℝ) + 32 / c + 4
  have hK_pos : 0 < K_pref := by positivity
  let C_sad : ℝ := |k ^ 2 / (2 * c) - k / c + 1 / 2 + ((1 - k) / c) * c| +
    |(1 - k) / c| + |Real.log K_pref| + 16 * C₀ + 3
  let C_mid : ℝ := Real.log (divisorChainGen (Complex.exp (-(u₀ : ℂ)))).re
  let C : ℝ := max 1 (max C_sad C_mid)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u ⟨hu0, hu12⟩ ↦ ?_⟩
  let L := Real.log (1 / u)
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hu0]; linarith)
  have hLL_gt1 : 1 < Real.log (L + 3) := by
    have h3 : 1 < Real.log 3 := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)
    exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) (by linarith))
  have hLL_sq_ge1 : 1 ≤ (Real.log (L + 3)) ^ 2 := by nlinarith
  have hF_pos : 0 < (divisorChainGen (Complex.exp (-(u : ℂ)))).re :=
    lt_of_lt_of_le zero_lt_one (divisorChainGen_exp_neg_ofReal hu0).2
  by_cases hsmall : u₀ ≤ u
  · have hlog_le : Real.log (divisorChainGen (Complex.exp (-(u : ℂ)))).re ≤ C_mid :=
      Real.log_le_log hF_pos (divisorChainGen_exp_neg_antitone hu₀_pos hu0 hsmall)
    have hC_ge : C_mid ≤ C := (le_max_right C_sad C_mid).trans (le_max_right 1 _)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlead : 0 ≤ L ^ 2 / (2 * c) + (1 / 2) * L := by positivity
    nlinarith
  · push Not at hsmall
    have hu_lt_14 : u < 1 / 4 := lt_of_lt_of_le hsmall (min_le_left _ _)
    have hu_lt_M' : u < divisorChainMainTermDeriv (J₀ : ℝ) / 2 :=
      lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_left _ _))
    have hu_lt_J₀ : u < 160 / (c * ((J₀ : ℝ) + 1)) :=
      lt_of_lt_of_le hsmall
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hu_lt_expC₀ : u < Real.exp (-C₀) :=
      lt_of_lt_of_le hsmall
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hL_gt_C₀ : C₀ < L := by
      have h1 : Real.exp C₀ < 1 / u := by
        rw [lt_div_iff₀ hu0]
        have := mul_lt_mul_of_pos_left hu_lt_expC₀ (Real.exp_pos C₀)
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have h2 := Real.log_lt_log (Real.exp_pos C₀) h1
      rwa [Real.log_exp] at h2
    rcases exists_saddle_point (fun hx ↦ (hJ₀ hx).1) hu0 (by linarith [(hJ₀ le_rfl).2.1])
      with ⟨x₀, hx₀_ge, hx₀_eq⟩
    let S₀ := divisorChainMainTerm x₀ - x₀ * u
    have hderiv_pos : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ 0 < divisorChainMainTermDeriv x :=
      fun hx ↦ ⟨by linarith [(hJ₀ hx).1], (hJ₀ hx).2.1⟩
    have hderiv2_neg : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ divisorChainMainTermDeriv2 x < 0 :=
      fun hx ↦ ⟨by linarith [(hJ₀ hx).1], (hJ₀ hx).2.2.2.2⟩
    have hconc : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → divisorChainMainTerm x - x * u ≤ S₀ := fun hx ↦ by
      have h := mainTerm_tangent_le hderiv_pos hderiv2_neg hx₀_ge hx
      rw [hx₀_eq] at h; dsimp only [S₀]; linarith
    let A : ℝ := (16 / c) * (L + 10) / u
    have hA_gt_J₀ : (J₀ : ℝ) + 1 < A := by
      have h1 : 160 / (c * ((J₀ : ℝ) + 1)) * ((J₀ : ℝ) + 1) = 160 / c := by
        field_simp [hc_pos.ne', (show (J₀ : ℝ) + 1 ≠ 0 by positivity)]
      have h16c_pos : (0 : ℝ) < 16 / c := _root_.div_pos (by norm_num) hc_pos
      have h2 : (160 : ℝ) / c < (16 / c) * (L + 10) := by
        rw [show (160 : ℝ) / c = (16 / c) * 10 by ring]; nlinarith
      have h3 : (J₀ : ℝ) + 1 < (160 / c) / u := by
        rw [lt_div_iff₀ hu0]
        have := mul_lt_mul_of_pos_right hu_lt_J₀ (by positivity : (0 : ℝ) < (J₀ : ℝ) + 1)
        linarith
      exact h3.trans (div_lt_div_of_pos_right h2 hu0)
    have hA_pos : 0 < A := by positivity
    let N : ℕ := ⌈A⌉₊
    have hA_le_N : A ≤ (N : ℝ) := Nat.le_ceil A
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hA_pos hA_le_N
    have hJ₀_lt_N : (J₀ : ℝ) < (N : ℝ) := by linarith
    have hJ₀_le_N : J₀ ≤ N := by exact_mod_cast hJ₀_lt_N.le
    have hN_le_2A : (N : ℝ) ≤ 2 * A := by
      have h1 := Nat.ceil_lt_add_one hA_pos.le
      have h2 : (1 : ℝ) ≤ A := by linarith [hJ₀_ge]
      linarith
    have hlogN_lt : Real.log (N : ℝ) < 2 * (L + 10) :=
      laplace_cutoff_log_lt hL_pos hu0 rfl hN_le_2A hN_pos
    have hM'N_le : divisorChainMainTermDeriv (N : ℝ) ≤ u / 4 := by
      have hbd := (hJ₀ hJ₀_lt_N.le).2.2.2.1
      calc divisorChainMainTermDeriv (N : ℝ)
            ≤ (2 / c) * Real.log (N : ℝ) / (N : ℝ) :=
          (le_div_iff₀' hN_pos).2 (by simpa [c] using hbd)
        _ ≤ (2 / c) * (2 * (L + 10)) / A :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogN_lt.le (by positivity))
            hN_pos.le).trans (div_le_div_of_nonneg_left (by positivity) hA_pos hA_le_N)
        _ = u / 4 := by
          dsimp only [A, c]; field_simp [hc_pos.ne', hu0.ne', (show L + 10 ≠ 0 by linarith)]; ring
    have hC₀N : C₀ * (2 / (N : ℝ)) ≤ u / 4 := by
      have h1 : 2 / (N : ℝ) ≤ 2 / A := div_le_div_of_nonneg_left (by norm_num) hA_pos hA_le_N
      have h2 : C₀ * (2 / A) = (C₀ * c / (8 * (L + 10))) * u := by
        dsimp only [A, c]; field_simp [hc_pos.ne', hu0.ne', (show L + 10 ≠ 0 by linarith)]; ring
      have h3 : C₀ * c / (8 * (L + 10)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      calc C₀ * (2 / (N : ℝ)) ≤ C₀ * (2 / A) := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
        _ = (C₀ * c / (8 * (L + 10))) * u := h2
        _ ≤ (1 / 4) * u := mul_le_mul_of_nonneg_right h3 hu0.le
        _ = u / 4 := by ring
    have hF_le := laplace_small_u_F_le hC₀_pos hC₀ hJ₀_ge hJ₀_le_N hderiv_pos hderiv2_neg
      hconc hu0 hu_lt_14 hL_pos (hN_le_2A.trans_eq (by dsimp only [A, c, L]; ring)) hM'N_le hC₀N
    have hS₀_le := saddle_mainTerm_sub_le (hJ₀ hx₀_ge).1 (hJ₀ hx₀_ge).2.2.1
    rw [hx₀_eq] at hS₀_le
    have hlog_sad := laplace_log_combine hC₀_pos hK_pos hu0 hF_pos hL_pos
      (by exact_mod_cast le_trans hJ₀_ge hJ₀_le_N) hlogN_lt hF_le hS₀_le
    have hC_ge_sad : C_sad ≤ C := (le_max_left C_sad C_mid).trans (le_max_right 1 _)
    dsimp only [C_sad, L, c, k] at hlog_sad hC_ge_sad ⊢
    nlinarith [mul_le_mul_of_nonneg_right hC_ge_sad (sq_nonneg (Real.log (Real.log (1 / u) + 3)))]

end Nat

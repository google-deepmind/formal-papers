module

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import PaperLib.Analysis.SpecialFunctions.LogSine
public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Catalan's Constant, Alternating Trigamma Differences, and Order-Two Clausen Identities

This module defines Catalan's constant $G = \sum_{n=0}^{\infty} (-1)^n / (2n + 1)^2$
(`Real.catalanConstant`) and develops its analytic theory across Hurwitz--trigamma series, rational
digamma differences, complex dilogarithm and Bloch--Wigner values, order-two Clausen distribution
laws, log-sine integrals, and classical real logarithmic and arctangent integrals.

## Main declarations

* `Real.catalanConstant`, `Real.catalanConstant_def`, `Real.summable_abs_catalanConstant_term`,
  `Real.summable_catalanConstant_term`, `Real.hasSum_catalanConstant`,
  `Real.sum_range_two_mul_lt_catalanConstant`, `Real.catalanConstant_lt_sum_range_two_mul_add_one`,
  `Real.catalanConstant_pos`, `Real.nine_tenths_lt_catalanConstant`, `Real.catalanConstant_lt_one`,
  `Real.catalanConstant_gt_915_div_1000`, `Real.catalanConstant_lt_917_div_1000`.
* `Real.summable_abs_alternating_inv_mul_add_sq`, `Real.hasSum_alternating_inv_mul_add_sq`,
  `Real.tsum_alternating_inv_mul_add_sq`, `Real.polygamma_one_one_fourth_sub_three_fourths`,
  `Real.polygamma_one_three_fourths_sub_one_fourth`, `Real.polygamma_one_one_fourth`,
  `Real.polygamma_one_three_fourths`, `Real.digamma_one_half_sub_one`,
  `Real.digamma_one_fourth_sub_one`, `Real.digamma_three_fourths_sub_one`,
  `Real.digamma_one_third_sub_one`, `Real.digamma_two_thirds_sub_one`.
* `Real.im_polylog_two_I`, `Real.blochWigner_I_eq_catalanConstant`,
  `Real.multipleClausen_two_pi_div_two`, `Real.sum_multipleClausen_two_add_div`,
  `Real.multipleClausen_two_pi`, `Real.multipleClausen_two_sub_pi_sub`,
  `Real.multipleClausen_two_pi_div_three`,
  `Real.multipleClausen_two_pi_div_six_add_five_pi_div_six`,
  `Real.multipleClausen_two_eq_logSineBasic`, `Real.logSineBasic_two_pi`,
  `Real.logSineBasic_two_pi_div_two`.
* `Real.intervalIntegrable_log_div_sq_add_one`, `Real.integral_neg_log_div_sq_add_one`,
  `Real.integral_log_div_sq_add_one`, `Real.integrableOn_Ioi_one_log_div_sq_add_one`,
  `Real.integral_Ioi_one_log_div_sq_add_one`, `Real.intervalIntegrable_arctan_div_self`,
  `Real.integral_arctan_div_self`.

## References

* Necdet Batır, *Logarithmic integrals with applications to BBP and Euler-type sums*,
  arXiv:2302.06640 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Real

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Part 1: Catalan's Constant, Alternating Envelopes, and Rational Enclosures -/

/-- Catalan's constant $G = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^2} \approx 0.915965594$. -/
noncomputable def catalanConstant : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2

/-- Definitional series expansion of `Real.catalanConstant`. -/
theorem catalanConstant_def :
    catalanConstant = ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by rfl

/-- The defining series for Catalan's constant converges absolutely. -/
theorem summable_abs_catalanConstant_term :
    Summable fun n : ℕ ↦ |(-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2| := by
  have hbase : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine hbase.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- The defining series for Catalan's constant is summable. -/
theorem summable_catalanConstant_term :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 :=
  summable_abs_catalanConstant_term.of_abs

/-- Unconditional convergence of the alternating odd-square series to `Real.catalanConstant`. -/
theorem hasSum_catalanConstant :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) catalanConstant :=
  catalanConstant_def ▸ summable_catalanConstant_term.hasSum

private lemma tsum_pos_of_pair_pos {f : ℕ → ℝ} (hf : Summable f)
    (hpos : ∀ j : ℕ, 0 < f (2 * j) + f (2 * j + 1)) : 0 < ∑' k : ℕ, f k := by
  have he : Summable fun j : ℕ ↦ f (2 * j) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable fun j : ℕ ↦ f (2 * j + 1) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hpair : HasSum f (∑' j : ℕ, (f (2 * j) + f (2 * j + 1))) := by
    rw [he.tsum_add ho]; exact he.hasSum.even_add_odd ho.hasSum
  rw [hpair.tsum_eq]
  exact (he.add ho).tsum_pos (fun j ↦ (hpos j).le) 0 (hpos 0)

/-- Every even partial sum of the defining alternating series strictly underestimates
`Real.catalanConstant`. -/
theorem sum_range_two_mul_lt_catalanConstant (m : ℕ) :
    (∑ n ∈ Finset.range (2 * m), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) < catalanConstant := by
  rw [catalanConstant_def, ← summable_catalanConstant_term.sum_add_tsum_nat_add (2 * m)]
  suffices htail : 0 < ∑' k : ℕ, (-1 : ℝ) ^ (k + 2 * m) / (2 * ((k + 2 * m : ℕ) : ℝ) + 1) ^ 2 by
    linarith
  refine tsum_pos_of_pair_pos ((summable_nat_add_iff (2 * m)).mpr summable_catalanConstant_term)
    fun j ↦ ?_
  have hev : Even (2 * j + 2 * m) := ⟨j + m, by ring⟩
  have hod : Odd (2 * j + 1 + 2 * m) := ⟨j + m, by ring⟩
  rw [hev.neg_one_pow, hod.neg_one_pow, neg_div, ← sub_eq_add_neg]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ (by push_cast; linarith) (by positivity) (by norm_num)))

/-- Every odd partial sum of the defining alternating series strictly overestimates
`Real.catalanConstant`. -/
theorem catalanConstant_lt_sum_range_two_mul_add_one (m : ℕ) :
    catalanConstant < ∑ n ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by
  rw [catalanConstant_def, ← summable_catalanConstant_term.sum_add_tsum_nat_add (2 * m + 1)]
  suffices htail : 0 < ∑' k : ℕ, -((-1 : ℝ) ^ (k + (2 * m + 1)) /
      (2 * ((k + (2 * m + 1) : ℕ) : ℝ) + 1) ^ 2) by
    rw [tsum_neg] at htail; linarith
  refine tsum_pos_of_pair_pos
    (((summable_nat_add_iff (2 * m + 1)).mpr summable_catalanConstant_term).neg) fun j ↦ ?_
  have hod : Odd (2 * j + (2 * m + 1)) := ⟨j + m, by ring⟩
  have hev : Even (2 * j + 1 + (2 * m + 1)) := ⟨j + m + 1, by ring⟩
  rw [hod.neg_one_pow, hev.neg_one_pow, neg_div, neg_neg, ← sub_eq_add_neg]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ (by push_cast; linarith) (by positivity) (by norm_num)))

/-- Catalan's constant is strictly positive: $0 < G$. -/
theorem catalanConstant_pos : 0 < catalanConstant := by
  simpa using sum_range_two_mul_lt_catalanConstant 0

/-- Catalan's constant exceeds $9 / 10$. -/
theorem nine_tenths_lt_catalanConstant : (9 : ℝ) / 10 < catalanConstant :=
  lt_trans (by norm_num [Finset.sum_range_succ]) (sum_range_two_mul_lt_catalanConstant 2)

/-- Catalan's constant is strictly less than $1$. -/
theorem catalanConstant_lt_one : catalanConstant < 1 := by
  simpa using catalanConstant_lt_sum_range_two_mul_add_one 0

/-- Three-decimal rational lower bound $915 / 1000 < G$ obtained by pairing adjacent alternating
terms after $12$ terms. -/
theorem catalanConstant_gt_915_div_1000 : (915 : ℝ) / 1000 < catalanConstant :=
  lt_trans (by norm_num [Finset.sum_range_succ]) (sum_range_two_mul_lt_catalanConstant 6)

/-- Three-decimal rational upper bound $G < 917 / 1000$ obtained by pairing adjacent alternating
terms after $11$ terms. -/
theorem catalanConstant_lt_917_div_1000 : catalanConstant < (917 : ℝ) / 1000 :=
  (catalanConstant_lt_sum_range_two_mul_add_one 5).trans (by norm_num [Finset.sum_range_succ])

/-! ### Part 2: Alternating Hurwitz--Trigamma Differences and Rational Digamma/Trigamma Values -/

/-- For $q > 0$ and $a > 0$, the alternating quadratic reciprocal series
$\sum_{n=0}^{\infty} (-1)^n / (qn + a)^2$ converges absolutely. -/
theorem summable_abs_alternating_inv_mul_add_sq {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    Summable fun n : ℕ ↦ |(-1 : ℝ) ^ n / (q * (n : ℝ) + a) ^ 2| := by
  have hs := (summable_abs_polygamma_series (m := 1) le_rfl (a / q)).mul_left (1 / q ^ 2)
  refine hs.congr fun n ↦ ?_
  have hqn : 0 < q * (n : ℝ) + a := by linarith [mul_nonneg hq.le (Nat.cast_nonneg (α := ℝ) n)]
  have han : 0 < a / q + (n : ℝ) := add_pos_of_pos_of_nonneg (div_pos ha hq) (Nat.cast_nonneg n)
  rw [abs_div, abs_div, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
    one_pow, one_mul, Nat.factorial_one, Nat.cast_one, abs_one, abs_of_pos han, abs_of_pos hqn]
  have hmul : q * (a / q + (n : ℝ)) = q * (n : ℝ) + a := by field_simp [hq.ne']; ring
  rw [one_div_mul_one_div, ← mul_pow, hmul]

/-- For $q > 0$ and $a > 0$, the alternating quadratic reciprocal series has sum
$\bigl(\psi^{(1)}(a / (2q)) - \psi^{(1)}((a + q) / (2q))\bigr) / (4q^2)$. -/
theorem hasSum_alternating_inv_mul_add_sq {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (q * (n : ℝ) + a) ^ 2)
      ((polygamma 1 (a / (2 * q)) - polygamma 1 ((a + q) / (2 * q))) / (4 * q ^ 2)) := by
  have hx0 : 0 < a / (2 * q) := div_pos ha (by positivity)
  have hx1 : 0 < (a + q) / (2 * q) := div_pos (add_pos ha hq) (by positivity)
  have heven : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k) / (q * ((2 * k : ℕ) : ℝ) + a) ^ 2)
      (polygamma 1 (a / (2 * q)) / (4 * q ^ 2)) := by
    refine ((hasSum_polygamma_of_pos (m := 1) le_rfl hx0).div_const
      (4 * q ^ 2)).congr_fun fun k ↦ ?_
    have hmul : q * ((2 * k : ℕ) : ℝ) + a = (2 * q) * (a / (2 * q) + (k : ℝ)) := by
      field_simp [hq.ne']; push_cast; ring
    rw [(even_two_mul k).neg_one_pow, hmul, mul_pow, show (2 * q) ^ 2 = 4 * q ^ 2 by ring, div_div]
    simp only [Nat.factorial_one, Nat.cast_one]; ring
  have hodd : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1) / (q * ((2 * k + 1 : ℕ) : ℝ) + a) ^ 2)
      (-polygamma 1 ((a + q) / (2 * q)) / (4 * q ^ 2)) := by
    refine (((hasSum_polygamma_of_pos (m := 1) le_rfl hx1).neg).div_const
      (4 * q ^ 2)).congr_fun fun k ↦ ?_
    have hmul : q * ((2 * k + 1 : ℕ) : ℝ) + a = (2 * q) * ((a + q) / (2 * q) + (k : ℝ)) := by
      field_simp [hq.ne']; push_cast; ring
    rw [(odd_two_mul_add_one k).neg_one_pow, hmul, mul_pow, show (2 * q) ^ 2 = 4 * q ^ 2 by ring,
      neg_div, neg_div, div_div]
    simp only [Nat.factorial_one, Nat.cast_one]; ring
  rw [sub_div, sub_eq_add_neg, ← neg_div]
  exact heven.even_add_odd hodd

/-- Closed-form `tsum` evaluation of $\sum_{n=0}^{\infty} (-1)^n / (qn + a)^2$ for $q > 0$ and
$a > 0$. -/
theorem tsum_alternating_inv_mul_add_sq {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    (∑' n : ℕ, (-1 : ℝ) ^ n / (q * (n : ℝ) + a) ^ 2) =
      (polygamma 1 (a / (2 * q)) - polygamma 1 ((a + q) / (2 * q))) / (4 * q ^ 2) :=
  (hasSum_alternating_inv_mul_add_sq hq ha).tsum_eq

/-- Quarter-integer trigamma difference $\psi^{(1)}(1 / 4) - \psi^{(1)}(3 / 4) = 16 G$. -/
theorem polygamma_one_one_fourth_sub_three_fourths :
    polygamma 1 (1 / 4) - polygamma 1 (3 / 4) = 16 * catalanConstant := by
  have h := hasSum_catalanConstant.unique (hasSum_alternating_inv_mul_add_sq two_pos zero_lt_one)
  norm_num at h; linarith

/-- Quarter-integer trigamma difference $\psi^{(1)}(3 / 4) - \psi^{(1)}(1 / 4) = -16 G$. -/
theorem polygamma_one_three_fourths_sub_one_fourth :
    polygamma 1 (3 / 4) - polygamma 1 (1 / 4) = -16 * catalanConstant := by
  linarith [polygamma_one_one_fourth_sub_three_fourths]

private lemma one_fourth_ne_intCast (k : ℤ) : (1 / 4 : ℝ) ≠ (k : ℝ) := fun h ↦ by
  have hk : (4 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * (k : ℝ) = 1)
  omega

private lemma polygamma_one_three_fourths_add_one_fourth :
    polygamma 1 (3 / 4) + polygamma 1 (1 / 4) = 2 * π ^ 2 := by
  have hrefl := polygamma_one_one_sub_add (x := (1 / 4 : ℝ)) one_fourth_ne_intCast
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4 : ℝ) = π / 4 by ring,
    Real.sin_pi_div_four] at hrefl
  rw [hrefl, div_pow, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Quarter-integer trigamma special value $\psi^{(1)}(1 / 4) = \pi^2 + 8 G$. -/
theorem polygamma_one_one_fourth : polygamma 1 (1 / 4) = π ^ 2 + 8 * catalanConstant := by
  linarith [polygamma_one_one_fourth_sub_three_fourths, polygamma_one_three_fourths_add_one_fourth]

/-- Three-quarters trigamma special value $\psi^{(1)}(3 / 4) = \pi^2 - 8 G$. -/
theorem polygamma_one_three_fourths : polygamma 1 (3 / 4) = π ^ 2 - 8 * catalanConstant := by
  linarith [polygamma_one_one_fourth_sub_three_fourths, polygamma_one_three_fourths_add_one_fourth]

/-- Half-integer real digamma difference $\psi(1 / 2) - \psi(1) = -2 \log 2$. -/
theorem digamma_one_half_sub_one : digamma (1 / 2) - digamma 1 = -2 * log 2 := by
  apply Complex.ofReal_injective
  have hlog2 : ((log 2 : ℝ) : ℂ) = Complex.log 2 := by simp
  push_cast
  rw [← Complex.digamma_ofReal (x := (1 / 2 : ℝ)), ← Complex.digamma_ofReal (x := (1 : ℝ)),
    show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, Complex.ofReal_one,
    Complex.digamma_one_half, Complex.digamma_one, hlog2]; ring

private lemma real_digamma_one_sub {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    digamma (1 - x) - digamma x = π * (cos (π * x) / sin (π * x)) := by
  have hc := Complex.digamma_one_sub (s := (x : ℂ)) fun k hk ↦ hx k (by exact_mod_cast hk)
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    Complex.digamma_ofReal, Complex.digamma_ofReal, Complex.cot,
    show (π : ℂ) * (x : ℂ) = ((π * x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hc
  have hre := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.ofReal_re, ← Complex.ofReal_div, ← Complex.ofReal_mul] at hre
  linarith

/-- Quarter-integer real digamma difference $\psi(1 / 4) - \psi(1) = -\pi / 2 - 3 \log 2$. -/
theorem digamma_one_fourth_sub_one : digamma (1 / 4) - digamma 1 = -π / 2 - 3 * log 2 := by
  have hdupC := Complex.digamma_two_mul (s := ((1 / 4 : ℝ) : ℂ)) fun m hm ↦ by
    have hr : (2 : ℝ) * (1 / 4 : ℝ) = -(m : ℝ) := by simpa using congrArg Complex.re hm
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog2 : Complex.log (2 : ℂ) = ((log 2 : ℝ) : ℂ) := by simp
  rw [show (2 : ℂ) * ((1 / 4 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    show ((1 / 4 : ℝ) : ℂ) + 1 / 2 = ((3 / 4 : ℝ) : ℂ) by push_cast; norm_num,
    Complex.digamma_ofReal, Complex.digamma_ofReal, Complex.digamma_ofReal, hlog2] at hdupC
  have hdup : digamma (1 / 2) = 1 / 2 * (digamma (1 / 4) + digamma (3 / 4)) + log 2 := by
    have hre := congrArg Complex.re hdupC
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re] at hre
    norm_num at hre; linarith
  have hrefl := real_digamma_one_sub (x := (1 / 4 : ℝ)) one_fourth_ne_intCast
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4 : ℝ) = π / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self (by positivity : (√2 / 2 : ℝ) ≠ 0), mul_one] at hrefl
  linarith [digamma_one_half_sub_one]

/-- Three-quarters real digamma difference $\psi(3 / 4) - \psi(1) = \pi / 2 - 3 \log 2$. -/
theorem digamma_three_fourths_sub_one : digamma (3 / 4) - digamma 1 = π / 2 - 3 * log 2 := by
  have hrefl := real_digamma_one_sub (x := (1 / 4 : ℝ)) one_fourth_ne_intCast
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4 : ℝ) = π / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self (by positivity : (√2 / 2 : ℝ) ≠ 0), mul_one] at hrefl
  linarith [digamma_one_fourth_sub_one]

private lemma sum_inv_thirds_triplication (N : ℕ) :
    (∑ k ∈ Finset.range N, ((1 / 3 + (k : ℝ))⁻¹ + (2 / 3 + (k : ℝ))⁻¹ + (1 + (k : ℝ))⁻¹)) =
      3 * ∑ j ∈ Finset.range (3 * N), (1 + (j : ℝ))⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
      mul_add]
    have h1 : 3 * (1 + ((3 * N : ℕ) : ℝ))⁻¹ = (1 / 3 + (N : ℝ))⁻¹ := by
      field_simp [show (1 + ((3 * N : ℕ) : ℝ)) ≠ 0 by positivity,
        show (1 / 3 + (N : ℝ)) ≠ 0 by positivity]; push_cast; ring
    have h2 : 3 * (1 + ((3 * N + 1 : ℕ) : ℝ))⁻¹ = (2 / 3 + (N : ℝ))⁻¹ := by
      field_simp [show (1 + ((3 * N + 1 : ℕ) : ℝ)) ≠ 0 by positivity,
        show (2 / 3 + (N : ℝ)) ≠ 0 by positivity]; push_cast; ring
    have h3 : 3 * (1 + ((3 * N + 2 : ℕ) : ℝ))⁻¹ = (1 + (N : ℝ))⁻¹ := by
      field_simp [show (1 + ((3 * N + 2 : ℕ) : ℝ)) ≠ 0 by positivity,
        show (1 + (N : ℝ)) ≠ 0 by positivity]; push_cast; ring
    linarith

private lemma abs_six_combo_le (x₁ x₂ x₃ x₄ x₅ x₆ B : ℝ)
    (h1 : |x₁| ≤ B) (h2 : |x₂| ≤ B) (h3 : |x₃| ≤ B) (h4 : 3 * |x₄| ≤ B)
    (h5 : |x₅| ≤ B) (h6 : |x₆| ≤ B) :
    |x₁ + x₂ + x₃ - 3 * x₄ + x₅ + x₆| ≤ 6 * B := by
  rw [abs_le] at h1 h2 h3 h5 h6 ⊢
  have h4' : |3 * x₄| ≤ B := by rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [abs_le] at h4'; constructor <;> linarith

private lemma digamma_one_third_add_two_thirds_sub_two_mul_one :
    digamma (1 / 3) + digamma (2 / 3) - 2 * digamma 1 = -3 * log 3 := by
  set Δ : ℝ := (digamma (1 / 3) + digamma (2 / 3) - 2 * digamma 1) - (-3 * log 3)
  have hbound : ∀ N : ℕ, 1 ≤ N → |Δ| ≤ 6 * (1 / (N : ℝ)) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hne_pos : ∀ {x : ℝ}, 0 < x → ∀ m : ℕ, x ≠ -(m : ℝ) := fun hx m ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hr1 := digamma_apply_add_nat (hne_pos (by norm_num : (0 : ℝ) < 1 / 3)) N
    have hr2 := digamma_apply_add_nat (hne_pos (by norm_num : (0 : ℝ) < 2 / 3)) N
    have hr3 := digamma_apply_add_nat (hne_pos zero_lt_one) N
    have hr4 := digamma_apply_add_nat (hne_pos zero_lt_one) (3 * N)
    have hsum := sum_inv_thirds_triplication N
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have htele : digamma (1 / 3) + digamma (2 / 3) - 2 * digamma 1 =
        digamma (1 / 3 + N) + digamma (2 / 3 + N) + digamma (1 + N) -
          3 * digamma (1 + ((3 * N : ℕ) : ℝ)) := by linarith
    have hlog3N : log (1 + ((3 * N : ℕ) : ℝ)) = log 3 + log (1 / 3 + (N : ℝ)) := by
      rw [show (1 : ℝ) + ((3 * N : ℕ) : ℝ) = 3 * (1 / 3 + (N : ℝ)) by push_cast; ring,
        log_mul (by norm_num) (by positivity)]
    have hΔ_eq : Δ =
        (digamma (1 / 3 + N) - log (1 / 3 + N)) + (digamma (2 / 3 + N) - log (2 / 3 + N)) +
          (digamma (1 + N) - log (1 + N)) -
          3 * (digamma (1 + ((3 * N : ℕ) : ℝ)) - log (1 + ((3 * N : ℕ) : ℝ))) +
          (log (2 / 3 + N) - log (1 / 3 + N)) + (log (1 + N) - log (1 / 3 + N)) := by
      dsimp only [Δ]; rw [htele, hlog3N]; ring
    rw [hΔ_eq]
    refine abs_six_combo_le _ _ _ _ _ _ (1 / (N : ℝ))
      ((abs_digamma_sub_log_le (by positivity)).trans
        (one_div_le_one_div_of_le hN_pos (by linarith)))
      ((abs_digamma_sub_log_le (by positivity)).trans
        (one_div_le_one_div_of_le hN_pos (by linarith)))
      ((abs_digamma_sub_log_le (by positivity)).trans
        (one_div_le_one_div_of_le hN_pos (by linarith))) ?_ ?_ ?_
    · calc
        3 * |digamma (1 + ((3 * N : ℕ) : ℝ)) - log (1 + ((3 * N : ℕ) : ℝ))|
          ≤ 3 * (1 / (1 + ((3 * N : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (abs_digamma_sub_log_le (by positivity)) (by norm_num)
        _ = 1 / (1 / 3 + (N : ℝ)) := by
            field_simp [show (1 + ((3 * N : ℕ) : ℝ)) ≠ 0 by positivity,
              show (1 / 3 + (N : ℝ)) ≠ 0 by positivity]; push_cast; ring
        _ ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (by positivity) (by linarith))),
        ← log_div (by positivity) (by positivity)]
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [show (2 / 3 + (N : ℝ)) / (1 / 3 + (N : ℝ)) - 1 = (1 / 3 : ℝ) / (1 / 3 + (N : ℝ)) by
        field_simp [show (1 / 3 + (N : ℝ)) ≠ 0 by positivity]; ring]
      exact div_le_div₀ zero_le_one (by norm_num) hN_pos (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (by positivity) (by linarith))),
        ← log_div (by positivity) (by positivity)]
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [show (1 + (N : ℝ)) / (1 / 3 + (N : ℝ)) - 1 = (2 / 3 : ℝ) / (1 / 3 + (N : ℝ)) by
        field_simp [show (1 / 3 + (N : ℝ)) ≠ 0 by positivity]; ring]
      exact div_le_div₀ zero_le_one (by norm_num) hN_pos (by linarith)
  have hΔ0 : Δ = 0 := by
    by_contra hne
    have hpos : 0 < |Δ| := abs_pos.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / |Δ|)
    have hN1 : 1 ≤ N := by
      by_contra h0; push Not at h0; rw [Nat.lt_one_iff.mp h0, Nat.cast_zero] at hN
      linarith [div_pos (by norm_num : (0 : ℝ) < 6) hpos]
    have hle := hbound N hN1
    rw [mul_one_div] at hle
    linarith [(div_lt_iff₀' (by positivity : (0 : ℝ) < N)).mpr ((div_lt_iff₀ hpos).mp hN)]
  dsimp only [Δ] at hΔ0; linarith

private lemma digamma_two_thirds_sub_one_third :
    digamma (2 / 3) - digamma (1 / 3) = π * √3 / 3 := by
  have hrefl := real_digamma_one_sub (x := (1 / 3 : ℝ)) fun k hk ↦ by
    have hkZ : (3 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * (k : ℝ) = 1)
    omega
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3 : ℝ) = π / 3 by ring,
    Real.cos_pi_div_three, Real.sin_pi_div_three] at hrefl
  rw [hrefl]; field_simp [show (√3 : ℝ) ≠ 0 by positivity]
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- One-third real digamma difference $\psi(1 / 3) - \psi(1) = -\pi\sqrt{3} / 6 - (3 / 2)\log 3$. -/
theorem digamma_one_third_sub_one :
    digamma (1 / 3) - digamma 1 = -π * √3 / 6 - 3 / 2 * log 3 := by
  linarith [digamma_one_third_add_two_thirds_sub_two_mul_one, digamma_two_thirds_sub_one_third]

/-- Two-thirds real digamma difference $\psi(2 / 3) - \psi(1) = \pi\sqrt{3} / 6 - (3 / 2)\log 3$. -/
theorem digamma_two_thirds_sub_one :
    digamma (2 / 3) - digamma 1 = π * √3 / 6 - 3 / 2 * log 3 := by
  linarith [digamma_one_third_add_two_thirds_sub_two_mul_one, digamma_two_thirds_sub_one_third]

/-! ### Part 3: Dilogarithm Bridges, Order-Two Clausen Distribution, and Log-Sine Integral -/

/-- The imaginary part of the principal complex dilogarithm at $i$ equals Catalan's constant:
$\mathrm{Im}\,\mathrm{Li}_2(i) = G$. -/
theorem im_polylog_two_I : (TauCeti.Polylog.polylog 2 Complex.I).im = catalanConstant := by
  rw [TauCeti.Polylog.polylog_two_I_im, catalanConstant_def]

/-- The Bloch--Wigner dilogarithm at $i$ equals Catalan's constant: $D(i) = G$. -/
theorem blochWigner_I_eq_catalanConstant :
    TauCeti.Polylog.blochWigner Complex.I = catalanConstant := by
  rw [TauCeti.Polylog.blochWigner_I, catalanConstant_def]

/-- The order-two Clausen function at $\pi / 2$ equals Catalan's constant:
$\mathrm{Cl}_2(\pi / 2) = G$. -/
theorem multipleClausen_two_pi_div_two : multipleClausen [2] (π / 2) = catalanConstant := by
  have hev : Even ([2] : List ℕ).sum := by simp
  rw [multipleClausen_of_even hev,
    show Complex.I * ((π / 2 : ℝ) : ℂ) = (π / 2 : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  have htau := MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0
    (z := Complex.I) (by simp)
  simpa only [zero_add, Nat.cast_ofNat, im_polylog_two_I] using congrArg Complex.im htau

private lemma sum_exp_two_pi_I_div_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ j ∈ Finset.range m, (Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) / (m : ℂ))) ^ j) =
      if m ∣ n then (m : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) / (m : ℂ))
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [Nat.cast_mul, mul_div_assoc, mul_div_cancel_left₀ _ hmC,
        show 2 * (π : ℂ) * Complex.I * (q : ℂ) = ((q : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) by
          push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 : ℂ) * (π : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : (n : ℂ) / (m : ℂ) = (q : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hq)
      have hmulC : (n : ℂ) = (m : ℂ) * (q : ℂ) := by
        rw [← div_mul_cancel₀ (n : ℂ) hmC, hdiv, mul_comm]
      have hmulZ : (n : ℤ) = (m : ℤ) * q := by exact_mod_cast hmulC
      have hq_nn : 0 ≤ q := by
        by_contra hneg; push Not at hneg
        have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
        nlinarith [Nat.cast_nonneg (α := ℤ) n]
      rw [← Int.toNat_of_nonneg hq_nn] at hmulZ
      exact hdvd ⟨q.toNat, by exact_mod_cast hmulZ⟩
    have hζm : ζ ^ m = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_natCast_mul,
        show (m : ℂ) * (2 * (π : ℂ) * Complex.I * (n : ℂ) / (m : ℂ)) =
          ((n : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) by field_simp [hmC]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    have hgeom := geom_sum_mul ζ m; rw [hζm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma sum_multiplePolylog_two_exp_add_div {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    (∑ j ∈ Finset.range m,
        MultipleZeta.multiplePolylog [2]
          (Complex.exp (Complex.I * ((θ + 2 * π * (j : ℝ) / (m : ℝ) : ℝ) : ℂ)))) =
      MultipleZeta.multiplePolylog [2] (Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))) /
        (m : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_term : ∀ α : ℝ,
      Summable fun k : ℕ ↦ Complex.exp (Complex.I * (α : ℂ)) ^ (k + 1) / ((k + 1 : ℂ) ^ 2) :=
    fun α ↦ (MultipleZeta.summable_multipleHarmonicUnit_mul_pow_div_pow (k := 2)
      (z := Complex.exp (Complex.I * (α : ℂ)))
      (Or.inl ⟨le_rfl, by rw [Complex.norm_exp_I_mul_ofReal]⟩) 0).congr fun _ ↦ by simp
  simp_rw [MultipleZeta.multiplePolylog_singleton]
  have hcomm := Summable.tsum_finsetSum (s := Finset.range m)
    (f := fun (j : ℕ) (k : ℕ) ↦
      Complex.exp (Complex.I * ((θ + 2 * π * (j : ℝ) / (m : ℝ) : ℝ) : ℂ)) ^ (k + 1) /
        ((k + 1 : ℂ) ^ 2))
    (fun j _ ↦ hsum_term (θ + 2 * π * (j : ℝ) / (m : ℝ)))
  rw [← hcomm]
  have hinner : ∀ k : ℕ,
      (∑ j ∈ Finset.range m,
          Complex.exp (Complex.I * ((θ + 2 * π * (j : ℝ) / (m : ℝ) : ℝ) : ℂ)) ^ (k + 1) /
            ((k + 1 : ℂ) ^ 2)) =
        if m ∣ (k + 1) then
          (m : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) ^ (k + 1) / ((k + 1 : ℂ) ^ 2))
        else 0 := fun k ↦ by
    have hrew : ∀ j : ℕ,
        Complex.exp (Complex.I * ((θ + 2 * π * (j : ℝ) / (m : ℝ) : ℝ) : ℂ)) ^ (k + 1) /
          ((k + 1 : ℂ) ^ 2) =
        (Complex.exp (Complex.I * (θ : ℂ)) ^ (k + 1) / ((k + 1 : ℂ) ^ 2)) *
          (Complex.exp (2 * (π : ℂ) * Complex.I * ((k + 1 : ℕ) : ℂ) / (m : ℂ))) ^ j := fun j ↦ by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
          div_mul_eq_mul_div,
        ← Complex.exp_add]
      congr 1; congr 1; push_cast; ring
    simp_rw [hrew, ← Finset.mul_sum]; rw [sum_exp_two_pi_I_div_pow hm (k + 1)]; split_ifs <;> ring
  simp_rw [hinner]
  let f : ℕ → ℕ := fun q ↦ m * (q + 1) - 1
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
    dsimp only [f] at h
    have h1 : 1 ≤ m * (q₁ + 1) := Nat.mul_pos hm (Nat.succ_pos q₁)
    have h2 : 1 ≤ m * (q₂ + 1) := Nat.mul_pos hm (Nat.succ_pos q₂)
    exact Nat.succ_injective
      (Nat.eq_of_mul_eq_mul_left hm (by omega : m * (q₁ + 1) = m * (q₂ + 1)))
  have hf_range : Set.range f = {k : ℕ | m ∣ (k + 1)} := by
    ext k; simp only [Set.mem_range, Set.mem_ofPred_eq, f]; refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      rw [Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos q))]; exact dvd_mul_right m (q + 1)
    · rintro ⟨r, hr⟩
      have hr1 : 1 ≤ r := by
        by_contra hr0; push Not at hr0; rw [Nat.lt_one_iff.mp hr0, mul_zero] at hr; omega
      exact ⟨r - 1, by rw [Nat.sub_add_cancel hr1, ← hr, Nat.add_sub_cancel]⟩
  let g : ℕ → ℂ := fun k ↦
    (m : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) ^ (k + 1) / ((k + 1 : ℂ) ^ 2))
  have hind : (fun k : ℕ ↦ if m ∣ (k + 1) then g k else 0) = (Set.range f).indicator g := by
    ext k; rw [hf_range, Set.indicator_apply]; rfl
  change (∑' k : ℕ, if m ∣ (k + 1) then g k else 0) = _
  rw [hind, ← tsum_subtype (Set.range f) g, ← (Equiv.ofInjective f hf_inj).tsum_eq,
    ← tsum_div_const]
  refine tsum_congr fun q ↦ ?_
  have hq_val : ((Equiv.ofInjective f hf_inj q : Set.range f) : ℕ) = m * (q + 1) - 1 := rfl
  dsimp only [g]; rw [hq_val]
  have hsub : m * (q + 1) - 1 + 1 = m * (q + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos q))
  have hcast : ((m * (q + 1) - 1 : ℕ) : ℂ) + 1 = (m : ℂ) * ((q : ℂ) + 1) := by exact_mod_cast hsub
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) ^ (m * (q + 1)) =
      Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) ^ (q + 1) := by
    rw [pow_mul, ← Complex.exp_natCast_mul]; congr 1; congr 1; push_cast; ring
  have hqC : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  rw [hsub, hexp, hcast, mul_pow]; field_simp [hmC, hqC]

/-- **Distribution identity for the order-two Clausen function**: for every integer $m \ge 1$ and
every $\theta \in \mathbb{R}$,
$\sum_{j=0}^{m-1} \mathrm{Cl}_2(\theta + 2\pi j / m) = \mathrm{Cl}_2(m\theta) / m$. -/
theorem sum_multipleClausen_two_add_div {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    (∑ j ∈ Finset.range m, multipleClausen [2] (θ + 2 * π * (j : ℝ) / (m : ℝ))) =
      multipleClausen [2] ((m : ℝ) * θ) / (m : ℝ) := by
  have hev : Even ([2] : List ℕ).sum := by simp
  simp_rw [multipleClausen_of_even hev]
  have him := congrArg Complex.im (sum_multiplePolylog_two_exp_add_div hm θ)
  rwa [Complex.im_sum, show ((m : ℂ)) = (((m : ℝ)) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_im] at him

private lemma multipleClausen_two_neg (θ : ℝ) :
    multipleClausen [2] (-θ) = -multipleClausen [2] θ := by
  have h := multipleClausen_neg [2] θ
  have hsign : -(-1 : ℝ) ^ ([2] : List ℕ).sum = -1 := by norm_num
  rw [hsign] at h; linarith

/-- The order-two Clausen function vanishes at $\pi$: $\mathrm{Cl}_2(\pi) = 0$. -/
theorem multipleClausen_two_pi : multipleClausen [2] π = 0 := by
  have hper := multipleClausen_add_two_pi [2] (-π)
  rw [show (-π : ℝ) + 2 * π = π by ring, multipleClausen_two_neg] at hper; linarith

/-- Duplication-reflection identity for the order-two Clausen function:
$\mathrm{Cl}_2(\theta) - \mathrm{Cl}_2(\pi - \theta) = \frac{1}{2}\,\mathrm{Cl}_2(2\theta)$. -/
theorem multipleClausen_two_sub_pi_sub (θ : ℝ) :
    multipleClausen [2] θ - multipleClausen [2] (π - θ) = 1 / 2 * multipleClausen [2] (2 * θ) := by
  have hdist := sum_multipleClausen_two_add_div (m := 2) (by norm_num) θ
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hdist
  simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Nat.cast_one, mul_one,
    Nat.cast_ofNat] at hdist
  rw [show θ + 2 * π / 2 = -(π - θ) + 2 * π by ring, multipleClausen_add_two_pi,
    multipleClausen_two_neg] at hdist; linarith

/-- Order-two Clausen relation between $\pi / 3$ and $2\pi / 3$:
$\mathrm{Cl}_2(\pi / 3) = \frac{3}{2}\,\mathrm{Cl}_2(2\pi / 3)$. -/
theorem multipleClausen_two_pi_div_three :
    multipleClausen [2] (π / 3) = 3 / 2 * multipleClausen [2] (2 * π / 3) := by
  have h := multipleClausen_two_sub_pi_sub (π / 3)
  rw [show π - π / 3 = 2 * π / 3 by ring, show 2 * (π / 3) = 2 * π / 3 by ring] at h; linarith

/-- Order-two Clausen identity at $\pi / 6$ and $5\pi / 6$ in terms of Catalan's constant:
$\mathrm{Cl}_2(\pi / 6) + \mathrm{Cl}_2(5\pi / 6) = \frac{4}{3}\,G$. -/
theorem multipleClausen_two_pi_div_six_add_five_pi_div_six :
    multipleClausen [2] (π / 6) + multipleClausen [2] (5 * π / 6) = 4 / 3 * catalanConstant := by
  have hdist := sum_multipleClausen_two_add_div (m := 3) (by norm_num) (π / 6)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hdist
  simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Nat.cast_one, mul_one,
    Nat.cast_ofNat] at hdist
  rw [show π / 6 + 2 * π / 3 = 5 * π / 6 by ring,
    show π / 6 + 2 * π * 2 / 3 = -(π / 2) + 2 * π by ring, show (3 : ℝ) * (π / 6) = π / 2 by ring,
    multipleClausen_add_two_pi, multipleClausen_two_neg, multipleClausen_two_pi_div_two] at hdist
  linarith

private lemma norm_one_sub_exp_I_mul_ofReal (t : ℝ) :
    ‖1 - Complex.exp (Complex.I * (t : ℂ))‖ = |2 * sin (t / 2)| := by
  have hsq : ‖1 - Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 = |2 * sin (t / 2)| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_sub, sq_abs]
    have hcos : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
      have h := cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h
      linarith [sin_sq_add_cos_sq (t / 2)]
    have hsin : sin t = 2 * sin (t / 2) * cos (t / 2) := by
      simpa only [show 2 * (t / 2) = t by ring] using sin_two_mul (t / 2)
    rw [hcos, hsin]; nlinarith [sin_sq_add_cos_sq (t / 2)]
  nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * (t : ℂ))), abs_nonneg (2 * sin (t / 2))]

private lemma one_sub_exp_I_mul_mem_slitPlane_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * π)) :
    1 - Complex.exp (Complex.I * (t : ℂ)) ∈ Complex.slitPlane := by
  by_cases him : (1 - Complex.exp (Complex.I * (t : ℂ))).im ≠ 0
  · exact Or.inr him
  · push Not at him
    rw [Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero, mul_comm Complex.I (t : ℂ),
      Complex.exp_ofReal_mul_I_im] at him
    have hsin_half : sin (t / 2) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).ne'
    have hsin2 : 2 * sin (t / 2) * cos (t / 2) = 0 := by
      rw [← sin_two_mul, show 2 * (t / 2) = t by ring, him]
    have hcos_half : cos (t / 2) = 0 :=
      (mul_eq_zero.mp hsin2).resolve_left (mul_ne_zero two_ne_zero hsin_half)
    have hcos_neg : cos t = -1 := by
      have h := cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring, hcos_half] at h
      linarith [sin_sq_add_cos_sq (t / 2)]
    left; rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I (t : ℂ),
      Complex.exp_ofReal_mul_I_re, hcos_neg]; norm_num

private lemma multipleClausen_two_eq_logSineBasic_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) (2 * π)) : multipleClausen [2] θ = logSineBasic 2 θ := by
  have hev : Even ([2] : List ℕ).sum := by simp
  have hcirc := MultipleZeta.multiplePolylog_two_exp_I_mul_sub_zeta 0 hθ
  simp only [List.replicate_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one] at hcirc
  have him_lhs : (MultipleZeta.multiplePolylog [2] (Complex.exp (Complex.I * (θ : ℂ))) -
      (MultipleZeta.multipleZeta [2] : ℂ)).im = multipleClausen [2] θ := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, multipleClausen_of_even hev]
  have hint_arg : IntervalIntegrable
      (fun t : ℝ ↦ (Complex.arg (1 - Complex.exp (Complex.I * (t : ℂ))) : ℂ)) volume 0 θ := by
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · simp
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hθ_pos.le]
      have hcont : ContinuousOn
          (fun t : ℝ ↦ (Complex.arg (1 - Complex.exp (Complex.I * (t : ℂ))) : ℂ)) (Ioo 0 θ) := by
        intro t ht
        have hmem := one_sub_exp_I_mul_mem_slitPlane_of_mem_Ioo ⟨ht.1, ht.2.trans_le hθ.2⟩
        have hf : ContinuousAt (fun u : ℝ ↦ 1 - Complex.exp (Complex.I * (u : ℂ))) t := by fun_prop
        have harg : ContinuousAt
            (fun u : ℝ ↦ Complex.arg (1 - Complex.exp (Complex.I * (u : ℂ)))) t :=
          ContinuousAt.comp (g := Complex.arg)
            (f := fun u : ℝ ↦ 1 - Complex.exp (Complex.I * (u : ℂ)))
            (Complex.continuousAt_arg hmem) hf
        exact (Complex.continuous_ofReal.continuousAt.comp harg).continuousWithinAt
      refine IntegrableOn.of_bound measure_Ioo_lt_top (hcont.aestronglyMeasurable measurableSet_Ioo)
        π ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_arg_le_pi _
  have hint_log : IntervalIntegrable
      (fun t : ℝ ↦ Complex.I * ((-log |2 * sin (t / 2)| : ℝ) : ℂ)) volume 0 θ := by
    have hr : IntervalIntegrable (fun t : ℝ ↦ -log |2 * sin (t / 2)|) volume 0 θ := by
      simpa only [Pi.neg_def, pow_zero, one_mul, pow_one] using
        (intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 θ).neg
    exact ⟨(Complex.ofRealCLM.integrable_comp hr.1).const_mul Complex.I,
      (Complex.ofRealCLM.integrable_comp hr.2).const_mul Complex.I⟩
  have hdecomp : ∀ t : ℝ,
      Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * (t : ℂ)))) =
        (Complex.arg (1 - Complex.exp (Complex.I * (t : ℂ))) : ℂ) +
          Complex.I * ((-log |2 * sin (t / 2)| : ℝ) : ℂ) := fun t ↦ by
    set w : ℂ := 1 - Complex.exp (Complex.I * (t : ℂ))
    have hw : Complex.log w = (log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
      simpa only [Complex.log_re, Complex.log_im] using (Complex.re_add_im (Complex.log w)).symm
    rw [hw, norm_one_sub_exp_I_mul_ofReal, Complex.ofReal_neg]; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hdecomp] at hcirc
  rw [intervalIntegral.integral_add hint_arg hint_log, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at hcirc
  have him := congrArg Complex.im hcirc
  rw [him_lhs, Complex.add_im, Complex.ofReal_im, zero_add, Complex.I_mul_im,
    Complex.ofReal_re, intervalIntegral.integral_neg] at him
  rw [logSineBasic_def, logSine_def]; simpa using him

/-- **Global identification of the order-two Clausen function and basic log-sine integral**:
for every $\theta \in \mathbb{R}$, $\mathrm{Cl}_2(\theta) = \mathrm{Ls}_2(\theta)$. -/
theorem multipleClausen_two_eq_logSineBasic (θ : ℝ) :
    multipleClausen [2] θ = logSineBasic 2 θ := by
  have hpi : logSine 2 0 π = 0 := by
    rw [← logSineBasic_def, ← multipleClausen_two_eq_logSineBasic_of_mem_Icc
      ⟨pi_pos.le, by linarith [pi_pos]⟩, multipleClausen_two_pi]
  obtain ⟨m, ε, σ₀, hε, hσ₀, rfl⟩ := exists_two_pi_mul_add_mul_Icc θ
  have hσ₀_2pi : σ₀ ∈ Icc (0 : ℝ) (2 * π) := ⟨hσ₀.1, by linarith [hσ₀.2, pi_pos]⟩
  have hls : logSineBasic 2 (2 * m * π + ε * σ₀) = (ε : ℝ) * logSineBasic 2 σ₀ := by
    rw [logSineBasic_def, logSine_two_pi_mul_add_sign (by norm_num : 0 < 2) m hε σ₀,
      logSine_zero_two_pi_mul, hpi, mul_zero, zero_add, Finset.sum_range_one]
    simp [logSineBasic_def]
  have hper_int : ∀ (k : ℤ) (α : ℝ),
      multipleClausen [2] (α + 2 * k * π) = multipleClausen [2] α := by
    have hnat : ∀ (r : ℕ) (α : ℝ),
        multipleClausen [2] (α + 2 * r * π) = multipleClausen [2] α := fun r ↦ by
      induction r with
      | zero => intro α; simp
      | succ r ih =>
        intro α
        rw [show α + 2 * ((r + 1 : ℕ) : ℝ) * π = (α + 2 * (r : ℝ) * π) + 2 * π by push_cast; ring,
          multipleClausen_add_two_pi, ih]
    intro k α; cases k with
    | ofNat r => simpa using hnat r α
    | negSucc r =>
      have h1 := hnat (r + 1) (α + 2 * (Int.negSucc r : ℝ) * π)
      rw [show α + 2 * (Int.negSucc r : ℝ) * π + 2 * ((r + 1 : ℕ) : ℝ) * π = α by
        simp only [Int.cast_negSucc]; push_cast; ring] at h1
      exact h1.symm
  have hcl : multipleClausen [2] (2 * m * π + ε * σ₀) = (ε : ℝ) * multipleClausen [2] σ₀ := by
    rw [add_comm (2 * (m : ℝ) * π) ((ε : ℝ) * σ₀), hper_int m ((ε : ℝ) * σ₀)]
    rcases hε with rfl | rfl
    · simp only [Int.cast_one, one_mul]
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, multipleClausen_two_neg]
  rw [hcl, hls, multipleClausen_two_eq_logSineBasic_of_mem_Icc hσ₀_2pi]

/-- The order-two basic log-sine integral vanishes at $\pi$: $\mathrm{Ls}_2(\pi) = 0$. -/
theorem logSineBasic_two_pi : logSineBasic 2 π = 0 := by
  rw [← multipleClausen_two_eq_logSineBasic, multipleClausen_two_pi]

/-- The order-two basic log-sine integral at $\pi / 2$ equals Catalan's constant:
$\mathrm{Ls}_2(\pi / 2) = -\int_0^{\pi/2} \log |2 \sin(t / 2)|\,dt = G$. -/
theorem logSineBasic_two_pi_div_two : logSineBasic 2 (π / 2) = catalanConstant := by
  rw [← multipleClausen_two_eq_logSineBasic, multipleClausen_two_pi_div_two]

/-! ### Part 4: Classical Real Integrals for Catalan's Constant -/

private lemma integral_unit_eq_catalanConstant {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc (0 : ℝ) 1)))
    (hF_norm : ∀ n : ℕ, (∫ x in Ioc (0 : ℝ) 1, ‖F n x‖) = 1 / (2 * (n : ℝ) + 1) ^ 2)
    (hF_val : ∀ n : ℕ, (∫ x in Ioc (0 : ℝ) 1, F n x) = (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2)
    (hae : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ ↦ F n x) (f x)) :
    (∫ x in (0 : ℝ)..1, f x) = catalanConstant := by
  have hsum_norm : Summable fun n : ℕ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖F n x‖ := by
    simp_rw [hF_norm]
    exact summable_abs_catalanConstant_term.congr fun n ↦ by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  have hhasSum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hpt : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), (∑' n : ℕ, F n x) = f x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx1 hx
    exact (hae x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩).tsum_eq
  rw [funext hF_val, integral_congr_ae hpt, ← intervalIntegral.integral_of_le zero_le_one]
    at hhasSum
  exact hhasSum.unique hasSum_catalanConstant

/-- The logarithmic Cauchy integrand $\log x / (x^2 + 1)$ is interval integrable on $[0, 1]$. -/
theorem intervalIntegrable_log_div_sq_add_one :
    IntervalIntegrable (fun x : ℝ ↦ log x / (x ^ 2 + 1)) MeasureTheory.volume 0 1 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x ^ 2 + 1)⁻¹) (uIcc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun x _ ↦ by positivity
  simpa only [div_eq_mul_inv] using
    (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).mul_continuousOn hcont

private lemma integral_neg_log_mul_pow_unit (m : ℕ) :
    (∫ x in (0 : ℝ)..1, (-log x) * x ^ m) = 1 / ((m : ℝ) + 1) ^ 2 := by
  let H : ℝ → ℝ := fun x ↦
    -(x ^ m * (x * log x)) / ((m : ℝ) + 1) + x ^ (m + 1) / ((m : ℝ) + 1) ^ 2
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hH_cont : ContinuousOn H (Icc 0 1) :=
    ContinuousOn.add ((((continuous_pow m).mul continuous_mul_log).neg.div_const _).continuousOn)
      (by fun_prop)
  have hH_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt H ((-log x) * x ^ m) x := fun x hx ↦ by
    have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) (((m : ℝ) + 1) * x ^ m) x := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hasDerivAt_pow (m + 1) x
    have hmul := hpow1.mul (hasDerivAt_log hx.1.ne')
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t ^ m * (t * log t)) / ((m : ℝ) + 1))
        (-(((m : ℝ) + 1) * x ^ m * log x + x ^ (m + 1) * x⁻¹) / ((m : ℝ) + 1)) x :=
      (hmul.neg.div_const ((m : ℝ) + 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by
          dsimp only [Pi.neg_apply, Pi.mul_apply]; rw [pow_succ]; ring)
    refine (hd1.add (hpow1.div_const (((m : ℝ) + 1) ^ 2))).congr_deriv ?_
    rw [pow_succ]; field_simp [hx.1.ne', hm1]; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (-log x) * x ^ m) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).neg.mul_continuousOn
      (continuous_pow m).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hH_cont hH_deriv hint]
  simp [H]

/-- Unit-interval logarithmic integral for Catalan's constant:
$\int_0^1 \frac{-\log x}{x^2 + 1}\,dx = G$. -/
theorem integral_neg_log_div_sq_add_one :
    (∫ x in (0 : ℝ)..1, -log x / (x ^ 2 + 1)) = catalanConstant := by
  refine integral_unit_eq_catalanConstant
    (F := fun n x ↦ (-1 : ℝ) ^ n * ((-log x) * x ^ (2 * n)))
    (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).neg.mul_continuousOn
        (continuous_pow (2 * n)).continuousOn).const_mul ((-1 : ℝ) ^ n)))
    (fun n ↦ ?_) (fun n ↦ ?_) (fun x hx ↦ ?_)
  · have hcongr : EqOn (fun x : ℝ ↦ ‖(-1 : ℝ) ^ n * ((-log x) * x ^ (2 * n))‖)
        (fun x : ℝ ↦ (-log x) * x ^ (2 * n)) (Ioc 0 1) := fun x hx ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (mul_nonneg (neg_nonneg.mpr (log_nonpos hx.1.le hx.2))
          (pow_nonneg hx.1.le _))]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le zero_le_one, integral_neg_log_mul_pow_unit]; push_cast; rfl
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_neg_log_mul_pow_unit, mul_one_div]; push_cast; rfl
  · have hgeom : HasSum (fun n : ℕ ↦ (-x ^ 2) ^ n) ((1 - (-x ^ 2))⁻¹) :=
      hasSum_geometric_of_abs_lt_one (by
        rw [abs_neg, abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2])
    have hm := hgeom.mul_left (-log x)
    rw [show (1 : ℝ) - -x ^ 2 = x ^ 2 + 1 by ring, ← div_eq_mul_inv] at hm
    exact hm.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul (x ^ 2), mul_pow, ← pow_mul]; ring

/-- Signed unit-interval logarithmic integral: $\int_0^1 \frac{\log x}{x^2 + 1}\,dx = -G$. -/
theorem integral_log_div_sq_add_one :
    (∫ x in (0 : ℝ)..1, log x / (x ^ 2 + 1)) = -catalanConstant := by
  have heq : (fun x : ℝ ↦ log x / (x ^ 2 + 1)) = fun x : ℝ ↦ -(-log x / (x ^ 2 + 1)) := by
    funext x; ring
  rw [heq, intervalIntegral.integral_neg, integral_neg_log_div_sq_add_one]

private lemma image_inv_Ioo_zero_one : (fun u : ℝ ↦ u⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
  ext x; simp only [mem_image, mem_Ioo, mem_Ioi]; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact one_lt_inv₀ hu0 |>.mpr hu1
  · exact ⟨x⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hx), inv_lt_one_of_one_lt₀ hx⟩, inv_inv x⟩

private lemma eqOn_inv_jacobian_log_div_sq_add_one :
    EqOn (fun u : ℝ ↦ |-(u ^ 2)⁻¹| • (log u⁻¹ / ((u⁻¹) ^ 2 + 1)))
      (fun u : ℝ ↦ -log u / (u ^ 2 + 1)) (Ioo 0 1) := fun u hu ↦ by
  simp only [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hu.1), log_inv]
  field_simp [hu.1.ne', show u ^ 2 + 1 ≠ 0 by positivity, show (u⁻¹) ^ 2 + 1 ≠ 0 by positivity]
  ring

/-- The logarithmic Cauchy integrand $\log x / (x^2 + 1)$ is Lebesgue integrable on
$(1, \infty)$. -/
theorem integrableOn_Ioi_one_log_div_sq_add_one :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ log x / (x ^ 2 + 1)) (Set.Ioi 1) := by
  rw [← image_inv_Ioo_zero_one,
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt) inv_injective.injOn]
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (by simpa only [Pi.neg_def, neg_div] using intervalIntegrable_log_div_sq_add_one.neg)).congr_fun
    (fun u hu ↦ (eqOn_inv_jacobian_log_div_sq_add_one hu).symm) measurableSet_Ioo

/-- Half-line logarithmic integral on $(1, \infty)$ for Catalan's constant:
$\int_1^{\infty} \frac{\log x}{x^2 + 1}\,dx = G$. -/
theorem integral_Ioi_one_log_div_sq_add_one :
    (∫ x in Set.Ioi (1 : ℝ), log x / (x ^ 2 + 1)) = catalanConstant := by
  rw [← image_inv_Ioo_zero_one,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt) inv_injective.injOn,
    setIntegral_congr_fun measurableSet_Ioo eqOn_inv_jacobian_log_div_sq_add_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_neg_log_div_sq_add_one]

/-- The inverse-tangent cardinal integrand $\arctan x / x$ is interval integrable on $[0, 1]$. -/
theorem intervalIntegrable_arctan_div_self :
    IntervalIntegrable (fun x : ℝ ↦ arctan x / x) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hcont : ContinuousOn (fun x : ℝ ↦ arctan x / x) (Ioo 0 1) :=
    ContinuousOn.div continuous_arctan.continuousOn continuousOn_id fun _ hx ↦ hx.1.ne'
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    (hcont.aestronglyMeasurable measurableSet_Ioo) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (div_nonneg (arctan_pos.mpr hx.1).le hx.1.le)]
  exact (div_le_one hx.1).mpr (arctan_lt_self hx.1).le

/-- **Inverse-tangent integral representation of Catalan's constant**:
$\int_0^1 \frac{\arctan x}{x}\,dx = G$. -/
theorem integral_arctan_div_self :
    (∫ x in (0 : ℝ)..1, arctan x / x) = catalanConstant := by
  refine integral_unit_eq_catalanConstant
    (F := fun n x ↦ (-1 : ℝ) ^ n * x ^ (2 * n) / (2 * (n : ℝ) + 1))
    (fun n ↦ (((continuous_pow (2 * n)).const_mul ((-1 : ℝ) ^ n)).div_const _).integrableOn_Ioc)
    (fun n ↦ ?_) (fun n ↦ ?_) (fun x hx ↦ ?_)
  · have hcongr : EqOn (fun x : ℝ ↦ ‖(-1 : ℝ) ^ n * x ^ (2 * n) / (2 * (n : ℝ) + 1)‖)
        (fun x : ℝ ↦ x ^ (2 * n) / (2 * (n : ℝ) + 1)) (Ioc 0 1) := fun x hx ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hx.1.le _), abs_of_pos (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_div,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    rw [div_div, sq]
  · have hrew : (fun x : ℝ ↦ (-1 : ℝ) ^ n * x ^ (2 * n) / (2 * (n : ℝ) + 1)) =
        fun x : ℝ ↦ ((-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) * x ^ (2 * n) := by funext x; ring
    rw [hrew, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity]
  · have hx_lt : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2
    refine ((Real.hasSum_arctan hx_lt).div_const x).congr_fun fun n ↦ ?_
    rw [pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hx.1.ne', show (2 * (n : ℝ) + 1) ≠ 0 by positivity]

end Real

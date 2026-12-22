module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Analytic Bounds for the Configuration Model

Pure real-analytic Stirling, binomial, odd-double-factorial, binary-entropy, large-cut decay,
Chernoff moment-generating-function, and power-law/harmonic finite-sum inequalities supporting
conductance and erased-graph analyses of the configuration model. All public declarations live in
namespace `ProbabilityTheory.ConfigurationModel`.

## Main declarations

- **Conductance threshold constants**: `conductanceEps`, `conductanceBeta`, `conductanceEps_def`,
  `conductanceBeta_def`, `conductanceEps_pos`, `conductanceBeta_pos`,
  `conductanceEps_add_conductanceBeta`.
- **Stirling, binomial, and odd-double-factorial bounds**: `factorial_le_eleven_div_ten_mul`,
  `div_exp_one_pow_le_factorial`, `choose_le_mul_exp_div_pow`,
  `factorial_two_mul_div_factorial_le`, `doubleFactorial_two_mul_sub_one_eq_factorial_div`,
  `doubleFactorial_two_mul_sub_one_le_stirling`, `factorial_div_factorial_two_mul_le`,
  `factorial_div_factorial_sub_mul_le`.
- **Binary entropy factor and small-set exponent bounds**: `binaryEntropyFactor`,
  `binaryEntropyFactor_def`, `binaryEntropyFactor_zero`, `binaryEntropyFactor_one_half`,
  `binaryEntropyFactor_pos`, `strictAntiOn_binaryEntropyFactor`,
  `choose_le_inv_binaryEntropyFactor_pow`, `smallSetExponent_le_of_ten_le`,
  `smallSetExponent_le_of_lt_ten`.
- **Large-set base factor and exponential decay bounds**: `largeSetBaseFactor`,
  `largeSetBaseFactor_def`, `largeSetBaseFactor_pos`, `largeSetThetaFactor`,
  `largeSetThetaFactor_def`, `largeSetThetaFactor_pos`, `largeSetBaseFactor_one_div_theta_rpow`,
  `log_largeSetThetaFactor`, `largeSetThetaFactor_le_of_three_le`, `largeSetBoundBase`,
  `largeSetBoundBase_def`, `largeSetBoundBase_pos`, `largeSetBoundBase_eq_thetaFactor_three`,
  `largeSetBoundBase_le_eighty_two_div_hundred`,
  `two_mul_largeSetBaseFactor_one_div_theta_pow_le_largeSetBoundBase_pow`,
  `largeSetBoundBase_pow_le_eighty_two_div_hundred_pow`.
- **Chernoff MGF and power-law / harmonic finite-sum bounds**: `chernoff_mgf_exp_bound`,
  `sum_Icc_rpow_neg_le_of_one_lt`, `sum_Icc_one_rpow_neg_le_of_one_lt`,
  `sum_Icc_one_inv_le_one_add_log`.

## References

* Kenta Kasai, *Finite-Degree Quantum LDPC Codes Reaching the Gilbert-Varshamov Bound*,
  arXiv:2603.24588 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Nat

namespace ProbabilityTheory.ConfigurationModel

/-! ## Conductance Constants and Numerical Log Estimates -/

/-- Conductance threshold $\varepsilon = 1 / 100$. -/
noncomputable def conductanceEps : ℝ := 1 / 100

/-- Complementary internal-stub fraction $\beta = 99 / 100 = 1 - \varepsilon$. -/
noncomputable def conductanceBeta : ℝ := 99 / 100

theorem conductanceEps_def : conductanceEps = 1 / 100 := rfl

theorem conductanceBeta_def : conductanceBeta = 99 / 100 := rfl

@[simp]
theorem conductanceEps_pos : 0 < conductanceEps := by
  unfold conductanceEps; norm_num

@[simp]
theorem conductanceBeta_pos : 0 < conductanceBeta := by
  unfold conductanceBeta; norm_num

@[simp]
theorem conductanceEps_add_conductanceBeta : conductanceEps + conductanceBeta = 1 := by
  unfold conductanceEps conductanceBeta; norm_num

private lemma log_ten_bounds : (2.30249 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.30268 := by
  have hlog := congr_arg Real.log
    (show (10 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (10 : ℕ) * (125 / 128) by norm_num)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 125 / 128 by positivity)
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125 / 128 by positivity)
  push_cast at hlog
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log_three_bounds : (1.09856 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.09866 := by
  have hlog := congr_arg Real.log
    (show (3 : ℝ) ^ (4 : ℕ) = (2 : ℝ) ^ (3 : ℕ) * 10 * (81 / 80) by norm_num)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 81 / 80 by positivity)
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 81 / 80 by positivity)
  push_cast at hlog
  exact ⟨by linarith [Real.log_two_gt_d9, log_ten_bounds.1],
    by linarith [Real.log_two_lt_d9, log_ten_bounds.2]⟩

private lemma log_beta_bounds :
    -(1 / 99 : ℝ) ≤ Real.log conductanceBeta ∧ Real.log conductanceBeta ≤ -(1 / 100 : ℝ) := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 99 / 100 by positivity)
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 99 / 100 by positivity)
  unfold conductanceBeta; exact ⟨by linarith, by linarith⟩

private lemma log_eps_eq : Real.log conductanceEps = -2 * Real.log 10 := by
  rw [show conductanceEps = ((10 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num [conductanceEps],
    Real.log_inv, Real.log_pow]; ring

private noncomputable def conductanceEntropyConstant : ℝ :=
  conductanceEps * Real.log conductanceEps + conductanceBeta * Real.log conductanceBeta

private lemma log_eps_beta_rpow :
    Real.log (conductanceEps ^ conductanceEps * conductanceBeta ^ conductanceBeta) =
      conductanceEntropyConstant := by
  have := conductanceEps_pos; have := conductanceBeta_pos
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow conductanceEps_pos,
    Real.log_rpow conductanceBeta_pos]; rfl

private lemma conductanceEntropyConstant_bounds :
    -0.05606 < conductanceEntropyConstant ∧ conductanceEntropyConstant < -0.05594 := by
  have hval : conductanceEntropyConstant =
      (1 / 100 : ℝ) * (-2 * Real.log 10) + (99 / 100 : ℝ) * Real.log conductanceBeta := by
    unfold conductanceEntropyConstant; rw [log_eps_eq]; rfl
  rw [hval]
  exact ⟨by linarith [log_ten_bounds.2, log_beta_bounds.1],
    by linarith [log_ten_bounds.1, log_beta_bounds.2]⟩

/-! ## Stirling, Binomial, and Odd-Double-Factorial Ratio Bounds -/

private lemma factorial_eq_stirlingSeq_mul {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) =
      Stirling.stirlingSeq n / Real.sqrt Real.pi *
        (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) := by
  have hpi : Real.sqrt (2 * Real.pi * n) = Real.sqrt Real.pi * Real.sqrt (2 * n) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have : Real.sqrt Real.pi ≠ 0 := by positivity
  have : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
  have : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  rw [Stirling.stirlingSeq, hpi]; field_simp

private lemma sqrt_two_mul_two_pi (k : ℕ) :
    Real.sqrt (2 * Real.pi * ((2 * k : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi * k) := by
  push_cast; rw [← Real.sqrt_mul (by positivity)]; ring_nf

private lemma two_mul_div_exp_pow (k : ℕ) :
    (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) =
      (4 * (k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
  push_cast; rw [pow_mul, ← mul_pow]; congr 1; field_simp; ring

/-- Stirling upper bound: for $n \ne 0$, $n! \le \frac{11}{10} \sqrt{2\pi n} (n / e)^n$. -/
theorem factorial_le_eleven_div_ten_mul {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) ≤
      (11 / 10 : ℝ) * (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hle : Stirling.stirlingSeq (k + 1) ≤ Real.exp 1 / Real.sqrt 2 := by
    simpa [Stirling.stirlingSeq_one] using Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  have hdiv : Stirling.stirlingSeq (k + 1) / Real.sqrt Real.pi ≤ 11 / 10 := by
    refine (div_le_div_of_nonneg_right hle (by positivity)).trans ?_
    rw [div_div, ← Real.sqrt_mul (by positivity), div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.pi_gt_d2]
  rw [factorial_eq_stirlingSeq_mul (Nat.succ_ne_zero k)]
  exact mul_le_mul_of_nonneg_right hdiv (by positivity)

/-- For every natural number $n$ (including $n = 0$), $(n / e)^n \le n!$. -/
theorem div_exp_one_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
      nlinarith [Real.two_le_pi]
    exact (le_mul_of_one_le_left (by positivity) h1).trans (Stirling.le_factorial_stirling n)

/-- Stirling upper bound on binomial coefficients: for $s \ne 0$,
$\binom{n}{s} \le \left(\frac{e n}{s}\right)^s$. -/
theorem choose_le_mul_exp_div_pow {n s : ℕ} (hs : s ≠ 0) :
    (n.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  have hdesc : (s.factorial : ℝ) * (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n s).symm.trans_le
      (Nat.descFactorial_le_pow n s)
  have hmul : ((s : ℝ) / Real.exp 1) ^ s * (n.choose s : ℝ) ≤ (n : ℝ) ^ s :=
    (mul_le_mul_of_nonneg_right (div_exp_one_pow_le_factorial s) (Nat.cast_nonneg _)).trans hdesc
  rw [← le_div_iff₀' (by positivity)] at hmul
  exact hmul.trans_eq (by rw [← div_pow, div_div_eq_mul_div, mul_comm (n : ℝ)])

/-- For $k \ne 0$, $\frac{(2k)!}{k!} \le \sqrt{2} \left(\frac{4k}{e}\right)^k$. -/
theorem factorial_two_mul_div_factorial_le {k : ℕ} (hk : k ≠ 0) :
    ((2 * k).factorial : ℝ) / (k.factorial : ℝ) ≤
      Real.sqrt 2 * (4 * (k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hanti : Stirling.stirlingSeq (2 * (j + 1)) ≤ Stirling.stirlingSeq (j + 1) := by
    simpa [show 2 * j + 1 + 1 = 2 * (j + 1) by omega] using
      Stirling.stirlingSeq'_antitone (show j ≤ 2 * j + 1 by omega)
  have hs_pos : 0 < Stirling.stirlingSeq (j + 1) := Stirling.stirlingSeq'_pos j
  rw [factorial_eq_stirlingSeq_mul (by omega : 2 * (j + 1) ≠ 0),
    factorial_eq_stirlingSeq_mul (Nat.succ_ne_zero j), sqrt_two_mul_two_pi, two_mul_div_exp_pow]
  have hmul : Stirling.stirlingSeq (2 * (j + 1)) / Stirling.stirlingSeq (j + 1) *
        (Real.sqrt 2 * (4 * ((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1)) ≤
      Real.sqrt 2 * (4 * ((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) :=
    mul_le_of_le_one_left (by positivity) ((div_le_one hs_pos).mpr hanti)
  refine le_trans (le_of_eq ?_) hmul
  have : Real.sqrt Real.pi ≠ 0 := by positivity
  have : Real.sqrt (2 * Real.pi * ((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have : (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) ≠ 0 := by positivity
  have : Stirling.stirlingSeq (j + 1) ≠ 0 := hs_pos.ne'
  field_simp

/-- Exact factorial representation of the odd double factorial:
$(2k - 1)!! = \frac{(2k)!}{2^k k!}$ in $\mathbb{R}$. -/
theorem doubleFactorial_two_mul_sub_one_eq_factorial_div (k : ℕ) :
    (((2 * k - 1)‼ : ℕ) : ℝ) = ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
  have hnat : (2 * k - 1)‼ * (2 ^ k * k.factorial) = (2 * k).factorial := by
    rcases k with _ | j
    · rfl
    · rw [← Nat.doubleFactorial_two_mul (j + 1), mul_comm,
        show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      exact (Nat.factorial_eq_mul_doubleFactorial (2 * j + 1)).symm
  rw [eq_div_iff (by positivity)]; exact_mod_cast hnat

/-- Stirling upper bound on the odd double factorial: for $k \ne 0$,
$(2k - 1)!! \le \sqrt{2} \left(\frac{2k}{e}\right)^k$. -/
theorem doubleFactorial_two_mul_sub_one_le_stirling {k : ℕ} (hk : k ≠ 0) :
    (((2 * k - 1)‼ : ℕ) : ℝ) ≤ Real.sqrt 2 * (2 * (k : ℝ) / Real.exp 1) ^ k := by
  rw [doubleFactorial_two_mul_sub_one_eq_factorial_div, div_mul_eq_div_div, div_right_comm]
  refine (div_le_div_of_nonneg_right (factorial_two_mul_div_factorial_le hk)
    (by positivity)).trans_eq ?_
  rw [mul_div_assoc, ← div_pow]; congr 2; ring

/-- For $m \ne 0$, $\frac{m!}{(2m)!} \le \frac{11}{10\sqrt{2}} \left(\frac{e}{4m}\right)^m$. -/
theorem factorial_div_factorial_two_mul_le {m : ℕ} (hm : m ≠ 0) :
    (m.factorial : ℝ) / ((2 * m).factorial : ℝ) ≤
      (11 / 10 : ℝ) / Real.sqrt 2 * (Real.exp 1 / (4 * (m : ℝ))) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) *
      (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) := by positivity
  refine (div_le_div₀ (by positivity) (factorial_le_eleven_div_ten_mul hm) hden_pos
    (Stirling.le_factorial_stirling (2 * m))).trans_eq ?_
  rw [sqrt_two_mul_two_pi, two_mul_div_exp_pow,
    show (Real.exp 1 / (4 * (m : ℝ))) ^ m = ((4 * (m : ℝ) / Real.exp 1) ^ m)⁻¹ by
      rw [← inv_pow, inv_div]]
  have : Real.sqrt (2 * Real.pi * (m : ℝ)) ≠ 0 := by positivity
  have : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have : (4 * (m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  field_simp

/-- For $r \ne 0$ and $2r < D$,
$\frac{D!}{(D - 2r)! r!} \le \frac{11}{10\sqrt{2\pi r}} \sqrt{\frac{D}{D - 2r}}
\frac{(D/e)^D}{((D - 2r)/e)^{D - 2r} (r/e)^r}$. -/
theorem factorial_div_factorial_sub_mul_le {D r : ℕ} (hr : r ≠ 0) (hD : 2 * r < D) :
    (D.factorial : ℝ) / (((D - 2 * r).factorial : ℝ) * (r.factorial : ℝ)) ≤
      (11 / 10 : ℝ) / Real.sqrt (2 * Real.pi * r) *
        Real.sqrt ((D : ℝ) / ((D - 2 * r : ℕ) : ℝ)) *
        (((D : ℝ) / Real.exp 1) ^ D /
          ((((D - 2 * r : ℕ) : ℝ) / Real.exp 1) ^ (D - 2 * r) *
            ((r : ℝ) / Real.exp 1) ^ r)) := by
  have hsub_pos : (0 : ℝ) < (D - 2 * r : ℕ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have h1 : 0 < Real.sqrt (2 * Real.pi * (D - 2 * r : ℕ)) *
      (((D - 2 * r : ℕ) : ℝ) / Real.exp 1) ^ (D - 2 * r) := by positivity
  have h2 : 0 < Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r := by positivity
  refine (div_le_div₀ (by positivity) (factorial_le_eleven_div_ten_mul (by omega : D ≠ 0))
    (mul_pos h1 h2) (mul_le_mul (Stirling.le_factorial_stirling _)
      (Stirling.le_factorial_stirling _) (by positivity) (by positivity))).trans_eq ?_
  have hsq : Real.sqrt (2 * Real.pi * D) / Real.sqrt (2 * Real.pi * (D - 2 * r : ℕ)) =
      Real.sqrt ((D : ℝ) / ((D - 2 * r : ℕ) : ℝ)) := by
    rw [← Real.sqrt_div (by positivity)]; congr 1
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← hsq]; ring

/-! ## Binary Entropy Factor and Small-Set Exponent Bounds -/

/-- The binary entropy base function $g(x) = x^x (1 - x)^{1 - x}$. -/
noncomputable def binaryEntropyFactor (x : ℝ) : ℝ := x ^ x * (1 - x) ^ (1 - x)

theorem binaryEntropyFactor_def (x : ℝ) :
    binaryEntropyFactor x = x ^ x * (1 - x) ^ (1 - x) := rfl

@[simp]
theorem binaryEntropyFactor_zero : binaryEntropyFactor 0 = 1 := by simp [binaryEntropyFactor]

theorem binaryEntropyFactor_one_half : binaryEntropyFactor (1 / 2) = 1 / 2 := by
  unfold binaryEntropyFactor
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.rpow_add (by positivity)]; norm_num

/-- Positivity of $g(x)$ for $0 \le x < 1$. -/
theorem binaryEntropyFactor_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < binaryEntropyFactor x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · unfold binaryEntropyFactor
    have : 0 < 1 - x := sub_pos.mpr hx1
    positivity

private lemma log_binaryEntropyFactor {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (binaryEntropyFactor x) = x * Real.log x + (1 - x) * Real.log (1 - x) := by
  unfold binaryEntropyFactor
  have h1 : 0 < 1 - x := sub_pos.mpr hx1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0, Real.log_rpow h1]

/-- The binary entropy base function $g(x) = x^x (1 - x)^{1 - x}$ is strictly decreasing on
$(0, 1/2]$. -/
theorem strictAntiOn_binaryEntropyFactor :
    StrictAntiOn binaryEntropyFactor (Set.Ioc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [← Real.exp_log (binaryEntropyFactor_pos hy.1.le (by linarith [hy.2])),
    ← Real.exp_log (binaryEntropyFactor_pos hx.1.le (by linarith [hx.2])), Real.exp_lt_exp,
    log_binaryEntropyFactor hy.1 (by linarith [hy.2]),
    log_binaryEntropyFactor hx.1 (by linarith [hx.2])]
  have hanti : StrictAntiOn (fun t ↦ t * Real.log t + (1 - t) * Real.log (1 - t))
      (Set.Ioc 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (1 / 2)) ?_ ?_
    · refine ContinuousOn.add (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦ ht.1.ne'))
        ((continuousOn_const.sub continuousOn_id).mul
          (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
            fun t ht ↦ ne_of_gt (by linarith [ht.2])))
    · intro t ht; rw [interior_Ioc] at ht
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have hd3 : HasDerivAt (fun s ↦ (1 - s) * Real.log (1 - s)) ((Real.log (1 - t) + 1) * -1) t :=
        HasDerivAt.comp t (Real.hasDerivAt_mul_log h1.ne') ((hasDerivAt_id t).const_sub (1 : ℝ))
      have hd : HasDerivAt (fun s ↦ s * Real.log s + (1 - s) * Real.log (1 - s))
          (Real.log t - Real.log (1 - t)) t := by
        convert (Real.hasDerivAt_mul_log ht.1.ne').fun_add hd3 using 1; ring
      rw [hd.deriv]; linarith [Real.log_lt_log ht.1 (by linarith [ht.2] : t < 1 - t)]
  exact hanti hx hy hxy

/-- Entropy upper bound on $\binom{n}{k}$ via `binaryEntropyFactor`: for $1 \le k$ and
$k + 1 \le n$, $\binom{n}{k} \le g(k / n)^{-n}$. -/
theorem choose_le_inv_binaryEntropyFactor_pow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (n.choose k : ℝ) ≤ 1 / (binaryEntropyFactor ((k : ℝ) / (n : ℝ))) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hp : (0 : ℝ) < (k : ℝ) / (n : ℝ) := div_pos hk_pos hn_pos
  have hp1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have hq : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := sub_nonneg.mpr hp1.le
  rw [le_div_iff₀ (pow_pos (binaryEntropyFactor_pos hp.le hp1) n)]
  have hpow : (binaryEntropyFactor ((k : ℝ) / (n : ℝ))) ^ n =
      ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
    rw [binaryEntropyFactor_def, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hp.le, ← Real.rpow_mul hq, div_mul_cancel₀ _ hn_pos.ne',
      show (1 - (k : ℝ) / (n : ℝ)) * (n : ℝ) = ((n - k : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), sub_mul, one_mul, div_mul_cancel₀ _ hn_pos.ne'],
      Real.rpow_natCast, Real.rpow_natCast]
  calc (n.choose k : ℝ) * (binaryEntropyFactor ((k : ℝ) / (n : ℝ))) ^ n
      = ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) * (n.choose k : ℝ) := by
        rw [hpow]; ring
    _ ≤ ∑ j ∈ range (n + 1),
          ((k : ℝ) / (n : ℝ)) ^ j * (1 - (k : ℝ) / (n : ℝ)) ^ (n - j) * (n.choose j : ℝ) :=
        single_le_sum (f := fun j ↦
          ((k : ℝ) / (n : ℝ)) ^ j * (1 - (k : ℝ) / (n : ℝ)) ^ (n - j) * (n.choose j : ℝ))
          (fun j _ ↦ by positivity) (mem_range.mpr (by omega))
    _ = 1 := by
        simpa [add_sub_cancel] using (add_pow ((k : ℝ) / (n : ℝ)) (1 - (k : ℝ) / (n : ℝ)) n).symm

/-- For $\rho \ge 3$ and $s \ge 10$, $\frac{1}{s} + 1 - \frac{3 \beta \rho}{8} \le -0.01375$. -/
theorem smallSetExponent_le_of_ten_le {s ρ : ℝ} (hs : 10 ≤ s) (hρ : 3 ≤ ρ) :
    1 / s + 1 - 3 * conductanceBeta * ρ / 8 ≤ -0.01375 := by
  have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 10) hs
  unfold conductanceBeta; linarith

/-- For $\rho \ge 3$, $1 - \frac{3 \beta \rho}{8} \le -0.11$. -/
theorem smallSetExponent_le_of_lt_ten {ρ : ℝ} (hρ : 3 ≤ ρ) :
    1 - 3 * conductanceBeta * ρ / 8 ≤ -0.11 := by
  unfold conductanceBeta; linarith

/-! ## Large-Cut Base Factor and Exponential Decay Bounds -/

/-- The base factor $A(\alpha) = \frac{(\alpha\beta)^{\alpha\beta}(1-\alpha\beta)^{1-\alpha\beta}}
{(\varepsilon^\varepsilon \beta^\beta)^{2\alpha}}$ in the large-set cut bound. -/
noncomputable def largeSetBaseFactor (α : ℝ) : ℝ :=
  ((α * conductanceBeta) ^ (α * conductanceBeta) *
    (1 - α * conductanceBeta) ^ (1 - α * conductanceBeta)) /
    (conductanceEps ^ conductanceEps * conductanceBeta ^ conductanceBeta) ^ (2 * α)

theorem largeSetBaseFactor_def (α : ℝ) :
    largeSetBaseFactor α =
      ((α * conductanceBeta) ^ (α * conductanceBeta) *
        (1 - α * conductanceBeta) ^ (1 - α * conductanceBeta)) /
        (conductanceEps ^ conductanceEps * conductanceBeta ^ conductanceBeta) ^ (2 * α) := rfl

/-- Positivity of $A(\alpha)$ for $0 < \alpha \le 1$. -/
theorem largeSetBaseFactor_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 < largeSetBaseFactor α := by
  unfold largeSetBaseFactor
  have := conductanceEps_pos
  have := conductanceBeta_pos
  have : 0 < 1 - α * conductanceBeta := by rw [conductanceBeta_def]; linarith
  positivity

/-- The auxiliary large-cut function $T(\theta) = \left(\frac{\beta}{\theta}\right)^\beta
\left(1 - \frac{\beta}{\theta}\right)^{\theta - \beta}$. -/
noncomputable def largeSetThetaFactor (θ : ℝ) : ℝ :=
  (conductanceBeta / θ) ^ conductanceBeta * (1 - conductanceBeta / θ) ^ (θ - conductanceBeta)

theorem largeSetThetaFactor_def (θ : ℝ) :
    largeSetThetaFactor θ =
      (conductanceBeta / θ) ^ conductanceBeta * (1 - conductanceBeta / θ) ^ (θ - conductanceBeta) :=
  rfl

/-- Positivity of $T(\theta)$ for $\theta > \beta$. -/
theorem largeSetThetaFactor_pos {θ : ℝ} (hθ : conductanceBeta < θ) :
    0 < largeSetThetaFactor θ := by
  unfold largeSetThetaFactor
  have hθ_pos : 0 < θ := lt_trans conductanceBeta_pos hθ
  have : 0 < conductanceBeta / θ := div_pos conductanceBeta_pos hθ_pos
  have : 0 < 1 - conductanceBeta / θ := sub_pos.mpr ((div_lt_one hθ_pos).mpr hθ)
  positivity

/-- Identity $(A(1 / \theta))^{\theta / 2} = \frac{(T(\theta))^{1/2}}
{\varepsilon^\varepsilon \beta^\beta}$ for $\theta > \beta$. -/
theorem largeSetBaseFactor_one_div_theta_rpow {θ : ℝ} (hθ : conductanceBeta < θ) :
    (largeSetBaseFactor (1 / θ)) ^ (θ / 2) =
      (largeSetThetaFactor θ) ^ (1 / 2 : ℝ) /
        (conductanceEps ^ conductanceEps * conductanceBeta ^ conductanceBeta) := by
  unfold largeSetBaseFactor largeSetThetaFactor
  have hθ_pos : 0 < θ := lt_trans conductanceBeta_pos hθ
  have h1 : 0 < conductanceBeta / θ := div_pos conductanceBeta_pos hθ_pos
  have h2 : 0 < 1 - conductanceBeta / θ := sub_pos.mpr ((div_lt_one hθ_pos).mpr hθ)
  have hC : 0 < conductanceEps ^ conductanceEps * conductanceBeta ^ conductanceBeta := by
    have := conductanceEps_pos; have := conductanceBeta_pos; positivity
  rw [one_div_mul_eq_div]
  generalize conductanceEps ^ conductanceEps * conductanceBeta ^ conductanceBeta = C at hC ⊢
  have hL : 0 < ((conductanceBeta / θ) ^ (conductanceBeta / θ) *
      (1 - conductanceBeta / θ) ^ (1 - conductanceBeta / θ) / C ^ (2 * (1 / θ))) ^ (θ / 2) := by
    positivity
  have hR : 0 < ((conductanceBeta / θ) ^ conductanceBeta *
      (1 - conductanceBeta / θ) ^ (θ - conductanceBeta)) ^ (1 / 2 : ℝ) / C := by positivity
  rw [← Real.exp_log hL, ← Real.exp_log hR]; congr 1
  rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow h1, Real.log_rpow h2,
    Real.log_rpow hC, Real.log_div (by positivity) hC.ne',
    Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h1, Real.log_rpow h2]
  have := hθ_pos.ne'; field_simp

/-- Logarithm of $T(\theta)$ for $\theta > \beta$:
$\ln T(\theta) = \beta \ln \beta + (\theta - \beta) \ln(\theta - \beta) - \theta \ln \theta$. -/
theorem log_largeSetThetaFactor {θ : ℝ} (hθ : conductanceBeta < θ) :
    Real.log (largeSetThetaFactor θ) =
      conductanceBeta * Real.log conductanceBeta +
        (θ - conductanceBeta) * Real.log (θ - conductanceBeta) - θ * Real.log θ := by
  unfold largeSetThetaFactor
  have hbeta := conductanceBeta_pos
  have hθ_pos : 0 < θ := lt_trans hbeta hθ
  have hsub : 0 < θ - conductanceBeta := sub_pos.mpr hθ
  rw [show 1 - conductanceBeta / θ = (θ - conductanceBeta) / θ by have := hθ_pos.ne'; field_simp,
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (div_pos hbeta hθ_pos), Real.log_rpow (div_pos hsub hθ_pos),
    Real.log_div hbeta.ne' hθ_pos.ne', Real.log_div hsub.ne' hθ_pos.ne']
  ring

/-- Monotonicity of $T(\theta)$: for all $\theta \ge 3$, $T(\theta) \le T(3)$. -/
theorem largeSetThetaFactor_le_of_three_le {θ : ℝ} (hθ : 3 ≤ θ) :
    largeSetThetaFactor θ ≤ largeSetThetaFactor 3 := by
  rcases eq_or_lt_of_le hθ with rfl | hlt
  · exact le_rfl
  · have h3 : conductanceBeta < 3 := by unfold conductanceBeta; norm_num
    have hθ_gt : conductanceBeta < θ := lt_trans h3 hlt
    rw [← Real.exp_log (largeSetThetaFactor_pos hθ_gt), ← Real.exp_log (largeSetThetaFactor_pos h3),
      Real.exp_le_exp, log_largeSetThetaFactor hθ_gt, log_largeSetThetaFactor h3]
    have hanti : StrictAntiOn
        (fun t ↦ conductanceBeta * Real.log conductanceBeta +
          (t - conductanceBeta) * Real.log (t - conductanceBeta) - t * Real.log t) (Set.Ici 3) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 3) ?_ ?_
      · refine ContinuousOn.sub (ContinuousOn.add continuousOn_const
          ((continuousOn_id.sub continuousOn_const).mul
            (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const)
              fun t ht ↦ ne_of_gt (by linarith [Set.mem_Ici.mp ht, h3]))))
          (continuousOn_id.mul
            (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [Set.mem_Ici.mp ht])))
      · intro t ht; rw [interior_Ici] at ht
        have ht_gt : conductanceBeta < t := lt_trans h3 ht
        have ht_pos : 0 < t := lt_trans conductanceBeta_pos ht_gt
        have hsub : 0 < t - conductanceBeta := sub_pos.mpr ht_gt
        have hd2 : HasDerivAt (fun s ↦ (s - conductanceBeta) * Real.log (s - conductanceBeta))
            ((Real.log (t - conductanceBeta) + 1) * 1) t :=
          HasDerivAt.comp t (Real.hasDerivAt_mul_log hsub.ne')
            (by simpa using (hasDerivAt_id t).sub_const conductanceBeta)
        have hd : HasDerivAt (fun s ↦ conductanceBeta * Real.log conductanceBeta +
            (s - conductanceBeta) * Real.log (s - conductanceBeta) - s * Real.log s)
            (Real.log ((t - conductanceBeta) / t)) t := by
          convert ((hasDerivAt_const t _).fun_add hd2).fun_sub
            (Real.hasDerivAt_mul_log ht_pos.ne') using 1
          rw [Real.log_div hsub.ne' ht_pos.ne']; ring
        rw [hd.deriv]
        exact Real.log_neg (div_pos hsub ht_pos)
          ((div_lt_one ht_pos).mpr (by linarith [conductanceBeta_pos]))
    exact (hanti Set.self_mem_Ici (Set.mem_Ici.mpr hθ) hlt).le

/-- The large-cut base constant $2 \frac{(\beta/3)^{\beta/2}(1 - \beta/3)^{(3 - \beta)/2}}
{\varepsilon^\varepsilon \beta^\beta}$. -/
noncomputable def largeSetBoundBase : ℝ :=
  2 * ((conductanceBeta / 3) ^ (conductanceBeta / 2) *
    (1 - conductanceBeta / 3) ^ ((3 - conductanceBeta) / 2)) /
    (conductanceEps ^ conductanceEps * conductanceBeta ^ conductanceBeta)

theorem largeSetBoundBase_def :
    largeSetBoundBase =
      2 * ((conductanceBeta / 3) ^ (conductanceBeta / 2) *
        (1 - conductanceBeta / 3) ^ ((3 - conductanceBeta) / 2)) /
        (conductanceEps ^ conductanceEps * conductanceBeta ^ conductanceBeta) := rfl

/-- Expressing `largeSetBoundBase` via `largeSetThetaFactor 3`. -/
theorem largeSetBoundBase_eq_thetaFactor_three :
    largeSetBoundBase =
      2 * (largeSetThetaFactor 3) ^ (1 / 2 : ℝ) /
        (conductanceEps ^ conductanceEps * conductanceBeta ^ conductanceBeta) := by
  unfold largeSetBoundBase largeSetThetaFactor; congr 2
  have h1 : 0 < conductanceBeta / 3 := by unfold conductanceBeta; norm_num
  have h2 : 0 < 1 - conductanceBeta / 3 := by unfold conductanceBeta; norm_num
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le]
  congr 1 <;> (congr 1; ring)

@[simp]
theorem largeSetBoundBase_pos : 0 < largeSetBoundBase := by
  rw [largeSetBoundBase_eq_thetaFactor_three]
  have := conductanceEps_pos
  have := conductanceBeta_pos
  have := largeSetThetaFactor_pos (by unfold conductanceBeta; norm_num : conductanceBeta < 3)
  positivity

private lemma log_largeSetBoundBase :
    Real.log largeSetBoundBase =
      Real.log 2 + 1 / 2 * ((99 / 100 : ℝ) * Real.log conductanceBeta +
        2 * (201 / 200 : ℝ) * (Real.log 2 + Real.log (201 / 200 : ℝ)) - 3 * Real.log 3) -
      conductanceEntropyConstant := by
  rw [largeSetBoundBase_eq_thetaFactor_three]
  have := conductanceEps_pos; have := conductanceBeta_pos
  have h3 : conductanceBeta < 3 := by unfold conductanceBeta; norm_num
  have hT3 := largeSetThetaFactor_pos h3
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hT3, log_largeSetThetaFactor h3, log_eps_beta_rpow,
    show 3 - conductanceBeta = 2 * (201 / 200 : ℝ) by norm_num [conductanceBeta],
    Real.log_mul (by positivity) (by positivity)]; rfl

/-- Numerical upper bound on the large-cut base constant: `largeSetBoundBase ≤ 82 / 100`. -/
theorem largeSetBoundBase_le_eighty_two_div_hundred : largeSetBoundBase ≤ 82 / 100 := by
  rw [← Real.exp_log largeSetBoundBase_pos,
    ← Real.exp_log (show (0 : ℝ) < 82 / 100 by positivity), Real.exp_le_exp, log_largeSetBoundBase]
  have h82 : (-0.2 : ℝ) ≤ Real.log (82 / 100 : ℝ) := by
    rw [show (82 / 100 : ℝ) = (41 / 40 : ℝ) * (2 : ℝ) ^ (3 : ℕ) / 10 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 41 / 40 by positivity)
    push_cast; linarith [Real.log_two_gt_d9, log_ten_bounds.2]
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 201 / 200 by positivity)
  linarith [conductanceEntropyConstant_bounds.1, log_beta_bounds.2,
    Real.log_two_lt_d9, log_three_bounds.1]

/-- For $\theta \ge 3$ and $n \in \mathbb{N}$,
$(2 (A(1 / \theta))^{\theta / 2})^n \le (\mathrm{largeSetBoundBase})^n$. -/
theorem two_mul_largeSetBaseFactor_one_div_theta_pow_le_largeSetBoundBase_pow
    {θ : ℝ} (hθ : 3 ≤ θ) (n : ℕ) :
    (2 * (largeSetBaseFactor (1 / θ)) ^ (θ / 2)) ^ n ≤ largeSetBoundBase ^ n := by
  have hθ_gt : conductanceBeta < θ := lt_of_lt_of_le (by unfold conductanceBeta; norm_num) hθ
  rw [largeSetBaseFactor_one_div_theta_rpow hθ_gt]
  have := largeSetThetaFactor_pos hθ_gt; have := conductanceEps_pos; have := conductanceBeta_pos
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [largeSetBoundBase_eq_thetaFactor_three, mul_div_assoc]
  have := largeSetThetaFactor_le_of_three_le hθ; gcongr

/-- For all $n \in \mathbb{N}$, $(\mathrm{largeSetBoundBase})^n \le (82 / 100)^n$. -/
theorem largeSetBoundBase_pow_le_eighty_two_div_hundred_pow (n : ℕ) :
    largeSetBoundBase ^ n ≤ (82 / 100 : ℝ) ^ n :=
  pow_le_pow_left₀ largeSetBoundBase_pos.le largeSetBoundBase_le_eighty_two_div_hundred n

/-! ## Chernoff MGF and Power-Law / Harmonic Finite-Sum Bounds -/

/-- Multiplicative Chernoff MGF upper bound: for $N \in \mathbb{N}$ and $q, x \in \mathbb{R}$ with
$0 < q$, $0 < N q$, and $N q < x$, there exists $t > 0$ (namely $t = \ln(x / (N q))$) such that
$e^{-tx} (1 - q + q e^t)^N \le (e N q / x)^x$. -/
theorem chernoff_mgf_exp_bound {N : ℕ} {q x : ℝ} (hq : 0 < q) (hNq : 0 < (N : ℝ) * q)
    (hx : (N : ℝ) * q < x) :
    ∃ t : ℝ, 0 < t ∧
      Real.exp (-t * x) * (1 - q + q * Real.exp t) ^ N ≤
        (Real.exp 1 * (N : ℝ) * q / x) ^ x := by
  have hx_pos : 0 < x := lt_trans hNq hx
  have hratio_gt : 1 < x / ((N : ℝ) * q) := (one_lt_div hNq).mpr hx
  refine ⟨Real.log (x / ((N : ℝ) * q)), Real.log_pos hratio_gt, ?_⟩
  set t : ℝ := Real.log (x / ((N : ℝ) * q))
  have ht_pos : 0 < t := Real.log_pos hratio_gt
  have hexp_t : Real.exp t = x / ((N : ℝ) * q) := Real.exp_log (lt_trans zero_lt_one hratio_gt)
  have hbase_nonneg : 0 ≤ 1 - q + q * Real.exp t := by
    have : 0 ≤ q * (Real.exp t - 1) := mul_nonneg hq.le (sub_nonneg.mpr (Real.one_le_exp ht_pos.le))
    linarith
  have hbase_le : 1 - q + q * Real.exp t ≤ Real.exp (q * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp (q * (Real.exp t - 1))]
  have hrhs_pos : 0 < Real.exp 1 * (N : ℝ) * q / x := by
    have : 0 < Real.exp 1 := Real.exp_pos 1
    rw [mul_assoc]
    positivity
  have hlog_rhs : Real.log (Real.exp 1 * (N : ℝ) * q / x) = 1 - t := by
    rw [show Real.exp 1 * (N : ℝ) * q / x = Real.exp 1 / (x / ((N : ℝ) * q)) by
        have := hNq.ne'; have := hx_pos.ne'; field_simp,
      Real.log_div (Real.exp_pos 1).ne' (lt_trans zero_lt_one hratio_gt).ne', Real.log_exp]
  calc Real.exp (-t * x) * (1 - q + q * Real.exp t) ^ N
      ≤ Real.exp (-t * x) * (Real.exp (q * (Real.exp t - 1))) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nonneg hbase_le N) (Real.exp_pos _).le
    _ = Real.exp (-t * x + (N : ℝ) * (q * (Real.exp t - 1))) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
    _ = Real.exp (-t * x + x - (N : ℝ) * q) := by
        congr 1
        rw [hexp_t, show (N : ℝ) * (q * (x / ((N : ℝ) * q) - 1)) =
            ((N : ℝ) * q) * (x / ((N : ℝ) * q)) - (N : ℝ) * q by ring,
          mul_div_cancel₀ _ hNq.ne']
        ring
    _ ≤ Real.exp ((1 - t) * x) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1 * (N : ℝ) * q / x) ^ x := by
        rw [Real.rpow_def_of_pos hrhs_pos, hlog_rhs]

/-- Integral comparison upper bound for power-law tail sums: for $p > 1$, $j \ge 2$, and
$n \in \mathbb{N}$, $\sum_{k=j}^n k^{-p} \le \frac{(j - 1)^{1 - p}}{p - 1}$. -/
theorem sum_Icc_rpow_neg_le_of_one_lt {p : ℝ} (hp : 1 < p) {j : ℕ} (hj : 2 ≤ j) (n : ℕ) :
    ∑ k ∈ Finset.Icc j n, (k : ℝ) ^ (-p) ≤ ((j - 1 : ℕ) : ℝ) ^ (1 - p) / (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hj1_pos : (0 : ℝ) < (j - 1 : ℕ) := by exact_mod_cast (show 0 < j - 1 by omega)
  by_cases hjn : j ≤ n
  · have hle : j - 1 ≤ n := by omega
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p)) (Set.Icc ((j - 1 : ℕ) : ℝ) (n : ℝ)) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hj1_pos hx.1) hxy (by linarith)
    have hsum_eq :
        ∑ k ∈ Finset.Icc j n, (k : ℝ) ^ (-p) =
          ∑ k ∈ Finset.Ico (j - 1) n, (((k + 1 : ℕ) : ℝ)) ^ (-p) := by
      rw [Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ) ^ (-p)) (j - 1) n 1]
      congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hint_eq :
        ∫ x in ((j - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-p) =
          (((j - 1 : ℕ) : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p)) / (p - 1) := by
      have h0 : (0 : ℝ) ∉ Set.uIcc ((j - 1 : ℕ) : ℝ) (n : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hle), Set.mem_Icc]
        intro ⟨h, _⟩; linarith
      rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show (-p + 1 : ℝ) = 1 - p by ring]
      have : (1 - p : ℝ) ≠ 0 := by linarith
      have : p - 1 ≠ 0 := hp1.ne'
      field_simp; ring
    calc ∑ k ∈ Finset.Icc j n, (k : ℝ) ^ (-p)
        = ∑ k ∈ Finset.Ico (j - 1) n, (((k + 1 : ℕ) : ℝ)) ^ (-p) := hsum_eq
      _ ≤ ∫ x in ((j - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-p) := hanti.sum_le_integral_Ico hle
      _ = (((j - 1 : ℕ) : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p)) / (p - 1) := hint_eq
      _ ≤ ((j - 1 : ℕ) : ℝ) ^ (1 - p) / (p - 1) := by
          gcongr; linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (1 - p)]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- Integral comparison upper bound for the full $p$-series partial sum: for $p > 1$ and
$n \in \mathbb{N}$, $\sum_{k=1}^n k^{-p} \le 1 + \frac{1}{p - 1}$. -/
theorem sum_Icc_one_rpow_neg_le_of_one_lt {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-p) ≤ 1 + 1 / (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have htail := sum_Icc_rpow_neg_le_of_one_lt hp (le_refl 2) n
    simpa using add_le_add_left htail (1 : ℝ)

/-- Harmonic partial sum upper bound: for $n \ge 1$,
$\sum_{k=1}^n k^{-1} \le 1 + \ln n$. -/
theorem sum_Icc_one_inv_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log n := by
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.left_mem_Icc.mpr hn
  rw [← Finset.add_sum_erase (Finset.Icc 1 n) _ h1mem, Nat.cast_one, inv_one]
  gcongr
  have hanti : AntitoneOn (fun x : ℝ ↦ x⁻¹) (Set.Icc ((1 : ℕ) : ℝ) (n : ℝ)) := by
    intro x hx y hy hxy
    exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (by simpa using hx.1)) hxy
  have hsum_eq :
      ∑ k ∈ (Finset.Icc 1 n).erase 1, (k : ℝ)⁻¹ =
        ∑ k ∈ Finset.Ico 1 n, (((k + 1 : ℕ) : ℝ))⁻¹ := by
    rw [Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ)⁻¹) 1 n 1]
    congr 1; ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega
  calc ∑ k ∈ (Finset.Icc 1 n).erase 1, (k : ℝ)⁻¹
      = ∑ k ∈ Finset.Ico 1 n, (((k + 1 : ℕ) : ℝ))⁻¹ := hsum_eq
    _ ≤ ∫ x in ((1 : ℕ) : ℝ)..(n : ℝ), x⁻¹ := hanti.sum_le_integral_Ico hn
    _ = Real.log n := by
        rw [Nat.cast_one, integral_inv_of_pos zero_lt_one (Nat.cast_pos.mpr hn), div_one]

end ProbabilityTheory.ConfigurationModel

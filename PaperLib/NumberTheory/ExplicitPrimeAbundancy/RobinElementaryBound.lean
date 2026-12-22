module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobin

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.PrimeCounting

/-!
# Elementary Proof of Robin's Distinct Prime Factor Upper Bound

This module gives an unconditional, purely elementary proof of Robin's (1983) distinct prime
factor upper bound `Nat.RobinPrimeFactorUpperBound`: for every $n \ge 3$,
$\omega(n) \le \frac{138402}{100000}\frac{\log n}{\log \log n}$.

The proof uses no zero-free regions or zeta-function estimates and proceeds in four self-contained
stages:
1. **Primorial reduction**: the universal lower bound $e \le u / \log u$ clears $\omega(n) \le 3$,
   while for $k = \omega(n) \ge 4$ the primorial lower bound $N_k = \prod_{i < k} p_i \le n$ and
   monotonicity of $u \mapsto u / \log u$ on $[e, \infty)$ reduce the statement to
   $\pi(p) \log \vartheta(p) \le \frac{138402}{100000} \vartheta(p)$ for every prime $p \ge 7$.
2. **Certified finite verification ($p \le 2000$)**: a kernel-decidable integer interval
   certificate based on the logarithmic series `Real.sum_range_le_log_div` and
   `Real.log_div_le_sum_range_add` verifies every prime $7 \le p \le 2000$ (including the global
   maximum at $p_8 = 23$, $N_9 = 223{,}092{,}870$) and simultaneously yields $\pi(200) = 46$ and
   $\vartheta(200) \ge 188.5$.
3. **Chebyshev's 1852 `30`-identity**: comparing $T(x) = \sum_{n \le x} \log n$ with
   $x \log x - x + 1$ and evaluating $U(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)$ gives
   both $\psi(x) \ge A x - 5 \log x + 5$ and $\psi(x) \le \frac{6}{5} A x + \frac{3}{2}(\log x)^2$
   (with $A = \frac{\log 2}{2} + \frac{\log 3}{3} + \frac{\log 5}{5} - \frac{\log 30}{30}$),
   which together with Costa–Pereira's bound yield $\frac{84}{100} x \le \vartheta(x) \le
   \frac{115}{100} x$ for all $x \ge 2000$.
4. **Elementary Abel summation tail ($x \ge 2000$)**: subtracting
   `Chebyshev.primeCounting_eq_theta_div_log_add_integral` at $200$ from its value at $x$ and
   majorizing the tail integral by the antiderivative
   $H(t) = \frac{B}{c_{200}}\bigl(\frac{t}{(\log t)^2} + \frac{2t}{(\log t)^3}\bigr) +
   \frac{3}{2}\log t$ proves $\pi(\lfloor x \rfloor) \log \vartheta(x) \le
   \frac{138402}{100000}\vartheta(x)$ for all $x \ge 2000$.

## Main declarations

- `Nat.robinPrimeFactorUpperBound_elementary`
-/

open Finset
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Nat

section ElementaryLogLemmas

private lemma exp_le_div_log {u : ℝ} (hu : 1 < u) : Real.exp 1 ≤ u / Real.log u := by
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have hlog_pos : 0 < Real.log u := Real.log_pos hu
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.log (u / Real.exp 1) ≤ u / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (_root_.div_pos hu_pos hexp_pos)
  rw [Real.log_div hu_pos.ne' hexp_pos.ne', Real.log_exp] at h1
  have h2 : Real.log u ≤ u / Real.exp 1 := by linarith
  rw [le_div_iff₀ hlog_pos]
  have h3 : Real.exp 1 * Real.log u ≤ Real.exp 1 * (u / Real.exp 1) :=
    mul_le_mul_of_nonneg_left h2 hexp_pos.le
  rwa [mul_div_cancel₀ _ hexp_pos.ne'] at h3

private lemma log_div_antitone {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    Real.log v / v ≤ Real.log u / u := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hlogu_ge : 1 ≤ Real.log u := by
    have h := Real.log_le_log (Real.exp_pos 1) hu
    rwa [Real.log_exp] at h
  have hdiv_ge : 1 ≤ v / u := (one_le_div hu_pos).mpr huv
  have h1 : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (_root_.div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at h1
  have h2 : Real.log v - Real.log u ≤ (v / u - 1) * Real.log u := by nlinarith
  rw [div_le_div_iff₀ hv_pos hu_pos]
  have h3 : u * (Real.log v - Real.log u) ≤ u * ((v / u - 1) * Real.log u) :=
    mul_le_mul_of_nonneg_left h2 hu_pos.le
  have h4 : u * ((v / u - 1) * Real.log u) = (v - u) * Real.log u := by field_simp
  linarith

private lemma div_log_monotone {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hlogu_pos : 0 < Real.log u := by
    have h := Real.log_le_log (Real.exp_pos 1) hu
    rw [Real.log_exp] at h
    linarith
  have hlogv_pos : 0 < Real.log v := hlogu_pos.trans_le (Real.log_le_log hu_pos huv)
  have hanti := log_div_antitone hu huv
  rw [div_le_div_iff₀ hv_pos hu_pos] at hanti
  rw [div_le_div_iff₀ hlogu_pos hlogv_pos]
  linarith

private lemma log_sq_div_antitone {u v : ℝ} (hu : Real.exp 2 ≤ u) (huv : u ≤ v) :
    Real.log v ^ 2 / v ≤ Real.log u ^ 2 / u := by
  have hu_pos : 0 < u := (Real.exp_pos 2).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hsu : Real.exp 1 ≤ Real.sqrt u := by
    rw [Real.le_sqrt (Real.exp_pos 1).le hu_pos.le, ← Real.exp_natCast_mul]
    simpa using hu
  have hsuv : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
  have hanti := log_div_antitone hsu hsuv
  rw [Real.log_sqrt hu_pos.le, Real.log_sqrt hv_pos.le] at hanti
  have hhalf : Real.log v / Real.sqrt v ≤ Real.log u / Real.sqrt u := by
    have h1 : Real.log v / 2 / Real.sqrt v = (Real.log v / Real.sqrt v) / 2 := by ring
    have h2 : Real.log u / 2 / Real.sqrt u = (Real.log u / Real.sqrt u) / 2 := by ring
    linarith
  have hlv_nn : 0 ≤ Real.log v / Real.sqrt v := by
    have h1 : 1 ≤ v := by
      have hexp : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      linarith
    exact div_nonneg (Real.log_nonneg h1) (Real.sqrt_nonneg v)
  have hsq : (Real.log v / Real.sqrt v) ^ 2 ≤ (Real.log u / Real.sqrt u) ^ 2 :=
    pow_le_pow_left₀ hlv_nn hhalf 2
  rwa [div_pow, div_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hu_pos.le] at hsq

end ElementaryLogLemmas

section CertifiedFiniteCheck

private def log2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + log2Aux fuel (n / 2)

private def log2Fast (n : ℕ) : ℕ := log2Aux 16 n

private lemma log2Aux_bounds (fuel n : ℕ) (hn1 : 1 ≤ n) (hn2 : n < 2 ^ (fuel + 1)) :
    2 ^ log2Aux fuel n ≤ n ∧ n < 2 ^ (log2Aux fuel n + 1) := by
  induction fuel generalizing n with
  | zero =>
    simp only [log2Aux, pow_zero] at hn2 ⊢
    omega
  | succ fuel ih =>
    simp only [log2Aux]
    split_ifs with hlt
    · simp only [pow_zero]
      omega
    · have hhalf1 : 1 ≤ n / 2 := by omega
      have hhalf2 : n / 2 < 2 ^ (fuel + 1) := by
        rw [pow_succ] at hn2
        omega
      obtain ⟨hlo, hhi⟩ := ih (n / 2) hhalf1 hhalf2
      rw [Nat.add_comm 1 (log2Aux fuel (n / 2)), pow_succ, pow_succ]
      omega

private lemma log2Fast_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 65536) :
    2 ^ log2Fast n ≤ n ∧ n < 2 ^ (log2Fast n + 1) :=
  log2Aux_bounds 16 n hn1 (by omega)

private def logLb1M (p : ℕ) : ℕ :=
  let b := log2Fast p
  let m := 2 ^ b
  let u := p - m
  let v := p + m
  b * 693147
    + (2000000 * u) / v
    + (2000000 * u ^ 3) / (3 * v ^ 3)
    + (2000000 * u ^ 5) / (5 * v ^ 5)
    + (2000000 * u ^ 7) / (7 * v ^ 7)

private def logUb1M (L : ℕ) : ℕ :=
  let b := log2Fast (L / 1000000)
  let m := 1000000 * 2 ^ b
  let u := L - m
  let v := L + m
  b * 693148
    + (2000000 * u) / v
    + (2000000 * u ^ 3) / (3 * v ^ 3)
    + (2000000 * u ^ 5) / (5 * v ^ 5)
    + (2000000 * u ^ 7) / (7 * v ^ 7)
    + (3000000 * u ^ 9) / v ^ 9
    + 5

private lemma nat_div_cast_le_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  Nat.cast_div_le

private lemma div_le_nat_div_cast_add_one {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb_r]
  have hlt : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
  have hle : (a : ℝ) ≤ (b : ℝ) * (((a / b : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
  linarith

private lemma logLb1M_sound {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < 65536) :
    (logLb1M p : ℝ) / 1000000 ≤ Real.log p := by
  dsimp only [logLb1M]
  set b := log2Fast p
  set m := 2 ^ b
  set u := p - m
  set v := p + m
  obtain ⟨hmp, hpm2⟩ := log2Fast_bounds hp1 hp2
  have hm_pos : 0 < m := by positivity
  have hv_pos : (0 : ℝ) < v := by positivity
  set t : ℝ := (u : ℝ) / (v : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have hu_cast : (u : ℝ) = (p : ℝ) - (m : ℝ) := Nat.cast_sub hmp
  have hv_cast : (v : ℝ) = (p : ℝ) + (m : ℝ) := Nat.cast_add p m
  have ht1 : t < 1 := by
    rw [div_lt_one hv_pos]
    have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    linarith
  have hsum := Real.sum_range_le_log_div ht0 ht1 4
  simp only [sum_range_succ, sum_range_zero] at hsum
  norm_num at hsum
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hp_eq : (p : ℝ) = (2 : ℝ) ^ b * ((1 + t) / (1 - t)) := by
    have hm_r : (m : ℝ) = (2 : ℝ) ^ b := by simp [m]
    rw [← hm_r]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hfrac : (1 + t) / (1 - t) = (p : ℝ) / (m : ℝ) := by
      rw [div_eq_div_iff h1mt.ne' hm_ne]
      dsimp [t]
      rw [hu_cast, hv_cast]
      have hpm_ne : (p : ℝ) + (m : ℝ) ≠ 0 := by rw [← hv_cast]; exact hv_pos.ne'
      field_simp [hpm_ne]
      ring
    rw [hfrac, mul_div_cancel₀ _ hm_ne]
  have hlogp : Real.log (p : ℝ) = (b : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    rw [hp_eq, Real.log_mul (by positivity) (_root_.div_pos h1pt h1mt).ne', Real.log_pow]
  have hd1 : (((2000000 * u) / v : ℕ) : ℝ) ≤ 2000000 * t := by
    have h := nat_div_cast_le_div (2000000 * u) v
    push_cast at h
    dsimp [t]
    linarith [show (2000000 : ℝ) * (u : ℝ) / (v : ℝ) = 2000000 * ((u : ℝ) / (v : ℝ)) by ring]
  have hd3 : (((2000000 * u ^ 3) / (3 * v ^ 3) : ℕ) : ℝ) ≤ 2000000 * (t ^ 3 / 3) := by
    have h := nat_div_cast_le_div (2000000 * u ^ 3) (3 * v ^ 3)
    push_cast at h
    have heq : (2000000 : ℝ) * (u : ℝ) ^ 3 / (3 * (v : ℝ) ^ 3) = 2000000 * (t ^ 3 / 3) := by
      dsimp [t]; rw [div_pow]; ring
    linarith
  have hd5 : (((2000000 * u ^ 5) / (5 * v ^ 5) : ℕ) : ℝ) ≤ 2000000 * (t ^ 5 / 5) := by
    have h := nat_div_cast_le_div (2000000 * u ^ 5) (5 * v ^ 5)
    push_cast at h
    have heq : (2000000 : ℝ) * (u : ℝ) ^ 5 / (5 * (v : ℝ) ^ 5) = 2000000 * (t ^ 5 / 5) := by
      dsimp [t]; rw [div_pow]; ring
    linarith
  have hd7 : (((2000000 * u ^ 7) / (7 * v ^ 7) : ℕ) : ℝ) ≤ 2000000 * (t ^ 7 / 7) := by
    have h := nat_div_cast_le_div (2000000 * u ^ 7) (7 * v ^ 7)
    push_cast at h
    have heq : (2000000 : ℝ) * (u : ℝ) ^ 7 / (7 * (v : ℝ) ^ 7) = 2000000 * (t ^ 7 / 7) := by
      dsimp [t]; rw [div_pow]; ring
    linarith
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hl2 : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith

private lemma logUb1M_sound {L : ℕ} (hL1 : 1000000 ≤ L) (hL2 : L < 65536 * 1000000) :
    Real.log ((L : ℝ) / 1000000) ≤ (logUb1M L : ℝ) / 1000000 := by
  dsimp only [logUb1M]
  set q := L / 1000000
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hq2 : q < 65536 := by dsimp [q]; omega
  set b := log2Fast q
  set m := 1000000 * 2 ^ b
  set u := L - m
  set v := L + m
  obtain ⟨hb_lo, hb_hi⟩ := log2Fast_bounds hq1 hq2
  have hm_le_L : m ≤ L := by
    have h1 : 1000000 * 2 ^ b ≤ 1000000 * q := Nat.mul_le_mul_left 1000000 hb_lo
    have h2 : 1000000 * q ≤ L := Nat.mul_div_le L 1000000
    exact h1.trans h2
  have hL_lt_2m : L < 2 * m := by
    have h1 : q + 1 ≤ 2 ^ (b + 1) := hb_hi
    have h2 : L < 1000000 * (q + 1) := Nat.lt_mul_div_succ L (by norm_num)
    have h3 : 1000000 * (q + 1) ≤ 1000000 * 2 ^ (b + 1) := Nat.mul_le_mul_left 1000000 h1
    have h4 : 1000000 * 2 ^ (b + 1) = 2 * m := by dsimp [m]; rw [pow_succ]; ring
    omega
  have hm_pos : 0 < m := by positivity
  have hv_pos_nat : 0 < v := by omega
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv_pos_nat
  set t : ℝ := (u : ℝ) / (v : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have hu_cast : (u : ℝ) = (L : ℝ) - (m : ℝ) := Nat.cast_sub hm_le_L
  have hv_cast : (v : ℝ) = (L : ℝ) + (m : ℝ) := Nat.cast_add L m
  have ht_lt_third : t < 1 / 3 := by
    rw [div_lt_div_iff₀ hv_pos (by norm_num : (0 : ℝ) < 3)]
    have hL2m : (L : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hL_lt_2m
    linarith
  have ht1 : t < 1 := lt_trans ht_lt_third (by norm_num)
  have hsum := Real.log_div_le_sum_range_add ht0 ht1 4
  simp only [sum_range_succ, sum_range_zero] at hsum
  norm_num at hsum
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hL_eq : (L : ℝ) / 1000000 = (2 : ℝ) ^ b * ((1 + t) / (1 - t)) := by
    have hm_r : (m : ℝ) = 1000000 * (2 : ℝ) ^ b := by simp [m]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have hfrac : (1 + t) / (1 - t) = (L : ℝ) / (m : ℝ) := by
      rw [div_eq_div_iff h1mt.ne' hm_ne]
      dsimp [t]
      rw [hu_cast, hv_cast]
      have hLm_ne : (L : ℝ) + (m : ℝ) ≠ 0 := by rw [← hv_cast]; exact hv_pos.ne'
      field_simp [hLm_ne]
      ring
    rw [hfrac, hm_r]
    have h2b_ne : ((2 : ℝ) ^ b) ≠ 0 := by positivity
    field_simp
  have hlogL :
      Real.log ((L : ℝ) / 1000000) = (b : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    rw [hL_eq, Real.log_mul (by positivity) (_root_.div_pos h1pt h1mt).ne', Real.log_pow]
  have htail : 2 * (t ^ 9 / (1 - t ^ 2)) ≤ 3 * t ^ 9 := by
    have hdenom : (2 : ℝ) / 3 ≤ 1 - t ^ 2 := by nlinarith
    have hdenom_pos : 0 < 1 - t ^ 2 := by linarith
    have ht9_nn : 0 ≤ t ^ 9 := pow_nonneg ht0 9
    rw [show 2 * (t ^ 9 / (1 - t ^ 2)) = (2 / (1 - t ^ 2)) * t ^ 9 by ring]
    have hcoef : 2 / (1 - t ^ 2) ≤ 3 := by rw [div_le_iff₀ hdenom_pos]; linarith
    exact mul_le_mul_of_nonneg_right hcoef ht9_nn
  have hd1 : 2000000 * t ≤ (((2000000 * u) / v : ℕ) : ℝ) + 1 := by
    have h := div_le_nat_div_cast_add_one (a := 2000000 * u) hv_pos_nat
    push_cast at h
    dsimp [t]
    linarith [show (2000000 : ℝ) * (u : ℝ) / (v : ℝ) = 2000000 * ((u : ℝ) / (v : ℝ)) by ring]
  have hd3 : 2000000 * (t ^ 3 / 3) ≤ (((2000000 * u ^ 3) / (3 * v ^ 3) : ℕ) : ℝ) + 1 := by
    have h := div_le_nat_div_cast_add_one (a := 2000000 * u ^ 3) (b := 3 * v ^ 3) (by positivity)
    push_cast at h
    have heq : (2000000 : ℝ) * (u : ℝ) ^ 3 / (3 * (v : ℝ) ^ 3) = 2000000 * (t ^ 3 / 3) := by
      dsimp [t]; rw [div_pow]; ring
    linarith
  have hd5 : 2000000 * (t ^ 5 / 5) ≤ (((2000000 * u ^ 5) / (5 * v ^ 5) : ℕ) : ℝ) + 1 := by
    have h := div_le_nat_div_cast_add_one (a := 2000000 * u ^ 5) (b := 5 * v ^ 5) (by positivity)
    push_cast at h
    have heq : (2000000 : ℝ) * (u : ℝ) ^ 5 / (5 * (v : ℝ) ^ 5) = 2000000 * (t ^ 5 / 5) := by
      dsimp [t]; rw [div_pow]; ring
    linarith
  have hd7 : 2000000 * (t ^ 7 / 7) ≤ (((2000000 * u ^ 7) / (7 * v ^ 7) : ℕ) : ℝ) + 1 := by
    have h := div_le_nat_div_cast_add_one (a := 2000000 * u ^ 7) (b := 7 * v ^ 7) (by positivity)
    push_cast at h
    have heq : (2000000 : ℝ) * (u : ℝ) ^ 7 / (7 * (v : ℝ) ^ 7) = 2000000 * (t ^ 7 / 7) := by
      dsimp [t]; rw [div_pow]; ring
    linarith
  have hd9 : 3000000 * t ^ 9 ≤ (((3000000 * u ^ 9) / v ^ 9 : ℕ) : ℝ) + 1 := by
    have h := div_le_nat_div_cast_add_one (a := 3000000 * u ^ 9) (b := v ^ 9) (by positivity)
    push_cast at h
    have heq : (3000000 : ℝ) * (u : ℝ) ^ 9 / (v : ℝ) ^ 9 = 3000000 * t ^ 9 := by
      dsimp [t]; rw [div_pow]; ring
    linarith
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hl2 : Real.log 2 ≤ (693148 : ℝ) / 1000000 := by linarith [Real.log_two_lt_d9]
  push_cast
  nlinarith

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 ||
          n == 19 || n == 23 || n == 29 || n == 31 || n == 37 || n == 41 || n == 43 then true
  else
    !(n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 || n % 11 == 0 || n % 13 == 0 ||
      n % 17 == 0 || n % 19 == 0 || n % 23 == 0 || n % 29 == 0 || n % 31 == 0 ||
      n % 37 == 0 || n % 41 == 0 || n % 43 == 0)

private lemma prime_le_44_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 44) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨
    p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 := by
  have hdec : ∀ q ≤ 44, q.Prime →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨
      q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 := by decide
  exact hdec p hle hp

private lemma isPrimeSmall_eq_true_iff {n : ℕ} (hn : n ≤ 2000) :
    isPrimeSmall n = true ↔ n.Prime := by
  dsimp only [isPrimeSmall]
  constructor
  · intro h
    by_cases hlt : n < 2
    · simp [hlt] at h
    simp only [hlt, ↓reduceIte] at h
    split_ifs at h with hsmall
    · simp only [Bool.or_eq_true, beq_iff_eq] at hsmall
      rcases hsmall with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
        rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
    · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmf_prime : n.minFac.Prime := Nat.minFac_prime hne1
      have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmf_le : n.minFac ≤ 44 := by nlinarith
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmf_dvd
      rcases prime_le_44_mem hmf_prime hmf_le with
        heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
        rw [heq] at hmod <;> simp [hmod] at h
  · intro hp
    have hnotlt : ¬ n < 2 := not_lt.mpr hp.two_le
    simp only [hnotlt, ↓reduceIte]
    split_ifs with hsmall
    · rfl
    · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsmall
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      have hndvd : ∀ d : ℕ, d.Prime → n ≠ d → n % d ≠ 0 := by
        intro d hd hne hmod
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
        · exact hd.ne_one h1
        · exact hne h2.symm
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals exact hndvd _ (by decide) (by tauto)

private def robinLoopAux : ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | 0, _, k, th => (true, k, th)
  | fuel + 1, n, k, th =>
    if isPrimeSmall n then
      let k' := k + 1
      let th' := th + logLb1M n
      let ok := if k' < 4 then true
                else th' ≥ 3000000 && th' < 65536000000 &&
                     100000 * k' * logUb1M th' ≤ 138402 * th'
      let res := robinLoopAux fuel (n + 1) k' th'
      (ok && res.1, res.2.1, res.2.2)
    else
      robinLoopAux fuel (n + 1) k th

private lemma robinLoopAux_add (a b : ℕ) :
    ∀ n k th,
      robinLoopAux (a + b) n k th =
        let r1 := robinLoopAux a n k th
        let r2 := robinLoopAux b (n + a) r1.2.1 r1.2.2
        (r1.1 && r2.1, r2.2.1, r2.2.2) := by
  induction a with
  | zero =>
    intro n k th
    simp [robinLoopAux]
  | succ a ih =>
    intro n k th
    rw [Nat.succ_add]
    by_cases h1 : isPrimeSmall n = true
    · simp only [robinLoopAux, h1, ↓reduceIte]
      rw [ih (n + 1) (k + 1) (th + logLb1M n)]
      dsimp only
      simp only [show n + 1 + a = n + (a + 1) by omega, Bool.and_assoc]
    · have h1' : isPrimeSmall n = false := Bool.eq_false_iff.mpr h1
      simp only [robinLoopAux, h1', Bool.false_eq_true, ↓reduceIte]
      rw [ih (n + 1) k th]
      simp only [show n + 1 + a = n + (a + 1) by omega]

private lemma robinLoopAux_one (n k th : ℕ) :
    robinLoopAux 1 n k th =
      if isPrimeSmall n then
        let k' := k + 1
        let th' := th + logLb1M n
        let ok := if k' < 4 then true
                  else th' ≥ 3000000 && th' < 65536000000 &&
                       100000 * k' * logUb1M th' ≤ 138402 * th'
        (ok, k', th')
      else (true, k, th) := by
  change robinLoopAux (0 + 1) n k th = _
  simp only [robinLoopAux, Bool.and_true]

private def robinLoopChunks : ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | 0, _, k, th => (true, k, th)
  | c + 1, n, k, th =>
    let r1 := robinLoopAux 200 n k th
    let r2 := robinLoopChunks c (n + 200) r1.2.1 r1.2.2
    (r1.1 && r2.1, r2.2.1, r2.2.2)

private lemma robinLoopChunks_eq_aux (c : ℕ) :
    ∀ n k th, robinLoopChunks c n k th = robinLoopAux (200 * c) n k th := by
  induction c with
  | zero =>
    intro n k th
    simp [robinLoopChunks, robinLoopAux]
  | succ c ih =>
    intro n k th
    simp only [robinLoopChunks]
    rw [ih, show 200 * (c + 1) = 200 + 200 * c by omega, robinLoopAux_add]

private lemma robinLoop_inv (N : ℕ) (hN : N ≤ 2000) :
    (robinLoopAux (N + 1) 0 0 0).2.1 = Nat.primeCounting N ∧
      ((robinLoopAux (N + 1) 0 0 0).2.2 : ℝ) / 1000000 ≤ Chebyshev.theta (N : ℝ) ∧
      ((robinLoopAux (N + 1) 0 0 0).1 = true → ∀ p, p.Prime → 7 ≤ p → p ≤ N →
        (Nat.primeCounting p : ℝ) * Real.log (Chebyshev.theta (p : ℝ)) ≤
          (138402 / 100000 : ℝ) * Chebyshev.theta (p : ℝ)) := by
  induction N with
  | zero =>
    have h0 : robinLoopAux 1 0 0 0 = (true, 0, 0) := by decide
    rw [h0]
    refine ⟨by decide, by simp, ?_⟩
    intro _ p _ hp7 hp0
    omega
  | succ N ih =>
    have hN' : N ≤ 2000 := by omega
    obtain ⟨hpi, hth, hchk⟩ := ih hN'
    have hstep := robinLoopAux_add (N + 1) 1 0 0 0
    simp only [Nat.zero_add] at hstep
    set r := robinLoopAux (N + 1) 0 0 0
    have hpi_succ :
        Nat.primeCounting (N + 1) =
          if (N + 1).Prime then Nat.primeCounting N + 1 else Nat.primeCounting N := by
      simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
      split_ifs <;> omega
    have hth_succ :
        Chebyshev.theta ((N + 1 : ℕ) : ℝ) =
          if (N + 1).Prime then Chebyshev.theta (N : ℝ) + Real.log ((N + 1 : ℕ) : ℝ)
          else Chebyshev.theta (N : ℝ) := by
      simp only [Chebyshev.theta, Nat.floor_natCast]
      have hIoc : Ioc 0 (N + 1) = Ioc 0 N ∪ {N + 1} := by
        ext m; simp only [mem_Ioc, mem_union, mem_singleton]; omega
      rw [hIoc, Finset.filter_union, Finset.sum_union]
      · simp only [Finset.filter_singleton]
        split_ifs <;> simp
      · exact (Finset.disjoint_singleton_right.mpr (by simp)).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hisp : isPrimeSmall (N + 1) = true ↔ (N + 1).Prime := isPrimeSmall_eq_true_iff hN
    rw [hstep]
    dsimp only
    rw [robinLoopAux_one]
    by_cases hp : (N + 1).Prime
    · have htrue : isPrimeSmall (N + 1) = true := hisp.mpr hp
      simp only [htrue, ↓reduceIte]
      have hlb : (logLb1M (N + 1) : ℝ) / 1000000 ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
        logLb1M_sound (by omega) (by omega)
      have hth_new : ((r.2.2 + logLb1M (N + 1) : ℕ) : ℝ) / 1000000 ≤
          Chebyshev.theta ((N + 1 : ℕ) : ℝ) := by
        rw [hth_succ, ite_eq_left hp, Nat.cast_add]
        linarith
      refine ⟨by rw [hpi_succ, ite_eq_left hp, hpi], hth_new, ?_⟩
      intro hok p hpp hp7 hpN
      simp only [Bool.and_eq_true] at hok
      rcases lt_or_eq_of_le hpN with hlt | rfl
      · exact hchk hok.1 p hpp hp7 (by omega)
      · have hk4 : 4 ≤ Nat.primeCounting (N + 1) := by
          have hpi7 : Nat.primeCounting 7 = 4 := by decide
          exact hpi7 ▸ Nat.monotone_primeCounting hp7
        have hpi_eq_nat : Nat.primeCounting (N + 1) = r.2.1 + 1 := by
          rw [hpi_succ, ite_eq_left hp, hpi]
        have hrk4 : ¬ r.2.1 + 1 < 4 := by omega
        have hok2 := hok.2
        simp only [hrk4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok2
        obtain ⟨⟨hge3, hlt65⟩, hineq⟩ := hok2
        set L := r.2.2 + logLb1M (N + 1)
        have hL_ge : Real.exp 1 ≤ (L : ℝ) / 1000000 := by
          have hL3 : (3 : ℝ) ≤ (L : ℝ) / 1000000 := by
            have h3m : (3000000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hge3
            linarith
          linarith [Real.exp_one_lt_d9]
        have hanti : Real.log (Chebyshev.theta ((N + 1 : ℕ) : ℝ)) /
              Chebyshev.theta ((N + 1 : ℕ) : ℝ) ≤
            Real.log ((L : ℝ) / 1000000) / ((L : ℝ) / 1000000) :=
          log_div_antitone hL_ge hth_new
        have hub : Real.log ((L : ℝ) / 1000000) ≤ (logUb1M L : ℝ) / 1000000 :=
          logUb1M_sound (by omega) (by omega)
        have hL_pos : (0 : ℝ) < (L : ℝ) / 1000000 := (Real.exp_pos 1).trans_le hL_ge
        have hth_pos : 0 < Chebyshev.theta ((N + 1 : ℕ) : ℝ) := hL_pos.trans_le hth_new
        have hpi_eq : (Nat.primeCounting (N + 1) : ℝ) = ((r.2.1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast hpi_eq_nat
        have hineq_r : (100000 : ℝ) * ((r.2.1 + 1 : ℕ) : ℝ) * (logUb1M L : ℝ) ≤
            138402 * (L : ℝ) := by exact_mod_cast hineq
        have hratio : ((r.2.1 + 1 : ℕ) : ℝ) * Real.log ((L : ℝ) / 1000000) /
            ((L : ℝ) / 1000000) ≤ 138402 / 100000 := by
          rw [div_le_iff₀ hL_pos]
          have h1 : ((r.2.1 + 1 : ℕ) : ℝ) * Real.log ((L : ℝ) / 1000000) ≤
              ((r.2.1 + 1 : ℕ) : ℝ) * ((logUb1M L : ℝ) / 1000000) :=
            mul_le_mul_of_nonneg_left hub (Nat.cast_nonneg _)
          nlinarith
        have hstep1 : (Nat.primeCounting (N + 1) : ℝ) *
            (Real.log (Chebyshev.theta ((N + 1 : ℕ) : ℝ)) /
              Chebyshev.theta ((N + 1 : ℕ) : ℝ)) ≤ 138402 / 100000 := by
          rw [hpi_eq]
          calc ((r.2.1 + 1 : ℕ) : ℝ) *
                (Real.log (Chebyshev.theta ((N + 1 : ℕ) : ℝ)) /
                  Chebyshev.theta ((N + 1 : ℕ) : ℝ))
              ≤ ((r.2.1 + 1 : ℕ) : ℝ) *
                  (Real.log ((L : ℝ) / 1000000) / ((L : ℝ) / 1000000)) :=
                mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg _)
            _ = ((r.2.1 + 1 : ℕ) : ℝ) * Real.log ((L : ℝ) / 1000000) /
                  ((L : ℝ) / 1000000) := by ring
            _ ≤ 138402 / 100000 := hratio
        rw [← mul_div_assoc, div_le_iff₀ hth_pos] at hstep1
        exact hstep1
    · have hfalse : isPrimeSmall (N + 1) = false := by
        cases h : isPrimeSmall (N + 1) with
        | false => rfl
        | true => exact absurd (hisp.mp h) hp
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      refine ⟨by rw [hpi_succ, ite_eq_right hp]; exact hpi,
              by rw [hth_succ, ite_eq_right hp]; exact hth, ?_⟩
      intro hok p hpp hp7 hpN
      have hlt : p ≤ N := by
        rcases lt_or_eq_of_le hpN with h | rfl
        · omega
        · exact absurd hpp hp
      exact hchk hok p hpp hp7 hlt

private lemma robinLoopChunks_10_ok : (robinLoopChunks 10 0 0 0).1 = true := by decide

private lemma robinLoop_200_vals :
    (robinLoopAux 201 0 0 0).2.1 = 46 ∧ 188500000 ≤ (robinLoopAux 201 0 0 0).2.2 := by decide

private lemma robin_prime_le_2000 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hp2000 : p ≤ 2000) :
    (Nat.primeCounting p : ℝ) * Real.log (Chebyshev.theta (p : ℝ)) ≤
      (138402 / 100000 : ℝ) * Chebyshev.theta (p : ℝ) := by
  have hp1999 : p ≤ 1999 := by
    by_contra hgt
    have heq : p = 2000 := by omega
    subst heq
    have h2 : 2 ∣ 2000 := ⟨1000, rfl⟩
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  have h2000 : (200 * 10 : ℕ) = 2000 := by norm_num
  have hok : (robinLoopAux 2000 0 0 0).1 = true := by
    rw [← h2000, ← robinLoopChunks_eq_aux 10 0 0 0]
    exact robinLoopChunks_10_ok
  exact (robinLoop_inv 1999 (by omega)).2.2 hok p hp hp7 hp1999

private lemma primeCounting_200_eq : Nat.primeCounting 200 = 46 :=
  (robinLoop_inv 200 (by omega)).1.symm.trans robinLoop_200_vals.1

private lemma theta_200_ge : (1885 / 10 : ℝ) ≤ Chebyshev.theta 200 := by
  have h1 := (robinLoop_inv 200 (by omega)).2.1
  have h2 : (188500000 : ℝ) ≤ ((robinLoopAux 201 0 0 0).2.2 : ℝ) := by
    exact_mod_cast robinLoop_200_vals.2
  norm_num at h1 ⊢
  linarith

private lemma log_nat_bounds_of_cert {p lo hi : ℕ} (hp1 : 1 ≤ p) (hp2 : p < 65536)
    (hlo : lo ≤ logLb1M p) (hhi : logUb1M (p * 1000000) ≤ hi) :
    (lo : ℝ) / 1000000 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (hi : ℝ) / 1000000 := by
  have h1 := logLb1M_sound hp1 hp2
  have h2 := logUb1M_sound (L := p * 1000000) (by omega) (by omega)
  have hp_eq : ((p * 1000000 : ℕ) : ℝ) / 1000000 = (p : ℝ) := by push_cast; ring
  rw [hp_eq] at h2
  have hlo_r : (lo : ℝ) ≤ (logLb1M p : ℝ) := by exact_mod_cast hlo
  have hhi_r : (logUb1M (p * 1000000) : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by linarith, by linarith⟩

private lemma log_3_bounds : (109861 / 100000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 109862 / 100000 := by
  have h := log_nat_bounds_of_cert (p := 3) (lo := 1098610) (hi := 1098620)
    (by omega) (by omega) (by decide) (by decide)
  norm_num at h ⊢
  exact h

private lemma log_5_bounds : (160943 / 100000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 160945 / 100000 := by
  have h := log_nat_bounds_of_cert (p := 5) (lo := 1609430) (hi := 1609450)
    (by omega) (by omega) (by decide) (by decide)
  norm_num at h ⊢
  exact h

private lemma log_200_bounds :
    (52983 / 10000 : ℝ) ≤ Real.log 200 ∧ Real.log 200 ≤ 52984 / 10000 := by
  have h := log_nat_bounds_of_cert (p := 200) (lo := 5298300) (hi := 5298400)
    (by omega) (by omega) (by decide) (by decide)
  norm_num at h ⊢
  exact h

private lemma log_2000_bounds :
    (76008 / 10000 : ℝ) ≤ Real.log 2000 ∧ Real.log 2000 ≤ 76011 / 10000 := by
  have h := log_nat_bounds_of_cert (p := 2000) (lo := 7600800) (hi := 7601100)
    (by omega) (by omega) (by decide) (by decide)
  norm_num at h ⊢
  exact h

end CertifiedFiniteCheck

section ChebyshevThirtyIdentity

private noncomputable def logFact (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log n

private noncomputable def stirlingMain (t : ℝ) : ℝ :=
  t * Real.log t - t + 1

private lemma stirlingMain_diff_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * Real.log a ≤ stirlingMain b - stirlingMain a ∧
      stirlingMain b - stirlingMain a ≤ (b - a) * Real.log b := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (_root_.div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h2
  have hlo : 0 ≤ b * (Real.log b - Real.log a) - (b - a) := by
    have hmul : b * (Real.log a - Real.log b) ≤ b * (a / b - 1) :=
      mul_le_mul_of_nonneg_left h1 hb.le
    have hsim : b * (a / b - 1) = a - b := by field_simp
    linarith
  have hhi : a * (Real.log b - Real.log a) - (b - a) ≤ 0 := by
    have hmul : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left h2 ha.le
    have hsim : a * (b / a - 1) = b - a := by field_simp
    linarith
  dsimp [stirlingMain]
  exact ⟨by linarith, by linarith⟩

private lemma logFact_nat_bounds {N : ℕ} (hN : 1 ≤ N) :
    stirlingMain N ≤ ∑ n ∈ Icc 1 N, Real.log n ∧
      ∑ n ∈ Icc 1 N, Real.log n ≤ stirlingMain N + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [stirlingMain]
  | succ k hk ih =>
    have hsum : ∑ n ∈ Icc 1 (k + 1), Real.log n =
        (∑ n ∈ Icc 1 k, Real.log n) + Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hdiff := stirlingMain_diff_bounds (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
      (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k)
    have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub, one_mul, one_mul] at hdiff
    rw [hsum]
    exact ⟨by linarith [ih.1, hdiff.2], by linarith [ih.2, hdiff.1]⟩

private lemma logFact_bounds {x : ℝ} (hx : 1 ≤ x) :
    stirlingMain x - Real.log x ≤ logFact x ∧ logFact x ≤ stirlingMain x + Real.log x := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hloN, hhiN⟩ := logFact_nat_bounds hN1
  obtain ⟨hdlo, hdhi⟩ := stirlingMain_diff_bounds hN_pos hN_le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_mono : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le
  have hdiff_nn : 0 ≤ stirlingMain x - stirlingMain (N : ℝ) :=
    (mul_nonneg (by linarith) hlogN_nn).trans hdlo
  have hdiff_le : stirlingMain x - stirlingMain (N : ℝ) ≤ Real.log x := by
    have h1 : (x - (N : ℝ)) * Real.log x ≤ 1 * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith) hlogx_nn
    linarith
  dsimp [logFact]
  exact ⟨by linarith, by linarith⟩

private lemma card_filter_dvd_Icc (N d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have heq : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0
        have hqz : q = 0 := by omega
        subst hqz; omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hmN)
    · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨q, rfl⟩⟩
      · exact Nat.mul_pos hd hq1
      · have h := (Nat.le_div_iff_mul_le hd).mp hqle
        linarith [mul_comm q d]
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
    Nat.card_Icc]
  exact Nat.add_sub_cancel (N / d) 1

private lemma logFact_eq_sum_vonMangoldt (N : ℕ) :
    ∑ m ∈ Icc 1 N, Real.log m = ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∑ m ∈ Icc 1 N, Real.log m = ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, Λ d :=
    Finset.sum_congr rfl fun m _ ↦ ArithmeticFunction.vonMangoldt_sum.symm
  rw [h1]
  have h2 : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, Λ d =
      ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ m then Λ d else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hmN : m ≤ N := (mem_Icc.mp hm).2
    constructor
    · rintro ⟨hdvd, hm0⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hm1
      have hdN : d ≤ N := (Nat.le_of_dvd hm1 hdvd).trans hmN
      exact ⟨⟨hd1, hdN⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_filter_dvd_Icc N d (mem_Icc.mp hd).1]

private lemma logFact_div_eq_sum (x : ℝ) (k : ℕ) :
    logFact (x / k) = ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d * (((⌊x⌋₊ / d) / k : ℕ) : ℝ) := by
  dsimp only [logFact]
  rw [Nat.floor_div_natCast, logFact_eq_sum_vonMangoldt]
  have hsub : Icc 1 (⌊x⌋₊ / k) ⊆ Icc 1 ⌊x⌋₊ :=
    Icc_subset_Icc_right (Nat.div_le_self _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d]
  · intro d hd hdnot
    simp only [mem_Icc, not_and, not_le] at hd hdnot
    have hgt : ⌊x⌋₊ / k < d := hdnot hd.1
    have hzero : (⌊x⌋₊ / d) / k = 0 := by
      rw [Nat.div_div_eq_div_mul, mul_comm d k, ← Nat.div_div_eq_div_mul]
      exact Nat.div_eq_of_lt hgt
    simp [hzero]

private def chebWeightZ (q : ℕ) : ℤ :=
  (q : ℤ) - (q / 2 : ℕ) - (q / 3 : ℕ) - (q / 5 : ℕ) + (q / 30 : ℕ)

private lemma chebWeightZ_bounds (q : ℕ) : 0 ≤ chebWeightZ q ∧ chebWeightZ q ≤ 1 := by
  dsimp only [chebWeightZ]
  omega

private lemma chebWeightZ_eq_one {q : ℕ} (hq1 : 1 ≤ q) (hq5 : q ≤ 5) : chebWeightZ q = 1 := by
  dsimp only [chebWeightZ]
  omega

private noncomputable def chebU (x : ℝ) : ℝ :=
  logFact x - logFact (x / 2) - logFact (x / 3) - logFact (x / 5) + logFact (x / 30)

private lemma chebU_eq_sum (x : ℝ) :
    chebU x = ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d * (chebWeightZ (⌊x⌋₊ / d) : ℝ) := by
  dsimp only [chebU]
  have h1 : logFact x = ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d * ((⌊x⌋₊ / d : ℕ) : ℝ) :=
    logFact_eq_sum_vonMangoldt ⌊x⌋₊
  have h2 := logFact_div_eq_sum x 2
  have h3 := logFact_div_eq_sum x 3
  have h5 := logFact_div_eq_sum x 5
  have h30 := logFact_div_eq_sum x 30
  norm_num at h2 h3 h5 h30
  rw [h1, h2, h3, h5, h30, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [chebWeightZ, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma chebU_le_psi (x : ℝ) : chebU x ≤ ψ x := by
  rw [chebU_eq_sum, Chebyshev.psi]
  have hIcc : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hw : (chebWeightZ (⌊x⌋₊ / d) : ℝ) ≤ 1 := by exact_mod_cast (chebWeightZ_bounds _).2
  have hL : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

private lemma psi_sub_psi_div_six_le_chebU (x : ℝ) : ψ x - ψ (x / 6) ≤ chebU x := by
  rw [chebU_eq_sum, Chebyshev.psi, Chebyshev.psi]
  have hfl : ⌊x / 6⌋₊ = ⌊x⌋₊ / 6 := by
    simpa using Nat.floor_div_natCast x 6
  rw [hfl]
  have hsplit : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n - ∑ n ∈ Ioc 0 (⌊x⌋₊ / 6), Λ n =
      ∑ n ∈ Ioc (⌊x⌋₊ / 6) ⌊x⌋₊, Λ n := by
    have hdisj : Disjoint (Ioc 0 (⌊x⌋₊ / 6)) (Ioc (⌊x⌋₊ / 6) ⌊x⌋₊) :=
      Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
        simp only [mem_Ioc] at ha1 ha2; omega
    have hunion : Ioc 0 (⌊x⌋₊ / 6) ∪ Ioc (⌊x⌋₊ / 6) ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
      ext a; simp only [mem_union, mem_Ioc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    ring
  rw [hsplit]
  have hsub2 : Ioc (⌊x⌋₊ / 6) ⌊x⌋₊ ⊆ Icc 1 ⌊x⌋₊ := fun a ha ↦ by
    simp only [mem_Ioc, mem_Icc] at ha ⊢; omega
  calc ∑ d ∈ Ioc (⌊x⌋₊ / 6) ⌊x⌋₊, Λ d
      = ∑ d ∈ Ioc (⌊x⌋₊ / 6) ⌊x⌋₊, Λ d * (chebWeightZ (⌊x⌋₊ / d) : ℝ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [mem_Ioc] at hd
        have hq1 : 1 ≤ ⌊x⌋₊ / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hq5 : ⌊x⌋₊ / d ≤ 5 := by
          by_contra hgt
          have hge6 : 6 ≤ ⌊x⌋₊ / d := by omega
          have h6d : 6 * d ≤ ⌊x⌋₊ := by
            have := (Nat.le_div_iff_mul_le (by omega)).mp hge6
            linarith
          have hd_le : d ≤ ⌊x⌋₊ / 6 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          omega
        rw [chebWeightZ_eq_one hq1 hq5]
        simp
    _ ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d * (chebWeightZ (⌊x⌋₊ / d) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun d _ _ ↦ ?_
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (by exact_mod_cast (chebWeightZ_bounds _).1)

private noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private noncomputable def chebB : ℝ := (6 / 5 : ℝ) * chebA

private lemma log_30_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  have h30 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
  rw [h30, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private lemma chebA_bounds : (92128 / 100000 : ℝ) ≤ chebA ∧ chebA ≤ 92130 / 100000 := by
  dsimp only [chebA]
  rw [log_30_eq]
  obtain ⟨hl3_lo, hl3_hi⟩ := log_3_bounds
  obtain ⟨hl5_lo, hl5_hi⟩ := log_5_bounds
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  exact ⟨by linarith, by linarith⟩

private lemma chebB_bounds : (110553 / 100000 : ℝ) ≤ chebB ∧ chebB ≤ 110556 / 100000 := by
  dsimp only [chebB]
  obtain ⟨hlo, hhi⟩ := chebA_bounds
  exact ⟨by linarith, by linarith⟩

private lemma chebU_bounds {x : ℝ} (hx : 30 ≤ x) :
    chebA * x - 5 * Real.log x + 5 ≤ chebU x ∧ chebU x ≤ chebA * x + 5 * Real.log x - 7 := by
  have h1 := logFact_bounds (x := x) (by linarith)
  have h2 := logFact_bounds (x := x / 2) (by linarith)
  have h3 := logFact_bounds (x := x / 3) (by linarith)
  have h5 := logFact_bounds (x := x / 5) (by linarith)
  have h30 := logFact_bounds (x := x / 30) (by linarith)
  have hx_ne : x ≠ 0 := by linarith
  have hmain :
      stirlingMain x - stirlingMain (x / 2) - stirlingMain (x / 3) -
        stirlingMain (x / 5) + stirlingMain (x / 30) = chebA * x - 1 := by
    dsimp only [stirlingMain, chebA]
    rw [Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num),
      Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num)]
    ring
  have herr :
      Real.log x + Real.log (x / 2) + Real.log (x / 3) + Real.log (x / 5) + Real.log (x / 30) =
        5 * Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 30) := by
    rw [Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num),
      Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num)]
    ring
  have hlog900 : 6 < Real.log 2 + Real.log 3 + Real.log 5 + Real.log 30 := by
    rw [log_30_eq]
    linarith [Real.log_two_gt_d9, log_3_bounds.1, log_5_bounds.1]
  dsimp only [chebU]
  exact ⟨by linarith [h1.1, h2.2, h3.2, h5.2, h30.1],
         by linarith [h1.2, h2.1, h3.1, h5.1, h30.2]⟩

private lemma lcmUpto_le_three_pow {n : ℕ} (hn : n < 30) : Nat.lcmUpto n ≤ 3 ^ n := by
  have hdec : ∀ k < 30, Nat.lcmUpto k ≤ 3 ^ k := by decide
  exact hdec n hn

private lemma psi_le_chebB_mul_add {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ chebB * x + (3 / 2 : ℝ) * Real.log x ^ 2 := by
  suffices h : ∀ N : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ ≤ N →
      ψ y ≤ chebB * y + (3 / 2 : ℝ) * Real.log y ^ 2 from
    h ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro y hy1 hyN
    by_cases hy30 : y < 30
    · have hfl_lt : ⌊y⌋₊ < 30 := (Nat.floor_lt (by linarith)).mpr hy30
      have hlcm : Nat.lcmUpto ⌊y⌋₊ ≤ 3 ^ ⌊y⌋₊ := lcmUpto_le_three_pow hfl_lt
      have hpsi_eq : ψ y = Real.log (Nat.lcmUpto ⌊y⌋₊ : ℝ) := by
        rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
      have hlog_le : Real.log (Nat.lcmUpto ⌊y⌋₊ : ℝ) ≤ (⌊y⌋₊ : ℝ) * Real.log 3 := by
        have hpos : (0 : ℝ) < Nat.lcmUpto ⌊y⌋₊ := by exact_mod_cast Nat.lcmUpto_pos ⌊y⌋₊
        have hle : (Nat.lcmUpto ⌊y⌋₊ : ℝ) ≤ (3 : ℝ) ^ ⌊y⌋₊ := by exact_mod_cast hlcm
        simpa [Real.log_pow] using Real.log_le_log hpos hle
      have hlog3_le_B : Real.log 3 ≤ chebB := by
        linarith [log_3_bounds.2, chebB_bounds.1]
      have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hfl_nn : (0 : ℝ) ≤ ⌊y⌋₊ := Nat.cast_nonneg _
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hsq_nn : 0 ≤ (3 / 2 : ℝ) * Real.log y ^ 2 := by positivity
      rw [hpsi_eq]
      nlinarith
    · push Not at hy30
      have hy6_ge1 : 1 ≤ y / 6 := by linarith
      have hfl_lt : ⌊y / 6⌋₊ < N := by
        have hfl6 : ⌊y / 6⌋₊ = ⌊y⌋₊ / 6 := by simpa using Nat.floor_div_natCast y 6
        have hfl_ge30 : 30 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hy30
        omega
      have hih := ih ⌊y / 6⌋₊ hfl_lt (y / 6) hy6_ge1 le_rfl
      have hstep := (psi_sub_psi_div_six_le_chebU y).trans (chebU_bounds hy30).2
      have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
        have h6 : (6 : ℝ) = 2 * 3 := by norm_num
        rw [h6, Real.log_mul (by norm_num) (by norm_num)]
      have hlog6_lo : 179 / 100 ≤ Real.log 6 := by
        linarith [hlog6, Real.log_two_gt_d9, log_3_bounds.1]
      have hlog6_hi : Real.log 6 ≤ 180 / 100 := by
        linarith [hlog6, Real.log_two_lt_d9, log_3_bounds.2]
      have hlogy6 : Real.log (y / 6) = Real.log y - Real.log 6 :=
        Real.log_div (by linarith) (by norm_num)
      rw [hlogy6] at hih
      have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hBA : chebB * (y / 6) + chebA * y = chebB * y := by dsimp only [chebB]; ring
      nlinarith

private lemma rpow_inv_le_div {x c : ℝ} {k : ℕ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hc : 0 < c)
    (hpow : c ^ k ≤ x ^ (k - 1)) : x ^ (k : ℝ)⁻¹ ≤ x / c := by
  have hrhs_nn : 0 ≤ x / c := div_nonneg hx hc.le
  refine le_of_pow_le_pow_left₀ (by omega : k ≠ 0) hrhs_nn ?_
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hlhs : (x ^ (k : ℝ)⁻¹) ^ k = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hk_ne, Real.rpow_one]
  rw [hlhs, div_pow, le_div_iff₀ (pow_pos hc k)]
  have hxk : x ^ k = x * x ^ (k - 1) := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
  rw [hxk]
  have hmul := mul_le_mul_of_nonneg_left hpow hx
  linarith

private lemma theta_bounds_ge_2000 {x : ℝ} (hx : 2000 ≤ x) :
    (84 / 100 : ℝ) * x ≤ θ x ∧ θ x ≤ (115 / 100 : ℝ) * x := by
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx30 : 30 ≤ x := by linarith
  have hexp2 : Real.exp 2 ≤ 2000 := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog_div : Real.log x / x ≤ Real.log 2000 / 2000 :=
    log_div_antitone (by linarith [Real.exp_one_lt_d9]) hx
  have hlog_sq_div : Real.log x ^ 2 / x ≤ Real.log 2000 ^ 2 / 2000 :=
    log_sq_div_antitone hexp2 hx
  have hlogx_le : Real.log x ≤ (76011 / 20000000 : ℝ) * x := by
    have h1 : Real.log 2000 / 2000 ≤ 76011 / 20000000 := by linarith [log_2000_bounds.2]
    exact (div_le_iff₀ hx_pos).mp (hlog_div.trans h1)
  have hlogx_sq_le : Real.log x ^ 2 ≤ (578 / 20000 : ℝ) * x := by
    have h1 : Real.log 2000 ^ 2 / 2000 ≤ 578 / 20000 := by
      have hl := log_2000_bounds.2
      have hlnn : 0 ≤ Real.log 2000 := Real.log_nonneg (by norm_num)
      nlinarith
    exact (div_le_iff₀ hx_pos).mp (hlog_sq_div.trans h1)
  have hth_ub : θ x ≤ (115 / 100 : ℝ) * x := by
    have h1 := (Chebyshev.theta_le_psi x).trans (psi_le_chebB_mul_add hx1)
    have hB := chebB_bounds.2
    nlinarith
  have hth_lb : (84 / 100 : ℝ) * x ≤ θ x := by
    have hpsi_lb : chebA * x - 5 * Real.log x + 5 ≤ ψ x :=
      (chebU_bounds hx30).1.trans (chebU_le_psi x)
    have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have hp2 := psi_le_chebB_mul_add (Real.one_le_rpow hx1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹))
    have hp3 := psi_le_chebB_mul_add (Real.one_le_rpow hx1 (by positivity : (0 : ℝ) ≤ (3 : ℝ)⁻¹))
    have hp5 := psi_le_chebB_mul_add (Real.one_le_rpow hx1 (by positivity : (0 : ℝ) ≤ (5 : ℝ)⁻¹))
    rw [Real.log_rpow hx_pos] at hp2 hp3 hp5
    have hr2 : x ^ (2 : ℝ)⁻¹ ≤ x / 44 :=
      rpow_inv_le_div (k := 2) (by omega) hx_pos.le (by norm_num) (by norm_num; linarith)
    have hr3 : x ^ (3 : ℝ)⁻¹ ≤ x / 158 :=
      rpow_inv_le_div (k := 3) (by omega) hx_pos.le (by norm_num) (by
        have h : (2000 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
        norm_num at h ⊢; linarith)
    have hr5 : x ^ (5 : ℝ)⁻¹ ≤ x / 437 :=
      rpow_inv_le_div (k := 5) (by omega) hx_pos.le (by norm_num) (by
        have h : (2000 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
        norm_num at h ⊢; linarith)
    have hA_lo := chebA_bounds.1
    have hB_hi := chebB_bounds.2
    have hB_pos : 0 ≤ chebB := by linarith [chebB_bounds.1]
    have hlogx_sq_nn : 0 ≤ Real.log x ^ 2 := sq_nonneg _
    have hdiff_le :
        ψ (x ^ (2 : ℝ)⁻¹) + ψ (x ^ (3 : ℝ)⁻¹) + ψ (x ^ (5 : ℝ)⁻¹) ≤
          chebB * (x / 44 + x / 158 + x / 437) + (2 / 3 : ℝ) * Real.log x ^ 2 := by
      have hcoeff :
          (3 / 2 : ℝ) * ((2 : ℝ)⁻¹ * Real.log x) ^ 2 +
          (3 / 2 : ℝ) * ((3 : ℝ)⁻¹ * Real.log x) ^ 2 +
          (3 / 2 : ℝ) * ((5 : ℝ)⁻¹ * Real.log x) ^ 2 = (361 / 600 : ℝ) * Real.log x ^ 2 := by ring
      nlinarith
    nlinarith
  exact ⟨hth_lb, hth_ub⟩

end ChebyshevThirtyIdentity

section AbelSummationTail

private noncomputable def tailConst : ℝ :=
  chebB / (1 - 6 / Real.log 200 ^ 2)

private noncomputable def tailAntideriv (t : ℝ) : ℝ :=
  tailConst * (t / Real.log t ^ 2 + 2 * t / Real.log t ^ 3) + (3 / 2 : ℝ) * Real.log t

private lemma tailConst_bounds : (14 / 10 : ℝ) ≤ tailConst ∧ tailConst ≤ 141 / 100 := by
  dsimp only [tailConst]
  obtain ⟨hl_lo, hl_hi⟩ := log_200_bounds
  obtain ⟨hB_lo, hB_hi⟩ := chebB_bounds
  have hden_lo : 786 / 1000 ≤ 1 - 6 / Real.log 200 ^ 2 := by
    have hsq : (52983 / 10000 : ℝ) ^ 2 ≤ Real.log 200 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hl_lo 2
    have hdiv : 6 / Real.log 200 ^ 2 ≤ 6 / (52983 / 10000 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    norm_num at hdiv
    linarith
  have hden_hi : 1 - 6 / Real.log 200 ^ 2 ≤ 787 / 1000 := by
    have hsq : Real.log 200 ^ 2 ≤ (52984 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hl_hi 2
    have hdiv : 6 / (52984 / 10000 : ℝ) ^ 2 ≤ 6 / Real.log 200 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    norm_num at hdiv
    linarith
  have hden_pos : 0 < 1 - 6 / Real.log 200 ^ 2 := by linarith
  constructor
  · rw [le_div_iff₀ hden_pos]; nlinarith
  · rw [div_le_iff₀ hden_pos]; nlinarith

private lemma hasDerivAt_tailAntideriv {t : ℝ} (ht : 200 ≤ t) :
    HasDerivAt tailAntideriv
      (tailConst * (1 / Real.log t ^ 2 - 6 / Real.log t ^ 4) + (3 / 2 : ℝ) * t⁻¹) t := by
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog_ne : Real.log t ≠ 0 := hlog_pos.ne'
  have hd_log : HasDerivAt (fun s ↦ Real.log s) t⁻¹ t := Real.hasDerivAt_log ht_ne
  have hd_sq := hd_log.fun_pow 2
  have hd_cube := hd_log.fun_pow 3
  have hd1 := (hasDerivAt_id t).fun_div hd_sq (pow_ne_zero 2 hlog_ne)
  have hd2 := ((hasDerivAt_id t).const_mul (2 : ℝ)).fun_div hd_cube (pow_ne_zero 3 hlog_ne)
  have hd_sum : HasDerivAt tailAntideriv _ t :=
    ((hd1.fun_add hd2).const_mul tailConst).fun_add (hd_log.const_mul (3 / 2 : ℝ))
  refine hd_sum.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
  field_simp [ht_ne, hlog_ne]
  ring

private lemma pi_le_theta_div_log_add_tailAntideriv {x : ℝ} (hx : 200 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ θ x / Real.log x + tailAntideriv x := by
  have hpi_x := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := x) (by linarith)
  have hpi_200 := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := 200) (by norm_num)
  have hint_2_200 : IntervalIntegrable (fun t ↦ θ t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 200 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq 200
  have hint_200_x : IntervalIntegrable (fun t ↦ θ t / (t * Real.log t ^ 2))
      MeasureTheory.volume 200 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
      (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_2_200 hint_200_x
  let H' : ℝ → ℝ := fun t ↦
    tailConst * (1 / Real.log t ^ 2 - 6 / Real.log t ^ 4) + (3 / 2 : ℝ) * t⁻¹
  have hH'_cont : ContinuousOn H' (Set.Icc 200 x) := by
    intro t ht
    have ht_ne : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hlog2_ne : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 hlog_ne
    have hlog4_ne : Real.log t ^ 4 ≠ 0 := pow_ne_zero 4 hlog_ne
    dsimp only [H']
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hH'_int : IntervalIntegrable H' MeasureTheory.volume 200 x :=
    hH'_cont.intervalIntegrable_of_Icc hx
  have hftc : ∫ t in (200 : ℝ)..x, H' t = tailAntideriv x - tailAntideriv 200 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hH'_int
    rw [Set.uIcc_of_le hx] at ht
    exact hasDerivAt_tailAntideriv ht.1
  have hmono : ∫ t in (200 : ℝ)..x, θ t / (t * Real.log t ^ 2) ≤ ∫ t in (200 : ℝ)..x, H' t := by
    refine intervalIntegral.integral_mono_on hx hint_200_x hH'_int fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hlogt_sq_pos : 0 < Real.log t ^ 2 := sq_pos_of_pos hlogt_pos
    have hth_le : θ t ≤ chebB * t + (3 / 2 : ℝ) * Real.log t ^ 2 :=
      (Chebyshev.theta_le_psi t).trans (psi_le_chebB_mul_add (by linarith [ht.1]))
    have hdiv_le : θ t / (t * Real.log t ^ 2) ≤
        chebB / Real.log t ^ 2 + (3 / 2 : ℝ) * t⁻¹ := by
      have h1 := div_le_div_of_nonneg_right hth_le (mul_pos ht_pos hlogt_sq_pos).le
      have h2 : (chebB * t + (3 / 2 : ℝ) * Real.log t ^ 2) / (t * Real.log t ^ 2) =
          chebB / Real.log t ^ 2 + (3 / 2 : ℝ) * t⁻¹ := by field_simp
      linarith
    have hfactor : chebB / Real.log t ^ 2 ≤
        tailConst * (1 / Real.log t ^ 2 - 6 / Real.log t ^ 4) := by
      have hlog_mono : Real.log 200 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      have hsq_mono : Real.log 200 ^ 2 ≤ Real.log t ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog_mono 2
      have h6_le : 6 / Real.log t ^ 2 ≤ 6 / Real.log 200 ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num)
          (sq_pos_of_pos (Real.log_pos (by norm_num))) hsq_mono
      have hden_pos : 0 < 1 - 6 / Real.log 200 ^ 2 := by
        have hl := log_200_bounds.1
        have hsq : (52983 / 10000 : ℝ) ^ 2 ≤ Real.log 200 ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hl 2
        have hdiv : 6 / Real.log 200 ^ 2 ≤ 6 / (52983 / 10000 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
        norm_num at hdiv; linarith
      have hB_nn : 0 ≤ chebB := by linarith [chebB_bounds.1]
      have hprod : chebB ≤ tailConst * (1 - 6 / Real.log t ^ 2) := by
        dsimp only [tailConst]
        have h1 : 1 - 6 / Real.log 200 ^ 2 ≤ 1 - 6 / Real.log t ^ 2 := by linarith
        calc chebB = chebB / (1 - 6 / Real.log 200 ^ 2) * (1 - 6 / Real.log 200 ^ 2) :=
              (div_mul_cancel₀ chebB hden_pos.ne').symm
          _ ≤ chebB / (1 - 6 / Real.log 200 ^ 2) * (1 - 6 / Real.log t ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg hB_nn hden_pos.le)
      have h2 := div_le_div_of_nonneg_right hprod hlogt_sq_pos.le
      have h3 : tailConst * (1 - 6 / Real.log t ^ 2) / Real.log t ^ 2 =
          tailConst * (1 / Real.log t ^ 2 - 6 / Real.log t ^ 4) := by field_simp
      linarith
    dsimp only [H']
    linarith
  have hconst_neg :
      (Nat.primeCounting ⌊(200 : ℝ)⌋₊ : ℝ) - θ 200 / Real.log 200 - tailAntideriv 200 ≤ 0 := by
    have hfl200 : ⌊(200 : ℝ)⌋₊ = 200 := by norm_num
    rw [hfl200, primeCounting_200_eq]
    obtain ⟨hl_lo, hl_hi⟩ := log_200_bounds
    have hlog200_pos : 0 < Real.log 200 := by linarith
    have hth200 := theta_200_ge
    have hth_div : (1885 / 10 : ℝ) / (52984 / 10000 : ℝ) ≤ θ 200 / Real.log 200 :=
      div_le_div₀ (Chebyshev.theta_nonneg 200) hth200 hlog200_pos hl_hi
    have hsq_hi : Real.log 200 ^ 2 ≤ (52984 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog200_pos.le hl_hi 2
    have hcube_hi : Real.log 200 ^ 3 ≤ (52984 / 10000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hlog200_pos.le hl_hi 3
    have hg1 : 200 / (52984 / 10000 : ℝ) ^ 2 ≤ 200 / Real.log 200 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hlog200_pos 2) hsq_hi
    have hg2 : 400 / (52984 / 10000 : ℝ) ^ 3 ≤ 2 * 200 / Real.log 200 ^ 3 := by
      have h400 : (2 * 200 : ℝ) / Real.log 200 ^ 3 = 400 / Real.log 200 ^ 3 := by ring
      rw [h400]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hlog200_pos 3) hcube_hi
    have htc := tailConst_bounds.1
    dsimp only [tailAntideriv]
    norm_num at hth_div hg1 hg2 ⊢
    nlinarith
  linarith

private lemma robin_tail_ge_2000 {x : ℝ} (hx : 2000 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log (θ x) ≤ (138402 / 100000 : ℝ) * θ x := by
  have hx_pos : 0 < x := by linarith
  have hpi := pi_le_theta_div_log_add_tailAntideriv (by linarith : 200 ≤ x)
  obtain ⟨hth_lo, hth_hi⟩ := theta_bounds_ge_2000 hx
  have hth_pos : 0 < θ x := by linarith
  have hlogx_ge : (76008 / 10000 : ℝ) ≤ Real.log x :=
    log_2000_bounds.1.trans (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogth_pos : 0 < Real.log (θ x) := Real.log_pos (by linarith)
  have hterm1 : Real.log (θ x) / Real.log x ≤ 1 + (15 / 100 : ℝ) / (76008 / 10000 : ℝ) := by
    have h1 : Real.log (θ x) ≤ Real.log ((115 / 100 : ℝ) * x) := Real.log_le_log hth_pos hth_hi
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h1
    have h115 : Real.log (115 / 100 : ℝ) ≤ 15 / 100 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 115 / 100)
      linarith
    have h2 : Real.log (θ x) / Real.log x ≤ (15 / 100 + Real.log x) / Real.log x :=
      div_le_div_of_nonneg_right (by linarith) hlogx_pos.le
    have h3 : (15 / 100 + Real.log x) / Real.log x = 1 + (15 / 100 : ℝ) / Real.log x := by
      field_simp; ring
    have h4 : (15 / 100 : ℝ) / Real.log x ≤ (15 / 100 : ℝ) / (76008 / 10000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogx_ge
    linarith
  have hlogth_div_th : Real.log (θ x) / θ x ≤ Real.log x / ((84 / 100 : ℝ) * x) := by
    have h84_ge_e : Real.exp 1 ≤ (84 / 100 : ℝ) * x := by linarith [Real.exp_one_lt_d9]
    have hanti := log_div_antitone h84_ge_e hth_lo
    have hlog84 : Real.log ((84 / 100 : ℝ) * x) ≤ Real.log x :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log ((84 / 100 : ℝ) * x) / ((84 / 100 : ℝ) * x) ≤
        Real.log x / ((84 / 100 : ℝ) * x) :=
      div_le_div_of_nonneg_right hlog84 (by linarith)
    exact hanti.trans h2
  have hH_nn : 0 ≤ tailAntideriv x := by
    dsimp only [tailAntideriv]
    have htc_nn : 0 ≤ tailConst := by linarith [tailConst_bounds.1]
    positivity
  have hinv_le : 1 / Real.log x ≤ 1 / (76008 / 10000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogx_ge
  have hinv2_le : 2 / Real.log x ^ 2 ≤ 2 / (76008 / 10000 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hlogx_ge 2)
  have hexp2 : Real.exp 2 ≤ 2000 := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlogsq_div : Real.log x ^ 2 / x ≤ (76011 / 10000 : ℝ) ^ 2 / 2000 := by
    have h1 := log_sq_div_antitone hexp2 hx
    have h2 : Real.log 2000 ^ 2 / 2000 ≤ (76011 / 10000 : ℝ) ^ 2 / 2000 :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) log_2000_bounds.2 2) (by norm_num)
    exact h1.trans h2
  have hterm2 : tailAntideriv x * (Real.log (θ x) / θ x) ≤
      (100 / 84 : ℝ) *
        ((141 / 100 : ℝ) * (1 / (76008 / 10000 : ℝ) + 2 / (76008 / 10000 : ℝ) ^ 2) +
          (3 / 2 : ℝ) * ((76011 / 10000 : ℝ) ^ 2 / 2000)) := by
    have h1 : tailAntideriv x * (Real.log (θ x) / θ x) ≤
        tailAntideriv x * (Real.log x / ((84 / 100 : ℝ) * x)) :=
      mul_le_mul_of_nonneg_left hlogth_div_th hH_nn
    have h2 : tailAntideriv x * (Real.log x / ((84 / 100 : ℝ) * x)) =
        (100 / 84 : ℝ) *
          (tailConst * (1 / Real.log x + 2 / Real.log x ^ 2) +
            (3 / 2 : ℝ) * (Real.log x ^ 2 / x)) := by
      dsimp only [tailAntideriv]
      field_simp
    have htc_hi := tailConst_bounds.2
    have htc_nn : 0 ≤ tailConst := by linarith [tailConst_bounds.1]
    have hsum_nn : 0 ≤ 1 / Real.log x + 2 / Real.log x ^ 2 := by positivity
    nlinarith
  have hratio : (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log (θ x) / θ x) ≤ 138402 / 100000 := by
    have h1 : (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log (θ x) / θ x) ≤
        (θ x / Real.log x + tailAntideriv x) * (Real.log (θ x) / θ x) :=
      mul_le_mul_of_nonneg_right hpi (div_nonneg hlogth_pos.le hth_pos.le)
    have h2 : (θ x / Real.log x + tailAntideriv x) * (Real.log (θ x) / θ x) =
        Real.log (θ x) / Real.log x + tailAntideriv x * (Real.log (θ x) / θ x) := by
      field_simp
    norm_num at hterm1 hterm2
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hth_pos] at hratio
  exact hratio

end AbelSummationTail

section PrimorialReduction

private lemma robin_for_all_primes_ge_7 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (Nat.primeCounting p : ℝ) * Real.log (θ (p : ℝ)) ≤ (138402 / 100000 : ℝ) * θ (p : ℝ) := by
  by_cases hle : p ≤ 2000
  · exact robin_prime_le_2000 hp hp7 hle
  · have hge : (2000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2000 ≤ p)
    simpa [Nat.floor_natCast] using robin_tail_ge_2000 hge

private lemma theta_nth_prime_eq_log_prod_range {k : ℕ} (hk : 1 ≤ k) :
    θ (Nat.nth Nat.Prime (k - 1) : ℝ) = Real.log (∏ i ∈ range k, Nat.nth Nat.Prime i : ℕ) := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, primorial,
    ← Nat.primesLE_eq_filter_range, Nat.prod_primesLE_eq_prod_range_nth,
    Nat.primeCounting_nth_prime, Nat.sub_add_cancel hk]

/-- Elementary proof under standard Lean axioms of `Nat.RobinPrimeFactorUpperBound`: for every $n
\ge 3$,
$\omega(n) \le \frac{138402}{100000}\frac{\log n}{\log \log n}$. -/
public theorem robinPrimeFactorUpperBound_elementary : RobinPrimeFactorUpperBound := by
  rw [robinPrimeFactorUpperBound_iff]
  intro n hn
  set k := ArithmeticFunction.cardDistinctFactors n
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp3.trans_le hn_real)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  by_cases hk3 : k ≤ 3
  · have he := exp_le_div_log hlogn_gt1
    have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hk_r : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    have hmul : (138402 / 100000 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) =
        (138402 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by ring
    rw [hmul]
    nlinarith
  · push Not at hk3
    have hk4 : 4 ≤ k := hk3
    set p := Nat.nth Nat.Prime (k - 1)
    have hp_prime : p.Prime := Nat.prime_nth_prime (k - 1)
    have hp7 : 7 ≤ p := by
      have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      have hp3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
      exact hp3 ▸ hmono (by omega : 3 ≤ k - 1)
    have hpi_p : Nat.primeCounting p = k := by
      dsimp [p]
      rw [Nat.primeCounting_nth_prime, Nat.sub_add_cancel (by omega)]
    have hprim_le_n : ∏ i ∈ range k, Nat.nth Nat.Prime i ≤ n :=
      prod_nth_prime_le_of_pos (by omega) le_rfl
    have hprim4 : 210 ≤ ∏ i ∈ range k, Nat.nth Nat.Prime i := by
      have h4 : ∏ i ∈ range 4, Nat.nth Nat.Prime i = 210 := by
        norm_num [Finset.prod_range_succ]
      rw [← h4]
      exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hk4)
        fun i _ _ ↦ (Nat.prime_nth_prime i).one_le
    have hth_eq : θ (p : ℝ) = Real.log ((∏ i ∈ range k, Nat.nth Nat.Prime i : ℕ) : ℝ) :=
      theta_nth_prime_eq_log_prod_range (by omega)
    have hth_le_logn : θ (p : ℝ) ≤ Real.log (n : ℝ) := by
      rw [hth_eq]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < ∏ i ∈ range k, Nat.nth Nat.Prime i))
        (by exact_mod_cast hprim_le_n)
    have hth_ge_e : Real.exp 1 ≤ θ (p : ℝ) := by
      rw [hth_eq]
      have hlog210 :
          Real.log (210 : ℝ) ≤ Real.log ((∏ i ∈ range k, Nat.nth Nat.Prime i : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hprim4)
      have hlog128 : (7 : ℝ) * Real.log 2 ≤ Real.log (210 : ℝ) := by
        have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
        have hle := Real.log_le_log (by norm_num) (by norm_num : (128 : ℝ) ≤ 210)
        rw [h128, Real.log_pow] at hle
        simpa using hle
      linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
    have hlogth_pos : 0 < Real.log (θ (p : ℝ)) := by
      have h := Real.log_le_log (Real.exp_pos 1) hth_ge_e
      rw [Real.log_exp] at h
      linarith
    have hprime_ineq := robin_for_all_primes_ge_7 hp_prime hp7
    rw [hpi_p] at hprime_ineq
    have hmono := div_log_monotone hth_ge_e hth_le_logn
    have hk_le : (k : ℝ) ≤ (138402 / 100000 : ℝ) * (θ (p : ℝ) / Real.log (θ (p : ℝ))) := by
      rw [← mul_div_assoc, le_div_iff₀ hlogth_pos]
      exact hprime_ineq
    have hmul : (138402 / 100000 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) =
        (138402 / 100000 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by ring
    rw [hmul]
    exact hk_le.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

end PrimorialReduction

end Nat

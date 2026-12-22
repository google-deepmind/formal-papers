module

public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobin
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobinBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hanson's Bound, Rosser–Schoenfeld Prime-Counting Upper Bound, and Shared Helpers

This module establishes unconditional explicit prime distribution bounds under standard Lean axioms,
together with shared certified prime-counting checker helpers in `PaperLib.ExplicitPrimeBounds`:

1. **Hanson's bound** (Hanson 1972): $\mathrm{lcm}(1, \dots, n) \le 3^n$ for all $n \in \mathbb{N}$,
   hence $\psi(x) \le (\log 3) x$ and $\theta(x) \le (\log 3) x$ for all $x \ge 0$, proved via
   the smoothed explicit formula (`Complex.psi_div_x_sub_one_le`) for $x \ge e^{10}$, Sylvester's
   five-term multinomial divisor on $1807 \le n \le 22026$, and certified finite verification for
   $n < 1807$.
2. **Rosser–Schoenfeld prime-counting upper bound** (Rosser–Schoenfeld 1962):
   $\pi(\lfloor x \rfloor_+) \le \frac{125506}{100000} \frac{x}{\log x}$ for all $x > 1$ (and its
   integer and $\frac{125507}{100000}$ forms), proved via Abel summation
   (`Chebyshev.primeCounting_eq_theta_div_log_add_integral`) for $x \ge 25000$ and certified finite
   checks on $[3, 25000)$.
3. **Compatibility aliases for Rosser–Schoenfeld $n$-th prime and Robin bounds**:
   `Nat.rosserSchoenfeldNthPrimeUpperBound_proved`,
   `Nat.nth_prime_sub_one_le_mul_log_add_log_log_proved`, and
   `Nat.nth_prime_cardDistinctFactors_sub_one_le_mul_log_proved` delegate directly to the
   canonical unconditional theorems in
   `PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobinBounds`.

## Main declarations

- `Nat.lcmUpto_le_three_pow`, `Chebyshev.psi_le_log_three_mul`, `Chebyshev.theta_le_log_three_mul`
- `Nat.primeCounting_floor_le_125506_mul_div_log`, `Nat.primeCounting_le_125506_mul_div_log`,
  `Nat.primeCounting_floor_le_125507_mul_div_log`
- `Nat.rosserSchoenfeldNthPrimeUpperBound_proved`,
  `Nat.nth_prime_sub_one_le_mul_log_add_log_log_proved`,
  `Nat.nth_prime_cardDistinctFactors_sub_one_le_mul_log_proved`

## References

* Anuj Jakhar, Ravi Kalwaniya, *An extension of a second irreducibility theorem of I. Schur*,
  arXiv:2306.03294 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Set

namespace PaperLib.ExplicitPrimeBounds

/-! ### 1. Shared Logarithm, Exponential, and Binary Accumulator-Checker Helpers -/

/-- Certified upper bound on `Real.log y` to `10⁻⁶` precision from `Complex.expNegSplit`. -/
lemma log_le_d6 {y a : ℕ} (hy : 0 < y := by decide)
    (hcert : (y : ℤ) * (Complex.expNegSplit (a * 1000) + 25) ≤ Complex.fpS := by decide) :
    Real.log (y : ℝ) ≤ (a : ℝ) / 1000000 := by
  have h := Complex.log_le_of_expNegSplit (y := (y : ℝ)) (by exact_mod_cast hy) (n := a * 1000) (by
    rw [mul_div_assoc', div_le_one (by norm_num [Complex.fpS_def])]; exact_mod_cast hcert)
  have heq : ((a * 1000 : ℕ) : ℝ) / (Complex.fpS : ℝ) = (a : ℝ) / 1000000 := by
    push_cast; rw [Complex.fpS_def]; push_cast; ring
  linarith

/-- Certified lower bound on `Real.log y` to `10⁻⁶` precision from `Complex.expNegSplit`. -/
lemma le_log_d6 {y a : ℕ} (hy : 0 < y := by decide)
    (hcert : (Complex.fpS : ℤ) ≤ (y : ℤ) * (Complex.expNegSplit (a * 1000) - 25) := by decide) :
    (a : ℝ) / 1000000 ≤ Real.log (y : ℝ) := by
  have h := Complex.le_log_of_expNegSplit (y := (y : ℝ)) (by exact_mod_cast hy) (n := a * 1000) (by
    rw [mul_div_assoc', one_le_div (by norm_num [Complex.fpS_def])]; exact_mod_cast hcert)
  have heq : ((a * 1000 : ℕ) : ℝ) / (Complex.fpS : ℝ) = (a : ℝ) / 1000000 := by
    push_cast; rw [Complex.fpS_def]; push_cast; ring
  linarith

/-- Elementary upper bound `Real.log x ≤ x / Real.exp 1` for `0 < x`. -/
lemma log_le_div_exp_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h; linarith

/-- Explicit rational lower bound on `Real.exp k` for `k : ℕ`. -/
lemma exp_nat_gt_pow {k : ℕ} : (2718281828 / 1000000000 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k

/-- Explicit rational upper bound on `Real.exp k` for `k : ℕ`. -/
lemma exp_nat_le_pow {k : ℕ} : Real.exp k ≤ (2718281829 / 1000000000 : ℝ) ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k

/-- Real division `a / b` is bounded above by the integer ceiling `(a + b - 1) / b`. -/
lemma divCeil_ge (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 := Nat.div_add_mod (a + b - 1) b; have h2 := Nat.mod_lt (a + b - 1) hb
  exact_mod_cast (show a ≤ (a + b - 1) / b * b by rw [mul_comm] at h1; omega)

/-- Dyadic decomposition `n = 2^k (1 + t) / (1 - t)` with `0 ≤ t ≤ 1/3` for `n ≥ 1`. -/
lemma log_dyadic_decomp {n : ℕ} (hn : 1 ≤ n) :
    let k := Nat.log 2 n; let pw := 2 ^ k
    let t : ℝ := ((n - pw : ℕ) : ℝ) / ((n + pw : ℕ) : ℝ)
    0 ≤ t ∧ t ≤ 1 / 3 ∧ Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
  set k := Nat.log 2 n; set pw := 2 ^ k; set d := n - pw; set s := n + pw
  have hpw_le : pw ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 * pw := by
    simpa [pw, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hpw_pos : 0 < pw := by positivity
  have hs_pos : 0 < s := by omega
  have hpwR_pos : (0 : ℝ) < pw := by exact_mod_cast hpw_pos
  have hsR_pos : (0 : ℝ) < s := by exact_mod_cast hs_pos
  have hd_cast : (d : ℝ) = (n : ℝ) - pw := Nat.cast_sub hpw_le
  have hs_cast : (s : ℝ) = (n : ℝ) + pw := Nat.cast_add n pw
  set t : ℝ := (d : ℝ) / s
  have ht0 : 0 ≤ t := by positivity
  have ht_le : t ≤ 1 / 3 := by
    simp only [t, hd_cast, hs_cast]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (n : ℝ) < 2 * pw := by exact_mod_cast hlt
    linarith
  have hrat : (n : ℝ) / pw = (1 + t) / (1 - t) := by
    simp only [t, hd_cast, hs_cast]; field_simp [hpwR_pos.ne', hsR_pos.ne']; ring
  have hlog_split : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ k * ((n : ℝ) / pw) := by
      rw [show (2 : ℝ) ^ k = (pw : ℝ) by exact_mod_cast rfl, mul_div_cancel₀ _ hpwR_pos.ne']
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hn_eq, Real.log_mul (by positivity) (div_pos hn_posR hpwR_pos).ne', Real.log_pow, hrat]
  exact ⟨ht0, ht_le, hlog_split⟩

/-- Computable rational upper bound on `100000 * log n` via dyadic scaling and `atanh`. -/
@[expose] def logUb100k (n : ℕ) : ℕ :=
  let k := Nat.log 2 n; let pw := 2 ^ k; let d := n - pw; let s := n + pw
  k * 69315 + (200000 * d + s - 1) / s + (100000 * d ^ 3 + s ^ 3 - 1) / s ^ 3

/-- Soundness of `logUb100k`: `Real.log n ≤ logUb100k n / 100000` for every `1 ≤ n`. -/
lemma log_le_logUb100k {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (logUb100k n : ℝ) / 100000 := by
  set k := Nat.log 2 n; set pw := 2 ^ k; set d := n - pw; set s := n + pw
  have ⟨ht0, ht_le, hlog_split⟩ := log_dyadic_decomp hn
  set t : ℝ := (d : ℝ) / s
  have hpw_pos : 0 < pw := by positivity
  have hs_pos : 0 < s := by omega
  have hatanh : Real.log ((1 + t) / (1 - t)) ≤ 2 * t + t ^ 3 := by
    have hhi := Real.log_div_le_sum_range_add ht0 (by linarith : t < 1) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hhi; norm_num at hhi
    have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith
    have hrem : t ^ 5 / (1 - t ^ 2) ≤ (1 / 8 : ℝ) * t ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [show t ^ 5 = t ^ 3 * t ^ 2 by ring, pow_nonneg ht0 3]
    linarith [pow_nonneg ht0 3]
  have hc1 : 2 * t ≤ (((200000 * d + s - 1) / s : ℕ) : ℝ) / 100000 := by
    rw [show 2 * t = ((200000 * d : ℕ) : ℝ) / s / 100000 by simp only [t]; push_cast; ring]
    exact div_le_div_of_nonneg_right (divCeil_ge (200000 * d) hs_pos) (by norm_num)
  have hc3 : t ^ 3 ≤ (((100000 * d ^ 3 + s ^ 3 - 1) / s ^ 3 : ℕ) : ℝ) / 100000 := by
    rw [show t ^ 3 = ((100000 * d ^ 3 : ℕ) : ℝ) / ((s ^ 3 : ℕ) : ℝ) / 100000 by
      simp only [t]; push_cast; ring]
    exact div_le_div_of_nonneg_right (divCeil_ge _ (pow_pos hs_pos 3)) (by norm_num)
  have hk2 : (k : ℝ) * Real.log 2 ≤ ((k * 69315 : ℕ) : ℝ) / 100000 := by
    push_cast; nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) k]
  have hrhs : (logUb100k n : ℝ) / 100000 = ((k * 69315 : ℕ) : ℝ) / 100000 +
      (((200000 * d + s - 1) / s : ℕ) : ℝ) / 100000 +
      (((100000 * d ^ 3 + s ^ 3 - 1) / s ^ 3 : ℕ) : ℝ) / 100000 := by
    simp only [logUb100k, k, pw, d, s, Nat.cast_add]; ring
  linarith

/-- Concatenation lemma for adjacent prefix-sum accumulator checks. -/
lemma checkAcc_concat {f : ℕ → ℕ} {ok : ℕ → ℕ → Bool} {s1 s2 lo acc mid endAcc : ℕ}
    (h1 : mid = acc + ∑ j ∈ Finset.range s1, f (lo + j) ∧
      ∀ k < s1, ok (lo + k) (acc + ∑ j ∈ Finset.range (k + 1), f (lo + j)) = true)
    (h2 : endAcc = mid + ∑ j ∈ Finset.range s2, f (lo + s1 + j) ∧
      ∀ k < s2, ok (lo + s1 + k) (mid + ∑ j ∈ Finset.range (k + 1), f (lo + s1 + j)) = true) :
    endAcc = acc + ∑ j ∈ Finset.range (s1 + s2), f (lo + j) ∧
    ∀ k < s1 + s2, ok (lo + k) (acc + ∑ j ∈ Finset.range (k + 1), f (lo + j)) = true := by
  have hsplit : ∀ b : ℕ, ∑ j ∈ Finset.range (s1 + b), f (lo + j) =
      (∑ j ∈ Finset.range s1, f (lo + j)) + ∑ j ∈ Finset.range b, f (lo + s1 + j) := fun b ↦ by
    rw [Finset.sum_range_add]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  refine ⟨by rw [hsplit, ← add_assoc, ← h1.1]; exact h2.1, fun k hk ↦ ?_⟩
  by_cases hks : k < s1
  · exact h1.2 k hks
  · have hm := h2.2 (k - s1) (by omega)
    have hs := hsplit (k - s1 + 1); rw [show s1 + (k - s1 + 1) = k + 1 by omega] at hs
    rwa [show lo + s1 + (k - s1) = lo + k by omega,
      show mid + ∑ j ∈ Finset.range (k - s1 + 1), f (lo + s1 + j) =
        acc + ∑ j ∈ Finset.range (k + 1), f (lo + j) by omega] at hm

/-- Binary-tree running-sum checker with depth `≤ fuel` (avoids kernel recursion limits). -/
@[expose] def chkBin (f : ℕ → ℕ) (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, s, _, acc => if s == 0 then some acc else none
  | _ + 1, 0, _, acc => some acc
  | _ + 1, 1, n, acc => let acc' := acc + f n; if ok n acc' then some acc' else none
  | fuel + 1, s, n, acc =>
    let half := s / 2
    match chkBin f ok fuel half n acc with
    | none => none
    | some mid => chkBin f ok fuel (s - half) (n + half) mid

/-- Soundness of `chkBin`: successful evaluation certifies all intermediate predicates `ok`. -/
lemma chkBin_sound {f : ℕ → ℕ} {ok : ℕ → ℕ → Bool} :
    ∀ (fuel s lo acc endAcc : ℕ), chkBin f ok fuel s lo acc = some endAcc →
      endAcc = acc + ∑ j ∈ Finset.range s, f (lo + j) ∧
      ∀ k < s, ok (lo + k) (acc + ∑ j ∈ Finset.range (k + 1), f (lo + j)) = true
  | 0, s, _, acc, endAcc, h => by
      simp only [chkBin] at h; split_ifs at h with hs
      · have hs0 : s = 0 := by simpa using hs
        subst hs0; simp only [Option.some.injEq] at h
        exact ⟨by simp [h], fun _ hk ↦ by omega⟩
  | _ + 1, 0, _, acc, endAcc, h => by
      simp only [chkBin, Option.some.injEq] at h; exact ⟨by simp [h], fun _ hk ↦ by omega⟩
  | _ + 1, 1, lo, acc, endAcc, h => by
      simp only [chkBin] at h; split_ifs at h with hok
      · simp only [Option.some.injEq] at h
        refine ⟨by simp [← h], fun k hk ↦ ?_⟩; rcases Nat.lt_one_iff.mp hk with rfl; simpa using hok
  | fuel + 1, s + 2, lo, acc, endAcc, h => by
      simp only [chkBin] at h; set half := (s + 2) / 2
      cases h1 : chkBin f ok fuel half lo acc with
      | none => simp [h1] at h
      | some mid =>
        rw [h1] at h
        have hc := checkAcc_concat (chkBin_sound fuel half lo acc mid h1)
          (chkBin_sound fuel (s + 2 - half) (lo + half) mid endAcc h)
        rwa [show half + (s + 2 - half) = s + 2 by omega] at hc

/-- Explicit upper bound `Chebyshev.psi x ≤ (106 / 100) * x` for `Real.exp 10 ≤ x`. -/
lemma psi_le_106_mul {x : ℝ} (hx : Real.exp 10 ≤ x) :
    Chebyshev.psi x ≤ (106 / 100 : ℝ) * x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hx
  have hL10 : 10 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hmain := Complex.psi_div_x_sub_one_le hx (η := (1 / 50 : ℝ)) (T1 := (1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hmain
  have he5 : (148 : ℝ) ≤ Real.exp 5 := by have h := exp_nat_gt_pow (k := 5); norm_num at h; linarith
  have he7 : (1000 : ℝ) ≤ Real.exp 7 := by
    have h := exp_nat_gt_pow (k := 7); norm_num at h; linarith
  have he10 : (22000 : ℝ) ≤ Real.exp 10 := by
    have h := exp_nat_gt_pow (k := 10); norm_num at h; linarith
  have hlog1000 : Real.log (1000 : ℝ) ≤ 7 := (Real.log_le_iff_le_exp (by norm_num)).mpr he7
  have hlog100 : Real.log (100 : ℝ) ≤ 5 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have hexp5 : Real.exp (-Real.log x / 2) ≤ 1 / 148 := by
    calc Real.exp (-Real.log x / 2) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ (148 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he5
      _ = 1 / 148 := (one_div _).symm
  have hexp10 : Real.exp (-Real.log x) ≤ 1 / 22000 := by
    calc Real.exp (-Real.log x) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
      _ ≤ (22000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he10
      _ = 1 / 22000 := (one_div _).symm
  have hexp20 : Real.exp (-2 * Real.log x) ≤ (1 / 22000) ^ 2 := by
    rw [show Real.exp (-2 * Real.log x) = (Real.exp (-Real.log x)) ^ 2 by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp10 2
  have hexp_st : Real.exp (-Real.log x / ((97 / 10 : ℝ) * Real.log 1000)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hT1 : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) *
      (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤ 7 / (9 * (1000 : ℝ) ^ 3) := by
    have hle100 : (1000 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ 100 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
    have harg : Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ 7 := by
      linarith [Real.log_le_log (by positivity) hle100]
    have hinv : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) ≤ 1 / (9 * (1000 : ℝ) ^ 3) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [Real.pi_gt_three])
    calc _ ≤ 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) * 7 :=
          mul_le_mul_of_nonneg_left harg (by positivity)
      _ ≤ 1 / (9 * (1000 : ℝ) ^ 3) * 7 := mul_le_mul_of_nonneg_right hinv (by norm_num)
      _ = 7 / (9 * (1000 : ℝ) ^ 3) := by ring
  have hT2 : (20 * Real.log (1000 : ℝ) + 92) / (1000 : ℝ) ^ 4 ≤ 232 / (1000 : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htail : 30 * (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 * Real.exp (-2 * Real.log x) ≤
      30 * 49 * (1 / 22000) ^ 2 := by
    have hsq : (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 ≤ 49 := by
      rw [show (2 / (1 / 50 : ℝ)) = 100 by norm_num]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 100)]
    linarith [mul_le_mul hsq hexp20 (Real.exp_pos _).le (by norm_num)]
  have hbc :
      ((235 / 10 ^ 11 : ℝ) * Real.exp (-Real.log x / ((97 / 10) * Real.log 1000)) +
        ((1 / (3 * Real.pi * (1000 : ℝ) ^ 3)) *
          (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log 1000 + 92) / (1000 : ℝ) ^ 4)) *
        ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 ≤
      ((235 / 10 ^ 11 : ℝ) + (7 / (9 * (1000 : ℝ) ^ 3) + 232 / (1000 : ℝ) ^ 4)) * 102 ^ 3 := by
    rw [show ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 = 102 ^ 3 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hexp_st (by positivity : (0 : ℝ) ≤ 235 / 10 ^ 11)]
  exact (div_le_iff₀ hx0).mp (by linarith)

end PaperLib.ExplicitPrimeBounds

namespace ExplicitPrimeBounds

open PaperLib.ExplicitPrimeBounds

/-! ### 2. Hanson's Bound (`Regime A`: `e^10 ≤ x`, `Regime B`: Sylvester, `Regime C`: `< 1807`) -/

private lemma log_three_ge : (109861 / 100000 : ℝ) ≤ Real.log 3 := by
  linarith [le_log_d6 (y := 3) (a := 1098610)]

private lemma log_three_le : Real.log 3 ≤ 109862 / 100000 := by
  linarith [log_le_d6 (y := 3) (a := 1098620)]

/-! #### Regime B: Sylvester's 5-term multinomial divisor on `1807 ≤ n ≤ 22026` -/

private def sylvesterDenom (n : ℕ) : ℕ :=
  (n / 2).factorial * (n / 3).factorial * (n / 7).factorial *
    (n / 43).factorial * (n / 1807).factorial

private lemma sylvesterDenom_ne_zero (n : ℕ) : sylvesterDenom n ≠ 0 := by
  simp [sylvesterDenom, Nat.factorial_ne_zero]

private lemma lcmUpto_mul_sylvesterDenom_dvd_factorial (n : ℕ) :
    Nat.lcmUpto n * sylvesterDenom n ∣ n.factorial := by
  rw [← Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (Nat.lcmUpto_ne_zero n) (sylvesterDenom_ne_zero n)) (Nat.factorial_ne_zero n)]
  intro p hp
  set b := Nat.log p n + 1
  have hlog_le : ∀ a : ℕ, Nat.log p (n / a) < b := fun a ↦
    (Nat.log_mono_right (Nat.div_le_self n a)).trans_lt (Nat.lt_succ_self _)
  have hmul : ∀ u v : ℕ, u ≠ 0 → v ≠ 0 → (u * v).factorization p =
      u.factorization p + v.factorization p := fun u v hu hv ↦ by
    rw [Nat.factorization_mul hu hv, add_apply]
  have hf_ne := Nat.factorial_ne_zero
  unfold sylvesterDenom
  rw [hmul _ _ (Nat.lcmUpto_ne_zero n) (by positivity), hmul _ _ (by positivity) (hf_ne _),
    hmul _ _ (by positivity) (hf_ne _), hmul _ _ (by positivity) (hf_ne _),
    hmul _ _ (hf_ne _) (hf_ne _), Nat.factorization_lcmUpto n hp,
    Nat.factorization_factorial hp (n := n) (b := b) (Nat.lt_succ_self _),
    Nat.factorization_factorial hp (n := n / 2) (hlog_le 2),
    Nat.factorization_factorial hp (n := n / 3) (hlog_le 3),
    Nat.factorization_factorial hp (n := n / 7) (hlog_le 7),
    Nat.factorization_factorial hp (n := n / 43) (hlog_le 43),
    Nat.factorization_factorial hp (n := n / 1807) (hlog_le 1807)]
  rw [show Nat.log p n = ∑ _i ∈ Finset.Ico 1 b, 1 by simp [b], ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ Nat.log p n := by simp only [Finset.mem_Ico, b] at hi; omega
  have hpow_le : p ^ i ≤ n := (Nat.pow_le_pow_right hp.pos hi_le).trans
    (Nat.pow_log_le_self p fun h0 ↦ by subst h0; simp [b] at hi)
  have hm_ge : 1 ≤ n / p ^ i := Nat.div_pos hpow_le (pow_pos hp.pos i)
  have hcomm : ∀ a : ℕ, (n / a) / p ^ i = (n / p ^ i) / a := fun a ↦ by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [hcomm 2, hcomm 3, hcomm 7, hcomm 43, hcomm 1807]; omega

private lemma log_factorial_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.log k - k + 1 ≤ Real.log (k.factorial : ℝ) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      set t := r + 1; have ht_pos : (0 : ℝ) < t := by positivity
      have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
      have ih' := ih (by omega : 1 ≤ t)
      rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul ht1_pos.ne' (by exact_mod_cast Nat.factorial_ne_zero t)]
      have hstep : Real.log ((t + 1 : ℕ) : ℝ) - Real.log t ≤ 1 / t := by
        rw [← Real.log_div ht1_pos.ne' ht_pos.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos ht1_pos ht_pos)
        rw [show ((t + 1 : ℕ) : ℝ) / t - 1 = 1 / t by push_cast; field_simp [ht_pos.ne']; ring] at h
        exact h
      have hmul := mul_le_mul_of_nonneg_left hstep ht_pos.le
      rw [mul_one_div_cancel ht_pos.ne'] at hmul; push_cast at hmul ⊢; linarith

private lemma log_factorial_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log k - k + Real.log k + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      set t := r + 1; have ht_pos : (0 : ℝ) < t := by positivity
      have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
      have ih' := ih (by omega : 1 ≤ t)
      rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul ht1_pos.ne' (by exact_mod_cast Nat.factorial_ne_zero t)]
      have hstep : 1 / ((t + 1 : ℕ) : ℝ) ≤ Real.log ((t + 1 : ℕ) : ℝ) - Real.log t := by
        have h := Real.log_le_sub_one_of_pos (div_pos ht_pos ht1_pos)
        rw [Real.log_div ht_pos.ne' ht1_pos.ne'] at h
        have heq : 1 - (t : ℝ) / ((t + 1 : ℕ) : ℝ) = 1 / ((t + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [ht1_pos.ne']; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hstep ht1_pos.le
      rw [mul_one_div_cancel ht1_pos.ne'] at hmul; push_cast at hmul ⊢; linarith

private lemma log_div_factorial_ge {n a : ℕ} (ha : 0 < a) (han : a ≤ n) :
    ((n : ℝ) / a) * (Real.log n - Real.log a) - (n : ℝ) / a - (Real.log n - Real.log a) + 1 ≤
      Real.log ((n / a).factorial : ℝ) := by
  set k := n / a; have hk1 : 1 ≤ k := Nat.div_pos han ha
  have hfk := log_factorial_ge hk1
  set y : ℝ := (n : ℝ) / a; have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hky : (k : ℝ) ≤ y := by
    rw [le_div_iff₀ (by exact_mod_cast ha)]; exact_mod_cast Nat.div_mul_le_self n a
  have hy_pos : 0 < y := lt_of_lt_of_le hk_pos hky
  have hy_lt : y ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ (by exact_mod_cast ha)]
    have := Nat.div_add_mod n a; have := Nat.mod_lt n ha
    exact_mod_cast (show n ≤ (k + 1) * a by rw [add_mul, one_mul, mul_comm k a]; dsimp [k]; omega)
  have hlog_y_nn : 0 ≤ Real.log y := Real.log_nonneg (le_trans (by exact_mod_cast hk1) hky)
  have hlog_diff : (k : ℝ) * (Real.log y - Real.log k) ≤ y - k := by
    rw [← Real.log_div hy_pos.ne' hk_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hy_pos hk_pos)) hk_pos.le
    rw [show (k : ℝ) * (y / k - 1) = y - k by field_simp [hk_pos.ne']] at hmul; exact hmul
  have hlogy : Real.log y = Real.log n - Real.log a :=
    Real.log_div (by exact_mod_cast (by omega : n ≠ 0)) (by exact_mod_cast (by omega : a ≠ 0))
  nlinarith

private lemma psi_le_log_three_sylvester {n : ℕ} (hn1 : 1807 ≤ n) (hn2 : n ≤ 22026) :
    Chebyshev.psi n ≤ Real.log 3 * n := by
  have hle_nat : Nat.lcmUpto n * sylvesterDenom n ≤ n.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos n) (lcmUpto_mul_sylvesterDenom_dvd_factorial n)
  have hlog_le : Real.log (Nat.lcmUpto n : ℝ) + Real.log (sylvesterDenom n : ℝ) ≤
      Real.log (n.factorial : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast Nat.lcmUpto_ne_zero n)
      (by exact_mod_cast sylvesterDenom_ne_zero n)]
    exact Real.log_le_log (by
      exact_mod_cast mul_pos (Nat.lcmUpto_pos n) (Nat.pos_of_ne_zero (sylvesterDenom_ne_zero n)))
      (by exact_mod_cast hle_nat)
  have hfpos : ∀ k : ℕ, (0 : ℝ) < k.factorial := fun k ↦ by exact_mod_cast Nat.factorial_pos k
  have hdenom_log : Real.log (sylvesterDenom n : ℝ) =
      Real.log ((n / 2).factorial : ℝ) + Real.log ((n / 3).factorial : ℝ) +
      Real.log ((n / 7).factorial : ℝ) + Real.log ((n / 43).factorial : ℝ) +
      Real.log ((n / 1807).factorial : ℝ) := by
    simp only [sylvesterDenom, Nat.cast_mul]
    rw [Real.log_mul (by positivity) (hfpos _).ne', Real.log_mul (by positivity) (hfpos _).ne',
      Real.log_mul (by positivity) (hfpos _).ne', Real.log_mul (hfpos _).ne' (hfpos _).ne']
  have hf_n := log_factorial_le (k := n) (by omega)
  have hf_2 := log_div_factorial_ge (n := n) (a := 2) (by decide) (by omega)
  have hf_3 := log_div_factorial_ge (n := n) (a := 3) (by decide) (by omega)
  have hf_7 := log_div_factorial_ge (n := n) (a := 7) (by decide) (by omega)
  have hf_43 := log_div_factorial_ge (n := n) (a := 43) (by decide) (by omega)
  have hf_1807 := log_div_factorial_ge (n := n) (a := 1807) (by decide) (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hl2u : Real.log 2 ≤ 69315 / 100000 := by linarith [Real.log_two_lt_d9]
  have hl2l : (69314 / 100000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl3u := log_three_le; have hl3l := log_three_ge
  have hl7u : Real.log 7 ≤ 19460 / 10000 := by linarith [log_le_d6 (y := 7) (a := 1946000)]
  have hl7l : (19459 / 10000 : ℝ) ≤ Real.log 7 := by linarith [le_log_d6 (y := 7) (a := 1945900)]
  have hl43u : Real.log 43 ≤ 37613 / 10000 := by linarith [log_le_d6 (y := 43) (a := 3761300)]
  have hl43l : (37611 / 10000 : ℝ) ≤ Real.log 43 := by linarith [le_log_d6 (y := 43) (a := 3761100)]
  have hl1807u : Real.log 1807 ≤ 74995 / 10000 := by linarith [log_le_d6 (y := 1807) (a := 7499500)]
  have hl1807l : (74993 / 10000 : ℝ) ≤ Real.log 1807 := by
    linarith [le_log_d6 (y := 1807) (a := 7499300)]
  have hcomb : Chebyshev.psi n ≤
      (n : ℝ) * ((1 / 3263442 : ℝ) * Real.log n + 108241 / 100000) +
        6 * Real.log n - 18998 / 1000 := by
    rw [Chebyshev.psi_eq_log_lcmUpto]
    have hmul := mul_le_mul_of_nonneg_left
      (show (1 / 3263442 : ℝ) * (Real.log n - 1) + Real.log 2 / 2 + Real.log 3 / 3 +
          Real.log 7 / 7 + Real.log 43 / 43 + Real.log 1807 / 1807 ≤
        (1 / 3263442 : ℝ) * Real.log n + 108241 / 100000 by linarith) hn_pos.le
    linarith
  have hn_log : ∀ m c : ℕ, n ≤ m → logUb100k m ≤ c → Real.log n ≤ (c : ℝ) / 100000 :=
    fun m c hnm hc ↦ ((Real.log_le_log hn_pos (by exact_mod_cast hnm)).trans
      (log_le_logUb100k (by omega))).trans (div_le_div_of_nonneg_right
        (by exact_mod_cast hc) (by norm_num))
  by_cases h2400 : n ≤ 2400
  · have hlog := hn_log 2400 778350 h2400 (by decide)
    have hnR : (1807 : ℝ) ≤ n := by exact_mod_cast hn1
    norm_num at hlog; nlinarith
  · by_cases h4000 : n ≤ 4000
    · have hlog := hn_log 4000 830400 h4000 (by decide)
      have hnR : (2400 : ℝ) ≤ n := by exact_mod_cast (by omega : 2400 ≤ n)
      norm_num at hlog; nlinarith
    · have hlog := hn_log 22026 1000110 hn2 (by decide)
      have hnR : (4000 : ℝ) ≤ n := by exact_mod_cast (by omega : 4000 ≤ n)
      norm_num at hlog; nlinarith

/-! #### Regime C: Certified finite verification for `n < 1807` -/

private def isPowOf (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if n == 1 then true else if n == 0 || p ≤ 1 then false
    else if n % p == 0 then isPowOf p fuel (n / p) else false

private def smallPrimes41 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private def vmUbAux (n : ℕ) : List ℕ → ℕ
  | [] => logUb100k n
  | p :: ps => if n % p == 0 then if isPowOf p 12 n then logUb100k p else 0 else vmUbAux n ps

private def vmUb (n : ℕ) : ℕ := if n < 2 then 0 else vmUbAux n smallPrimes41

private lemma isPowOf_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ k fuel, k < fuel → isPowOf p fuel (p ^ k) = true
  | 0, fuel, h => by cases fuel with | zero => omega | succ _ => simp [isPowOf]
  | k + 1, fuel, h => by
      cases fuel with
      | zero => omega
      | succ f =>
          simp only [isPowOf]
          have hgt1 : 1 < p ^ (k + 1) := one_lt_pow₀ (by omega) (by omega)
          have hmod : p ^ (k + 1) % p = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
          have hdiv : p ^ (k + 1) / p = p ^ k := by
            rw [pow_succ]; exact Nat.mul_div_cancel _ (by omega)
          simp only [beq_false_of_ne (by omega : p ^ (k + 1) ≠ 1),
            beq_false_of_ne (by omega : p ^ (k + 1) ≠ 0), show ¬ p ≤ 1 by omega, Bool.false_or,
            hmod, beq_self_eq_true, ↓reduceIte, hdiv]
          exact isPowOf_pow hp k f (by omega)

private lemma vmUbAux_of_primePow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hk12 : k < 12) :
    ∀ ps : List ℕ, (∀ q ∈ ps, q.Prime) →
      (p ∈ ps → vmUbAux (p ^ k) ps = logUb100k p) ∧
      (p ∉ ps → vmUbAux (p ^ k) ps = logUb100k (p ^ k))
  | [], _ => ⟨fun h ↦ by simp at h, fun _ ↦ rfl⟩
  | q :: qs, hq => by
    have hq_prime : q.Prime := hq q (by simp)
    have hqs := vmUbAux_of_primePow hp hk hk12 qs (fun r hr ↦ hq r (by simp [hr]))
    by_cases hpq : p = q
    · subst hpq
      have hdvd : p ^ k % p = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [pow_succ]; exact Nat.mul_mod_left _ _
      exact ⟨fun _ ↦ by simp [vmUbAux, hdvd, isPowOf_pow hp.two_le k 12 hk12],
        fun h ↦ by simp at h⟩
    · have hndvd : ¬ q ∣ p ^ k := fun h ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow h)).symm
      have hmod : (p ^ k % q == 0) = false :=
        beq_false_of_ne fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
      refine ⟨fun hm ↦ ?_, fun hnot ↦ ?_⟩
      · simp only [List.mem_cons] at hm; simp only [vmUbAux, hmod, Bool.false_eq_true, ↓reduceIte]
        exact hqs.1 (hm.resolve_left hpq)
      · simp only [List.mem_cons, not_or] at hnot
        simp only [vmUbAux, hmod, Bool.false_eq_true, ↓reduceIte]; exact hqs.2 hnot.2

private lemma vonMangoldt_le_ub {n : ℕ} (hn : n < 1849) :
    ArithmeticFunction.vonMangoldt n ≤ (vmUb n : ℝ) / 100000 := by
  by_cases hpp : IsPrimePow n
  · rw [isPrimePow_nat_iff] at hpp; obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hge2 : ¬ p ^ k < 2 := by have := one_lt_pow₀ hp.one_lt (by omega : k ≠ 0); omega
    have hk12 : k < 12 := by
      by_contra h
      have : 2048 ≤ p ^ k := calc 2048 = 2 ^ 11 := by norm_num
        _ ≤ p ^ 11 := Nat.pow_le_pow_left hp.two_le 11
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp, vmUb, ite_eq_right_iff.mpr (by omega)]
    have haux := vmUbAux_of_primePow hp hk hk12 smallPrimes41 (by decide)
    by_cases hp41 : p ≤ 41
    · rw [haux.1 ((by decide : ∀ q ≤ 41, q.Prime → q ∈ smallPrimes41) p hp41 hp)]
      exact log_le_logUb100k hp.one_le
    · have hnot : p ∉ smallPrimes41 := fun hm ↦ by
        have := (by decide : ∀ q ∈ smallPrimes41, q ≤ 41) p hm; omega
      have hk1 : k = 1 := by
        by_contra hne
        have h43 : 43 ≤ p := by
          have : p ≠ 42 := fun h ↦ by subst h; exact absurd hp (by decide)
          omega
        have : 1849 ≤ p ^ k := calc 1849 = 43 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left h43 2
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      rw [haux.2 hnot, hk1, pow_one]; exact log_le_logUb100k hp.one_le
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]; positivity

private def psiOk (n acc : ℕ) : Bool := decide (acc ≤ 109861 * n)

private lemma chkPsi0 : chkBin vmUb psiOk 9 230 1 0 = some 22792442 := by decide

private lemma chkPsi1 : chkBin vmUb psiOk 9 230 231 22792442 = some 45874354 := by decide

private lemma chkPsi2 : chkBin vmUb psiOk 9 230 461 45874354 = some 69283317 := by decide

private lemma chkPsi3 : chkBin vmUb psiOk 9 230 691 69283317 = some 91817785 := by decide

private lemma chkPsi4 : chkBin vmUb psiOk 9 230 921 91817785 = some 114442853 := by decide

private lemma chkPsi5 : chkBin vmUb psiOk 9 230 1151 114442853 = some 137163298 := by decide

private lemma chkPsi6 : chkBin vmUb psiOk 9 230 1381 137163298 = some 162035030 := by decide

private lemma chkPsi7 : chkBin vmUb psiOk 9 230 1611 162035030 = some 183278248 := by decide

private lemma sum_vmUb_le_small {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 1807) :
    ∑ m ∈ Finset.Ioc 0 n, vmUb m ≤ 109861 * n := by
  have hsum_eq : ∀ k : ℕ, ∑ m ∈ Finset.Ioc 0 k, vmUb m = ∑ j ∈ Finset.range k, vmUb (1 + j) := by
    intro k; induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le r), Finset.sum_range_succ, ih, add_comm 1 r]
  have h01 := checkAcc_concat (chkBin_sound _ _ _ _ _ chkPsi0) (chkBin_sound _ _ _ _ _ chkPsi1)
  have h02 := checkAcc_concat h01 (chkBin_sound _ _ _ _ _ chkPsi2)
  have h03 := checkAcc_concat h02 (chkBin_sound _ _ _ _ _ chkPsi3)
  have h04 := checkAcc_concat h03 (chkBin_sound _ _ _ _ _ chkPsi4)
  have h05 := checkAcc_concat h04 (chkBin_sound _ _ _ _ _ chkPsi5)
  have h06 := checkAcc_concat h05 (chkBin_sound _ _ _ _ _ chkPsi6)
  have h07 := checkAcc_concat h06 (chkBin_sound _ _ _ _ _ chkPsi7)
  have hok := h07.2 (n - 1) (by omega)
  simp only [psiOk, decide_eq_true_eq, zero_add, show 1 + (n - 1) = n by omega,
    show n - 1 + 1 = n by omega] at hok
  rwa [hsum_eq]

private lemma psi_nat_le_log_three (n : ℕ) : Chebyshev.psi n ≤ Real.log 3 * n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases h1 : n < 1807
    · have hsum : Chebyshev.psi n ≤ ((∑ m ∈ Finset.Ioc 0 n, vmUb m : ℕ) : ℝ) / 100000 := by
        rw [Chebyshev.psi, Nat.floor_natCast, Nat.cast_sum, Finset.sum_div]
        exact Finset.sum_le_sum fun m hm ↦
          vonMangoldt_le_ub (lt_trans (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hm).2) (by omega))
      have hnat : ((∑ m ∈ Finset.Ioc 0 n, vmUb m : ℕ) : ℝ) ≤ 109861 * (n : ℝ) := by
        exact_mod_cast sum_vmUb_le_small (by omega) h1
      nlinarith [log_three_ge, Nat.cast_nonneg (α := ℝ) n]
    · by_cases h2 : n ≤ 22026
      · exact psi_le_log_three_sylvester (by omega) h2
      · have hexp10 : Real.exp 10 ≤ (n : ℝ) := by
          have h := exp_nat_le_pow (k := 10); norm_num at h
          have : (22027 : ℝ) ≤ n := by exact_mod_cast (by omega : 22027 ≤ n)
          linarith
        nlinarith [psi_le_106_mul hexp10, log_three_ge, Nat.cast_nonneg (α := ℝ) n]

end ExplicitPrimeBounds

namespace Nat

/-- **Hanson's upper bound** (Hanson 1972): for every natural number $n \in \mathbb{N}$,
$\mathrm{lcm}(1, \dots, n) \le 3^n$. -/
theorem lcmUpto_le_three_pow (n : ℕ) : Nat.lcmUpto n ≤ 3 ^ n := by
  have hpsi := ExplicitPrimeBounds.psi_nat_le_log_three n
  rw [Chebyshev.psi_eq_log_lcmUpto, mul_comm, ← Real.log_pow] at hpsi
  have hle : (Nat.lcmUpto n : ℝ) ≤ (3 : ℝ) ^ n := by
    have h := Real.exp_le_exp.mpr hpsi
    rwa [Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos n), Real.exp_log (by positivity)] at h
  exact_mod_cast hle

end Nat

namespace Chebyshev

/-- **Hanson's upper bound for $\psi$**: for every real number $x \ge 0$,
$\psi(x) \le (\log 3) x$. -/
theorem psi_le_log_three_mul {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ Real.log 3 * x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  exact (ExplicitPrimeBounds.psi_nat_le_log_three ⌊x⌋₊).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (Real.log_nonneg (by norm_num)))

/-- **Hanson's upper bound for $\theta$**: for every real number $x \ge 0$,
$\theta(x) \le (\log 3) x$. -/
theorem theta_le_log_three_mul {x : ℝ} (hx : 0 ≤ x) : Chebyshev.theta x ≤ Real.log 3 * x :=
  (Chebyshev.theta_le_psi x).trans (psi_le_log_three_mul hx)

end Chebyshev

/-! ### 3. Shared Analytic Integral Bounds and Prime-Counting Helpers -/

namespace PaperLib.ExplicitPrimeBounds

/-- Upper bound for `∫ t in a..b, 1 / (log t)^2` using the left-endpoint constant bound
`(log a)⁻¹^2 ≥ (log t)⁻¹^2` and `c ≤ log a`. -/
lemma integral_one_div_log_sq_le_of_le {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hc : 0 < c) (hca : c ≤ Real.log a) :
    ∫ t in a..b, 1 / Real.log t ^ 2 ≤ (b - a) / c ^ 2 := by
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  calc ∫ t in a..b, 1 / Real.log t ^ 2
      ≤ ∫ _ in a..b, 1 / Real.log a ^ 2 :=
        intervalIntegral.integral_mono_on hab
          (Chebyshev.intervalIntegrable_one_div_log_sq ha (lt_of_lt_of_le ha hab))
          intervalIntegrable_const fun t ht ↦
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hlog_pos)
            (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by linarith) ht.1) 2)
    _ = (b - a) / Real.log a ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]
    _ ≤ (b - a) / c ^ 2 :=
        div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hca 2)

/-- Antiderivative upper bound `∫ t in a..b, 1 / (log t)^2 ≤ F(b) - F(a)` for `8200 ≤ a ≤ b`,
where `F(t) = t / (log t)^2 + 3 t / (log t)^3`. -/
lemma integral_one_div_log_sq_le_F {a b : ℝ} (ha : 8200 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.log t ^ 2 ≤
      (b / Real.log b ^ 2 + 3 * b / Real.log b ^ 3) -
      (a / Real.log a ^ 2 + 3 * a / Real.log a ^ 3) := by
  let F : ℝ → ℝ := fun t ↦ t / Real.log t ^ 2 + 3 * t / Real.log t ^ 3
  let g : ℝ → ℝ := fun t ↦ 1 / Real.log t ^ 2 + (Real.log t - 9) / Real.log t ^ 4
  have hlog8200 : (9 : ℝ) ≤ Real.log 8200 := by
    have h := exp_nat_le_pow (k := 9); norm_num at h
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith)
  have hlog_ge : ∀ t : ℝ, a ≤ t → 9 ≤ Real.log t := fun t ht ↦
    hlog8200.trans (Real.log_le_log (by norm_num) (by linarith))
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (g t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlog_ge t ht.1)).ne'
    have hdlog := Real.hasDerivAt_log ht_pos.ne'
    refine (((hasDerivAt_id t).div (hdlog.pow 2) (pow_ne_zero 2 hlog_ne)).add
      (((hasDerivAt_id t).const_mul 3).div (hdlog.pow 3) (pow_ne_zero 3 hlog_ne))).congr_deriv ?_
    simp only [g, id_eq, Pi.pow_apply]; field_simp [ht_pos.ne', hlog_ne]; ring
  have hg_cont : ContinuousOn g (Set.uIcc a b) := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlog_ge t ht.1)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable]
  refine intervalIntegral.integral_mono_on hab
    (Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith))
    hg_cont.intervalIntegrable fun t ht ↦ ?_
  have hnn : 0 ≤ (Real.log t - 9) / Real.log t ^ 4 :=
    div_nonneg (by linarith [hlog_ge t ht.1]) (by positivity)
  simp only [g]; linarith

end PaperLib.ExplicitPrimeBounds

namespace ExplicitPrimeBounds

open PaperLib.ExplicitPrimeBounds

private lemma primeCounting_floor_le_125506_large {x : ℝ} (hx : 25000 ≤ x) :
    ((Nat.floor x).primeCounting : ℝ) ≤ (125506 / 100000 : ℝ) * x / Real.log x := by
  have hx_pos : 0 < x := by linarith
  have habel := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith : 2 ≤ x)
  have hint_all : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ x →
      IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2)) volume a b :=
    fun a b ha hab hbx ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hbx)))
  have hsplit1 : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..8200, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (8200 : ℝ)..25000, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (25000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_all 2 25000 le_rfl (by norm_num) hx) (hint_all 25000 x (by norm_num) hx le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_all 2 8200 le_rfl (by norm_num) (by linarith))
        (hint_all 8200 25000 (by norm_num) (by norm_num) hx)]
  have hI_bd : ∀ (a b C : ℝ), 2 ≤ a → a ≤ b → b ≤ x →
      (∀ t ∈ Set.Icc a b, Chebyshev.theta t ≤ C * t) →
      ∫ t in a..b, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        C * ∫ t in a..b, 1 / Real.log t ^ 2 := fun a b C ha hab hbx hth ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hint_all a b ha hab hbx)
      ((Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)).const_mul C)
      fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    calc Chebyshev.theta t / (t * Real.log t ^ 2)
        ≤ (C * t) / (t * Real.log t ^ 2) := div_le_div_of_nonneg_right (hth t ht) (by positivity)
      _ = C * (1 / Real.log t ^ 2) := by field_simp [ht_pos.ne']
  have he10_le : Real.exp 10 ≤ 25000 := by
    have h := exp_nat_le_pow (k := 10); norm_num at h; linarith
  have hI1 := hI_bd 2 8200 (Real.log 3) le_rfl (by norm_num) (by linarith)
    fun t ht ↦ Chebyshev.theta_le_log_three_mul (by linarith [ht.1])
  have hI2 := hI_bd 8200 25000 (Real.log 3) (by norm_num) (by norm_num) hx
    fun t ht ↦ Chebyshev.theta_le_log_three_mul (by linarith [ht.1])
  have hI3 := hI_bd 25000 x (106 / 100) (by norm_num) hx le_rfl
    fun t ht ↦ (Chebyshev.theta_le_psi t).trans (psi_le_106_mul (he10_le.trans ht.1))
  have hJ1 : ∫ t in (2 : ℝ)..8200, 1 / Real.log t ^ 2 ≤ 230 := by
    have hi := fun (a b : ℝ) (ha : 1 < a) (hb : 1 < b) ↦
      Chebyshev.intervalIntegrable_one_div_log_sq ha hb
    have hs1 : ∫ t in (2 : ℝ)..8200, 1 / Real.log t ^ 2 =
        (∫ t in (2 : ℝ)..20, 1 / Real.log t ^ 2) + (∫ t in (20 : ℝ)..200, 1 / Real.log t ^ 2) +
        (∫ t in (200 : ℝ)..2000, 1 / Real.log t ^ 2) +
        (∫ t in (2000 : ℝ)..8200, 1 / Real.log t ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 2 2000 (by norm_num) (by norm_num))
          (hi 2000 8200 (by norm_num) (by norm_num)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 2 200 (by norm_num) (by norm_num))
          (hi 200 2000 (by norm_num) (by norm_num)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 2 20 (by norm_num) (by norm_num))
          (hi 20 200 (by norm_num) (by norm_num))]
    have d1 := integral_one_div_log_sq_le_of_le (a := 2) (b := 20) (c := 693 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.log_two_gt_d9])
    have d2 := integral_one_div_log_sq_le_of_le (a := 20) (b := 200) (c := 299 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [le_log_d6 (y := 20) (a := 2990000)])
    have d3 := integral_one_div_log_sq_le_of_le (a := 200) (b := 2000) (c := 529 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [le_log_d6 (y := 200) (a := 5290000)])
    have d4 := integral_one_div_log_sq_le_of_le (a := 2000) (b := 8200) (c := 760 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [le_log_d6 (y := 2000) (a := 7600000)])
    linarith
  have hJ2 := integral_one_div_log_sq_le_F (a := 8200) (b := 25000) le_rfl (by norm_num)
  have hJ3 := integral_one_div_log_sq_le_F (a := 25000) (b := x) (by norm_num) hx
  have hl8200_le : Real.log (8200 : ℝ) ≤ 902 / 100 := by
    linarith [log_le_d6 (y := 8200) (a := 9020000)]
  have hl25000_ge : (1012 / 100 : ℝ) ≤ Real.log 25000 := by
    linarith [le_log_d6 (y := 25000) (a := 10120000)]
  have hl25000_le : Real.log (25000 : ℝ) ≤ 1013 / 100 := by
    linarith [log_le_d6 (y := 25000) (a := 10130000)]
  have hF_mono : ∀ (t u v : ℝ), 0 ≤ t → 0 < u → u ≤ v →
      t / v ^ 2 + 3 * t / v ^ 3 ≤ t / u ^ 2 + 3 * t / u ^ 3 := fun t u v ht hu huv ↦
    add_le_add (div_le_div_of_nonneg_left ht (pow_pos hu 2) (pow_le_pow_left₀ hu.le huv 2))
      (div_le_div_of_nonneg_left (by linarith) (pow_pos hu 3) (pow_le_pow_left₀ hu.le huv 3))
  have hF8200_ge : (134 : ℝ) ≤ 8200 / Real.log 8200 ^ 2 + 3 * 8200 / Real.log 8200 ^ 3 := by
    linarith [hF_mono 8200 (Real.log 8200) (902 / 100) (by norm_num)
      (Real.log_pos (by norm_num)) hl8200_le]
  have hF25000_le : (25000 : ℝ) / Real.log 25000 ^ 2 + 3 * 25000 / Real.log 25000 ^ 3 ≤ 317 := by
    linarith [hF_mono 25000 (1012 / 100) (Real.log 25000) (by norm_num) (by norm_num) hl25000_ge]
  have hF25000_ge : (315 : ℝ) ≤ 25000 / Real.log 25000 ^ 2 + 3 * 25000 / Real.log 25000 ^ 3 := by
    linarith [hF_mono 25000 (Real.log 25000) (1013 / 100) (by norm_num) (by linarith) hl25000_le]
  have hlogx_ge : (1012 / 100 : ℝ) ≤ Real.log x :=
    hl25000_ge.trans (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hconst_ub :
      Real.log 3 * (230 + (25000 / Real.log 25000 ^ 2 + 3 * 25000 / Real.log 25000 ^ 3) -
          (8200 / Real.log 8200 ^ 2 + 3 * 8200 / Real.log 8200 ^ 3)) -
        (106 / 100 : ℝ) * (25000 / Real.log 25000 ^ 2 + 3 * 25000 / Real.log 25000 ^ 3) ≤
      121 := by nlinarith [log_three_le, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hth_x : Chebyshev.theta x / Real.log x ≤ (106 / 100 : ℝ) * x / Real.log x :=
    div_le_div_of_nonneg_right
      ((Chebyshev.theta_le_psi x).trans (psi_le_106_mul (he10_le.trans hx))) hlogx_pos.le
  have hpi_le : ((Nat.floor x).primeCounting : ℝ) ≤
      (106 / 100 : ℝ) * (x / Real.log x + x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3) + 121 := by
    have h3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hm1 := mul_le_mul_of_nonneg_left hJ1 h3_nn
    have hm2 := mul_le_mul_of_nonneg_left hJ2 h3_nn
    have hm3 := mul_le_mul_of_nonneg_left hJ3 (by norm_num : (0 : ℝ) ≤ 106 / 100)
    have hlin : (106 / 100 : ℝ) * x / Real.log x +
        (106 / 100 : ℝ) * (x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3) =
        (106 / 100 : ℝ) * (x / Real.log x + x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3) := by ring
    linarith
  have hlogx_div : Real.log x / x ≤ (1013 / 100 : ℝ) / 25000 := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hx_pos (by norm_num : (0 : ℝ) < 25000))
    rw [Real.log_div hx_pos.ne' (by norm_num)] at hsub
    rw [div_le_div_iff₀ hx_pos (by norm_num)]; nlinarith
  have hinv1 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hlogx_ge
  have hinv2 := div_le_div_of_nonneg_left (a := (3 : ℝ)) (by norm_num) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) hlogx_ge 2)
  have hfactor :
      (106 / 100 : ℝ) * (x / Real.log x + x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3) + 121 =
      (x / Real.log x) * ((106 / 100 : ℝ) * (1 + 1 / Real.log x + 3 / Real.log x ^ 2) +
        121 * (Real.log x / x)) := by field_simp [hx_pos.ne', hlogx_pos.ne']
  have hfinal := mul_le_mul_of_nonneg_left
    (show (106 / 100 : ℝ) * (1 + 1 / Real.log x + 3 / Real.log x ^ 2) +
        121 * (Real.log x / x) ≤ 125506 / 100000 by linarith)
    (div_nonneg hx_pos.le hlogx_pos.le)
  linarith [show (x / Real.log x) * (125506 / 100000 : ℝ) =
    (125506 / 100000 : ℝ) * x / Real.log x by ring]

/-! #### Regime `3 ≤ x < 25000`: Certified finite upper bound on `π` -/

private lemma div_log_le_div_log {a x : ℝ} (ha : 3 ≤ a) (hax : a ≤ x) :
    a / Real.log a ≤ x / Real.log x := by
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  have hloga_gt1 : 1 < Real.log a :=
    (Real.lt_log_iff_exp_lt ha_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogx_pos : 0 < Real.log x :=
    lt_trans zero_lt_one (hloga_gt1.trans_le (Real.log_le_log ha_pos hax))
  rw [div_le_div_iff₀ (by linarith) hlogx_pos]
  have hsub := Real.log_le_sub_one_of_pos (div_pos hx_pos ha_pos)
  rw [Real.log_div hx_pos.ne' ha_pos.ne'] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub ha_pos.le
  rw [show a * (x / a - 1) = x - a by field_simp [ha_pos.ne']] at hmul
  nlinarith

end ExplicitPrimeBounds

namespace PaperLib.ExplicitPrimeBounds

/-- Primes in `[11, 157]` used to build the trial-division primorial sieve `primorial11to157`. -/
@[expose] def primes11to157 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

/-- Product of all primes in `[11, 157]`. -/
@[expose] def primorial11to157 : ℕ :=
  168453176160559499241122700418817829581226526894714178202047

/-- Verification that `primorial11to157` equals `primes11to157.prod`. -/
lemma primorial11to157_eq : primorial11to157 = primes11to157.prod := by decide

/-- Sieve prime-candidate predicate using trial division by primes `≤ 11` up to `157`, and
coprimality with `210` and `primorial11to157` above `157`. -/
@[expose] def isPrimeCand (n : ℕ) : Bool :=
  if n ≤ 157 then
    decide (2 ≤ n) && (n == 2 || n % 2 != 0) && (n == 3 || n % 3 != 0) &&
    (n == 5 || n % 5 != 0) && (n == 7 || n % 7 != 0) && (n == 11 || n % 11 != 0)
  else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && Nat.gcd n primorial11to157 == 1

/-- Every prime satisfies `isPrimeCand p = true`. -/
lemma isPrimeCand_of_prime {p : ℕ} (hp : p.Prime) : isPrimeCand p = true := by
  have hne : ∀ d : ℕ, 1 < d → p = d ∨ p % d ≠ 0 := fun d hd ↦ by
    by_cases hpd : p = d
    · exact Or.inl hpd
    · exact Or.inr fun h ↦ by
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  unfold isPrimeCand; split_ifs with h157
  · have h2 : p = 2 ∨ p % 2 = 1 := by rcases hne 2 (by decide) with h | h <;> omega
    simp [hp.two_le, h2, hne 3 (by decide), hne 5 (by decide), hne 7 (by decide),
      hne 11 (by decide)]
  · have hmod : ∀ d : ℕ, 1 < d → d ≤ 157 → p % d ≠ 0 := fun d hd1 hd2 h0 ↦ by
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have h2 : p % 2 = 1 := by have := hmod 2 (by decide) (by decide); omega
    have hcop : Nat.Coprime p primorial11to157 := by
      rw [primorial11to157_eq]
      have hlist : ∀ l : List ℕ, (∀ q ∈ l, 0 < q ∧ q ≤ 157) → Nat.Coprime p l.prod := fun l ↦ by
        induction l with
        | nil => intro _; exact Nat.coprime_one_right p
        | cons q qs ih =>
          intro hq; rw [List.prod_cons]; have hq1 := hq q (by simp)
          exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq1.1 (by omega))).mul_right
            (ih fun r hr ↦ hq r (by simp [hr]))
      exact hlist primes11to157 (by decide)
    simp [h2, hmod 3 (by decide) (by decide), hmod 5 (by decide) (by decide),
      hmod 7 (by decide) (by decide), hcop.gcd_eq_one]

/-- Indicator `1` if `isPrimeCand n` and `0` otherwise. -/
@[expose] def piBit (n : ℕ) : ℕ := if isPrimeCand n then 1 else 0

/-- Sieved upper-bound prime-counting function `∑ m ≤ n, piBit m`. -/
@[expose] def piCnt (n : ℕ) : ℕ := ∑ m ∈ Finset.range (n + 1), piBit m

/-- Soundness of `piCnt`: `n.primeCounting ≤ piCnt n`. -/
lemma primeCounting_le_piCnt (n : ℕ) : n.primeCounting ≤ piCnt n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, piCnt,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_le_sum fun m _ ↦ ?_; simp only [piBit]; split_ifs with hp hc
  · exact le_rfl
  · exact absurd (isPrimeCand_of_prime hp) (by simp [hc])
  · exact Nat.zero_le 1
  · exact le_rfl

/-- Wheel-modulo-30 coprime residues in `Finset.range 30`. -/
@[expose] def offsets30 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

/-- Sum of `piBit` over the eight wheel-modulo-30 offsets in block `[30k, 30k + 30)`. -/
@[expose] def blk30 (k : ℕ) : ℕ :=
  let b := 30 * k
  piBit (b + 1) + piBit (b + 7) + piBit (b + 11) + piBit (b + 13) +
  piBit (b + 17) + piBit (b + 19) + piBit (b + 23) + piBit (b + 29)

/-- Block sum `∑ j < 30, piBit (30 * k + j)` is at most `blk30 k` for `6 ≤ k` (`180 > 157`). -/
lemma sum_block30_le {k : ℕ} (hk : 6 ≤ k) :
    ∑ j ∈ Finset.range 30, piBit (30 * k + j) ≤ blk30 k := by
  have hzero : ∀ j ∈ Finset.range 30, j ∉ offsets30 → piBit (30 * k + j) = 0 := by
    intro j hj hnot
    have hdiv : j % 2 = 0 ∨ j % 3 = 0 ∨ j % 5 = 0 :=
      (by decide : ∀ r < 30, r ∉ offsets30 → r % 2 = 0 ∨ r % 3 = 0 ∨ r % 5 = 0)
        j (Finset.mem_range.mp hj) hnot
    have hf : isPrimeCand (30 * k + j) = false := by
      unfold isPrimeCand; rw [ite_eq_right_iff.mpr (by omega)]
      rcases hdiv with h2 | h3 | h5
      · simp [show (30 * k + j) % 2 = 0 by omega]
      · simp [show (30 * k + j) % 3 = 0 by omega]
      · simp [show (30 * k + j) % 5 = 0 by omega]
    simp [piBit, hf]
  rw [← Finset.sum_subset (by decide : offsets30 ⊆ Finset.range 30) hzero]
  have hsum : ∑ j ∈ offsets30, piBit (30 * k + j) = blk30 k := by
    simp only [offsets30, blk30]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; omega
  omega

/-- Base value `piCnt 2 = 1`. -/
lemma piCnt_two : piCnt 2 = 1 := by decide

/-- Addition identity `piCnt (a + b) = piCnt a + ∑ j < b, piBit (a + 1 + j)`. -/
lemma piCnt_add (a b : ℕ) :
    piCnt (a + b) = piCnt a + ∑ j ∈ Finset.range b, piBit (a + 1 + j) := by
  simp only [piCnt, show a + b + 1 = (a + 1) + b by omega, Finset.sum_range_add]

end PaperLib.ExplicitPrimeBounds

namespace ExplicitPrimeBounds

open PaperLib.ExplicitPrimeBounds

private def piPtOk (n acc : ℕ) : Bool := n == 113 || decide (acc * logUb100k n ≤ 125506 * n)

private def piBlkOk (k acc : ℕ) : Bool := decide (acc * logUb100k (30 * k) ≤ 125506 * (30 * k))

private lemma piPt0 : chkBin piBit piPtOk 9 199 3 1 = some 46 := by decide

private lemma piPt1 : chkBin piBit piPtOk 9 199 202 46 = some 78 := by decide

private lemma piPt2 : chkBin piBit piPtOk 9 199 401 78 = some 109 := by decide

private lemma piBlk0 : chkBin blk30 piBlkOk 9 204 20 109 = some 867 := by decide

private lemma piBlk1 : chkBin blk30 piBlkOk 9 204 224 867 = some 1530 := by decide

private lemma piBlk2 : chkBin blk30 piBlkOk 9 204 428 1530 = some 2156 := by decide

private lemma piBlk3 : chkBin blk30 piBlkOk 9 202 632 2156 = some 2763 := by decide

private lemma primeCounting_113_le : ((113 : ℕ).primeCounting : ℝ) ≤
    (125506 / 100000 : ℝ) * 113 / Real.log 113 := by
  have hpi : (113 : ℕ).primeCounting ≤ 30 := by
    have h1 := primeCounting_le_piCnt 113
    have h3 := (chkBin_sound _ _ _ _ _ (by decide : chkBin piBit piPtOk 9 111 3 1 = some 30)).1
    have hadd := piCnt_add 2 111; rw [piCnt_two] at hadd; norm_num at hadd; omega
  have hlog : Real.log (113 : ℝ) ≤ 4727392 / 1000000 := log_le_d6 (y := 113) (a := 4727392)
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  calc ((113 : ℕ).primeCounting : ℝ) * Real.log 113
      ≤ 30 * (4727392 / 1000000 : ℝ) :=
        mul_le_mul (by exact_mod_cast hpi) hlog (Real.log_pos (by norm_num)).le (by norm_num)
    _ ≤ (125506 / 100000 : ℝ) * 113 := by norm_num

private lemma primeCounting_le_of_nat_cert {n a : ℕ} (ha3 : 3 ≤ a)
    (hcert : piCnt n * logUb100k a ≤ 125506 * a) :
    (n.primeCounting : ℝ) ≤ (125506 / 100000 : ℝ) * a / Real.log a := by
  have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  rw [le_div_iff₀ hlog_pos]
  have hpi : (n.primeCounting : ℝ) ≤ piCnt n := by exact_mod_cast primeCounting_le_piCnt n
  have h1 := mul_le_mul hpi (log_le_logUb100k (by omega : 1 ≤ a)) hlog_pos.le (Nat.cast_nonneg _)
  have hcertR : (piCnt n : ℝ) * (logUb100k a : ℝ) ≤ 125506 * (a : ℝ) := by exact_mod_cast hcert
  linarith

private lemma primeCounting_floor_le_125506_mid {x : ℝ} (hx3 : 3 ≤ x) (hx25 : x < 25000) :
    ((Nat.floor x).primeCounting : ℝ) ≤ (125506 / 100000 : ℝ) * x / Real.log x := by
  set n := Nat.floor x; have hn3 : 3 ≤ n := Nat.le_floor hx3
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn25 : n < 25000 := by exact_mod_cast lt_of_le_of_lt hn_le_x hx25
  have hp01 := checkAcc_concat (chkBin_sound _ _ _ _ _ piPt0) (chkBin_sound _ _ _ _ _ piPt1)
  have hp02 := checkAcc_concat hp01 (chkBin_sound _ _ _ _ _ piPt2)
  have hpi599 : piCnt 599 = 109 := by
    have hs := piCnt_add 2 597; have hsum := hp02.1
    rw [piCnt_two] at hs; norm_num at hs hsum; omega
  have hmul_div : ∀ a : ℝ, 3 ≤ a → a ≤ x →
      (125506 / 100000 : ℝ) * a / Real.log a ≤ (125506 / 100000 : ℝ) * x / Real.log x :=
    fun a ha hax ↦ by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_log_le_div_log ha hax) (by norm_num)
  by_cases h600 : n < 600
  · refine le_trans ?_ (hmul_div (n : ℝ) (by exact_mod_cast hn3) hn_le_x)
    by_cases h113 : n = 113
    · rw [h113]; exact primeCounting_113_le
    · refine primeCounting_le_of_nat_cert hn3 ?_
      have hok := hp02.2 (n - 3) (by omega)
      simp only [piPtOk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        show 3 + (n - 3) = n by omega, show n - 3 + 1 = n - 2 by omega] at hok
      have hs := piCnt_add 2 (n - 2); rw [piCnt_two, show 2 + (n - 2) = n by omega] at hs
      rw [hs]; exact hok.resolve_left h113
  · set k := n / 30; have hk20 : 20 ≤ k := by omega
    have ha_le_x : ((30 * k : ℕ) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast Nat.mul_div_le n 30) hn_le_x
    have hpi_mono : (n.primeCounting : ℝ) ≤ ((30 * k + 29).primeCounting : ℝ) := by
      exact_mod_cast Nat.monotone_primeCounting (by omega : n ≤ 30 * k + 29)
    refine hpi_mono.trans (le_trans ?_
      (hmul_div ((30 * k : ℕ) : ℝ) (by exact_mod_cast (by omega : 3 ≤ 30 * k)) ha_le_x))
    refine primeCounting_le_of_nat_cert (by omega) ?_
    have hblock_le : ∀ d : ℕ,
        piCnt (30 * (20 + d) + 29) ≤ 109 + ∑ j ∈ Finset.range (d + 1), blk30 (20 + j) := by
      intro d; induction d with
      | zero =>
        have hs := piCnt_add 599 30; rw [hpi599, show 599 + 30 = 30 * 20 + 29 by norm_num] at hs
        have hb := sum_block30_le (k := 20) (by omega)
        have hsh : ∑ j ∈ Finset.range 30, piBit (599 + 1 + j) =
            ∑ j ∈ Finset.range 30, piBit (30 * 20 + j) := Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [zero_add, Finset.sum_range_one, add_zero]; omega
      | succ r ih =>
        have hs := piCnt_add (30 * (20 + r) + 29) 30
        rw [show 30 * (20 + r) + 29 + 30 = 30 * (20 + (r + 1)) + 29 by omega] at hs
        have hb := sum_block30_le (k := 20 + (r + 1)) (by omega)
        have hsh : ∑ j ∈ Finset.range 30, piBit (30 * (20 + r) + 29 + 1 + j) =
            ∑ j ∈ Finset.range 30, piBit (30 * (20 + (r + 1)) + j) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [Finset.sum_range_succ]; omega
    have hb01 := checkAcc_concat (chkBin_sound _ _ _ _ _ piBlk0) (chkBin_sound _ _ _ _ _ piBlk1)
    have hb02 := checkAcc_concat hb01 (chkBin_sound _ _ _ _ _ piBlk2)
    have hb03 := checkAcc_concat hb02 (chkBin_sound _ _ _ _ _ piBlk3)
    have hok := hb03.2 (k - 20) (by omega)
    simp only [piBlkOk, decide_eq_true_eq, show 20 + (k - 20) = k by omega] at hok
    have hbk := hblock_le (k - 20); rw [show 20 + (k - 20) = k by omega] at hbk
    exact (Nat.mul_le_mul_right _ hbk).trans hok

end ExplicitPrimeBounds

namespace Nat

/-- **Rosser–Schoenfeld prime-counting upper bound**: for every real number $x > 1$,
$\pi(\lfloor x \rfloor_+) \le \frac{125506}{100000} \frac{x}{\log x}$. -/
theorem primeCounting_floor_le_125506_mul_div_log {x : ℝ} (hx : 1 < x) :
    ((Nat.floor x).primeCounting : ℝ) ≤ (125506 / 100000 : ℝ) * x / Real.log x := by
  by_cases hx3 : x < 3
  · have hfl : Nat.floor x ≤ 2 := by
      have hlt : Nat.floor x < 3 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hx3)
      omega
    have hpi : (Nat.floor x).primeCounting ≤ 1 :=
      (Nat.monotone_primeCounting hfl).trans (by decide : (2 : ℕ).primeCounting ≤ 1)
    have hdiv : Real.exp 1 ≤ x / Real.log x := by
      rw [le_div_iff₀ (Real.log_pos hx)]
      have h := mul_le_mul_of_nonneg_right
        (PaperLib.ExplicitPrimeBounds.log_le_div_exp_one (by linarith : 0 < x)) (Real.exp_pos 1).le
      rwa [div_mul_cancel₀ _ (Real.exp_pos 1).ne', mul_comm] at h
    have h1 : ((Nat.floor x).primeCounting : ℝ) ≤ 1 := by exact_mod_cast hpi
    have hmul : (125506 / 100000 : ℝ) * Real.exp 1 ≤ (125506 / 100000 : ℝ) * x / Real.log x := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
    linarith [Real.exp_one_gt_d9]
  · by_cases hx25 : x < 25000
    · exact ExplicitPrimeBounds.primeCounting_floor_le_125506_mid (by linarith) hx25
    · exact ExplicitPrimeBounds.primeCounting_floor_le_125506_large (by linarith)

/-- **Integer Rosser–Schoenfeld prime-counting upper bound**: for every natural number $n \ge 2$,
$\pi(n) \le \frac{125506}{100000} \frac{n}{\log n}$. -/
theorem primeCounting_le_125506_mul_div_log {n : ℕ} (hn : 2 ≤ n) :
    (n.primeCounting : ℝ) ≤ (125506 / 100000 : ℝ) * n / Real.log n := by
  simpa only [Nat.floor_natCast] using
    primeCounting_floor_le_125506_mul_div_log (x := (n : ℝ)) (by exact_mod_cast (by omega : 1 < n))

/-- **Rounded Rosser–Schoenfeld prime-counting upper bound**: for every real number $x > 1$,
$\pi(\lfloor x \rfloor_+) \le \frac{125507}{100000} \frac{x}{\log x}$. -/
theorem primeCounting_floor_le_125507_mul_div_log {x : ℝ} (hx : 1 < x) :
    ((Nat.floor x).primeCounting : ℝ) ≤ (125507 / 100000 : ℝ) * x / Real.log x := by
  refine (primeCounting_floor_le_125506_mul_div_log hx).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) (Real.log_pos hx).le

/-! ### 4. Rosser–Schoenfeld $n$-th Prime Upper Bound & Robin Combination (Delegated) -/

/-- **Unconditional (under standard Lean axioms) Rosser–Schoenfeld $n$-th prime upper bound**: for
every natural number $n \ge 6$, $p_{n - 1} \le n(\log n + \log \log n)$.
Delegates to the canonical bound in
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobinBounds`. -/
theorem rosserSchoenfeldNthPrimeUpperBound_proved : Nat.RosserSchoenfeldNthPrimeUpperBound :=
  Nat.rosserSchoenfeldNthPrimeUpperBound

/-- **Unconditional (under standard Lean axioms) one-indexed $n$-th prime upper bound**: for every
$n \ge 6$, $p_{n - 1} \le n(\log n + \log \log n)$.
Delegates to the canonical bound in
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobinBounds`. -/
theorem nth_prime_sub_one_le_mul_log_add_log_log_proved {n : ℕ} (hn : 6 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ n * (Real.log n + Real.log (Real.log n)) :=
  Nat.nth_prime_sub_one_le_mul_log_add_log_log hn

/-- **Unconditional (under standard Lean axioms) Rosser–Schoenfeld and Robin combined bound**: for
every $b \in \mathbb{N}$ with $6 \le \omega(b)$,
$p_{\omega(b) - 1} \le \frac{157681}{100000} \log b$.
Delegates to the canonical bound in
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobinBounds`. -/
theorem nth_prime_cardDistinctFactors_sub_one_le_mul_log_proved {b : ℕ}
    (hb : 6 ≤ ArithmeticFunction.cardDistinctFactors b) :
    (Nat.nth Nat.Prime (ArithmeticFunction.cardDistinctFactors b - 1) : ℝ) ≤
      (157681 / 100000 : ℝ) * Real.log b :=
  Nat.nth_prime_cardDistinctFactors_sub_one_le_mul_log hb

end Nat

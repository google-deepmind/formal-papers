module

public import PaperLib.NumberTheory.Sieve.CoprimeMatching.Basic
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev-30 Prime Bounds and Prime-Interval Coprime Partner Bounds

This module establishes elementary Chebyshev-30 bounds on the Chebyshev functions $\psi$ and
$\vartheta$, derives an explicit prime-counting upper bound via Abel summation, verifies the
coprime-interval degree threshold on $[300, 6000)$ via a prime-count lookup table, and proves the
coprime-interval threshold `Nat.le_card_filter_coprimeIntervalLB_of_prime_interval` in the
prime-interval regimes:
* `m = 0`, `m = 1` (via Bertrand's postulate);
* `300 ≤ n < 6000` and `m < n / 16`;
* `6000 ≤ n`, `m < n / 33`, and `Real.log (2 * n) ≤ 56 ∨ (m : ℝ) ≤ (165 / 100) * n / log (2 * n)`.

## Main declarations

- `Chebyshev.psi_ge_chebyshev30`: `(92129 / 100000 : ℝ) * x - 4 * Real.log x ≤ Chebyshev.psi x`
  for `30 ≤ x`.
- `Chebyshev.theta_le_chebyshev30`:
  `Chebyshev.theta x ≤ (1106 / 1000 : ℝ) * x + 4 * (Real.log (x + 2)) ^ 2` for `0 ≤ x`.
- `Nat.primeCounting_le_chebyshev30`: explicit Abel-summation upper bound on `n.primeCounting` for
  `404 ≤ n`.
- `Nat.le_card_filter_coprimeIntervalLB_of_prime_interval`: threshold bound in the prime-interval
  regimes.

## References

* Holly Carter, N. Bradley Fox, *Odd Prime Graph Labelings*, arXiv:2208.08488 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Chebyshev

/-! ### 1. Elementary Chebyshev-30 Identity and Bounds on `ψ` and `θ` -/

private lemma chebyshev30_digit_bounds (k : ℕ) :
    k / 2 + k / 3 + k / 5 ≤ k + k / 30 ∧
      k + k / 30 ≤ k / 2 + k / 3 + k / 5 + 1 ∧
      (1 ≤ k → k ≤ 5 → k + k / 30 = k / 2 + k / 3 + k / 5 + 1) := by
  set q := k / 30
  set r := k % 30
  have hqr : 30 * q + r = k := by
    have := Nat.div_add_mod k 30
    omega
  have hr : r < 30 := Nat.mod_lt k (by decide)
  have h2 : k / 2 = 15 * q + r / 2 := by omega
  have h3 : k / 3 = 10 * q + r / 3 := by omega
  have h5 : k / 5 = 6 * q + r / 5 := by omega
  have hfin : ∀ t : Fin 30,
      t.val / 2 + t.val / 3 + t.val / 5 ≤ t.val ∧
        t.val ≤ t.val / 2 + t.val / 3 + t.val / 5 + 1 ∧
        (1 ≤ t.val → t.val ≤ 5 → t.val = t.val / 2 + t.val / 3 + t.val / 5 + 1) := by
    decide
  have hfin_r := hfin ⟨r, hr⟩
  dsimp only at hfin_r
  refine ⟨?_, ?_, fun hk1 hk5 ↦ ?_⟩ <;> omega

private def chebNum (n : ℕ) : ℕ :=
  n.factorial * (n / 30).factorial

private def chebDen (n : ℕ) : ℕ :=
  (n / 2).factorial * (n / 3).factorial * (n / 5).factorial

private lemma chebNum_ne_zero (n : ℕ) : chebNum n ≠ 0 := by
  simp [chebNum, Nat.factorial_ne_zero]

private lemma chebDen_ne_zero (n : ℕ) : chebDen n ≠ 0 := by
  simp [chebDen, Nat.factorial_ne_zero]

private lemma chebNum_dvd_chebDen_mul_lcmUpto (n : ℕ) :
    chebNum n ∣ chebDen n * Nat.lcmUpto n := by
  rw [← Nat.factorization_prime_le_iff_dvd (chebNum_ne_zero n)
    (mul_ne_zero (chebDen_ne_zero n) (Nat.lcmUpto_ne_zero n))]
  intro p hp
  set b := Nat.log p n + 1
  have hlog_le : ∀ a : ℕ, Nat.log p (n / a) < b := fun a ↦
    (Nat.log_mono_right (Nat.div_le_self n a)).trans_lt (Nat.lt_succ_self _)
  have hmul : ∀ u v : ℕ, u ≠ 0 → v ≠ 0 → (u * v).factorization p =
      u.factorization p + v.factorization p := fun u v hu hv ↦ by
    rw [Nat.factorization_mul hu hv, add_apply]
  have hf_ne := Nat.factorial_ne_zero
  unfold chebNum chebDen
  rw [hmul _ _ (hf_ne _) (hf_ne _), hmul _ _ (by positivity) (Nat.lcmUpto_ne_zero n),
    hmul _ _ (by positivity) (hf_ne _), hmul _ _ (hf_ne _) (hf_ne _),
    Nat.factorization_lcmUpto n hp,
    Nat.factorization_factorial hp (n := n) (b := b) (Nat.lt_succ_self _),
    Nat.factorization_factorial hp (n := n / 30) (hlog_le 30),
    Nat.factorization_factorial hp (n := n / 2) (hlog_le 2),
    Nat.factorization_factorial hp (n := n / 3) (hlog_le 3),
    Nat.factorization_factorial hp (n := n / 5) (hlog_le 5)]
  rw [show Nat.log p n = ∑ _i ∈ Finset.Ico 1 b, 1 by simp [b],
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomm : ∀ a : ℕ, (n / a) / p ^ i = (n / p ^ i) / a := fun a ↦ by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [hcomm 30, hcomm 2, hcomm 3, hcomm 5]
  exact (chebyshev30_digit_bounds (n / p ^ i)).2.1

private lemma chebDen_mul_shell_dvd_chebNum (n : ℕ) (_hn : 30 ≤ n) :
    chebDen n * (∏ p ∈ Nat.primesLE n \ Nat.primesLE (n / 6), p) ∣ chebNum n := by
  set S := Nat.primesLE n \ Nat.primesLE (n / 6)
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  have hP_ne : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS_pr p hp).ne_zero
  rw [← Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (chebDen_ne_zero n) hP_ne) (chebNum_ne_zero n)]
  intro p hp
  set b := Nat.log p n + 1
  have hlog_le : ∀ a : ℕ, Nat.log p (n / a) < b := fun a ↦
    (Nat.log_mono_right (Nat.div_le_self n a)).trans_lt (Nat.lt_succ_self _)
  have hmul : ∀ u v : ℕ, u ≠ 0 → v ≠ 0 → (u * v).factorization p =
      u.factorization p + v.factorization p := fun u v hu hv ↦ by
    rw [Nat.factorization_mul hu hv, add_apply]
  have hP_fac : (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
    have hsf : Squarefree (∏ q ∈ S, q) :=
      Finset.squarefree_prod_of_pairwise_isCoprime
        (fun q hq r hr hqr ↦ Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (hS_pr q hq) (hS_pr r hr)).mpr hqr))
        (fun q hq ↦ (hS_pr q hq).squarefree)
    have hpf : (∏ q ∈ S, q).primeFactors = S := Nat.primeFactors_prod hS_pr
    split_ifs with hpS
    · exact Nat.factorization_eq_one_of_squarefree hsf hp (Finset.dvd_prod_of_mem _ hpS)
    · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hpS (hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hdvd, hP_ne⟩)
  have hf_ne := Nat.factorial_ne_zero
  unfold chebNum chebDen
  rw [hmul _ _ (by positivity) hP_ne, hmul _ _ (by positivity) (hf_ne _),
    hmul _ _ (hf_ne _) (hf_ne _), hmul _ _ (hf_ne _) (hf_ne _), hP_fac,
    Nat.factorization_factorial hp (n := n) (b := b) (Nat.lt_succ_self _),
    Nat.factorization_factorial hp (n := n / 30) (hlog_le 30),
    Nat.factorization_factorial hp (n := n / 2) (hlog_le 2),
    Nat.factorization_factorial hp (n := n / 3) (hlog_le 3),
    Nat.factorization_factorial hp (n := n / 5) (hlog_le 5)]
  have hcomm : ∀ i a : ℕ, (n / a) / p ^ i = (n / p ^ i) / a := fun i a ↦ by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  simp_rw [hcomm, ← Finset.sum_add_distrib]
  split_ifs with hpS
  · rcases Finset.mem_sdiff.mp hpS with ⟨hpn, hnot⟩
    have hpn_le : p ≤ n := Nat.le_of_mem_primesLE hpn
    have hpn_gt : n / 6 < p := by
      by_contra hle
      exact hnot (Nat.mem_primesLE.mpr ⟨by omega, hp⟩)
    have h1_mem : 1 ∈ Finset.Ico 1 b := by
      have : 1 ≤ Nat.log p n := Nat.log_pos hp.one_lt hpn_le
      exact Finset.mem_Ico.mpr ⟨le_rfl, by dsimp [b]; omega⟩
    have hq_lo : 1 ≤ n / p := Nat.div_pos hpn_le hp.pos
    have hq_hi : n / p ≤ 5 := by
      have h6p : n < 6 * p := by omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))
    rw [← Finset.add_sum_erase (Finset.Ico 1 b) _ h1_mem,
      ← Finset.add_sum_erase (Finset.Ico 1 b) (fun i ↦ n / p ^ i + (n / p ^ i) / 30) h1_mem]
    have h1 : (n / p ^ 1) / 2 + (n / p ^ 1) / 3 + (n / p ^ 1) / 5 + 1 =
        n / p ^ 1 + (n / p ^ 1) / 30 := by
      rw [pow_one]
      exact ((chebyshev30_digit_bounds (n / p)).2.2 hq_lo hq_hi).symm
    have hrest : ∑ i ∈ (Finset.Ico 1 b).erase 1,
          ((n / p ^ i) / 2 + (n / p ^ i) / 3 + (n / p ^ i) / 5) ≤
        ∑ i ∈ (Finset.Ico 1 b).erase 1, (n / p ^ i + (n / p ^ i) / 30) :=
      Finset.sum_le_sum fun i _ ↦ (chebyshev30_digit_bounds _).1
    omega
  · rw [add_zero]
    exact Finset.sum_le_sum fun i _ ↦ (chebyshev30_digit_bounds _).1

private lemma log_factorial_step_le (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℝ) * Real.log (k + 1) - (k + 1 : ℝ)) - ((k : ℝ) * Real.log k - k) ≤
      Real.log (k + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog : Real.log ((k + 1 : ℝ) / k) ≤ (k + 1 : ℝ) / k - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hk_pos.ne'] at hlog
  have hmul : (k : ℝ) * (Real.log (k + 1) - Real.log k) ≤ (k : ℝ) * ((k + 1 : ℝ) / k - 1) :=
    mul_le_mul_of_nonneg_left hlog hk_pos.le
  have hsimp : (k : ℝ) * ((k + 1 : ℝ) / k - 1) = 1 := by
    field_simp
    ring
  linarith

private lemma log_factorial_step_ge (k : ℕ) (hk : 1 ≤ k) :
    Real.log k ≤
      ((k + 1 : ℝ) * Real.log (k + 1) - (k + 1 : ℝ)) - ((k : ℝ) * Real.log k - k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < k + 1 := by positivity
  have hlog : Real.log ((k : ℝ) / (k + 1)) ≤ (k : ℝ) / (k + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
  have hmul : (k + 1 : ℝ) * (Real.log (k + 1) - Real.log k) ≥
      (k + 1 : ℝ) * (1 - (k : ℝ) / (k + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk1_pos.le
  have hsimp : (k + 1 : ℝ) * (1 - (k : ℝ) / (k + 1)) = 1 := by
    field_simp
    ring
  linarith

private lemma log_factorial_bounds :
    ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * Real.log m - m + 1 ≤ Real.log (m.factorial : ℝ) ∧
        Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m - m + Real.log m + 1
  | 0, hm => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    obtain ⟨ih_lo, ih_hi⟩ := log_factorial_bounds (k + 1) (by omega)
    have hfac : Real.log (((k + 2).factorial : ℕ) : ℝ) =
        Real.log (((k + 1).factorial : ℕ) : ℝ) + Real.log ((k + 2 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), add_comm]
    have hcast1 : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    have hs_le := log_factorial_step_le (k + 1) (by omega)
    have hs_ge := log_factorial_step_ge (k + 1) (by omega)
    rw [hcast1] at hs_le hs_ge
    constructor <;> linarith

private lemma mul_log_sub_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog_a : 0 ≤ Real.log a := Real.log_nonneg ha
  have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
  have h1 : b - a ≤ b * (Real.log b - Real.log a) := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 - a / b ≤ Real.log b - Real.log a)
      hb_pos.le
    have hsimp : b * (1 - a / b) = b - a := by field_simp
    linarith
  have h2 : 0 ≤ (b - a) * Real.log a := mul_nonneg (by linarith) hlog_a
  nlinarith

private lemma mul_log_sub_diff_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hgap : b ≤ a + 1) :
    b * Real.log b - b - (a * Real.log a - a) ≤ Real.log b := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog_b : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog
  have h1 : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have hsimp : a * (b / a - 1) = b - a := by field_simp
    linarith
  have h2 : (b - a) * Real.log b ≤ 1 * Real.log b := mul_le_mul_of_nonneg_right (by linarith) hlog_b
  linarith

private noncomputable def chebC0 : ℝ :=
  7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

private lemma chebC0_bounds :
    (92129 / 100000 : ℝ) < chebC0 ∧ chebC0 < (92130 / 100000 : ℝ) := by
  unfold chebC0
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have h5lo := Real.log_five_gt_d9
  have h5hi := Real.log_five_lt_d9
  constructor <;> linarith

private lemma log_two_mul_three_mul_five :
    Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]

private lemma log_nineHundred_gt_six : (6 : ℝ) < Real.log 900 := by
  have h900 : Real.log 900 = 2 * (Real.log 2 + Real.log 3 + Real.log 5) := by
    rw [show (900 : ℝ) = 30 * 30 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      ← two_mul, log_two_mul_three_mul_five]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private lemma cheb_main_alg (n : ℝ) (hn : 30 ≤ n) :
    (n * Real.log n - n) + (n / 30 * Real.log (n / 30) - n / 30) -
      (n / 2 * Real.log (n / 2) - n / 2) - (n / 3 * Real.log (n / 3) - n / 3) -
      (n / 5 * Real.log (n / 5) - n / 5) = chebC0 * n := by
  have hn_pos : 0 < n := by linarith
  rw [Real.log_div hn_pos.ne' (by norm_num), Real.log_div hn_pos.ne' (by norm_num),
    Real.log_div hn_pos.ne' (by norm_num), Real.log_div hn_pos.ne' (by norm_num),
    log_two_mul_three_mul_five]
  unfold chebC0
  ring

private noncomputable def T30 (n : ℕ) : ℝ :=
  Real.log (chebNum n : ℝ) - Real.log (chebDen n : ℝ)

private lemma T30_bounds {n : ℕ} (hn : 30 ≤ n) :
    chebC0 * (n : ℝ) - 4 * Real.log (n : ℝ) + 5 ≤ T30 n ∧
      T30 n ≤ chebC0 * (n : ℝ) + 5 * Real.log (n : ℝ) := by
  have hnR : (30 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by omega
  have h30 : 1 ≤ n / 30 := Nat.div_pos hn (by decide)
  have h2 : 1 ≤ n / 2 := Nat.div_pos (by omega) (by decide)
  have h3 : 1 ≤ n / 3 := Nat.div_pos (by omega) (by decide)
  have h5 : 1 ≤ n / 5 := Nat.div_pos (by omega) (by decide)
  have hT : T30 n = Real.log (n.factorial : ℝ) + Real.log ((n / 30).factorial : ℝ) -
      Real.log ((n / 2).factorial : ℝ) - Real.log ((n / 3).factorial : ℝ) -
      Real.log ((n / 5).factorial : ℝ) := by
    unfold T30 chebNum chebDen
    have hf_ne : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m ↦
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    rw [Real.log_mul (hf_ne _) (hf_ne _),
      Real.log_mul (mul_ne_zero (hf_ne _) (hf_ne _)) (hf_ne _),
      Real.log_mul (hf_ne _) (hf_ne _)]
    ring
  obtain ⟨hn_lo, hn_hi⟩ := log_factorial_bounds n hn1
  obtain ⟨h30_lo, h30_hi⟩ := log_factorial_bounds (n / 30) h30
  obtain ⟨h2_lo, h2_hi⟩ := log_factorial_bounds (n / 2) h2
  obtain ⟨h3_lo, h3_hi⟩ := log_factorial_bounds (n / 3) h3
  obtain ⟨h5_lo, h5_hi⟩ := log_factorial_bounds (n / 5) h5
  have hcast_le : ∀ a : ℕ, 1 ≤ a → ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / a := fun a ha ↦ by
    rw [le_div_iff₀ (Nat.cast_pos.mpr ha)]
    exact_mod_cast Nat.div_mul_le_self n a
  have hcast_ge : ∀ a : ℕ, 1 ≤ a → (n : ℝ) / a ≤ ((n / a : ℕ) : ℝ) + 1 := fun a ha ↦ by
    rw [div_le_iff₀ (Nat.cast_pos.mpr ha)]
    have hdiv : n ≤ (n / a + 1) * a := by
      have := Nat.lt_div_mul_add (a := n) (b := a) ha
      nlinarith
    exact_mod_cast hdiv
  have hf_le : ∀ a : ℕ, 1 ≤ a → 1 ≤ n / a →
      ((n / a : ℕ) : ℝ) * Real.log (n / a : ℕ) - (n / a : ℕ) ≤
        (n : ℝ) / a * Real.log ((n : ℝ) / a) - (n : ℝ) / a := fun a ha hna ↦
    mul_log_sub_mono (Nat.one_le_cast.mpr hna) (hcast_le a ha)
  have hf_ge : ∀ a : ℕ, 1 ≤ a → 1 ≤ n / a →
      (n : ℝ) / a * Real.log ((n : ℝ) / a) - (n : ℝ) / a - Real.log ((n : ℝ) / a) ≤
        ((n / a : ℕ) : ℝ) * Real.log (n / a : ℕ) - (n / a : ℕ) := fun a ha hna ↦ by
    have := mul_log_sub_diff_le (Nat.one_le_cast.mpr hna) (hcast_le a ha) (hcast_ge a ha)
    linarith
  have hlog30_le : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 30) :=
    Real.log_le_log (Nat.cast_pos.mpr h30) (hcast_le 30 (by decide))
  have hlog2_le : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 2) :=
    Real.log_le_log (Nat.cast_pos.mpr h2) (hcast_le 2 (by decide))
  have hlog3_le : Real.log ((n / 3 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 3) :=
    Real.log_le_log (Nat.cast_pos.mpr h3) (hcast_le 3 (by decide))
  have hlog5_le : Real.log ((n / 5 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 5) :=
    Real.log_le_log (Nat.cast_pos.mpr h5) (hcast_le 5 (by decide))
  have hdiv_logs : Real.log ((n : ℝ) / 30) + Real.log ((n : ℝ) / 2) +
      Real.log ((n : ℝ) / 3) + Real.log ((n : ℝ) / 5) = 4 * Real.log (n : ℝ) - Real.log 900 := by
    rw [Real.log_div hn_pos.ne' (by norm_num), Real.log_div hn_pos.ne' (by norm_num),
      Real.log_div hn_pos.ne' (by norm_num), Real.log_div hn_pos.ne' (by norm_num),
      show (900 : ℝ) = 30 * 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have halg := cheb_main_alg n hnR
  have h900 := log_nineHundred_gt_six
  have hpos_logs : 0 ≤ Real.log ((n : ℝ) / 30) ∧ 0 ≤ Real.log ((n : ℝ) / 2) ∧
      0 ≤ Real.log ((n : ℝ) / 3) ∧ 0 ≤ Real.log ((n : ℝ) / 5) := by
    refine ⟨Real.log_nonneg ?_, Real.log_nonneg ?_, Real.log_nonneg ?_, Real.log_nonneg ?_⟩ <;>
      linarith
  have hlo : chebC0 * (n : ℝ) - 4 * Real.log (n : ℝ) + 5 ≤ T30 n := by
    have h1 := hf_ge 30 (by decide) h30
    have h2' := hf_le 2 (by decide) h2
    have h3' := hf_le 3 (by decide) h3
    have h5' := hf_le 5 (by decide) h5
    linarith
  have hhi : T30 n ≤ chebC0 * (n : ℝ) + 5 * Real.log (n : ℝ) := by
    have h1 := hf_le 30 (by decide) h30
    have h2' := hf_ge 2 (by decide) h2
    have h3' := hf_ge 3 (by decide) h3
    have h5' := hf_ge 5 (by decide) h5
    have hlog_n_pos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    linarith
  exact ⟨hlo, hhi⟩

private lemma T30_le_psi (n : ℕ) : T30 n ≤ Chebyshev.psi n := by
  have hdvd : chebNum n ≤ chebDen n * Nat.lcmUpto n :=
    Nat.le_of_dvd (mul_pos (Nat.pos_of_ne_zero (chebDen_ne_zero n)) (Nat.lcmUpto_pos n))
      (chebNum_dvd_chebDen_mul_lcmUpto n)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (chebNum_ne_zero n)))
    ((Nat.cast_le (α := ℝ)).mpr hdvd)
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (chebDen_ne_zero n))
    (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)), ← Chebyshev.psi_eq_log_lcmUpto] at hlog
  unfold T30
  linarith

private lemma theta_sub_theta_le_T30 {n : ℕ} (hn : 30 ≤ n) :
    Chebyshev.theta n - Chebyshev.theta ((n / 6 : ℕ) : ℝ) ≤ T30 n := by
  set S := Nat.primesLE n \ Nat.primesLE (n / 6)
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  have hP_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hS_pr p hp).pos
  have hdvd : chebDen n * (∏ p ∈ S, p) ≤ chebNum n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (chebNum_ne_zero n)) (chebDen_mul_shell_dvd_chebNum n hn)
  have hlog := Real.log_le_log
    (Nat.cast_pos.mpr (mul_pos (Nat.pos_of_ne_zero (chebDen_ne_zero n)) hP_pos))
    ((Nat.cast_le (α := ℝ)).mpr hdvd)
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (chebDen_ne_zero n))
    (Nat.cast_ne_zero.mpr hP_pos.ne'), Nat.cast_prod,
    Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr (hS_pr p hp).ne_zero)] at hlog
  have hsub : Nat.primesLE (n / 6) ⊆ Nat.primesLE n := by
    intro p hp
    rcases Nat.mem_primesLE.mp hp with ⟨hle, hp'⟩
    exact Nat.mem_primesLE.mpr ⟨le_trans hle (Nat.div_le_self n 6), hp'⟩
  have hth : ∑ p ∈ S, Real.log (p : ℝ) =
      Chebyshev.theta n - Chebyshev.theta ((n / 6 : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log n, Chebyshev.theta_eq_sum_primesLE_log (n / 6),
      Finset.sum_sdiff_eq_sub hsub]
  unfold T30
  linarith

/-- Chebyshev's elementary lower bound on $\psi(x)$: for all $x \ge 30$,
`0.92129 * x - 4 * Real.log x ≤ Chebyshev.psi x`. -/
theorem psi_ge_chebyshev30 {x : ℝ} (hx : 30 ≤ x) :
    (92129 / 100000 : ℝ) * x - 4 * Real.log x ≤ Chebyshev.psi x := by
  set n := ⌊x⌋₊
  have hn : 30 ≤ n := Nat.le_floor hx
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog : Real.log (n : ℝ) ≤ Real.log x :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) hnx
  have hpsi : T30 n ≤ Chebyshev.psi x := by
    refine (T30_le_psi n).trans ?_
    rw [← Chebyshev.psi_eq_psi_coe_floor x]
  have hT := (T30_bounds hn).1
  have hc0 := chebC0_bounds.1
  nlinarith

private lemma theta_le_chebyshev30_nat :
    ∀ n : ℕ, Chebyshev.theta n ≤ (1106 / 1000 : ℝ) * n + 4 * (Real.log (n + 2 : ℝ)) ^ 2 := by
  intro n
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  by_cases hn2 : n < 2
  · rw [Chebyshev.theta_eq_zero_of_lt_two (by exact_mod_cast hn2)]
    positivity
  · by_cases hn30 : n < 30
    · have h4 : Chebyshev.theta n ≤ Real.log 4 * (n : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
      have hlog4 : Real.log 4 < (13863 / 10000 : ℝ) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), ← two_mul]
        linarith [Real.log_two_lt_d9]
      by_cases hn28 : n < 28
      · have hlog_n2 : (1386 / 1000 : ℝ) ≤ Real.log (n + 2 : ℝ) := by
          have h4le : Real.log 4 ≤ Real.log (n + 2 : ℝ) := by
            refine Real.log_le_log (by norm_num) ?_
            exact_mod_cast (by omega : 4 ≤ n + 2)
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            ← two_mul] at h4le
          linarith [Real.log_two_gt_d9]
        have hsq : (1386 / 1000 : ℝ) ^ 2 ≤ (Real.log (n + 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hlog_n2 2
        have hnR : (n : ℝ) ≤ 27 := by exact_mod_cast (by omega : n ≤ 27)
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith only [h4, hlog4, hsq, hnR, hn0]
      · have hn_ge : 28 ≤ n := by omega
        have hlog_n2 : (329 / 100 : ℝ) ≤ Real.log (n + 2 : ℝ) := by
          have h27le : Real.log 27 ≤ Real.log (n + 2 : ℝ) := by
            refine Real.log_le_log (by norm_num) ?_
            exact_mod_cast (by omega : 27 ≤ n + 2)
          rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow] at h27le
          push_cast at h27le
          linarith [Real.log_three_gt_d9]
        have hsq : (329 / 100 : ℝ) ^ 2 ≤ (Real.log (n + 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hlog_n2 2
        have hnR : (n : ℝ) ≤ 29 := by exact_mod_cast (by omega : n ≤ 29)
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith only [h4, hlog4, hsq, hnR, hn0]
    · have hn : 30 ≤ n := by omega
      have hdiv_lt : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
      have hih := ih (n / 6) hdiv_lt
      have hstep := theta_sub_theta_le_T30 hn
      have hT := (T30_bounds hn).2
      have hc0 := chebC0_bounds.2
      have hdiv_cast : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self n 6
      have hratio : 4 * ((n / 6 : ℕ) : ℝ) + 8 ≤ (n : ℝ) + 2 := by
        have : (30 : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      have hgap : (1386 / 1000 : ℝ) ≤
          Real.log (n + 2 : ℝ) - Real.log ((n / 6 : ℕ) + 2 : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have h4le : Real.log 4 ≤ Real.log ((n + 2 : ℝ) / ((n / 6 : ℕ) + 2 : ℝ)) := by
          refine Real.log_le_log (by norm_num) ?_
          rw [le_div_iff₀ (by positivity)]
          linarith
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          ← two_mul] at h4le
        linarith [Real.log_two_gt_d9]
      have hsum_ge : Real.log (n : ℝ) ≤
          Real.log (n + 2 : ℝ) + Real.log ((n / 6 : ℕ) + 2 : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ Real.log (n + 2 : ℝ) :=
          Real.log_le_log (by positivity) (by linarith)
        have h2 : 0 ≤ Real.log ((n / 6 : ℕ) + 2 : ℝ) := Real.log_nonneg (by linarith)
        linarith
      have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact this)
      have hsq_diff : 5 * Real.log (n : ℝ) ≤
          4 * ((Real.log (n + 2 : ℝ)) ^ 2 - (Real.log ((n / 6 : ℕ) + 2 : ℝ)) ^ 2) := by
        have hfac : (Real.log (n + 2 : ℝ)) ^ 2 - (Real.log ((n / 6 : ℕ) + 2 : ℝ)) ^ 2 =
            (Real.log (n + 2 : ℝ) + Real.log ((n / 6 : ℕ) + 2 : ℝ)) *
              (Real.log (n + 2 : ℝ) - Real.log ((n / 6 : ℕ) + 2 : ℝ)) := by ring
        rw [hfac]
        nlinarith only [hgap, hsum_ge, hlog_n_nn]
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith only [hih, hstep, hT, hc0, hdiv_cast, hsq_diff, hn_nn]

/-- Chebyshev's elementary upper bound on $\vartheta(x)$: for all $x \ge 0$,
`Chebyshev.theta x ≤ (1106 / 1000 : ℝ) * x + 4 * (Real.log (x + 2)) ^ 2`. -/
theorem theta_le_chebyshev30 {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ (1106 / 1000 : ℝ) * x + 4 * (Real.log (x + 2)) ^ 2 := by
  rw [Chebyshev.theta_eq_theta_coe_floor x]
  have h1 := theta_le_chebyshev30_nat ⌊x⌋₊
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hfl0 : (0 : ℝ) ≤ ⌊x⌋₊ := Nat.cast_nonneg _
  have hlog : Real.log ((⌊x⌋₊ : ℝ) + 2) ≤ Real.log (x + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log ((⌊x⌋₊ : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hsq : (Real.log ((⌊x⌋₊ : ℝ) + 2)) ^ 2 ≤ (Real.log (x + 2)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog 2
  linarith

end Chebyshev

namespace Nat

/-! ### 2. Explicit Abel-Summation Upper Bound on `Nat.primeCounting` -/

private lemma exp_six_lt_404 : Real.exp 6 < (404 : ℝ) := by
  have he : Real.exp 1 < (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
  calc
    (Real.exp 1) ^ 6 < (27183 / 10000 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    _ < 404 := by norm_num

private lemma six_lt_log_of_le {t : ℝ} (ht : 404 ≤ t) : (6 : ℝ) < Real.log t := by
  rw [← Real.log_exp 6]
  exact Real.log_lt_log (Real.exp_pos 6) (lt_of_lt_of_le exp_six_lt_404 ht)

private lemma intervalIntegrable_theta_sub {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume a b := by
  have h1 := (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set
    (Set.Icc_subset_Icc_left ha)
  exact MeasureTheory.IntegrableOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])

private noncomputable def abelUpperAux (t : ℝ) : ℝ :=
  (1106 / 1000 : ℝ) * (t / Real.log t ^ 2 + 4 * t / Real.log t ^ 3) + 41 / 10 * Real.log t

private lemma hasDerivAt_abelUpperAux {t : ℝ} (ht : 404 ≤ t) :
    HasDerivAt abelUpperAux
      ((1106 / 1000 : ℝ) * (1 / Real.log t ^ 2 + (2 * Real.log t - 12) / Real.log t ^ 4) +
        41 / (10 * t)) t := by
  have ht_pos : 0 < t := by linarith
  have hlog_pos : 0 < Real.log t := by linarith [six_lt_log_of_le ht]
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
  have hlog2 : HasDerivAt (fun x ↦ Real.log x ^ 2) (2 * Real.log t ^ (2 - 1) * t⁻¹) t :=
    hlog.fun_pow 2
  have hlog3 : HasDerivAt (fun x ↦ Real.log x ^ 3) (3 * Real.log t ^ (3 - 1) * t⁻¹) t :=
    hlog.fun_pow 3
  have hd1 : HasDerivAt (fun x ↦ x / Real.log x ^ 2)
      ((1 * Real.log t ^ 2 - t * (2 * Real.log t ^ (2 - 1) * t⁻¹)) / (Real.log t ^ 2) ^ 2) t :=
    (hasDerivAt_id' t).fun_div hlog2 (pow_ne_zero 2 hlog_pos.ne')
  have hd2 : HasDerivAt (fun x ↦ 4 * x / Real.log x ^ 3)
      ((4 * 1 * Real.log t ^ 3 - 4 * t * (3 * Real.log t ^ (3 - 1) * t⁻¹)) /
        (Real.log t ^ 3) ^ 2) t :=
    ((hasDerivAt_id' t).const_mul 4).fun_div hlog3 (pow_ne_zero 3 hlog_pos.ne')
  have hd := ((hd1.fun_add hd2).const_mul (1106 / 1000 : ℝ)).fun_add
    (hlog.const_mul (41 / 10 : ℝ))
  change HasDerivAt abelUpperAux _ t at hd
  refine hd.congr_deriv ?_
  field_simp
  ring

/-- Explicit Abel-summation upper bound on `n.primeCounting` for `404 ≤ n`. -/
theorem primeCounting_le_chebyshev30 {n : ℕ} (hn : 404 ≤ n) :
    (n.primeCounting : ℝ) ≤
      ((1106 / 1000 : ℝ) * n + 4 * (Real.log (n + 2 : ℝ)) ^ 2) / Real.log n + 122 +
        (1106 / 1000 : ℝ) * (n / Real.log n ^ 2 + 4 * n / Real.log n ^ 3) +
        41 / 10 * Real.log n := by
  have hnR : (404 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have heq := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (n : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at heq
  have hth_n : Chebyshev.theta n / Real.log n ≤
      ((1106 / 1000 : ℝ) * n + 4 * (Real.log (n + 2 : ℝ)) ^ 2) / Real.log n :=
    div_le_div_of_nonneg_right (Chebyshev.theta_le_chebyshev30 (by linarith))
      (Real.log_nonneg (by linarith))
  have hi12 : ∫ t in (2 : ℝ)..404, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..20, Chebyshev.theta t / (t * Real.log t ^ 2)) +
        ∫ t in (20 : ℝ)..404, Chebyshev.theta t / (t * Real.log t ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_theta_sub (by norm_num) (by norm_num))
      (intervalIntegrable_theta_sub (by norm_num) (by norm_num))).symm
  have hi_full : ∫ t in (2 : ℝ)..n, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..404, Chebyshev.theta t / (t * Real.log t ^ 2)) +
        ∫ t in (404 : ℝ)..n, Chebyshev.theta t / (t * Real.log t ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_theta_sub (by norm_num) (by norm_num))
      (intervalIntegrable_theta_sub (by norm_num) hnR)).symm
  have hb1 : ∫ t in (2 : ℝ)..20, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ 52 := by
    have hlog2 : (6931 / 10000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog4 : Real.log 4 ≤ (13863 / 10000 : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), ← two_mul]
      linarith [Real.log_two_lt_d9]
    have hle : ∫ t in (2 : ℝ)..20, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        ∫ _t in (2 : ℝ)..20, (52 / 18 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_theta_sub (by norm_num) (by norm_num)) intervalIntegrable_const ?_
      intro t ht
      have ht2 : 2 ≤ t := ht.1
      have ht_pos : 0 < t := by linarith
      have hth : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht_pos.le
      have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      have hsq : (6931 / 10000 : ℝ) ^ 2 ≤ Real.log t ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [div_le_iff₀ (mul_pos ht_pos (by positivity))]
      have h1 : Chebyshev.theta t ≤ (13863 / 10000 : ℝ) * t :=
        hth.trans (mul_le_mul_of_nonneg_right hlog4 ht_pos.le)
      nlinarith only [ht_pos, hsq, h1]
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle.trans (by norm_num)
  have hb2 : ∫ t in (20 : ℝ)..404, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ 70 := by
    have hlog20 : (299 / 100 : ℝ) ≤ Real.log 20 := by
      rw [show (20 : ℝ) = 2 * 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    have hlog4 : Real.log 4 ≤ (13863 / 10000 : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), ← two_mul]
      linarith [Real.log_two_lt_d9]
    have hle : ∫ t in (20 : ℝ)..404, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        ∫ _t in (20 : ℝ)..404, (70 / 384 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_theta_sub (by norm_num) (by norm_num)) intervalIntegrable_const ?_
      intro t ht
      have ht20 : 20 ≤ t := ht.1
      have ht_pos : 0 < t := by linarith
      have hth : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht_pos.le
      have hlogt : Real.log 20 ≤ Real.log t := Real.log_le_log (by norm_num) ht20
      have hsq : (299 / 100 : ℝ) ^ 2 ≤ Real.log t ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [div_le_iff₀ (mul_pos ht_pos (by positivity))]
      have h1 : Chebyshev.theta t ≤ (13863 / 10000 : ℝ) * t :=
        hth.trans (mul_le_mul_of_nonneg_right hlog4 ht_pos.le)
      nlinarith only [ht_pos, hsq, h1]
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle.trans (by norm_num)
  let G' : ℝ → ℝ := fun t ↦
    (1106 / 1000 : ℝ) * (1 / Real.log t ^ 2 + (2 * Real.log t - 12) / Real.log t ^ 4) +
      41 / (10 * t)
  have hG'_cont : ContinuousOn G' (Set.uIcc 404 n) := by
    rw [Set.uIcc_of_le hnR]
    intro t ht
    have ht_pos : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := by linarith [six_lt_log_of_le ht.1]
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := simp [ht_pos, hlog_ne])
  have hftc : ∫ t in (404 : ℝ)..n, G' t = abelUpperAux n - abelUpperAux 404 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_abelUpperAux (Set.uIcc_of_le hnR ▸ ht).1)
      (hG'_cont.intervalIntegrable)
  have hb3 : ∫ t in (404 : ℝ)..n, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      abelUpperAux n := by
    have hmono : ∫ t in (404 : ℝ)..n, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        ∫ t in (404 : ℝ)..n, G' t := by
      refine intervalIntegral.integral_mono_on hnR
        (intervalIntegrable_theta_sub (by norm_num) hnR) hG'_cont.intervalIntegrable ?_
      intro t ht
      have ht404 : 404 ≤ t := ht.1
      have ht_pos : 0 < t := by linarith
      have hlog6 : 6 < Real.log t := six_lt_log_of_le ht404
      have hlog_pos : 0 < Real.log t := by linarith
      have hratio : Real.log (t + 2) ≤ (101 / 100 : ℝ) * Real.log t := by
        have hdiff : Real.log (t + 2) - Real.log t = Real.log ((t + 2) / t) := by
          rw [Real.log_div (by linarith) ht_pos.ne']
        have hsub : Real.log ((t + 2) / t) ≤ (t + 2) / t - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hstep : (t + 2) / t - 1 ≤ (2 / 404 : ℝ) := by
          have : (t + 2) / t - 1 = 2 / t := by field_simp; ring
          rw [this]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht404
        linarith
      have hsq_ratio : 4 * (Real.log (t + 2)) ^ 2 ≤ (41 / 10 : ℝ) * (Real.log t) ^ 2 := by
        have hpow : (Real.log (t + 2)) ^ 2 ≤ ((101 / 100 : ℝ) * Real.log t) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hratio 2
        nlinarith only [hpow]
      have hth := Chebyshev.theta_le_chebyshev30 ht_pos.le
      have hterm1 : (1106 / 1000 : ℝ) * t / (t * Real.log t ^ 2) ≤
          (1106 / 1000 : ℝ) * (1 / Real.log t ^ 2 + (2 * Real.log t - 12) / Real.log t ^ 4) := by
        have hnonneg : 0 ≤ (2 * Real.log t - 12) / Real.log t ^ 4 :=
          div_nonneg (by linarith) (by positivity)
        have heq_t : (1106 / 1000 : ℝ) * t / (t * Real.log t ^ 2) =
            (1106 / 1000 : ℝ) * (1 / Real.log t ^ 2) := by field_simp
        rw [heq_t]
        nlinarith only [hnonneg]
      have hterm2 : 4 * (Real.log (t + 2)) ^ 2 / (t * Real.log t ^ 2) ≤ 41 / (10 * t) := by
        rw [div_le_div_iff₀ (mul_pos ht_pos (by positivity)) (by positivity)]
        nlinarith only [ht_pos, hsq_ratio]
      have hdiv_th : Chebyshev.theta t / (t * Real.log t ^ 2) ≤
          (1106 / 1000 : ℝ) * t / (t * Real.log t ^ 2) +
            4 * (Real.log (t + 2)) ^ 2 / (t * Real.log t ^ 2) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hth (mul_pos ht_pos (by positivity)).le
      dsimp only [G']
      linarith only [hdiv_th, hterm1, hterm2]
    have h404_nn : 0 ≤ abelUpperAux 404 := by
      unfold abelUpperAux
      have hlog404 : 0 ≤ Real.log 404 := Real.log_nonneg (by norm_num)
      positivity
    linarith
  unfold abelUpperAux at hb3
  linarith

/-! ### 3. Prime-Count Lookup Table for `[300, 6000)` -/

private def smallPrimes109 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private def isPrime109 (n : ℕ) : Bool :=
  1 < n && (smallPrimes109.all fun p ↦ decide (n ≤ p) || decide (n % p ≠ 0))

private lemma smallPrimes109_all_prime : ∀ p ∈ smallPrimes109, p.Prime := by
  decide

private lemma prime_lt_113_mem_smallPrimes109 :
    ∀ p : Fin 113, p.val.Prime → p.val ∈ smallPrimes109 := by
  decide

private lemma isPrime109_iff {n : ℕ} (hn : n < 12769) :
    isPrime109 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime109, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true] at h
    rcases h with ⟨hn1, hall⟩
    by_contra hnp
    have hmin_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmin_lt : n.minFac < 113 := by nlinarith
    have hmem : n.minFac ∈ smallPrimes109 :=
      prime_lt_113_mem_smallPrimes109 ⟨n.minFac, hmin_lt⟩ hmin_pr
    have hmin_lt_n : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq ↦
      hnp (heq ▸ hmin_pr)
    have hdiv : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases hall n.minFac hmem with hle | hmod <;> omega
  · intro hp
    simp only [isPrime109, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true]
    refine ⟨hp.one_lt, fun p hmem ↦ ?_⟩
    by_cases hle : n ≤ p
    · exact Or.inl hle
    · refine Or.inr ?_
      have hp_pr := smallPrimes109_all_prime p hmem
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd p hdvd with hp1 | rfl
      · exact hp_pr.ne_one hp1
      · exact hle le_rfl

private def countPrimesAux (acc i : ℕ) : ℕ → ℕ
  | 0 => acc
  | n + 1 => countPrimesAux (if isPrime109 i then acc + 1 else acc) (i + 1) n

private lemma countPrimesAux_eq (acc i n : ℕ) :
    countPrimesAux acc i n =
      acc + ((Finset.Ico i (i + n)).filter (fun k ↦ isPrime109 k = true)).card := by
  induction n generalizing acc i with
  | zero => simp [countPrimesAux]
  | succ n ih =>
    rw [countPrimesAux, ih]
    have hsplit : Finset.Ico i (i + (n + 1)) = insert i (Finset.Ico (i + 1) (i + 1 + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : i ∉ Finset.Ico (i + 1) (i + 1 + n) := by simp
    rw [hsplit, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem (fun hm ↦ hnot (Finset.mem_filter.mp hm).1)]
      omega
    · ring

private def countBlock50 (b : ℕ) : ℕ :=
  countPrimesAux 0 (50 * b) 50

private def buildPiTableAux (acc b : ℕ) : ℕ → List ℕ
  | 0 => [acc]
  | k + 1 => acc :: buildPiTableAux (acc + countBlock50 b) (b + 1) k

private def piTable : List ℕ :=
  buildPiTableAux 0 0 240

private lemma getD_buildPiTableAux (acc b k j : ℕ) (hj : j ≤ k) :
    (buildPiTableAux acc b k).getD j 0 =
      acc + ∑ i ∈ Finset.range j, countBlock50 (b + i) := by
  induction k generalizing acc b j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [buildPiTableAux]
  | succ k ih =>
    cases j with
    | zero => simp [buildPiTableAux]
    | succ j =>
      simp only [buildPiTableAux, List.getD_cons_succ, ih (acc + countBlock50 b) (b + 1) j
        (by omega), Finset.sum_range_succ', add_zero]
      have hcongr : ∑ x ∈ Finset.range j, countBlock50 (b + 1 + x) =
          ∑ x ∈ Finset.range j, countBlock50 (b + (x + 1)) :=
        Finset.sum_congr rfl fun x _ ↦ by ring_nf
      rw [hcongr]
      omega

private lemma piTable_getD_eq_primeCounting (k : ℕ) (hk : k ≤ 240) :
    piTable.getD k 0 = (50 * k).primeCounting := by
  unfold piTable
  rw [getD_buildPiTableAux 0 0 240 k hk, zero_add]
  have hsum : ∑ i ∈ Finset.range k, countBlock50 (0 + i) =
      ((Finset.range (50 * k)).filter (fun m ↦ isPrime109 m = true)).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), zero_add, countBlock50, countPrimesAux_eq,
        zero_add, mul_add, mul_one]
      have hpart : Finset.range (50 * k + 50) =
          Finset.range (50 * k) ∪ Finset.Ico (50 * k) (50 * k + 50) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint ((Finset.range (50 * k)).filter (fun m ↦ isPrime109 m = true))
          ((Finset.Ico (50 * k) (50 * k + 50)).filter (fun m ↦ isPrime109 m = true)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_filter, Finset.mem_range] at hx1
        rw [Finset.mem_filter, Finset.mem_Ico] at hx2
        omega
      rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  rw [hsum, ← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE]
  constructor
  · rintro ⟨hm_lt, hm_pr⟩
    exact ⟨hm_lt.le, (isPrime109_iff (by omega)).mp hm_pr⟩
  · rintro ⟨hm_le, hm_pr⟩
    have hne : m ≠ 50 * k := by
      rintro rfl
      rcases k with _ | k
      · exact hm_pr.ne_zero rfl
      · have hdvd : 2 ∣ 50 * (k + 1) := ⟨25 * (k + 1), by omega⟩
        rcases hm_pr.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
    exact ⟨lt_of_le_of_ne hm_le hne, (isPrime109_iff (by omega)).mpr hm_pr⟩

private lemma small_bucket_table_ok :
    ∀ b ∈ List.range 60, 3 ≤ b →
      (100 * b + 99) / 16 + piTable.getD (b + 1) 0 ≤ piTable.getD (4 * b) 0 := by
  decide

/-! ### 4. Prime-Interval Coprime Partner Bounds -/

private lemma primeCounting_mono {a b : ℕ} (h : a ≤ b) :
    a.primeCounting ≤ b.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
  exact Nat.mem_primesLE.mpr ⟨hle.trans h, hpr⟩

private lemma primeCounting_le_self (n : ℕ) : n.primeCounting ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma card_filter_coprimeIntervalLB_ge_prime_interval {n m : ℕ}
    (hn : 1 ≤ n) (hm : 2 ≤ m) (hmn : 2 * m < n) :
    (2 * n - 1).primeCounting - ((n - 1) / m).primeCounting ≤
      ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  let S := Nat.primesLE (2 * n - 1) \ Nat.primesLE ((n - 1) / m)
  have hsub : Nat.primesLE ((n - 1) / m) ⊆ Nat.primesLE (2 * n - 1) := by
    intro p hp
    rcases Nat.mem_primesLE.mp hp with ⟨hle, hp'⟩
    exact Nat.mem_primesLE.mpr ⟨hle.trans (le_trans (Nat.div_le_self _ _) (by omega)), hp'⟩
  have hcard : S.card = (2 * n - 1).primeCounting - ((n - 1) / m).primeCounting := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun p ↦ (p - 1) / 2) ?_ ?_
  · intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
    have hp_pr := Nat.prime_of_mem_primesLE hp1
    have hp_le := Nat.le_of_mem_primesLE hp1
    have hp_gt : (n - 1) / m < p := by
      by_contra hle
      exact hp2 (Nat.mem_primesLE.mpr ⟨by omega, hp_pr⟩)
    have hdiv_ge : 2 ≤ (n - 1) / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hne2 : p ≠ 2 := by omega
    have hodd : Odd p := hp_pr.odd_of_ne_two hne2
    have hp_eq : 2 * ((p - 1) / 2) + 1 = p := by
      rcases hodd with ⟨k, rfl⟩
      omega
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
    · dsimp only
      omega
    · dsimp only
      rw [hp_eq]
      have hpm : n ≤ m * p := by
        have hlt : n - 1 < p * m := (Nat.div_lt_iff_lt_mul (by omega)).mp hp_gt
        rw [mul_comm] at hlt
        omega
      have hceil : primeCeilSum n p ≤ m := by
        rw [primeCeilSum_prime n hp_pr, Nat.div_le_iff_le_mul_add_pred hp_pr.pos, mul_comm p m]
        omega
      have hunion : n - m ≤ coprimeUnionLB n p := by
        rw [coprimeUnionLB_def]
        omega
      exact hunion.trans (coprimeUnionLB_le_coprimeIntervalLB n p)
  · intro p₁ hp₁ p₂ hp₂ heq
    have hpr₁ := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp₁).1
    have hpr₂ := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp₂).1
    have hgt₁ : (n - 1) / m < p₁ := by
      by_contra hle
      exact (Finset.mem_sdiff.mp hp₁).2 (Nat.mem_primesLE.mpr ⟨by omega, hpr₁⟩)
    have hgt₂ : (n - 1) / m < p₂ := by
      by_contra hle
      exact (Finset.mem_sdiff.mp hp₂).2 (Nat.mem_primesLE.mpr ⟨by omega, hpr₂⟩)
    have hdiv_ge : 2 ≤ (n - 1) / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have ho₁ := hpr₁.odd_of_ne_two (by omega)
    have ho₂ := hpr₂.odd_of_ne_two (by omega)
    rcases ho₁ with ⟨k₁, rfl⟩
    rcases ho₂ with ⟨k₂, rfl⟩
    dsimp only at heq
    omega

private lemma theta_two_mul_sub_one_ge {n : ℕ} (hn : 6000 ≤ n) :
    (92129 / 100000 : ℝ) * (2 * (n : ℝ) - 1) - 4 * Real.log (2 * (n : ℝ) - 1) -
        (73 / 10 : ℝ) * Real.sqrt (2 * (n : ℝ) - 1) ≤
      Chebyshev.theta (2 * (n : ℝ) - 1) := by
  set x : ℝ := 2 * (n : ℝ) - 1
  have hx : (11999 : ℝ) ≤ x := by
    have : (6000 : ℝ) ≤ n := Nat.cast_le.mpr hn
    dsimp [x]; linarith
  have hpsi := Chebyshev.psi_ge_chebyshev30 (x := x) (by linarith)
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hpsi_ub := fun {y : ℝ} (hy : 0 ≤ y) ↦ Chebyshev.psi_le_const_mul_self hy
  have hlog4_lt : Real.log 4 + 4 < (53863 / 10000 : ℝ) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), ← two_mul]
    linarith [Real.log_two_lt_d9]
  have hs_eq : Real.sqrt x = x ^ ((2 : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow, one_div]
  have hpow3 : x ^ ((3 : ℝ)⁻¹) ≤ Real.sqrt x / 4 := by
    rw [hs_eq]
    have hu_nn : 0 ≤ x ^ ((3 : ℝ)⁻¹) := Real.rpow_nonneg (by linarith) _
    have hv_nn : 0 ≤ x ^ ((2 : ℝ)⁻¹) / 4 := by positivity
    rw [← pow_le_pow_iff_left₀ hu_nn hv_nn (show 6 ≠ 0 by decide)]
    have h6_l : (x ^ ((3 : ℝ)⁻¹)) ^ 6 = x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have h6_r : (x ^ ((2 : ℝ)⁻¹) / 4) ^ 6 = x ^ 3 / 4096 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h6_l, h6_r, le_div_iff₀ (by norm_num)]
    nlinarith only [hx]
  have hpow5 : x ^ ((5 : ℝ)⁻¹) ≤ Real.sqrt x / 10 := by
    rw [hs_eq]
    have hu_nn : 0 ≤ x ^ ((5 : ℝ)⁻¹) := Real.rpow_nonneg (by linarith) _
    have hv_nn : 0 ≤ x ^ ((2 : ℝ)⁻¹) / 10 := by positivity
    rw [← pow_le_pow_iff_left₀ hu_nn hv_nn (show 10 ≠ 0 by decide)]
    have h10_l : (x ^ ((5 : ℝ)⁻¹)) ^ 10 = x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have h10_r : (x ^ ((2 : ℝ)⁻¹) / 10) ^ 10 = x ^ 5 / 10000000000 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h10_l, h10_r, le_div_iff₀ (by norm_num)]
    have hx2 : (11999 ^ 2 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
    have hx3 : (10000000000 : ℝ) ≤ x ^ 3 := by nlinarith only [hx, hx2]
    nlinarith only [hx2, hx3]
  have h1 : Chebyshev.psi (x ^ ((2 : ℝ)⁻¹)) ≤ (53863 / 10000 : ℝ) * Real.sqrt x := by
    rw [← hs_eq]
    exact (hpsi_ub (Real.sqrt_nonneg x)).trans
      (mul_le_mul_of_nonneg_right hlog4_lt.le (Real.sqrt_nonneg x))
  have h2 : Chebyshev.psi (x ^ ((3 : ℝ)⁻¹)) ≤ (53863 / 10000 : ℝ) * (Real.sqrt x / 4) :=
    (hpsi_ub (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul hlog4_lt.le hpow3 (Real.rpow_nonneg (by linarith) _) (by norm_num))
  have h3 : Chebyshev.psi (x ^ ((5 : ℝ)⁻¹)) ≤ (53863 / 10000 : ℝ) * (Real.sqrt x / 10) :=
    (hpsi_ub (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul hlog4_lt.le hpow5 (Real.rpow_nonneg (by linarith) _) (by norm_num))
  have hs_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith

private lemma primeCounting_two_mul_sub_one_ge_low {n : ℕ} (hn : 6000 ≤ n) :
    (170 / 100 : ℝ) * (n : ℝ) / Real.log (2 * (n : ℝ)) ≤
      ((2 * n - 1).primeCounting : ℝ) := by
  have hnR : (6000 : ℝ) ≤ n := Nat.cast_le.mpr hn
  set x : ℝ := 2 * (n : ℝ) - 1
  have hx_eq : ((2 * n - 1 : ℕ) : ℝ) = x := by
    have h1 : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hx : (11999 : ℝ) ≤ x := by dsimp [x]; linarith
  have hth := theta_two_mul_sub_one_ge hn
  have hpi := Chebyshev.theta_le_pi_mul_log (2 * n - 1)
  rw [hx_eq] at hpi
  have hs_ge : (109 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 109)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_le : Real.sqrt x ≤ x / 109 := by
    rw [le_div_iff₀ (by norm_num)]
    calc
      Real.sqrt x * 109 ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hs_ge (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt (by linarith)
  have hlog12000 : Real.log 12000 < (94 / 10 : ℝ) := by
    rw [show (12000 : ℝ) = 2 ^ 5 * 3 * 5 ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hlogx_ub : Real.log x ≤ (84 / 10 : ℝ) + x / 12000 := by
    have hsub : Real.log x - Real.log 12000 = Real.log (x / 12000) := by
      rw [Real.log_div (by linarith) (by norm_num)]
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 12000)
    linarith
  have hth_ge : (170 / 100 : ℝ) * (n : ℝ) ≤ Chebyshev.theta x := by
    have h1 : (170 / 100 : ℝ) * (n : ℝ) ≤
        (92129 / 100000 : ℝ) * x - 4 * ((84 / 10 : ℝ) + x / 12000) -
          (73 / 10 : ℝ) * (x / 109) := by
      dsimp [x]
      linarith
    linarith
  have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hlog_le : Real.log x ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by linarith) (by dsimp [x]; linarith)
  have hpi_nn : (0 : ℝ) ≤ ((2 * n - 1).primeCounting : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hlog_pos]
  exact hth_ge.trans (hpi.trans (mul_le_mul_of_nonneg_left hlog_le hpi_nn))

private lemma exp_fifteen_gt_3269000 : (3269000 : ℝ) < Real.exp 15 := by
  have he : (27182818 / 10000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
  calc
    (3269000 : ℝ) < (27182818 / 10000000 : ℝ) ^ 15 := by norm_num
    _ < (Real.exp 1) ^ 15 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)

private lemma primeCounting_two_mul_sub_one_ge_high {n : ℕ} (hn : 6000 ≤ n)
    (hL : 15 < Real.log (2 * (n : ℝ))) :
    (1832 / 1000 : ℝ) * (n : ℝ) / Real.log (2 * (n : ℝ)) ≤
      ((2 * n - 1).primeCounting : ℝ) := by
  have hnR : (6000 : ℝ) ≤ n := Nat.cast_le.mpr hn
  set x : ℝ := 2 * (n : ℝ) - 1
  have hx_eq : ((2 * n - 1 : ℕ) : ℝ) = x := by
    have h1 : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hlog_3269 : Real.log 3269000 < 15 := by
    rw [← Real.log_exp 15]
    exact Real.log_lt_log (by norm_num) exp_fifteen_gt_3269000
  have h2n_gt : (3269000 : ℝ) < 2 * (n : ℝ) := by
    rw [← Real.log_lt_log_iff (by norm_num) (by linarith)]
    linarith
  have hx_ge : (3240000 : ℝ) ≤ x := by dsimp [x]; linarith
  have hs_ge : (1800 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1800)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_le : Real.sqrt x ≤ x / 1800 := by
    rw [le_div_iff₀ (by norm_num)]
    calc
      Real.sqrt x * 1800 ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hs_ge (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt (by linarith)
  have hlog15 : Real.log 3240000 < (15 : ℝ) := by
    rw [← Real.log_exp 15]
    exact Real.log_lt_log (by norm_num) (lt_trans (by norm_num) exp_fifteen_gt_3269000)
  have hlogx_ub : Real.log x ≤ 14 + x / 3240000 := by
    have hsub : Real.log x - Real.log 3240000 = Real.log (x / 3240000) := by
      rw [Real.log_div (by linarith) (by norm_num)]
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < x / 3240000)
    linarith
  have hth := theta_two_mul_sub_one_ge hn
  have hpi := Chebyshev.theta_le_pi_mul_log (2 * n - 1)
  rw [hx_eq] at hpi
  have hth_ge : (1832 / 1000 : ℝ) * (n : ℝ) ≤ Chebyshev.theta x := by
    have h1 : (1832 / 1000 : ℝ) * (n : ℝ) ≤
        (92129 / 100000 : ℝ) * x - 4 * (14 + x / 3240000) - (73 / 10 : ℝ) * (x / 1800) := by
      dsimp [x]
      linarith
    linarith
  have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := by linarith
  have hlog_le : Real.log x ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by linarith) (by dsimp [x]; linarith)
  have hpi_nn : (0 : ℝ) ≤ ((2 * n - 1).primeCounting : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hlog_pos]
  exact hth_ge.trans (hpi.trans (mul_le_mul_of_nonneg_left hlog_le hpi_nn))

private lemma primeCounting_half_add_low_le {n : ℕ} (hn : 6000 ≤ n) :
    (((n - 1) / 2).primeCounting : ℝ) + (n : ℝ) / (2 * Real.log (2 * (n : ℝ))) + 1 ≤
      (170 / 100 : ℝ) * (n : ℝ) / Real.log (2 * (n : ℝ)) := by
  set L : ℝ := Real.log (2 * (n : ℝ))
  set k : ℕ := (n - 1) / 2
  have hk_ge : 2999 ≤ k := by dsimp [k]; omega
  have hk404 : 404 ≤ k := by omega
  have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by have := Nat.div_mul_le_self (n - 1) 2; omega : k * 2 ≤ n)
  have hk_ge_R : (2999 : ℝ) ≤ k := Nat.cast_le.mpr hk_ge
  have hnR : (6000 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hlog2999_gt : (8 : ℝ) < Real.log 2999 := by
    have he8 : Real.exp 8 < (2985 : ℝ) := by
      have he : Real.exp 1 < (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      calc
        (Real.exp 1) ^ 8 < (27183 / 10000 : ℝ) ^ 8 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < 2985 := by norm_num
    rw [← Real.log_exp 8]
    exact Real.log_lt_log (Real.exp_pos 8) (by linarith)
  have hlogk_gt8 : (8 : ℝ) < Real.log (k : ℝ) :=
    hlog2999_gt.trans_le (Real.log_le_log (by norm_num) hk_ge_R)
  have hlog12000_ge : (939 / 100 : ℝ) < Real.log 12000 := by
    rw [show (12000 : ℝ) = 2 ^ 5 * 3 * 5 ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hlog12000_lt : Real.log 12000 < (94 / 10 : ℝ) := by
    rw [show (12000 : ℝ) = 2 ^ 5 * 3 * 5 ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hL_ge : (939 / 100 : ℝ) < L :=
    hlog12000_ge.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hlogk_ge_L : (85 / 100 : ℝ) * L ≤ Real.log (k : ℝ) := by
    have h81 : (2 * (n : ℝ)) ≤ (81 / 20 : ℝ) * (k : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      exact_mod_cast (by dsimp [k]; omega : (2 * n) * 20 ≤ 81 * k)
    have hlog_81 : Real.log (81 / 20 : ℝ) < (140 / 100 : ℝ) := by
      rw [show (81 / 20 : ℝ) = (3 ^ 4 : ℝ) / (2 ^ 2 * 5) by norm_num,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
    have hlog_le : L ≤ Real.log (k : ℝ) + Real.log (81 / 20 : ℝ) := by
      calc
        L = Real.log (2 * (n : ℝ)) := rfl
        _ ≤ Real.log ((81 / 20 : ℝ) * (k : ℝ)) := Real.log_le_log (by linarith) h81
        _ = Real.log (81 / 20 : ℝ) + Real.log (k : ℝ) :=
            Real.log_mul (by norm_num) (by linarith)
        _ = Real.log (k : ℝ) + Real.log (81 / 20 : ℝ) := add_comm _ _
    linarith
  have hL_pos : 0 < L := by linarith
  have hk_log_ub : Real.log (k : ℝ) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hk2_log_ub : Real.log ((k : ℝ) + 2) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlogk_sq_ge : 8 * ((85 / 100 : ℝ) * L) ≤ Real.log (k : ℝ) ^ 2 :=
    by nlinarith only [hlogk_gt8, hlogk_ge_L, hL_pos]
  have hlogk_cu_ge : 64 * ((85 / 100 : ℝ) * L) ≤ Real.log (k : ℝ) ^ 3 := by
    have h1 : (64 : ℝ) ≤ Real.log (k : ℝ) ^ 2 := by nlinarith only [hlogk_gt8]
    nlinarith only [h1, hlogk_ge_L, hL_pos]
  have hpi := primeCounting_le_chebyshev30 hk404
  have ht1 : (1106 / 1000 : ℝ) * k / Real.log (k : ℝ) ≤ (1106 / 1700 : ℝ) * n / L := by
    rw [div_le_div_iff₀ hlogk_pos hL_pos]
    have hm1 : (1106 / 1000 : ℝ) * k * L ≤ (1106 / 1000 : ℝ) * (n / 2) * L := by
      nlinarith only [hk_le, hL_pos]
    have hm2 : (1106 / 1700 : ℝ) * n * ((85 / 100 : ℝ) * L) ≤
        (1106 / 1700 : ℝ) * n * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_left hlogk_ge_L (by positivity)
    linarith only [hm1, hm2]
  have ht2 : 4 * (Real.log ((k : ℝ) + 2)) ^ 2 / Real.log (k : ℝ) ≤ (400 / 85 : ℝ) * L := by
    rw [div_le_iff₀ hlogk_pos]
    have hsq : (Real.log ((k : ℝ) + 2)) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hk2_log_ub 2
    nlinarith only [hsq, hlogk_ge_L, hL_pos]
  have ht4 : (1106 / 1000 : ℝ) * k / Real.log (k : ℝ) ^ 2 ≤ (1106 / 13600 : ℝ) * n / L := by
    rw [div_le_div_iff₀ (pow_pos hlogk_pos 2) hL_pos]
    have hm1 : (1106 / 1000 : ℝ) * k * L ≤ (1106 / 1000 : ℝ) * (n / 2) * L := by
      nlinarith only [hk_le, hL_pos]
    have hm2 : (1106 / 13600 : ℝ) * n * (8 * ((85 / 100 : ℝ) * L)) ≤
        (1106 / 13600 : ℝ) * n * Real.log (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hlogk_sq_ge (by positivity)
    linarith only [hm1, hm2]
  have ht5 : (1106 / 1000 : ℝ) * (4 * k / Real.log (k : ℝ) ^ 3) ≤
      (2212 / 54400 : ℝ) * n / L := by
    have heq : (1106 / 1000 : ℝ) * (4 * k / Real.log (k : ℝ) ^ 3) =
        (4424 / 1000 : ℝ) * k / Real.log (k : ℝ) ^ 3 := by ring
    rw [heq, div_le_div_iff₀ (pow_pos hlogk_pos 3) hL_pos]
    have hm1 : (4424 / 1000 : ℝ) * k * L ≤ (4424 / 1000 : ℝ) * (n / 2) * L := by
      nlinarith only [hk_le, hL_pos]
    have hm2 : (2212 / 54400 : ℝ) * n * (64 * ((85 / 100 : ℝ) * L)) ≤
        (2212 / 54400 : ℝ) * n * Real.log (k : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hlogk_cu_ge (by positivity)
    linarith only [hm1, hm2]
  have ht6 : (41 / 10 : ℝ) * Real.log (k : ℝ) ≤ (41 / 10 : ℝ) * L := by
    nlinarith only [hk_log_ub]
  have hpi_comb : (k.primeCounting : ℝ) ≤
      (773 / 1000 : ℝ) * n / L + (881 / 100 : ℝ) * L + 122 := by
    have hadd1 : ((1106 / 1000 : ℝ) * k + 4 * (Real.log ((k : ℝ) + 2)) ^ 2) / Real.log (k : ℝ) =
        (1106 / 1000 : ℝ) * k / Real.log (k : ℝ) +
          4 * (Real.log ((k : ℝ) + 2)) ^ 2 / Real.log (k : ℝ) := add_div _ _ _
    have hadd2 : (1106 / 1000 : ℝ) * (k / Real.log (k : ℝ) ^ 2 + 4 * k / Real.log (k : ℝ) ^ 3) =
        (1106 / 1000 : ℝ) * k / Real.log (k : ℝ) ^ 2 +
          (1106 / 1000 : ℝ) * (4 * k / Real.log (k : ℝ) ^ 3) := by ring
    have hsum_coeff : (1106 / 1700 : ℝ) * n / L + (1106 / 13600 : ℝ) * n / L +
        (2212 / 54400 : ℝ) * n / L ≤ (773 / 1000 : ℝ) * n / L := by
      have : (0 : ℝ) ≤ n / L := by positivity
      have hrat : (1106 / 1700 : ℝ) + 1106 / 13600 + 2212 / 54400 ≤ 773 / 1000 := by norm_num
      calc
        _ = ((1106 / 1700 : ℝ) + 1106 / 13600 + 2212 / 54400) * (n / L) := by ring
        _ ≤ (773 / 1000 : ℝ) * (n / L) := mul_le_mul_of_nonneg_right hrat this
        _ = (773 / 1000 : ℝ) * n / L := by ring
    have hL_coeff : (400 / 85 : ℝ) * L + (41 / 10 : ℝ) * L ≤ (881 / 100 : ℝ) * L := by
      linarith only [hL_pos]
    linarith only [hpi, ht1, ht2, ht4, ht5, ht6, hadd1, hadd2, hsum_coeff, hL_coeff]
  set t : ℝ := L - Real.log 12000
  have ht_nn : 0 ≤ t := by
    have : Real.log 12000 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hexp_t : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hn_exp : 6000 * (1 + t + t ^ 2 / 2) ≤ (n : ℝ) := by
    have hexp_L : Real.exp L = 12000 * Real.exp t := by
      have : L = Real.log 12000 + t := by dsimp [t]; ring
      rw [this, Real.exp_add, Real.exp_log (by norm_num)]
    have h2n : 2 * (n : ℝ) = Real.exp L := (Real.exp_log (by linarith : 0 < 2 * (n : ℝ))).symm
    linarith only [hexp_t, hexp_L, h2n]
  have hL_ub : L ≤ 94 / 10 + t := by linarith only [hlog12000_ge, hlog12000_lt]
  have hpoly : (881 / 100 : ℝ) * L ^ 2 + 123 * L ≤ (427 / 1000 : ℝ) * n := by
    have hLsq : L ^ 2 ≤ (94 / 10 + t) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_ub 2
    nlinarith only [hn_exp, hL_ub, hLsq, ht_nn, hL_pos]
  have hdiv_poly : (881 / 100 : ℝ) * L + 123 ≤ (427 / 1000 : ℝ) * n / L := by
    rw [le_div_iff₀ hL_pos]
    nlinarith only [hpoly]
  have hsum_nl : (773 / 1000 : ℝ) * n / L + (427 / 1000 : ℝ) * n / L + (n : ℝ) / (2 * L) =
      (170 / 100 : ℝ) * n / L := by
    have hLne : L ≠ 0 := hL_pos.ne'
    field_simp
    ring
  linarith only [hpi_comb, hdiv_poly, hsum_nl]

private lemma le_card_filter_coprimeIntervalLB_of_le_one {n m : ℕ} (hm_lt : m < n) (hm : m ≤ 1) :
    m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · have h0 :
        0 ∈ (Finset.range n).filter (fun i ↦ n - 0 ≤ coprimeIntervalLB n (2 * i + 1)) := by
      simp [hm_lt, coprimeIntervalLB_one]
    exact Finset.card_pos.mpr ⟨0, h0⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨p, hp_pr, hn_lt_p, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    have hp_ne_2n : p ≠ 2 * n := by
      rintro rfl
      have hdvd : 2 ∣ 2 * n := ⟨n, by ring⟩
      rcases hp_pr.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
    have hp_odd : Odd p := hp_pr.odd_of_ne_two (by omega)
    set i := (p - 1) / 2
    have hi_lt : i < n := by dsimp [i]; omega
    have hi_pos : 0 < i := by dsimp [i]; omega
    have hp_eq : 2 * i + 1 = p := by
      rcases hp_odd with ⟨k, rfl⟩
      dsimp [i]
      omega
    have h0_mem :
        0 ∈ (Finset.range n).filter (fun j ↦ n - 1 ≤ coprimeIntervalLB n (2 * j + 1)) := by
      simp only [Finset.mem_filter, Finset.mem_range, mul_zero, zero_add, coprimeIntervalLB_one]
      exact ⟨by omega, by omega⟩
    have hi_mem :
        i ∈ (Finset.range n).filter (fun j ↦ n - 1 ≤ coprimeIntervalLB n (2 * j + 1)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, ?_⟩
      rw [hp_eq]
      have hceil : primeCeilSum n p = 1 := by
        rw [primeCeilSum_prime n hp_pr, Nat.div_eq_of_lt_le] <;> omega
      have hunion : n - 1 ≤ coprimeUnionLB n p := by rw [coprimeUnionLB_def, hceil]
      exact hunion.trans (coprimeUnionLB_le_coprimeIntervalLB n p)
    have hpair : ({0, i} : Finset ℕ) ⊆
        (Finset.range n).filter (fun j ↦ n - 1 ≤ coprimeIntervalLB n (2 * j + 1)) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hx']
        exact hi_mem
    have hcard2 : ({0, i} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    simpa [hcard2] using Finset.card_le_card hpair

/-- Prime-interval threshold bound for `Nat.coprimeIntervalLB`:
* `m = 0` or `m = 1` (`1 ≤ n`, via `0` and Bertrand's postulate);
* `300 ≤ n < 6000` and `m < n / 16`;
* `6000 ≤ n`, `m < n / 33`, and either `Real.log (2 * n) ≤ 56` or
  `(m : ℝ) ≤ (165 / 100) * n / Real.log (2 * n)`. -/
theorem le_card_filter_coprimeIntervalLB_of_prime_interval {n m : ℕ} (hm_lt : m < n)
    (hcase : m ≤ 1 ∨
      (300 ≤ n ∧ n < 6000 ∧ m < n / 16) ∨
      (6000 ≤ n ∧ m < n / 33 ∧
        (Real.log (2 * (n : ℝ)) ≤ 56 ∨
          (m : ℝ) ≤ (165 / 100 : ℝ) * (n : ℝ) / Real.log (2 * (n : ℝ))))) :
    m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  rcases hcase with hm1 | ⟨hn300, hn6000, hm16⟩ | ⟨hn6000, hm33, hlog_or⟩
  · exact le_card_filter_coprimeIntervalLB_of_le_one hm_lt hm1
  · by_cases hm1 : m ≤ 1
    · exact le_card_filter_coprimeIntervalLB_of_le_one hm_lt hm1
    · have hm2 : 2 ≤ m := by omega
      have h2mn : 2 * m < n := by omega
      refine le_trans ?_ (card_filter_coprimeIntervalLB_ge_prime_interval (by omega) hm2 h2mn)
      set b := n / 100
      have hb_ge : 3 ≤ b := by dsimp [b]; omega
      have hb_lt : b < 60 := by dsimp [b]; omega
      have htab := small_bucket_table_ok b (List.mem_range.mpr hb_lt) hb_ge
      rw [piTable_getD_eq_primeCounting (b + 1) (by omega),
        piTable_getD_eq_primeCounting (4 * b) (by omega)] at htab
      have hm_le : m + 1 ≤ (100 * b + 99) / 16 := by
        have h1 : m + 1 ≤ n / 16 := by omega
        have h2 : n ≤ 100 * b + 99 := by dsimp [b]; omega
        exact h1.trans (Nat.div_le_div_right h2)
      have hdiv_le : (n - 1) / m ≤ 50 * (b + 1) := by
        have h1 : (n - 1) / m ≤ (n - 1) / 2 := Nat.div_le_div_left hm2 (by omega)
        have h2 : (n - 1) / 2 ≤ 50 * (b + 1) := by dsimp [b]; omega
        exact h1.trans h2
      have hpi_lo : ((n - 1) / m).primeCounting ≤ (50 * (b + 1)).primeCounting :=
        primeCounting_mono hdiv_le
      have hpi_hi : (50 * (4 * b)).primeCounting ≤ (2 * n - 1).primeCounting := by
        have h200 : 50 * (4 * b) ≤ 2 * n := by dsimp [b]; omega
        by_cases hlt : 50 * (4 * b) ≤ 2 * n - 1
        · exact primeCounting_mono hlt
        · have heq : 50 * (4 * b) = 2 * n := by omega
          rw [heq, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
          refine Finset.card_le_card fun p hp ↦ ?_
          rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
          have hne : p ≠ 2 * n := by
            rintro rfl
            have hdvd : 2 ∣ 2 * n := ⟨n, by ring⟩
            rcases hpr.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
          exact Nat.mem_primesLE.mpr ⟨by omega, hpr⟩
      omega
  · by_cases hm1 : m ≤ 1
    · exact le_card_filter_coprimeIntervalLB_of_le_one hm_lt hm1
    · have hm2 : 2 ≤ m := by omega
      have h2mn : 2 * m < n := by omega
      refine le_trans ?_ (card_filter_coprimeIntervalLB_ge_prime_interval (by omega) hm2 h2mn)
      rw [Nat.le_sub_iff_add_le]
      swap
      · exact primeCounting_mono (le_trans (Nat.div_le_self _ _) (by omega))
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      set L : ℝ := Real.log (2 * (n : ℝ))
      have hnR : (6000 : ℝ) ≤ n := Nat.cast_le.mpr hn6000
      have hL_pos : 0 < L := Real.log_pos (by linarith)
      by_cases hm_half : (m : ℝ) ≤ (n : ℝ) / (2 * L)
      · have hpi_half :
            (((n - 1) / m).primeCounting : ℝ) ≤ (((n - 1) / 2).primeCounting : ℝ) := by
          exact_mod_cast primeCounting_mono (Nat.div_le_div_left hm2 (by omega))
        have hstep := primeCounting_half_add_low_le hn6000
        have hlo := primeCounting_two_mul_sub_one_ge_low hn6000
        linarith
      · have hm_gt : (n : ℝ) / (2 * L) < m := lt_of_not_ge hm_half
        have hdiv_lt : (((n - 1) / m : ℕ) : ℝ) ≤ 2 * L := by
          have h1 : (((n - 1) / m : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / m := by
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))]
            exact_mod_cast Nat.div_mul_le_self (n - 1) m
          have h2 : ((n - 1 : ℕ) : ℝ) / m ≤ (n : ℝ) / m := by
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
            exact_mod_cast Nat.sub_le n 1
          have h3 : (n : ℝ) / m ≤ 2 * L := by
            rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < m))]
            have := (div_lt_iff₀ (by positivity : 0 < 2 * L)).mp hm_gt
            nlinarith only [this]
          linarith
        have hpi_sub : (((n - 1) / m).primeCounting : ℝ) ≤ 2 * L := by
          have h1 : (((n - 1) / m).primeCounting : ℝ) ≤ (((n - 1) / m : ℕ) : ℝ) := by
            exact_mod_cast primeCounting_le_self _
          linarith
        have hsplit : L ≤ 56 ∨ (56 < L ∧ (m : ℝ) ≤ (165 / 100 : ℝ) * (n : ℝ) / L) := by
          rcases hlog_or with hL56 | hm_log
          · exact Or.inl hL56
          · by_cases hL56 : L ≤ 56
            · exact Or.inl hL56
            · exact Or.inr ⟨lt_of_not_ge hL56, hm_log⟩
        rcases hsplit with hL56 | ⟨hL56_gt, hm_log⟩
        · by_cases hL15 : L ≤ 15
          · have hlo := primeCounting_two_mul_sub_one_ge_low hn6000
            have hm_ub : (m : ℝ) + 1 ≤ (n : ℝ) / 33 := by
              have : m + 1 ≤ n / 33 := by omega
              rw [le_div_iff₀ (by norm_num)]
              exact_mod_cast (by have := Nat.mul_div_le n 33; omega : (m + 1) * 33 ≤ n)
            have h170 : (170 / 100 : ℝ) * (n : ℝ) / 15 ≤ (170 / 100 : ℝ) * (n : ℝ) / L :=
              div_le_div_of_nonneg_left (by positivity) hL_pos hL15
            linarith
          · have hL15_gt : 15 < L := lt_of_not_ge hL15
            have hlo := primeCounting_two_mul_sub_one_ge_high hn6000 hL15_gt
            have hlog_3269 : Real.log 3269000 < 15 := by
              rw [← Real.log_exp 15]
              exact Real.log_lt_log (by norm_num) exp_fifteen_gt_3269000
            have hn_big : (1634500 : ℝ) < n := by
              have h2n : (3269000 : ℝ) < 2 * (n : ℝ) := by
                rw [← Real.log_lt_log_iff (by norm_num) (by linarith)]
                linarith
              linarith
            have hm_ub : (m : ℝ) + 1 ≤ (n : ℝ) / 33 := by
              have : m + 1 ≤ n / 33 := by omega
              rw [le_div_iff₀ (by norm_num)]
              exact_mod_cast (by have := Nat.mul_div_le n 33; omega : (m + 1) * 33 ≤ n)
            have h56 : (1832 / 1000 : ℝ) * (n : ℝ) / 56 ≤ (1832 / 1000 : ℝ) * (n : ℝ) / L :=
              div_le_div_of_nonneg_left (by positivity) hL_pos hL56
            linarith
        · have hlo := primeCounting_two_mul_sub_one_ge_high hn6000 (by linarith)
          have hexp4 : L ^ 4 / 24 ≤ 2 * (n : ℝ) := by
            have h := Real.sum_le_exp_of_nonneg hL_pos.le 5
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
            norm_num at h
            have hle : L ^ 4 / 24 ≤ Real.exp L := by
              have hnn : 0 ≤ 1 + L + L ^ 2 / 2 + L ^ 3 / 6 := by positivity
              linarith
            rwa [Real.exp_log (by linarith : 0 < 2 * (n : ℝ))] at hle
          have hLsq : 2 * L + 1 ≤ (182 / 1000 : ℝ) * (n : ℝ) / L := by
            rw [le_div_iff₀ hL_pos]
            have hL1 : (56 : ℝ) ≤ L := hL56_gt.le
            have hL2 : (56 ^ 2 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
            have hL4 : (56 ^ 2 : ℝ) * L ^ 2 ≤ L ^ 4 := by nlinarith only [hL2]
            have h4 : (2 * L + 1) * L ≤ (91 / 1000 : ℝ) * (L ^ 4 / 24) := by
              nlinarith only [hL1, hL2, hL4]
            linarith only [h4, hexp4]
          change (1832 / 1000 : ℝ) * (n : ℝ) / L ≤ _ at hlo
          have hsum_nl : (165 / 100 : ℝ) * (n : ℝ) / L + (182 / 1000 : ℝ) * (n : ℝ) / L =
              (1832 / 1000 : ℝ) * (n : ℝ) / L := by
            have hLne : L ≠ 0 := hL_pos.ne'
            field_simp
            ring
          linarith only [hlo, hm_log, hpi_sub, hLsq, hsum_nl]

end Nat

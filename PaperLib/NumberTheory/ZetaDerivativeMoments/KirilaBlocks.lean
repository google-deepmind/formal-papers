/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Mertens Prime Reciprocal Estimates, Truncated Exponentials, and Kirila Block Bounds

This module proves interval prime reciprocal bounds, quadratic comparison inequalities for real
truncated exponential polynomials `truncExpReal`, and dyadic block-length and weight upper bounds
for Kirila's Dirichlet polynomial decomposition, under standard Lean axioms.

## Main declarations

* `RiemannZeta.DerivativeMoments.abs_sum_Ioc_prime_one_div_sub_log_div_le`,
  `RiemannZeta.DerivativeMoments.sum_Ioc_prime_one_div_le_ten`,
  `RiemannZeta.DerivativeMoments.sum_Ioc_prime_one_div_le_ten_of_le_pow`: Mertens–Rosser–Schoenfeld
  prime reciprocal estimates over intervals $(y, z]$.
* `RiemannZeta.DerivativeMoments.one_sub_exp_neg_half_mul_exp_two_mul_le_truncExpReal_sq`,
  `RiemannZeta.DerivativeMoments.exp_two_mul_le_truncExpReal_sq`,
  `RiemannZeta.DerivativeMoments.exp_two_mul_le_two_mul_truncExpReal_sq`,
  `RiemannZeta.DerivativeMoments.not_exp_two_mul_le_truncExpReal_sq_without_factor`: quadratic
  exponential comparison bounds and sharpness witness for `truncExpReal`.
* `RiemannZeta.DerivativeMoments.two_le_kirilaJ`, `RiemannZeta.DerivativeMoments.kirilaAlpha_le`,
  `RiemannZeta.DerivativeMoments.lt_kirilaAlpha_kirilaJ`,
  `RiemannZeta.DerivativeMoments.kirilaAlpha_le_twenty_mul`,
  `RiemannZeta.DerivativeMoments.sum_kirilaAlpha_mul_ceil_le`,
  `RiemannZeta.DerivativeMoments.sum_kirilaAlpha_mul_ceil_le_half`,
  `RiemannZeta.DerivativeMoments.kirilaWeight_prime_le_one`,
  `RiemannZeta.DerivativeMoments.kirilaWeight_prime_sq_le_half`,
  `RiemannZeta.DerivativeMoments.kirilaWeight_le_one`: dyadic block-length and smoothing-weight
  bounds for Kirila's method.

## References

* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology

namespace RiemannZeta.DerivativeMoments

/-! ## Section 1: Mertens–Rosser–Schoenfeld Prime Reciprocal Sums -/

private lemma filter_Ioc_prime_eq_sdiff (y z : ℝ) :
    (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime =
      (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, hz⟩, hp⟩
    refine ⟨⟨⟨hp.one_le, hz⟩, hp⟩, fun h ↦ ?_⟩
    obtain ⟨⟨_, hle⟩, _⟩ := h
    exact Nat.not_lt.mpr hle h1
  · rintro ⟨⟨⟨_, hz⟩, hp⟩, hnot⟩
    refine ⟨⟨?_, hz⟩, hp⟩
    by_contra hle
    exact hnot ⟨⟨hp.one_le, not_lt.mp hle⟩, hp⟩

/-- Interval prime reciprocal sum estimate: for `2 ≤ y ≤ z`,
`|(∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, 1 / p) - log (log z / log y)| ≤ 30 / log y`. -/
theorem abs_sum_Ioc_prime_one_div_sub_log_div_le {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    |(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
        Real.log (Real.log z / Real.log y)| ≤ 30 / Real.log y := by
  rw [filter_Ioc_prime_eq_sdiff]
  exact EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le hy hyz

private def coprime30030 (k : ℕ) : Prop :=
  k % 2 ≠ 0 ∧ k % 3 ≠ 0 ∧ k % 5 ≠ 0 ∧ k % 7 ≠ 0 ∧ k % 11 ≠ 0 ∧ k % 13 ≠ 0

private instance (k : ℕ) : Decidable (coprime30030 k) :=
  inferInstanceAs (Decidable (k % 2 ≠ 0 ∧ k % 3 ≠ 0 ∧ k % 5 ≠ 0 ∧
    k % 7 ≠ 0 ∧ k % 11 ≠ 0 ∧ k % 13 ≠ 0))

private lemma coprime_lt_51 :
    ∀ k : ℕ, k < 51 → coprime30030 k →
      k ∈ ({1, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ) := by
  decide

private lemma coprime_51_100 :
    ∀ k : ℕ, k < 50 → coprime30030 (k + 51) →
      k + 51 ∈ ({53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  decide

private lemma coprime_101_150 :
    ∀ k : ℕ, k < 50 → coprime30030 (k + 101) →
      k + 101 ∈ ({101, 103, 107, 109, 113, 127, 131, 137, 139, 149} : Finset ℕ) := by
  decide

private lemma coprime_151_200 :
    ∀ k : ℕ, k < 50 → coprime30030 (k + 151) →
      k + 151 ∈ ({151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  decide

private lemma coprime_201_250 :
    ∀ k : ℕ, k < 50 → coprime30030 (k + 201) →
      k + 201 ∈ ({211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  decide

private lemma not_dvd_of_prime_ne {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) :
    p % q ≠ 0 := fun hmod ↦ by
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
  · exact hq.ne_one h1
  · exact hne hself

private lemma mem_primes_3_to_250 {p : ℕ} (hp3 : 3 ≤ p) (hp250 : p ≤ 250) (hp : p.Prime) :
    p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
      79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
      167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hsmall : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13
  · rcases hsmall with rfl | rfl | rfl | rfl | rfl <;> decide
  push Not at hsmall
  have hcop : coprime30030 p :=
    ⟨not_dvd_of_prime_ne (by decide) hp (by omega),
     not_dvd_of_prime_ne (by decide) hp hsmall.1.symm,
     not_dvd_of_prime_ne (by decide) hp hsmall.2.1.symm,
     not_dvd_of_prime_ne (by decide) hp hsmall.2.2.1.symm,
     not_dvd_of_prime_ne (by decide) hp hsmall.2.2.2.1.symm,
     not_dvd_of_prime_ne (by decide) hp hsmall.2.2.2.2.symm⟩
  by_cases h1 : p < 51
  · rcases Finset.mem_insert.mp (coprime_lt_51 p h1 hcop) with rfl | hrest
    · omega
    · exact Finset.mem_of_subset (by decide) hrest
  by_cases h2 : p < 101
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 51 ≤ p)
    exact Finset.mem_of_subset (by decide) (coprime_51_100 k (by omega) hcop)
  by_cases h3 : p < 151
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 101 ≤ p)
    exact Finset.mem_of_subset (by decide) (coprime_101_150 k (by omega) hcop)
  by_cases h4 : p < 201
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 151 ≤ p)
    exact Finset.mem_of_subset (by decide) (coprime_151_200 k (by omega) hcop)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 201 ≤ p)
    exact Finset.mem_of_subset (by decide) (coprime_201_250 k (by omega) hcop)

private lemma sum_Icc_three_twoFifty_prime_one_div_lt :
    (∑ p ∈ (Finset.Icc 3 250).filter Nat.Prime, (1 / (p : ℝ))) < 3 / 2 := by
  have hsum_bound :
      (∑ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
        79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
        167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ),
        (1 : ℝ) / p) < 3 / 2 := by
    norm_num
  have hsub : (Finset.Icc 3 250).filter Nat.Prime ⊆
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
        79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
        167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) :=
    fun p hp ↦ by
      obtain ⟨hIcc, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp3, hp250⟩ := Finset.mem_Icc.mp hIcc
      exact mem_primes_3_to_250 hp3 hp250 hpp
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_lt hsum_bound

/-- Uniform upper bound `∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, 1 / p ≤ 10` for `2 ≤ y ≤ z`
satisfying `log z ≤ 20 * log y`. -/
theorem sum_Ioc_prime_one_div_le_ten {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z)
    (hlog : Real.log z ≤ 20 * Real.log y) :
    ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤ 10 := by
  have hlog20 : Real.log 20 < 3 := by
    have hexp3 : (20 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp3
  have hlog250 : (60 / 11 : ℝ) < Real.log 250 := by
    have hexp : Real.exp (60 / 11 : ℝ) < 250 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hmul : ((11 : ℕ) : ℝ) * (60 / 11 : ℝ) = 60 := by norm_num
      have hpow11 : (Real.exp (60 / 11 : ℝ)) ^ 11 < (250 : ℝ) ^ 11 := by
        rw [← Real.exp_natCast_mul, hmul, show (60 : ℝ) = 60 • (1 : ℝ) by norm_num, Real.exp_nsmul]
        exact (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide : 60 ≠ 0)).trans (by norm_num)
      exact lt_of_pow_lt_pow_left₀ 11 (by norm_num) hpow11
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp
  have htail_bd : ∀ a b : ℝ, 250 ≤ a → a ≤ b → Real.log b ≤ 20 * Real.log a →
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤ 17 / 2 :=
    fun a b ha hab hlogab ↦ by
    have hloga_gt : 60 / 11 < Real.log a := hlog250.trans_le (Real.log_le_log (by norm_num) ha)
    have hlogb_pos : 0 < Real.log b := by linarith [Real.log_le_log (by linarith) hab]
    have herr := (abs_le.mp (abs_sum_Ioc_prime_one_div_sub_log_div_le (by linarith) hab)).2
    have h1 : Real.log (Real.log b / Real.log a) ≤ 3 :=
      (Real.log_le_log (div_pos hlogb_pos (by linarith))
        ((div_le_iff₀ (by linarith)).mpr hlogab)).trans hlog20.le
    have h2 : 30 / Real.log a ≤ 11 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  by_cases hy250 : 250 ≤ y
  · exact (htail_bd y z hy250 hyz hlog).trans (by norm_num)
  · push Not at hy250
    have hy_fl : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
    have hsmall_le : ∀ m : ℕ, m ≤ 250 →
        ∑ p ∈ (Finset.Ioc ⌊y⌋₊ m).filter Nat.Prime, (1 / (p : ℝ)) ≤ 3 / 2 := fun m hm ↦ by
      have hsub : (Finset.Ioc ⌊y⌋₊ m).filter Nat.Prime ⊆ (Finset.Icc 3 250).filter Nat.Prime :=
        fun p hp ↦ by
          obtain ⟨hp_ioc, hpp⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, _⟩ := Finset.mem_Ioc.mp hp_ioc
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpp⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        sum_Icc_three_twoFifty_prime_one_div_lt.le
    by_cases hz250 : z ≤ 250
    · exact (hsmall_le ⌊z⌋₊ (Nat.floor_le_of_le hz250)).trans (by norm_num)
    · push Not at hz250
      have hy_fl_le : ⌊y⌋₊ ≤ 250 := Nat.floor_le_of_le hy250.le
      have hz_fl_ge : 250 ≤ ⌊z⌋₊ := Nat.le_floor hz250.le
      have hIoc_split : Finset.Ioc ⌊y⌋₊ ⌊z⌋₊ = Finset.Ioc ⌊y⌋₊ 250 ∪ Finset.Ioc 250 ⌊z⌋₊ := by
        ext p; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Ioc ⌊y⌋₊ 250).filter Nat.Prime)
          ((Finset.Ioc 250 ⌊z⌋₊).filter Nat.Prime) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
        have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
        omega
      rw [hIoc_split, Finset.filter_union, Finset.sum_union hdisj]
      have hpart1 := hsmall_le 250 le_rfl
      have hpart2 : ∑ p ∈ (Finset.Ioc ⌊(250 : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤ 17 / 2 :=
        htail_bd 250 z le_rfl hz250.le (hlog.trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hy250.le) (by norm_num)))
      have hfl250 : ⌊(250 : ℝ)⌋₊ = 250 := by norm_num
      rw [hfl250] at hpart2
      linarith

/-- Power-cutoff form of `sum_Ioc_prime_one_div_le_ten`: for `2 ≤ y ≤ z ≤ y ^ 20`,
`∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, 1 / p ≤ 10`. -/
theorem sum_Ioc_prime_one_div_le_ten_of_le_pow {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z)
    (hz : z ≤ y ^ (20 : ℝ)) :
    ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤ 10 := by
  refine sum_Ioc_prime_one_div_le_ten hy hyz ?_
  have hlog_le := Real.log_le_log (by linarith) hz
  rw [Real.log_rpow (by linarith)] at hlog_le
  linarith

/-! ## Section 2: Truncated Exponential Comparison Bounds -/

private lemma pow_le_exp_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ Real.exp k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Real.exp_add]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hstep : ((k : ℝ) + 1) ^ k ≤ Real.exp 1 * (k : ℝ) ^ k := by
        have h2 : (1 + (k : ℝ)⁻¹) * (k : ℝ) = (k : ℝ) + 1 := by
          field_simp [hk_pos.ne']
        rw [← h2, mul_pow]
        exact mul_le_mul_of_nonneg_right Real.one_add_inv_pow_le_exp (by positivity)
      calc
        ((k : ℝ) + 1) ^ (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by ring
        _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ ((k : ℝ) + 1) * (Real.exp 1 * (Real.exp k * (k.factorial : ℝ))) := by gcongr
        _ = Real.exp k * Real.exp 1 * (((k : ℝ) + 1) * (k.factorial : ℝ)) := by ring

private lemma abs_one_sub_exp_neg_mul_truncExpReal_le {r : ℕ} {x A : ℝ}
    (hA0 : 0 ≤ A) (hA2 : A ≤ 1 / 2) (hx : |x| ≤ (r : ℝ) * A) :
    |1 - Real.exp (-x) * truncExpReal r x| ≤
      (2 * Real.exp 1 * A) * (Real.exp (1 + A) * A) ^ r := by
  have hdiv : |x| / (((r + 1).succ : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((r + 1).succ : ℕ)) two_pos]
    have hr1 : (r : ℝ) ≤ ((r + 1).succ : ℕ) := Nat.cast_le.mpr (by omega)
    nlinarith
  have hb := Complex.exp_bound' (x := (x : ℂ)) (n := r + 1)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hdiv)
  have hcast : ((Real.exp x - truncExpReal r x : ℝ) : ℂ) =
      Complex.exp (x : ℂ) - ∑ m ∈ Finset.range (r + 1), (x : ℂ) ^ m / m.factorial := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, truncExpReal_def]
    simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hb
  have hfac_pos : (0 : ℝ) < ((r + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_bd : |x| ^ (r + 1) / ((r + 1).factorial : ℝ) ≤ Real.exp (r + 1) * A ^ (r + 1) := by
    rw [div_le_iff₀ hfac_pos]
    calc
      |x| ^ (r + 1) ≤ ((r : ℝ) * A) ^ (r + 1) := pow_le_pow_left₀ (abs_nonneg x) hx _
      _ = (r : ℝ) ^ (r + 1) * A ^ (r + 1) := mul_pow _ _ _
      _ ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 1) * A ^ (r + 1) := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg r) (Nat.cast_le.mpr (by omega)) _) (by positivity)
      _ ≤ (Real.exp ((r + 1 : ℕ) : ℝ) * ((r + 1).factorial : ℝ)) * A ^ (r + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_exp_mul_factorial (r + 1)) (by positivity)
      _ = Real.exp (r + 1) * A ^ (r + 1) * ((r + 1).factorial : ℝ) := by
            rw [Nat.cast_add_one]; ring
  have hid : 1 - Real.exp (-x) * truncExpReal r x =
      Real.exp (-x) * (Real.exp x - truncExpReal r x) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_pow : Real.exp ((r : ℝ) * A) * Real.exp (r : ℝ) = (Real.exp (1 + A)) ^ r := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
  rw [hid, abs_mul, abs_of_pos (Real.exp_pos (-x))]
  calc
    Real.exp (-x) * |Real.exp x - truncExpReal r x|
      ≤ Real.exp ((r : ℝ) * A) * (Real.exp (r + 1) * A ^ (r + 1) * 2) :=
          mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs x).trans hx))
            (hb.trans (mul_le_mul_of_nonneg_right hpow_bd zero_le_two))
            (abs_nonneg _) (Real.exp_nonneg _)
    _ = (2 * Real.exp 1 * A) * ((Real.exp ((r : ℝ) * A) * Real.exp (r : ℝ)) * A ^ r) := by
          rw [Real.exp_add (r : ℝ) 1, pow_succ A r]; ring
    _ = (2 * Real.exp 1 * A) * (Real.exp (1 + A) * A) ^ r := by rw [hexp_pow, mul_pow]

private lemma exp_two_mul_le_of_rel_err {r : ℕ} {x c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1)
    (herr : |1 - Real.exp (-x) * truncExpReal r x| ≤ c) :
    (1 - c) ^ 2 * Real.exp (2 * x) ≤ (truncExpReal r x) ^ 2 := by
  have h1 : 1 - c ≤ Real.exp (-x) * truncExpReal r x := by linarith [(abs_le.mp herr).2]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg x)
  rw [mul_assoc, mul_comm (truncExpReal r x) (Real.exp x), ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul] at h2
  have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_nonneg x)) h2 2
  rwa [mul_pow, ← Real.exp_natCast_mul, show (2 : ℕ) * x = 2 * x by norm_num] at hsq

private lemma rel_err_le_seventeen_div_forty {r : ℕ} {x : ℝ} (hx : |x| ≤ (r : ℝ) / 8) :
    |1 - Real.exp (-x) * truncExpReal r x| ≤ (17 / 40 : ℝ) ^ r := by
  have h18 : Real.exp (1 / 8 : ℝ) < 5 / 4 := by
    have hpow8 : (Real.exp (1 / 8 : ℝ)) ^ 8 < (5 / 4 : ℝ) ^ 8 := by
      rw [← Real.exp_natCast_mul]; norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow8
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbase : Real.exp (1 + 1 / 8 : ℝ) * (1 / 8) ≤ 17 / 40 := by
    rw [Real.exp_add]; nlinarith [Real.exp_pos (1 / 8 : ℝ)]
  have hbd := abs_one_sub_exp_neg_mul_truncExpReal_le (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
    (by simpa [div_eq_mul_inv] using hx)
  calc
    |1 - Real.exp (-x) * truncExpReal r x|
      ≤ (2 * Real.exp 1 * (1 / 8)) * (Real.exp (1 + 1 / 8 : ℝ) * (1 / 8)) ^ r := hbd
    _ ≤ 1 * (17 / 40 : ℝ) ^ r := mul_le_mul (by linarith)
          (pow_le_pow_left₀ (by positivity) hbase r) (by positivity) zero_le_one
    _ = (17 / 40 : ℝ) ^ r := one_mul _

private lemma seventeen_div_forty_pow_le_exp_neg_half (r : ℕ) :
    (17 / 40 : ℝ) ^ r ≤ Real.exp (-(r : ℝ) / 2) := by
  have hhalf : (17 / 40 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    have hpow2 : (17 / 40 : ℝ) ^ 2 < (Real.exp (-1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; exact lt_trans (by norm_num) Real.exp_neg_one_gt_d9
    exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_nonneg _) hpow2
  have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17 / 40) hhalf.le r
  rwa [← Real.exp_natCast_mul, show (r : ℝ) * (-1 / 2) = -(r : ℝ) / 2 by ring] at h1

/-- Lower comparison bound between `(1 - exp(-r/2))^2 * exp(2x)` and `(truncExpReal r x)^2`
for `1 ≤ r` and `|x| ≤ r / 8`. -/
theorem one_sub_exp_neg_half_mul_exp_two_mul_le_truncExpReal_sq {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : |x| ≤ (r : ℝ) / 8) :
    (1 - Real.exp (-(r : ℝ) / 2)) ^ 2 * Real.exp (2 * x) ≤ (truncExpReal r x) ^ 2 :=
  exp_two_mul_le_of_rel_err (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (by have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith))
    ((rel_err_le_seventeen_div_forty hx).trans (seventeen_div_forty_pow_le_exp_neg_half r))

/-- Quadratic upper bound `exp(2x) ≤ (1 + 2 * exp(-r/2))^2 * (truncExpReal r x)^2`
for `1 ≤ r` and `|x| ≤ r / 8`. -/
theorem exp_two_mul_le_truncExpReal_sq {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : |x| ≤ (r : ℝ) / 8) :
    Real.exp (2 * x) ≤ (1 + 2 * Real.exp (-(r : ℝ) / 2)) ^ 2 * (truncExpReal r x) ^ 2 := by
  set v : ℝ := (17 / 40 : ℝ) ^ r
  have hv_le : v ≤ 1 / 2 := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17 / 40)
    (by norm_num) r).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)
  have hsq := exp_two_mul_le_of_rel_err (by positivity : 0 ≤ v) (by linarith)
    (rel_err_le_seventeen_div_forty hx)
  have hv_exp := seventeen_div_forty_pow_le_exp_neg_half r
  have h1v : 1 ≤ (1 - v) * (1 + 2 * Real.exp (-(r : ℝ) / 2)) := by
    have hprod : 1 ≤ (1 - v) * (1 + 2 * v) := by
      have : (1 - v) * (1 + 2 * v) = 1 + v * (1 - 2 * v) := by ring
      nlinarith [show 0 ≤ v by positivity]
    exact hprod.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have h1v_sq : 1 ≤ (1 - v) ^ 2 * (1 + 2 * Real.exp (-(r : ℝ) / 2)) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ zero_le_one h1v 2
  calc
    Real.exp (2 * x)
      ≤ ((1 - v) ^ 2 * (1 + 2 * Real.exp (-(r : ℝ) / 2)) ^ 2) * Real.exp (2 * x) :=
          le_mul_of_one_le_left (Real.exp_nonneg _) h1v_sq
    _ = (1 + 2 * Real.exp (-(r : ℝ) / 2)) ^ 2 * ((1 - v) ^ 2 * Real.exp (2 * x)) := by ring
    _ ≤ (1 + 2 * Real.exp (-(r : ℝ) / 2)) ^ 2 * (truncExpReal r x) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Quadratic upper bound `exp(2x) ≤ 2 * (truncExpReal r x)^2` for `8 ≤ r` and
`|x| ≤ r / exp 2`. -/
theorem exp_two_mul_le_two_mul_truncExpReal_sq {r : ℕ} (hr : 8 ≤ r) {x : ℝ}
    (hx : |x| ≤ (r : ℝ) / Real.exp 2) :
    Real.exp (2 * x) ≤ 2 * (truncExpReal r x) ^ 2 := by
  have he2_gt : 7.38 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  have he_neg2 : Real.exp (-2 : ℝ) < 1 / 7 := by
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 1 / 7) (by norm_num; linarith)
  have hstep : Real.exp (1 + Real.exp (-2 : ℝ)) * Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    have hpow7 : (2 : ℝ) ^ 7 < (Real.exp (6 / 7 : ℝ)) ^ 7 := by
      rw [← Real.exp_natCast_mul]; norm_num
      rw [show (6 : ℝ) = 6 • (1 : ℝ) by norm_num, Real.exp_nsmul]
      exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by positivity) Real.exp_one_gt_d9.le 6)
    have h67 : (2 : ℝ) < Real.exp (6 / 7 : ℝ) := lt_of_pow_lt_pow_left₀ 7 (Real.exp_nonneg _) hpow7
    have hexp_le : Real.exp (1 + Real.exp (-2 : ℝ) + -2) ≤ Real.exp (-(6 / 7 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hinv_le : Real.exp (-(6 / 7 : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ zero_lt_two h67.le
    exact hexp_le.trans hinv_le
  have hbd := abs_one_sub_exp_neg_mul_truncExpReal_le (Real.exp_nonneg (-2))
    (by linarith) (by simpa [Real.exp_neg, div_eq_mul_inv] using hx)
  have h2e : 2 * Real.exp 1 * Real.exp (-2 : ℝ) ≤ 1 := by
    rw [mul_assoc, ← Real.exp_add]; norm_num; linarith [Real.exp_neg_one_lt_half]
  have herr : |1 - Real.exp (-x) * truncExpReal r x| ≤ 1 / 4 := calc
    |1 - Real.exp (-x) * truncExpReal r x|
      ≤ 1 * (1 / 2 : ℝ) ^ r := hbd.trans (mul_le_mul h2e
          (pow_le_pow_left₀ (by positivity) hstep r) (by positivity) zero_le_one)
    _ ≤ (1 / 2 : ℝ) ^ 8 := by
          rw [one_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    _ ≤ 1 / 4 := by norm_num
  have hsq := exp_two_mul_le_of_rel_err (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) herr
  nlinarith [sq_nonneg (truncExpReal r x)]

/-- Sharpness witness: without a `(1 + O(exp(-r/2)))^2` factor, `exp(2x) ≤ (truncExpReal r x)^2`
fails already at `r = 1` and `x = 1 / 8`. -/
theorem not_exp_two_mul_le_truncExpReal_sq_without_factor :
    ¬ (Real.exp (2 * (1 / 8 : ℝ)) ≤ (truncExpReal 1 (1 / 8 : ℝ)) ^ 2) := by
  have htrunc : (truncExpReal 1 (1 / 8 : ℝ)) ^ 2 = 486 / 384 := by
    simp [truncExpReal_def, Finset.sum_range_succ]; norm_num
  have hexp : 493 / 384 ≤ Real.exp (2 * (1 / 8 : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (1 / 8 : ℝ)) 4
    have hval : (∑ i ∈ Finset.range 4, (2 * (1 / 8 : ℝ)) ^ i / (i.factorial : ℝ)) = 493 / 384 := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  linarith

/-! ## Section 3: Kirila Dyadic Block-Length and Smoothing-Weight Bounds -/

private lemma kirilaJ_set_nonempty_and_bddAbove {M : ℕ} {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    let S := {j : ℕ | 1 ≤ j ∧ kirilaAlpha j T ≤ (10 : ℝ) ^ (-(M : ℤ))}
    S.Nonempty ∧ BddAbove S := by
  intro S
  have h10_ge1 : 1 ≤ (10 : ℝ) ^ ((M : ℝ) / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hlogT_ge : Real.exp (10 ^ ((M : ℝ) / 2)) ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hllT_ge : (10 : ℝ) ^ ((M : ℝ) / 2) ≤ Real.log (Real.log T) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hllT_pos : 0 < Real.log (Real.log T) := lt_of_lt_of_le zero_lt_one (h10_ge1.trans hllT_ge)
  have hsq_ge : (10 : ℝ) ^ M ≤ (Real.log (Real.log T)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hllT_ge 2
    have h2 : ((10 : ℝ) ^ ((M : ℝ) / 2)) ^ 2 = (10 : ℝ) ^ M := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
        show ((M : ℝ) / 2) * (2 : ℕ) = (M : ℝ) by ring, Real.rpow_natCast]
    linarith
  have h1_mem : 1 ∈ S := by
    refine ⟨le_rfl, ?_⟩
    rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero, zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by positivity) hsq_ge
  have hbdd : BddAbove S := by
    refine ⟨1 + Nat.ceil ((Real.log (Real.log T)) ^ 2), fun j hj ↦ ?_⟩
    obtain ⟨hj1, hj_le⟩ := hj
    rw [kirilaAlpha_of_pos hj1 T] at hj_le
    have h10_le1 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hpow20 : (20 : ℝ) ^ (j - 1) ≤ (Real.log (Real.log T)) ^ 2 :=
      (div_le_one (sq_pos_of_pos hllT_pos)).mp (hj_le.trans h10_le1)
    have hj_lt_pow : ∀ m : ℕ, m < 20 ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ']; omega
    have hj_real : ((j - 1 : ℕ) : ℝ) ≤ (Real.log (Real.log T)) ^ 2 := by
      have h1 : ((j - 1 : ℕ) : ℝ) ≤ ((20 ^ (j - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hj_lt_pow (j - 1)).le
      have h2 : ((20 ^ (j - 1) : ℕ) : ℝ) = (20 : ℝ) ^ (j - 1) := by push_cast; rfl
      linarith
    have hj_ceil : j - 1 ≤ Nat.ceil ((Real.log (Real.log T)) ^ 2) :=
      (Nat.ceil_natCast (j - 1)).symm.trans_le (Nat.ceil_mono hj_real)
    omega
  exact ⟨⟨1, h1_mem⟩, hbdd⟩

/-- Whenever `exp (exp (10 ^ (M / 2))) ≤ T`, we have `2 ≤ kirilaJ M T`. -/
theorem two_le_kirilaJ {M : ℕ} {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    2 ≤ kirilaJ M T := by
  obtain ⟨⟨j₀, hj₀⟩, hbdd⟩ := kirilaJ_set_nonempty_and_bddAbove hT
  have hle := hj₀.1.trans (le_csSup hbdd hj₀)
  rw [kirilaJ_def]; omega

/-- For `j < kirilaJ M T`, `kirilaAlpha j T ≤ 10 ^ (-M)`. -/
theorem kirilaAlpha_le {M j : ℕ} {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (hj : j < kirilaJ M T) :
    kirilaAlpha j T ≤ (10 : ℝ) ^ (-(M : ℤ)) := by
  obtain ⟨hne, hbdd⟩ := kirilaJ_set_nonempty_and_bddAbove hT
  rw [kirilaJ_def] at hj
  exact (kirilaAlpha_mono (by omega) T).trans (Nat.sSup_mem hne hbdd).2

/-- Strict lower bound `10 ^ (-M) < kirilaAlpha (kirilaJ M T) T`. -/
theorem lt_kirilaAlpha_kirilaJ {M : ℕ} {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    (10 : ℝ) ^ (-(M : ℤ)) < kirilaAlpha (kirilaJ M T) T := by
  obtain ⟨_, hbdd⟩ := kirilaJ_set_nonempty_and_bddAbove hT
  have hnot : kirilaJ M T ∉ {j : ℕ | 1 ≤ j ∧ kirilaAlpha j T ≤ (10 : ℝ) ^ (-(M : ℤ))} := by
    rw [kirilaJ_def]; exact notMem_of_csSup_lt (by omega) hbdd
  by_contra hle; push Not at hle
  exact hnot ⟨by rw [kirilaJ_def]; omega, hle⟩

/-- Upper bound `kirilaAlpha j T ≤ 20 * 10 ^ (-M)` for all `j ≤ kirilaJ M T`. -/
theorem kirilaAlpha_le_twenty_mul {M j : ℕ} {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (hj : j ≤ kirilaJ M T) :
    kirilaAlpha j T ≤ 20 * (10 : ℝ) ^ (-(M : ℤ)) := by
  obtain ⟨hne, hbdd⟩ := kirilaJ_set_nonempty_and_bddAbove hT
  have hmem := Nat.sSup_mem hne hbdd
  have hj_le := kirilaAlpha_mono hj T
  rw [kirilaJ_def, add_comm 1 _, kirilaAlpha_succ hmem.1 T] at hj_le
  exact hj_le.trans (mul_le_mul_of_nonneg_left hmem.2 (by norm_num))

/-- Dyadic block-length sum bound: for `j ≤ kirilaJ M T`,
`∑ l ∈ Icc 1 j, α_l(T) * ⌈8 * 10^(j - l)⌉₊ ≤ 360 * 10^(-M)`. -/
theorem sum_kirilaAlpha_mul_ceil_le {M j : ℕ} {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (hj : j ≤ kirilaJ M T) :
    ∑ l ∈ Finset.Icc 1 j, kirilaAlpha l T * (Nat.ceil (8 * (10 : ℝ) ^ (j - l)) : ℝ) ≤
      360 * (10 : ℝ) ^ (-(M : ℤ)) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  have hterm : ∀ l ∈ Finset.Icc 1 j,
      kirilaAlpha l T * (Nat.ceil (8 * (10 : ℝ) ^ (j - l)) : ℝ) ≤
        9 * kirilaAlpha j T * (1 / 2 : ℝ) ^ (j - l) := fun l hl ↦ by
    obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl
    have halpha_eq : kirilaAlpha l T = kirilaAlpha j T * (1 / 20 : ℝ) ^ (j - l) := by
      rw [kirilaAlpha_of_pos hl1 T, kirilaAlpha_of_pos (Nat.pos_of_ne_zero hj0) T]
      have hpow20 : (20 : ℝ) ^ (j - 1) = (20 : ℝ) ^ (l - 1) * (20 : ℝ) ^ (j - l) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow20, one_div, inv_pow]
      field_simp [(by positivity : (20 : ℝ) ^ (j - l) ≠ 0)]
    have hceil_le : (Nat.ceil (8 * (10 : ℝ) ^ (j - l)) : ℝ) ≤ 9 * (10 : ℝ) ^ (j - l) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (10 : ℝ) ^ (j - l))
      have h1_le : (1 : ℝ) ≤ (10 : ℝ) ^ (j - l) := one_le_pow₀ (by norm_num)
      linarith
    have hpow_half : (1 / 20 : ℝ) ^ (j - l) * (10 : ℝ) ^ (j - l) = (1 / 2 : ℝ) ^ (j - l) := by
      rw [← mul_pow]; congr 1; norm_num
    calc
      kirilaAlpha l T * (Nat.ceil (8 * (10 : ℝ) ^ (j - l)) : ℝ)
        ≤ kirilaAlpha l T * (9 * (10 : ℝ) ^ (j - l)) :=
            mul_le_mul_of_nonneg_left hceil_le (kirilaAlpha_nonneg l T)
      _ = 9 * kirilaAlpha j T * ((1 / 20 : ℝ) ^ (j - l) * (10 : ℝ) ^ (j - l)) := by
            rw [halpha_eq]; ring
      _ = 9 * kirilaAlpha j T * (1 / 2 : ℝ) ^ (j - l) := by rw [hpow_half]
  have hgeom_sum : ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (j - l) ≤ 2 := by
    have hbij : ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (j - l) =
        ∑ m ∈ Finset.range j, (1 / 2 : ℝ) ^ m := by
      refine Finset.sum_bij (fun l _ ↦ j - l)
        (fun l hl ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₂; omega)
        (fun m hm ↦ ⟨j - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega,
          by omega⟩, by have := Finset.mem_range.mp hm; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith [show ((1 / 2 : ℝ) ^ j - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ j by ring]
  calc
    ∑ l ∈ Finset.Icc 1 j, kirilaAlpha l T * (Nat.ceil (8 * (10 : ℝ) ^ (j - l)) : ℝ)
      ≤ ∑ l ∈ Finset.Icc 1 j, 9 * kirilaAlpha j T * (1 / 2 : ℝ) ^ (j - l) :=
          Finset.sum_le_sum hterm
    _ = 9 * kirilaAlpha j T * ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (j - l) := by
          rw [← Finset.mul_sum]
    _ ≤ 9 * kirilaAlpha j T * 2 :=
          mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg (by norm_num) (kirilaAlpha_nonneg j T))
    _ ≤ 9 * (20 * (10 : ℝ) ^ (-(M : ℤ))) * 2 := by
          gcongr; exact kirilaAlpha_le_twenty_mul hT hj
    _ = 360 * (10 : ℝ) ^ (-(M : ℤ)) := by ring

/-- When `3 ≤ M`, the dyadic block-length sum is bounded by `1 / 2`. -/
theorem sum_kirilaAlpha_mul_ceil_le_half {M j : ℕ} (hM : 3 ≤ M) {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (hj : j ≤ kirilaJ M T) :
    ∑ l ∈ Finset.Icc 1 j, kirilaAlpha l T * (Nat.ceil (8 * (10 : ℝ) ^ (j - l)) : ℝ) ≤ 1 / 2 := by
  have h1 := sum_kirilaAlpha_mul_ceil_le hT hj
  have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 1000 := by
    rw [zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
  linarith

private lemma kirilaWeight_factor_le_one {j : ℕ} (hj : 1 ≤ j) {T : ℝ} (hT : Real.exp 1 < T)
    {m : ℕ} (hm : 1 < m) :
    ((m : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T)))⁻¹ *
      (Real.log (T ^ kirilaAlpha j T / m) / Real.log (T ^ kirilaAlpha j T)) ≤ 1 := by
  have hT1 : 1 < T := lt_trans (lt_trans one_lt_two Real.exp_one_gt_two) hT
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_gt1 : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm
  have hden_pos : 0 < Real.log (T ^ kirilaAlpha j T) := by
    rw [Real.log_rpow (by linarith)]
    exact mul_pos (kirilaAlpha_pos hj hT) (Real.log_pos hT1)
  have hdiv_nn : 0 ≤ 1 / (kirilaAlpha j T * Real.log T) :=
    div_nonneg zero_le_one (mul_pos (kirilaAlpha_pos hj hT) (Real.log_pos hT1)).le
  have hinv_le1 : ((m : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_rpow hm_gt1.le hdiv_nn)
  have hlog_le1 : Real.log (T ^ kirilaAlpha j T / m) / Real.log (T ^ kirilaAlpha j T) ≤ 1 := by
    rw [div_le_one hden_pos]
    exact Real.log_le_log (div_pos (Real.rpow_pos_of_pos (by linarith) _) hm_pos)
      (div_le_self (Real.rpow_nonneg (by linarith) _) hm_gt1.le)
  by_cases hnonneg : 0 ≤ Real.log (T ^ kirilaAlpha j T / m) / Real.log (T ^ kirilaAlpha j T)
  · simpa using mul_le_mul hinv_le1 hlog_le1 hnonneg zero_le_one
  · push Not at hnonneg
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonneg.le).trans zero_le_one

/-- Upper bound `kirilaWeight Y j T p ≤ 1` on primes `p` for `1 ≤ j` and `exp 1 < T`. -/
theorem kirilaWeight_prime_le_one {Y : ℝ} {j : ℕ} (hj : 1 ≤ j) {T : ℝ} (hT : Real.exp 1 < T)
    {p : ℕ} (hp : p.Prime) :
    kirilaWeight Y j T p ≤ 1 := by
  have hlogp_pos : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have heq : kirilaWeight Y j T p =
      ((p : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T)))⁻¹ *
        (Real.log (T ^ kirilaAlpha j T / p) / Real.log (T ^ kirilaAlpha j T)) := by
    rw [kirilaWeight_def, kirilaLambda_prime hp]
    field_simp [hlogp_pos.ne']
  rw [heq]
  exact kirilaWeight_factor_le_one hj hT hp.one_lt

/-- Upper bound `kirilaWeight Y j T (p ^ 2) ≤ 1 / 2` on prime squares `p ^ 2` for `1 ≤ j` and
`exp 1 < T`. -/
theorem kirilaWeight_prime_sq_le_half {Y : ℝ} {j : ℕ} (hj : 1 ≤ j) {T : ℝ} (hT : Real.exp 1 < T)
    {p : ℕ} (hp : p.Prime) :
    kirilaWeight Y j T (p ^ 2) ≤ 1 / 2 := by
  have hlogp_pos : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  rw [kirilaWeight_def, kirilaLambda_prime_sq hp]
  split_ifs with hleY
  · have hp2_gt1 : 1 < p ^ 2 := by nlinarith [hp.two_le]
    have hlogq : Real.log (((p ^ 2 : ℕ) : ℝ)) = 2 * Real.log p := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
    have heq : Real.log p /
          ((((p ^ 2 : ℕ) : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T))) *
            Real.log (((p ^ 2 : ℕ) : ℝ))) *
          (Real.log (T ^ kirilaAlpha j T / ((p ^ 2 : ℕ) : ℝ)) / Real.log (T ^ kirilaAlpha j T)) =
        (1 / 2 : ℝ) * ((((p ^ 2 : ℕ) : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T)))⁻¹ *
          (Real.log (T ^ kirilaAlpha j T / ((p ^ 2 : ℕ) : ℝ)) /
            Real.log (T ^ kirilaAlpha j T))) := by
      rw [hlogq, div_eq_mul_inv, mul_inv, mul_inv]
      have hne : Real.log p ≠ 0 := hlogp_pos.ne'
      calc
        Real.log p * ((((p ^ 2 : ℕ) : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T)))⁻¹ *
            ((2 : ℝ)⁻¹ * (Real.log p)⁻¹)) *
            (Real.log (T ^ kirilaAlpha j T / ((p ^ 2 : ℕ) : ℝ)) / Real.log (T ^ kirilaAlpha j T))
          = (Real.log p * (Real.log p)⁻¹) * (2 : ℝ)⁻¹ *
              ((((p ^ 2 : ℕ) : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T)))⁻¹ *
                (Real.log (T ^ kirilaAlpha j T / ((p ^ 2 : ℕ) : ℝ)) /
                  Real.log (T ^ kirilaAlpha j T))) := by ring
        _ = (1 / 2 : ℝ) * ((((p ^ 2 : ℕ) : ℝ) ^ (1 / (kirilaAlpha j T * Real.log T)))⁻¹ *
              (Real.log (T ^ kirilaAlpha j T / ((p ^ 2 : ℕ) : ℝ)) /
                Real.log (T ^ kirilaAlpha j T))) := by
            rw [mul_inv_cancel₀ hne, one_mul, ← one_div 2]
    rw [heq]
    have hfac := kirilaWeight_factor_le_one hj hT hp2_gt1
    linarith
  · simp

/-- Global upper bound `kirilaWeight Y j T n ≤ 1` for all `n : ℕ` when `1 ≤ j` and `exp 1 < T`. -/
theorem kirilaWeight_le_one {Y : ℝ} {j : ℕ} (hj : 1 ≤ j) {T : ℝ} (hT : Real.exp 1 < T)
    (n : ℕ) :
    kirilaWeight Y j T n ≤ 1 := by
  by_cases hcond : n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2 ∧ (n : ℝ) ≤ Y
  · rcases hcond with hp | ⟨p, hp, rfl, _⟩
    · exact kirilaWeight_prime_le_one hj hT hp
    · exact (kirilaWeight_prime_sq_le_half hj hT hp).trans (by norm_num)
  · have h0 : kirilaLambda Y n = 0 := by
      simp only [kirilaLambda_def, ite_eq_right_iff]
      exact fun h ↦ False.elim (hcond h)
    rw [kirilaWeight_def, h0]
    simp

end RiemannZeta.DerivativeMoments

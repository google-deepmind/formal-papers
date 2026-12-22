module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite $q$-Hypergeometric Foundations for Warnaar's Rational $\mathrm{A}_2^{(1)}$ Bailey Tree

This module establishes the finite $q$-hypergeometric identities underlying Warnaar's rational
$\mathrm{A}_2^{(1)}$ Bailey tree over an arbitrary field `K` with a nonzero base `q : K` such that
`1 - q ^ (n + 1) ≠ 0` for all `n : ℕ` (a condition satisfied in particular over `ℂ` whenever
`0 < ‖q‖ < 1`, or over `ℚ` for any `q ∉ {0, 1, -1}`).

## Main declarations

* `QSeries.A2Bailey.invQPoch`: the integer-indexed reciprocal finite $q$-Pochhammer symbol
  `1 / (q; q)_n` for `n ≥ 0` and `0` for `n < 0`, together with its recurrence
  `invQPoch_sub_one`, `one_sub_mul_invQPoch_succ`, and Gaussian $q$-binomial relation
  `qBinom_eq_qPochhammer_mul_invQPoch`.
* `QSeries.A2Bailey.sum_invQPoch_three`, `QSeries.A2Bailey.sum_Icc_invQPoch_three`,
  `QSeries.A2Bailey.sum_Icc_of_le_invQPoch_three`, `QSeries.A2Bailey.sum_Icc_int_invQPoch_three`:
  the three-factor finite $q$-summation identity
  $\sum_{u=0}^{R} q^{u(u+S)} / ((q)_u (q)_{R-u} (q)_{u+S}) = 1 / ((q)_R (q)_{R+S})$ for all
  `R : ℕ` and `S : ℤ`.
* `QSeries.A2Bailey.qChuVandermonde_invQPoch`, `QSeries.A2Bailey.qChuVandermonde_invQPoch_dual`:
  the primary and dual reciprocal-$q$-Pochhammer forms of the finite $q$-Chu--Vandermonde identity
  for all `M N : ℕ` and `c : ℤ`.
* `QSeries.A2Bailey.master_a2_bailey_two_param`: the two-parameter $\mathrm{A}_2^{(1)}$ master
  double-sum identity for all `M N : ℕ` and `c₁ c₂ : ℤ`.
* `QSeries.A2Bailey.master_a2_bailey`: the general shifted three-parameter $\mathrm{A}_2^{(1)}$
  master double-sum identity for all `M N u : ℕ` and `a : Fin 3 → ℤ` with
  `∃ i, a i ≤ 0` and `∃ j, (u : ℤ) - a j ≤ 0`.
* `QSeries.A2Bailey.rat_one_sub_half_pow_ne_zero`,
  `QSeries.A2Bailey.invQPoch_rat_half_two_ne_zero`, `QSeries.A2Bailey.invQPoch_rat_half_neg_one`,
  `QSeries.A2Bailey.master_a2_bailey_two_param_rat_witness`,
  `QSeries.A2Bailey.master_a2_bailey_rat_witness`: concrete non-vacuity witnesses over `ℚ`.
-/

@[expose] public section

namespace QSeries.A2Bailey

section InvQPoch

variable {K : Type*} [Field K]

/-- The integer-indexed reciprocal finite $q$-Pochhammer symbol: `(q; q)_n⁻¹` for `n ≥ 0` and `0`
for `n < 0`. -/
def invQPoch (q : K) (n : ℤ) : K :=
  if 0 ≤ n then (TauCeti.qPochhammer q q n.toNat)⁻¹ else 0

/-- Explicit piecewise definition of `QSeries.A2Bailey.invQPoch`. -/
theorem invQPoch_def (q : K) (n : ℤ) :
    invQPoch q n = if 0 ≤ n then (TauCeti.qPochhammer q q n.toNat)⁻¹ else 0 :=
  rfl

/-- For negative integers `n < 0`, `invQPoch q n = 0`. -/
@[simp, grind =]
theorem invQPoch_of_neg (q : K) {n : ℤ} (hn : n < 0) : invQPoch q n = 0 := by
  rw [invQPoch_def, ite_eq_right (not_le.mpr hn)]

/-- For natural numbers `n : ℕ`, `invQPoch q n = (TauCeti.qPochhammer q q n)⁻¹`. -/
@[simp, grind =]
theorem invQPoch_natCast (q : K) (n : ℕ) :
    invQPoch q (n : ℤ) = (TauCeti.qPochhammer q q n)⁻¹ := by
  simp [invQPoch_def]

/-- At `n = 0`, `invQPoch q 0 = 1`. -/
@[simp, grind =]
theorem invQPoch_zero (q : K) : invQPoch q 0 = 1 := by
  simpa using invQPoch_natCast q 0

/-- For nonnegative integers `0 ≤ n`, `invQPoch q n = (TauCeti.qPochhammer q q n.toNat)⁻¹`. -/
theorem invQPoch_of_nonneg (q : K) {n : ℤ} (hn : 0 ≤ n) :
    invQPoch q n = (TauCeti.qPochhammer q q n.toNat)⁻¹ := by
  rw [invQPoch_def, ite_eq_left hn]

/-- If `1 - q ^ (n + 1) ≠ 0` for all `n : ℕ`, then `(q; q)_m ≠ 0` for all `m : ℕ`. -/
theorem qPochhammer_self_ne_zero {q : K} (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer q q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  apply hq k
  rw [pow_succ', hk, sub_self]

/-- For nonnegative integers `0 ≤ n`, `invQPoch q n ≠ 0` whenever `1 - q ^ (k + 1) ≠ 0` for all
`k : ℕ`. -/
theorem invQPoch_ne_zero_of_nonneg {q : K} (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    {n : ℤ} (hn : 0 ≤ n) : invQPoch q n ≠ 0 := by
  rw [invQPoch_of_nonneg q hn]
  exact inv_ne_zero (qPochhammer_self_ne_zero hq n.toNat)

/-- Universal recurrence `invQPoch q (n - 1) = (1 - q ^ n) * invQPoch q n` valid for all `n : ℤ`
whenever `1 - q ^ (k + 1) ≠ 0` for all `k : ℕ`. -/
theorem invQPoch_sub_one {q : K} (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) (n : ℤ) :
    invQPoch q (n - 1) = (1 - q ^ n) * invQPoch q n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [invQPoch_of_neg q (by omega), invQPoch_of_neg q hn, mul_zero]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, invQPoch_natCast, invQPoch_natCast,
      zpow_natCast, TauCeti.qPochhammer_succ, ← pow_succ', mul_inv,
      mul_comm (TauCeti.qPochhammer q q k)⁻¹, ← mul_assoc, mul_inv_cancel₀ (hq k), one_mul]

/-- Forward recurrence `(1 - q ^ (n + 1)) * invQPoch q (n + 1) = invQPoch q n` valid for all
`n : ℤ` whenever `1 - q ^ (k + 1) ≠ 0` for all `k : ℕ`. -/
theorem one_sub_mul_invQPoch_succ {q : K} (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) (n : ℤ) :
    (1 - q ^ (n + 1)) * invQPoch q (n + 1) = invQPoch q n := by
  have h := invQPoch_sub_one hq (n + 1)
  rw [add_sub_cancel_right] at h
  exact h.symm

/-- Denominator-cleared $q$-Pochhammer identity for `QAnalogue.qBinom` over any commutative ring. -/
private theorem qBinom_mul_qPochhammer_mul_qPochhammer {R : Type*} [CommRing R] (q : R)
    {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q n k * (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) =
      TauCeti.qPochhammer q q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hkn) with rfl | hlt
      · simp
      · have hk1 : k + 1 ≤ n := by omega
        have hk0 : k ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hpow : q ^ (k + 1) * (q * q ^ (n - (k + 1))) = q * q ^ n := by
          rw [← pow_succ', ← pow_succ', ← pow_add,
            show k + 1 + (n - (k + 1) + 1) = n + 1 by omega]
        have hpow' : q * q ^ k = q ^ (k + 1) := by rw [pow_succ']
        rw [QAnalogue.qBinom_succ_succ, add_mul, TauCeti.qPochhammer_succ q q n]
        have h1 : q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) *
            (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer q q (n + 1 - (k + 1))) =
            q ^ (k + 1) * (1 - q * q ^ (n - (k + 1))) * TauCeti.qPochhammer q q n := by
          rw [hsub, TauCeti.qPochhammer_succ q q (n - (k + 1)), ← ih hk1]
          ring
        have h2 : QAnalogue.qBinom q n k *
            (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer q q (n + 1 - (k + 1))) =
            (1 - q * q ^ k) * TauCeti.qPochhammer q q n := by
          rw [show n + 1 - (k + 1) = n - k by omega, TauCeti.qPochhammer_succ q q k, ← ih hk0]
          ring
        rw [h1, h2]
        linear_combination -TauCeti.qPochhammer q q n * hpow -
          TauCeti.qPochhammer q q n * hpow'

/-- Expressing the Gaussian $q$-binomial coefficient `QAnalogue.qBinom q n k` in terms of
`TauCeti.qPochhammer` and `invQPoch` for all `n k : ℕ` (including `n < k`, where both sides are
zero) whenever `1 - q ^ (m + 1) ≠ 0` for all `m : ℕ`. -/
theorem qBinom_eq_qPochhammer_mul_invQPoch {q : K} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    (n k : ℕ) :
    QAnalogue.qBinom q n k =
      TauCeti.qPochhammer q q n * invQPoch q k * invQPoch q ((n : ℤ) - k) := by
  rcases le_or_gt k n with hkn | hnk
  · rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega, invQPoch_natCast, invQPoch_natCast]
    have hden : TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k) ≠ 0 :=
      mul_ne_zero (qPochhammer_self_ne_zero hq k) (qPochhammer_self_ne_zero hq (n - k))
    have hmul := qBinom_mul_qPochhammer_mul_qPochhammer q hkn
    calc
      QAnalogue.qBinom q n k
        = QAnalogue.qBinom q n k *
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) *
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k))⁻¹ := by
          rw [mul_inv_cancel_right₀ hden]
      _ = TauCeti.qPochhammer q q n * (TauCeti.qPochhammer q q k)⁻¹ *
            (TauCeti.qPochhammer q q (n - k))⁻¹ := by
          rw [hmul, mul_inv]; ring
  · rw [QAnalogue.qBinom_eq_zero_of_lt q hnk,
      invQPoch_of_neg q (n := (n : ℤ) - k) (by omega), mul_zero]

end InvQPoch

section SumThree

variable {K : Type*} [Field K]

/-- Algebraic splitting identity `(1 - q^a) = (1 - q^(a - b)) + q^(a - b) * (1 - q^b)`. -/
private theorem one_sub_zpow_split {q : K} (hq0 : q ≠ 0) (a b : ℤ) :
    1 - q ^ a = (1 - q ^ (a - b)) + q ^ (a - b) * (1 - q ^ b) := by
  have hpow : q ^ (a - b) * q ^ b = q ^ a := by rw [← zpow_add₀ hq0, sub_add_cancel]
  linear_combination hpow

/-- Three-factor finite $q$-summation identity: for all `R : ℕ` and `S : ℤ`,
$$\sum_{u=0}^{R} q^{u(u+S)} \frac{1}{(q)_u (q)_{R-u} (q)_{u+S}}
  = \frac{1}{(q)_R (q)_{R+S}}.$$ -/
theorem sum_invQPoch_three {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (R : ℕ) (S : ℤ) :
    ∑ u ∈ Finset.range (R + 1),
      q ^ ((u : ℤ) * ((u : ℤ) + S)) * invQPoch q u * invQPoch q ((R : ℤ) - u) *
        invQPoch q ((u : ℤ) + S)
    = invQPoch q R * invQPoch q ((R : ℤ) + S) := by
  induction R generalizing S with
  | zero => simp
  | succ R ih =>
    apply mul_left_cancel₀ (show 1 - q ^ ((R + 1 : ℕ) : ℤ) ≠ 0 by rw [zpow_natCast]; exact hq R)
    rw [Finset.mul_sum]
    have hsplit : ∀ u : ℕ,
        (1 - q ^ ((R + 1 : ℕ) : ℤ)) *
          (q ^ ((u : ℤ) * ((u : ℤ) + S)) * invQPoch q u *
            invQPoch q (((R + 1 : ℕ) : ℤ) - u) * invQPoch q ((u : ℤ) + S))
        = (q ^ ((u : ℤ) * ((u : ℤ) + S)) * invQPoch q u *
            invQPoch q ((R : ℤ) - u) * invQPoch q ((u : ℤ) + S))
          + q ^ (((R + 1 : ℕ) : ℤ) - u) *
              (q ^ ((u : ℤ) * ((u : ℤ) + S)) * invQPoch q ((u : ℤ) - 1) *
                invQPoch q (((R + 1 : ℕ) : ℤ) - u) * invQPoch q ((u : ℤ) + S)) := fun u ↦ by
      have hsub1 : (1 - q ^ (((R + 1 : ℕ) : ℤ) - u)) * invQPoch q (((R + 1 : ℕ) : ℤ) - u) =
          invQPoch q ((R : ℤ) - u) := by
        rw [← invQPoch_sub_one hq, show (((R + 1 : ℕ) : ℤ) - u) - 1 = (R : ℤ) - u by omega]
      rw [one_sub_zpow_split hq0 ((R + 1 : ℕ) : ℤ) u, add_mul]
      congr 1
      · linear_combination
          (q ^ ((u : ℤ) * ((u : ℤ) + S)) * invQPoch q u * invQPoch q ((u : ℤ) + S)) * hsub1
      · linear_combination
          (q ^ (((R + 1 : ℕ) : ℤ) - u) * q ^ ((u : ℤ) * ((u : ℤ) + S)) *
            invQPoch q (((R + 1 : ℕ) : ℤ) - u) * invQPoch q ((u : ℤ) + S)) *
          (invQPoch_sub_one hq (u : ℤ)).symm
    have h1 :
        ∑ u ∈ Finset.range (R + 1 + 1),
          q ^ ((u : ℤ) * ((u : ℤ) + S)) * invQPoch q u *
            invQPoch q ((R : ℤ) - u) * invQPoch q ((u : ℤ) + S)
        = invQPoch q R * invQPoch q ((R : ℤ) + S) := by
      rw [Finset.sum_range_succ,
        invQPoch_of_neg q (n := (R : ℤ) - ((R + 1 : ℕ) : ℤ)) (by omega),
        mul_zero, zero_mul, add_zero]
      exact ih S
    have h2 :
        ∑ u ∈ Finset.range (R + 1 + 1),
          q ^ (((R + 1 : ℕ) : ℤ) - u) *
            (q ^ ((u : ℤ) * ((u : ℤ) + S)) * invQPoch q ((u : ℤ) - 1) *
              invQPoch q (((R + 1 : ℕ) : ℤ) - u) * invQPoch q ((u : ℤ) + S))
        = q ^ (((R + 1 : ℕ) : ℤ) + S) * (invQPoch q R * invQPoch q ((R : ℤ) + (S + 1))) := by
      rw [Finset.sum_range_succ',
        invQPoch_of_neg q (n := ((0 : ℕ) : ℤ) - 1) (by omega),
        mul_zero, zero_mul, zero_mul, mul_zero, add_zero, ← ih (S + 1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hexp : (((R + 1 : ℕ) : ℤ) - ((v + 1 : ℕ) : ℤ)) +
          ((v + 1 : ℕ) : ℤ) * (((v + 1 : ℕ) : ℤ) + S) =
          (((R + 1 : ℕ) : ℤ) + S) + (v : ℤ) * ((v : ℤ) + (S + 1)) := by push_cast; ring
      have hqeq : q ^ (((R + 1 : ℕ) : ℤ) - ((v + 1 : ℕ) : ℤ)) *
          q ^ (((v + 1 : ℕ) : ℤ) * (((v + 1 : ℕ) : ℤ) + S)) =
          q ^ (((R + 1 : ℕ) : ℤ) + S) * q ^ ((v : ℤ) * ((v : ℤ) + (S + 1))) := by
        rw [← zpow_add₀ hq0, hexp, zpow_add₀ hq0]
      rw [show (((v + 1 : ℕ) : ℤ) - 1) = (v : ℤ) by omega,
        show (((R + 1 : ℕ) : ℤ) - ((v + 1 : ℕ) : ℤ)) = (R : ℤ) - (v : ℤ) by omega,
        show ((v + 1 : ℕ) : ℤ) + S = (v : ℤ) + (S + 1) by omega]
      rw [show (((R + 1 : ℕ) : ℤ) - ((v + 1 : ℕ) : ℤ)) = (R : ℤ) - (v : ℤ) by omega,
        show ((v + 1 : ℕ) : ℤ) + S = (v : ℤ) + (S + 1) by omega] at hqeq
      linear_combination
        (invQPoch q v * invQPoch q ((R : ℤ) - v) * invQPoch q ((v : ℤ) + (S + 1))) * hqeq
    calc
      ∑ u ∈ Finset.range (R + 1 + 1),
          (1 - q ^ ((R + 1 : ℕ) : ℤ)) *
            (q ^ ((u : ℤ) * ((u : ℤ) + S)) * invQPoch q u *
              invQPoch q (((R + 1 : ℕ) : ℤ) - u) * invQPoch q ((u : ℤ) + S))
        = invQPoch q R * invQPoch q ((R : ℤ) + S) +
          q ^ (((R + 1 : ℕ) : ℤ) + S) * (invQPoch q R * invQPoch q ((R : ℤ) + (S + 1))) := by
          rw [← h1, ← h2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ hsplit u
      _ = (1 - q ^ ((R + 1 : ℕ) : ℤ)) *
            (invQPoch q (R + 1 : ℕ) * invQPoch q (((R + 1 : ℕ) : ℤ) + S)) := by
          rw [show (R : ℤ) + (S + 1) = ((R + 1 : ℕ) : ℤ) + S by omega,
            show (R : ℤ) + S = (((R + 1 : ℕ) : ℤ) + S) - 1 by omega,
            invQPoch_sub_one hq (((R + 1 : ℕ) : ℤ) + S),
            show (R : ℤ) = ((R + 1 : ℕ) : ℤ) - 1 by omega,
            invQPoch_sub_one hq ((R + 1 : ℕ) : ℤ)]
          ring

/-- Interval `Finset.Icc (0 : ℤ) R` form of `QSeries.A2Bailey.sum_invQPoch_three`. -/
theorem sum_Icc_invQPoch_three {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (R : ℕ) (S : ℤ) :
    ∑ u ∈ Finset.Icc (0 : ℤ) R,
      q ^ (u * (u + S)) * invQPoch q u * invQPoch q ((R : ℤ) - u) * invQPoch q (u + S)
    = invQPoch q R * invQPoch q ((R : ℤ) + S) := by
  rw [← sum_invQPoch_three hq0 hq R S]
  refine Finset.sum_nbij' (fun u : ℤ ↦ u.toNat) (fun u : ℕ ↦ (u : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega
  · intro u hu; rw [Finset.mem_range] at hu; rw [Finset.mem_Icc]; omega
  · intro u hu; rw [Finset.mem_Icc] at hu; omega
  · intro u _; exact Int.toNat_natCast u
  · intro u hu; rw [Finset.mem_Icc] at hu; rw [Int.toNat_of_nonneg hu.1]

/-- Superset-interval `Finset.Icc a b` form of `QSeries.A2Bailey.sum_invQPoch_three`: whenever
`a ≤ 0` and `(R : ℤ) ≤ b`, all terms outside `[0, R]` vanish so the sum over `Finset.Icc a b`
equals `invQPoch q R * invQPoch q (R + S)`. -/
theorem sum_Icc_of_le_invQPoch_three {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    {a b : ℤ} {R : ℕ} (ha : a ≤ 0) (hb : (R : ℤ) ≤ b) (S : ℤ) :
    ∑ u ∈ Finset.Icc a b,
      q ^ (u * (u + S)) * invQPoch q u * invQPoch q ((R : ℤ) - u) * invQPoch q (u + S)
    = invQPoch q R * invQPoch q ((R : ℤ) + S) := by
  rw [← sum_Icc_invQPoch_three hq0 hq R S]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc ha hb) fun u _ hu ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with hlt | hgt
  · rw [invQPoch_of_neg q hlt, mul_zero, zero_mul, zero_mul]
  · rw [invQPoch_of_neg q (n := (R : ℤ) - u) (by omega), mul_zero, zero_mul]

/-- Integer-parameter form of `QSeries.A2Bailey.sum_Icc_of_le_invQPoch_three`: for any `a b R S : ℤ`
with `a ≤ 0` and `R ≤ b` (including `R < 0`, where both sides are zero),
$$\sum_{u \in [a, b]} q^{u(u+S)} \frac{1}{(q)_u (q)_{R-u} (q)_{u+S}}
  = \frac{1}{(q)_R (q)_{R+S}}.$$ -/
theorem sum_Icc_int_invQPoch_three {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    {a b R : ℤ} (ha : a ≤ 0) (hb : R ≤ b) (S : ℤ) :
    ∑ u ∈ Finset.Icc a b,
      q ^ (u * (u + S)) * invQPoch q u * invQPoch q (R - u) * invQPoch q (u + S)
    = invQPoch q R * invQPoch q (R + S) := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [invQPoch_of_neg q hR, zero_mul]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rcases lt_or_ge u 0 with hu | hu
    · rw [invQPoch_of_neg q hu, mul_zero, zero_mul, zero_mul]
    · rw [invQPoch_of_neg q (n := R - u) (by omega), mul_zero, zero_mul]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, R = (r : ℤ) := ⟨R.toNat, by omega⟩
    exact sum_Icc_of_le_invQPoch_three hq0 hq ha hb S

end SumThree

section QChuVandermonde

variable {K : Type*} [Field K]

/-- Finite $q$-Chu--Vandermonde identity in reciprocal $q$-Pochhammer form:
for all `M N : ℕ` and `c : ℤ`,
$$\sum_{j=0}^{M} q^{j(j+c)} \frac{1}{(q)_j (q)_{j+c} (q)_{M-j} (q)_{N-c-j}}
  = \frac{(q)_{M+N}}{(q)_M (q)_N (q)_{M+c} (q)_{N-c}}.$$ -/
theorem qChuVandermonde_invQPoch {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (M N : ℕ) (c : ℤ) :
    ∑ j ∈ Finset.Icc (0 : ℤ) M,
      q ^ (j * (j + c)) * invQPoch q j * invQPoch q (j + c) *
        invQPoch q ((M : ℤ) - j) * invQPoch q ((N : ℤ) - c - j)
    = TauCeti.qPochhammer q q (M + N) * invQPoch q M * invQPoch q N *
        invQPoch q ((M : ℤ) + c) * invQPoch q ((N : ℤ) - c) := by
  induction M generalizing c with
  | zero =>
    simp only [Nat.cast_zero, Finset.Icc_self, Finset.sum_singleton, zero_mul, zpow_zero, one_mul,
      invQPoch_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one]
    rw [invQPoch_natCast, mul_inv_cancel₀ (qPochhammer_self_ne_zero hq N), one_mul]
  | succ M ih =>
    apply mul_left_cancel₀ (show 1 - q ^ ((M + 1 : ℕ) : ℤ) ≠ 0 by rw [zpow_natCast]; exact hq M)
    rw [Finset.mul_sum]
    have hsplit : ∀ j : ℤ,
        (1 - q ^ ((M + 1 : ℕ) : ℤ)) *
          (q ^ (j * (j + c)) * invQPoch q j * invQPoch q (j + c) *
            invQPoch q (((M + 1 : ℕ) : ℤ) - j) * invQPoch q ((N : ℤ) - c - j))
        = (q ^ (j * (j + c)) * invQPoch q j * invQPoch q (j + c) *
            invQPoch q ((M : ℤ) - j) * invQPoch q ((N : ℤ) - c - j))
          + q ^ (((M + 1 : ℕ) : ℤ) - j) *
              (q ^ (j * (j + c)) * invQPoch q (j - 1) * invQPoch q (j + c) *
                invQPoch q (((M + 1 : ℕ) : ℤ) - j) * invQPoch q ((N : ℤ) - c - j)) := fun j ↦ by
      have hsub1 : (1 - q ^ (((M + 1 : ℕ) : ℤ) - j)) * invQPoch q (((M + 1 : ℕ) : ℤ) - j) =
          invQPoch q ((M : ℤ) - j) := by
        rw [← invQPoch_sub_one hq, show (((M + 1 : ℕ) : ℤ) - j) - 1 = (M : ℤ) - j by omega]
      rw [one_sub_zpow_split hq0 ((M + 1 : ℕ) : ℤ) j, add_mul]
      congr 1
      · linear_combination
          (q ^ (j * (j + c)) * invQPoch q j * invQPoch q (j + c) *
            invQPoch q ((N : ℤ) - c - j)) * hsub1
      · linear_combination
          (q ^ (((M + 1 : ℕ) : ℤ) - j) * q ^ (j * (j + c)) * invQPoch q (j + c) *
            invQPoch q (((M + 1 : ℕ) : ℤ) - j) * invQPoch q ((N : ℤ) - c - j)) *
          (invQPoch_sub_one hq j).symm
    have hsum1 :
        ∑ j ∈ Finset.Icc (0 : ℤ) (M + 1 : ℕ),
          q ^ (j * (j + c)) * invQPoch q j * invQPoch q (j + c) *
            invQPoch q ((M : ℤ) - j) * invQPoch q ((N : ℤ) - c - j)
        = TauCeti.qPochhammer q q (M + N) * invQPoch q M * invQPoch q N *
            invQPoch q ((M : ℤ) + c) * invQPoch q ((N : ℤ) - c) := by
      rw [← ih c]
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j _ hj ↦ ?_).symm
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      rcases hj with hlt | hgt
      · rw [invQPoch_of_neg q hlt, mul_zero, zero_mul, zero_mul, zero_mul]
      · rw [invQPoch_of_neg q (n := (M : ℤ) - j) (by omega), mul_zero, zero_mul]
    have hsum2 :
        ∑ j ∈ Finset.Icc (0 : ℤ) (M + 1 : ℕ),
          q ^ (((M + 1 : ℕ) : ℤ) - j) *
            (q ^ (j * (j + c)) * invQPoch q (j - 1) * invQPoch q (j + c) *
              invQPoch q (((M + 1 : ℕ) : ℤ) - j) * invQPoch q ((N : ℤ) - c - j))
        = q ^ ((M : ℤ) + c + 1) *
            (TauCeti.qPochhammer q q (M + N) * invQPoch q M * invQPoch q N *
              invQPoch q ((M : ℤ) + (c + 1)) * invQPoch q ((N : ℤ) - (c + 1))) := by
      rw [← ih (c + 1), Finset.mul_sum]
      rw [(Finset.sum_subset (Finset.Icc_subset_Icc_left (a₁ := (0 : ℤ)) (a₂ := (1 : ℤ)) (by omega))
        fun j hj1 hj2 ↦ by
          rw [Finset.mem_Icc] at hj1 hj2
          rw [invQPoch_of_neg q (by omega), mul_zero, zero_mul, zero_mul, zero_mul, mul_zero]).symm]
      refine Finset.sum_nbij' (fun j ↦ j - 1) (fun k ↦ k + 1)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun j _ ↦ by omega) (fun k _ ↦ by omega) fun j _ ↦ ?_
      have hqeq : q ^ (((M + 1 : ℕ) : ℤ) - j) * q ^ (j * (j + c)) =
          q ^ ((M : ℤ) + c + 1) * q ^ ((j - 1) * ((j - 1) + (c + 1))) := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; push_cast; ring
      rw [show j + c = (j - 1) + (c + 1) by omega,
        show (((M + 1 : ℕ) : ℤ) - j) = (M : ℤ) - (j - 1) by omega,
        show (N : ℤ) - c - j = (N : ℤ) - (c + 1) - (j - 1) by omega]
      rw [show j + c = (j - 1) + (c + 1) by omega,
        show (((M + 1 : ℕ) : ℤ) - j) = (M : ℤ) - (j - 1) by omega] at hqeq
      linear_combination
        (invQPoch q (j - 1) * invQPoch q ((j - 1) + (c + 1)) *
          invQPoch q ((M : ℤ) - (j - 1)) * invQPoch q ((N : ℤ) - (c + 1) - (j - 1))) * hqeq
    rw [Finset.sum_congr rfl (fun j _ ↦ hsplit j), Finset.sum_add_distrib, hsum1, hsum2]
    have hpow : q ^ ((M : ℤ) + c + 1) * q ^ ((N : ℤ) - c) = q ^ (((M + N) + 1 : ℕ) : ℤ) := by
      rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
    have hcomb : (1 - q ^ (((M + 1 : ℕ) : ℤ) + c)) +
        q ^ ((M : ℤ) + c + 1) * (1 - q ^ ((N : ℤ) - c)) = 1 - q ^ (((M + N) + 1 : ℕ) : ℤ) := by
      rw [show (((M + 1 : ℕ) : ℤ) + c) = (M : ℤ) + c + 1 by push_cast; ring]
      linear_combination -hpow
    have hM1 : invQPoch q (M : ℤ) = (1 - q ^ ((M + 1 : ℕ) : ℤ)) * invQPoch q (M + 1 : ℕ) := by
      rw [show (M : ℤ) = ((M + 1 : ℕ) : ℤ) - 1 by omega, invQPoch_sub_one hq]
    have hMc1 : invQPoch q ((M : ℤ) + c) =
        (1 - q ^ (((M + 1 : ℕ) : ℤ) + c)) * invQPoch q (((M + 1 : ℕ) : ℤ) + c) := by
      rw [show (M : ℤ) + c = (((M + 1 : ℕ) : ℤ) + c) - 1 by omega, invQPoch_sub_one hq]
    have hNc1 : invQPoch q ((N : ℤ) - (c + 1)) =
        (1 - q ^ ((N : ℤ) - c)) * invQPoch q ((N : ℤ) - c) := by
      rw [show (N : ℤ) - (c + 1) = ((N : ℤ) - c) - 1 by omega, invQPoch_sub_one hq]
    rw [show M + 1 + N = (M + N) + 1 by omega, TauCeti.qPochhammer_succ,
      show q * q ^ (M + N) = q ^ (((M + N) + 1 : ℕ) : ℤ) by rw [zpow_natCast, pow_succ'],
      show (M : ℤ) + (c + 1) = ((M + 1 : ℕ) : ℤ) + c by omega, hM1, hMc1, hNc1]
    linear_combination
      ((1 - q ^ ((M + 1 : ℕ) : ℤ)) *
        (TauCeti.qPochhammer q q (M + N) * invQPoch q (M + 1 : ℕ) * invQPoch q N *
          invQPoch q (((M + 1 : ℕ) : ℤ) + c) * invQPoch q ((N : ℤ) - c))) * hcomb

/-- Dual form of the finite $q$-Chu--Vandermonde identity: obtained from
`QSeries.A2Bailey.qChuVandermonde_invQPoch` via the involution `j ↦ M - j` and `c' = N - M - c`. -/
theorem qChuVandermonde_invQPoch_dual {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (M N : ℕ) (c : ℤ) :
    ∑ j ∈ Finset.Icc (0 : ℤ) M,
      q ^ (((M : ℤ) - j) * ((N : ℤ) - c - j)) * invQPoch q ((M : ℤ) - j) * invQPoch q j *
        invQPoch q (j + c) * invQPoch q ((N : ℤ) - c - j)
    = TauCeti.qPochhammer q q (M + N) * invQPoch q M * invQPoch q N *
        invQPoch q ((M : ℤ) + c) * invQPoch q ((N : ℤ) - c) := by
  have h := qChuVandermonde_invQPoch hq0 hq M N ((N : ℤ) - (M : ℤ) - c)
  calc
    ∑ j ∈ Finset.Icc (0 : ℤ) M,
        q ^ (((M : ℤ) - j) * ((N : ℤ) - c - j)) * invQPoch q ((M : ℤ) - j) * invQPoch q j *
          invQPoch q (j + c) * invQPoch q ((N : ℤ) - c - j)
      = ∑ j' ∈ Finset.Icc (0 : ℤ) M,
          q ^ (j' * (j' + ((N : ℤ) - (M : ℤ) - c))) * invQPoch q j' *
            invQPoch q (j' + ((N : ℤ) - (M : ℤ) - c)) * invQPoch q ((M : ℤ) - j') *
            invQPoch q ((N : ℤ) - ((N : ℤ) - (M : ℤ) - c) - j') := by
          refine Finset.sum_nbij' (fun j ↦ (M : ℤ) - j) (fun j' ↦ (M : ℤ) - j')
            (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
            (fun j' hj' ↦ by rw [Finset.mem_Icc] at hj' ⊢; omega)
            (fun j _ ↦ by omega) (fun j' _ ↦ by omega) fun j _ ↦ ?_
          rw [show (M : ℤ) - j + ((N : ℤ) - (M : ℤ) - c) = (N : ℤ) - c - j by omega,
            show (M : ℤ) - ((M : ℤ) - j) = j by omega,
            show (N : ℤ) - ((N : ℤ) - (M : ℤ) - c) - ((M : ℤ) - j) = j + c by omega]
          ring
    _ = TauCeti.qPochhammer q q (M + N) * invQPoch q M * invQPoch q N *
          invQPoch q ((M : ℤ) + c) * invQPoch q ((N : ℤ) - c) := by
          rw [h, show (M : ℤ) + ((N : ℤ) - (M : ℤ) - c) = (N : ℤ) - c by omega,
            show (N : ℤ) - ((N : ℤ) - (M : ℤ) - c) = (M : ℤ) + c by omega]
          ring

end QChuVandermonde

section MasterIdentity

variable {K : Type*} [Field K]

/-- Termwise expansion of the summand in `master_a2_bailey_two_param` via the dual
$q$-Chu--Vandermonde identity. -/
private lemma master_two_param_expand {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (M N : ℕ) (c₁ c₂ : ℤ) {m n : ℤ} (hm : m ∈ Finset.Icc (0 : ℤ) M)
    (hn : n ∈ Finset.Icc (0 : ℤ) N) :
    q ^ (m ^ 2 - m * n + n ^ 2 + (c₁ + c₂) * (m - n))
      * TauCeti.qPochhammer q q (m + n).toNat
      * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
      * invQPoch q m * invQPoch q n
      * invQPoch q (m + c₁) * invQPoch q (n - c₁)
      * invQPoch q (m + c₂) * invQPoch q (n - c₂) =
    ∑ j ∈ Finset.Icc (0 : ℤ) M,
      (q ^ (-(c₁ * c₂)) * q ^ (j * (j + c₁)) * invQPoch q j * invQPoch q (j + c₁)) *
      (q ^ ((m - j) * ((m - j) + (j + c₂))) * invQPoch q (m - j)
        * invQPoch q ((M : ℤ) - m) * invQPoch q (m + c₂)) *
      (q ^ ((n - c₁ - j) * ((n - c₁ - j) + (j + c₁ - c₂))) * invQPoch q (n - c₁ - j)
        * invQPoch q ((N : ℤ) - n) * invQPoch q (n - c₂)) := by
  rw [Finset.mem_Icc] at hm hn
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = (m' : ℤ) := ⟨m.toNat, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = (n' : ℤ) := ⟨n.toNat, by omega⟩
  have hwiden :
      ∑ j ∈ Finset.Icc (0 : ℤ) m',
        q ^ (((m' : ℤ) - j) * ((n' : ℤ) - c₁ - j)) * invQPoch q ((m' : ℤ) - j) *
          invQPoch q j * invQPoch q (j + c₁) * invQPoch q ((n' : ℤ) - c₁ - j)
      = ∑ j ∈ Finset.Icc (0 : ℤ) M,
          q ^ (((m' : ℤ) - j) * ((n' : ℤ) - c₁ - j)) * invQPoch q ((m' : ℤ) - j) *
            invQPoch q j * invQPoch q (j + c₁) * invQPoch q ((n' : ℤ) - c₁ - j) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm.2) fun j _ hj ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rcases hj with hlt | hgt
    · rw [invQPoch_of_neg q hlt, mul_zero, zero_mul, zero_mul]
    · rw [invQPoch_of_neg q (by omega), mul_zero, zero_mul, zero_mul, zero_mul]
  rw [show ((m' : ℤ) + (n' : ℤ)).toNat = m' + n' by omega]
  calc
    q ^ ((m' : ℤ) ^ 2 - (m' : ℤ) * (n' : ℤ) + (n' : ℤ) ^ 2 + (c₁ + c₂) * ((m' : ℤ) - (n' : ℤ)))
        * TauCeti.qPochhammer q q (m' + n')
        * invQPoch q ((M : ℤ) - (m' : ℤ)) * invQPoch q ((N : ℤ) - (n' : ℤ))
        * invQPoch q (m' : ℤ) * invQPoch q (n' : ℤ)
        * invQPoch q ((m' : ℤ) + c₁) * invQPoch q ((n' : ℤ) - c₁)
        * invQPoch q ((m' : ℤ) + c₂) * invQPoch q ((n' : ℤ) - c₂)
      = (q ^ ((m' : ℤ) ^ 2 - (m' : ℤ) * (n' : ℤ) + (n' : ℤ) ^ 2 +
            (c₁ + c₂) * ((m' : ℤ) - (n' : ℤ)))
          * invQPoch q ((M : ℤ) - (m' : ℤ)) * invQPoch q ((N : ℤ) - (n' : ℤ))
          * invQPoch q ((m' : ℤ) + c₂) * invQPoch q ((n' : ℤ) - c₂))
        * (TauCeti.qPochhammer q q (m' + n') * invQPoch q m' * invQPoch q n'
            * invQPoch q ((m' : ℤ) + c₁) * invQPoch q ((n' : ℤ) - c₁)) := by ring
    _ = (q ^ ((m' : ℤ) ^ 2 - (m' : ℤ) * (n' : ℤ) + (n' : ℤ) ^ 2 +
            (c₁ + c₂) * ((m' : ℤ) - (n' : ℤ)))
          * invQPoch q ((M : ℤ) - (m' : ℤ)) * invQPoch q ((N : ℤ) - (n' : ℤ))
          * invQPoch q ((m' : ℤ) + c₂) * invQPoch q ((n' : ℤ) - c₂))
        * ∑ j ∈ Finset.Icc (0 : ℤ) M,
            q ^ (((m' : ℤ) - j) * ((n' : ℤ) - c₁ - j)) * invQPoch q ((m' : ℤ) - j) *
              invQPoch q j * invQPoch q (j + c₁) * invQPoch q ((n' : ℤ) - c₁ - j) := by
          rw [← qChuVandermonde_invQPoch_dual hq0 hq m' n' c₁, hwiden]
    _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hqeq :
              q ^ ((m' : ℤ) ^ 2 - (m' : ℤ) * (n' : ℤ) + (n' : ℤ) ^ 2 +
                    (c₁ + c₂) * ((m' : ℤ) - (n' : ℤ)))
                * q ^ (((m' : ℤ) - j) * ((n' : ℤ) - c₁ - j))
              = q ^ (-(c₁ * c₂)) * q ^ (j * (j + c₁))
                * q ^ (((m' : ℤ) - j) * (((m' : ℤ) - j) + (j + c₂)))
                * q ^ (((n' : ℤ) - c₁ - j) * (((n' : ℤ) - c₁ - j) + (j + c₁ - c₂))) := by
            rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
            congr 1; ring
          linear_combination
            (invQPoch q j * invQPoch q (j + c₁) * invQPoch q ((m' : ℤ) - j) *
              invQPoch q ((M : ℤ) - (m' : ℤ)) * invQPoch q ((m' : ℤ) + c₂) *
              invQPoch q ((n' : ℤ) - c₁ - j) * invQPoch q ((N : ℤ) - (n' : ℤ)) *
              invQPoch q ((n' : ℤ) - c₂)) * hqeq

/-- Two-parameter master $\mathrm{A}_2^{(1)}$ double-sum identity over an arbitrary field `K`:
for all `M N : ℕ` and `c₁ c₂ : ℤ`,
$$\sum_{m=0}^{M} \sum_{n=0}^{N} q^{m^2 - mn + n^2 + (c_1 + c_2)(m - n)}
    \frac{(q)_{m+n}}{(q)_{M-m} (q)_{N-n} (q)_m (q)_n (q)_{m+c_1} (q)_{n-c_1}
      (q)_{m+c_2} (q)_{n-c_2}}
  = q^{-c_1 c_2} \frac{(q)_{M+N}}{(q)_M (q)_N (q)_{M+c_1} (q)_{N-c_1}
      (q)_{M+c_2} (q)_{N-c_2}}.$$ -/
theorem master_a2_bailey_two_param {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (M N : ℕ) (c₁ c₂ : ℤ) :
    ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N,
      q ^ (m ^ 2 - m * n + n ^ 2 + (c₁ + c₂) * (m - n))
        * TauCeti.qPochhammer q q (m + n).toNat
        * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
        * invQPoch q m * invQPoch q n
        * invQPoch q (m + c₁) * invQPoch q (n - c₁)
        * invQPoch q (m + c₂) * invQPoch q (n - c₂)
    = q ^ (-(c₁ * c₂))
        * TauCeti.qPochhammer q q (M + N)
        * invQPoch q M * invQPoch q N
        * invQPoch q ((M : ℤ) + c₁) * invQPoch q ((N : ℤ) - c₁)
        * invQPoch q ((M : ℤ) + c₂) * invQPoch q ((N : ℤ) - c₂) := by
  let A : ℤ → K := fun j ↦
    q ^ (-(c₁ * c₂)) * q ^ (j * (j + c₁)) * invQPoch q j * invQPoch q (j + c₁)
  let B : ℤ → ℤ → K := fun j m ↦
    q ^ ((m - j) * ((m - j) + (j + c₂))) * invQPoch q (m - j)
      * invQPoch q ((M : ℤ) - m) * invQPoch q (m + c₂)
  let C : ℤ → ℤ → K := fun j n ↦
    q ^ ((n - c₁ - j) * ((n - c₁ - j) + (j + c₁ - c₂))) * invQPoch q (n - c₁ - j)
      * invQPoch q ((N : ℤ) - n) * invQPoch q (n - c₂)
  have hstep1 :
      ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N,
        q ^ (m ^ 2 - m * n + n ^ 2 + (c₁ + c₂) * (m - n))
          * TauCeti.qPochhammer q q (m + n).toNat
          * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
          * invQPoch q m * invQPoch q n
          * invQPoch q (m + c₁) * invQPoch q (n - c₁)
          * invQPoch q (m + c₂) * invQPoch q (n - c₂)
      = ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N, ∑ j ∈ Finset.Icc (0 : ℤ) M,
          A j * B j m * C j n :=
    Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦
      master_two_param_expand hq0 hq M N c₁ c₂ hm hn
  have hstep2 :
      ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N, ∑ j ∈ Finset.Icc (0 : ℤ) M,
        A j * B j m * C j n
      = ∑ j ∈ Finset.Icc (0 : ℤ) M,
          A j * (∑ m ∈ Finset.Icc (0 : ℤ) M, B j m) * (∑ n ∈ Finset.Icc (0 : ℤ) N, C j n) := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hstep3 :
      ∑ j ∈ Finset.Icc (0 : ℤ) M,
        A j * (∑ m ∈ Finset.Icc (0 : ℤ) M, B j m) * (∑ n ∈ Finset.Icc (0 : ℤ) N, C j n)
      = ∑ j ∈ Finset.Icc (0 : ℤ) M,
          q ^ (-(c₁ * c₂)) * invQPoch q ((M : ℤ) + c₂) * invQPoch q ((N : ℤ) - c₂)
            * (q ^ (j * (j + c₁)) * invQPoch q j * invQPoch q (j + c₁)
                * invQPoch q ((M : ℤ) - j) * invQPoch q ((N : ℤ) - c₁ - j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hm_sum :
        ∑ m ∈ Finset.Icc (0 : ℤ) M, B j m =
          invQPoch q ((M : ℤ) - j) * invQPoch q ((M : ℤ) + c₂) := by
      have hshift :
          ∑ m ∈ Finset.Icc (0 : ℤ) M, B j m
          = ∑ u ∈ Finset.Icc (-j) ((M : ℤ) - j),
              q ^ (u * (u + (j + c₂))) * invQPoch q u
                * invQPoch q (((M : ℤ) - j) - u) * invQPoch q (u + (j + c₂)) := by
        refine Finset.sum_nbij' (fun m ↦ m - j) (fun u ↦ u + j)
          (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega)
          (fun m _ ↦ by omega) (fun u _ ↦ by omega) fun m _ ↦ ?_
        simp only [B, show (M : ℤ) - j - (m - j) = (M : ℤ) - m by omega,
          show m - j + (j + c₂) = m + c₂ by omega]
      rw [hshift, sum_Icc_int_invQPoch_three hq0 hq (by omega) le_rfl (j + c₂),
        show (M : ℤ) - j + (j + c₂) = (M : ℤ) + c₂ by omega]
    rcases lt_or_ge (j + c₁) 0 with hjc | hjc
    · simp only [A, invQPoch_of_neg q hjc]; ring
    · have hn_sum :
          ∑ n ∈ Finset.Icc (0 : ℤ) N, C j n =
            invQPoch q ((N : ℤ) - c₁ - j) * invQPoch q ((N : ℤ) - c₂) := by
        have hshift :
            ∑ n ∈ Finset.Icc (0 : ℤ) N, C j n
            = ∑ v ∈ Finset.Icc (-(c₁ + j)) ((N : ℤ) - c₁ - j),
                q ^ (v * (v + (j + c₁ - c₂))) * invQPoch q v
                  * invQPoch q (((N : ℤ) - c₁ - j) - v) * invQPoch q (v + (j + c₁ - c₂)) := by
          refine Finset.sum_nbij' (fun n ↦ n - c₁ - j) (fun v ↦ v + c₁ + j)
            (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
            (fun v hv ↦ by rw [Finset.mem_Icc] at hv ⊢; omega)
            (fun n _ ↦ by omega) (fun v _ ↦ by omega) fun n _ ↦ ?_
          simp only [C, show (N : ℤ) - c₁ - j - (n - c₁ - j) = (N : ℤ) - n by omega,
            show n - c₁ - j + (j + c₁ - c₂) = n - c₂ by omega]
        rw [hshift, sum_Icc_int_invQPoch_three hq0 hq (by omega) le_rfl (j + c₁ - c₂),
          show (N : ℤ) - c₁ - j + (j + c₁ - c₂) = (N : ℤ) - c₂ by omega]
      rw [hm_sum, hn_sum]; simp only [A]; ring
  rw [hstep1, hstep2, hstep3, ← Finset.mul_sum, qChuVandermonde_invQPoch hq0 hq M N c₁]
  ring

/-- Shifted-variable reindexing identity matching the summand of `master_a2_bailey` to
`master_a2_bailey_two_param`. -/
private lemma master_a2_shift_eq {q : K} (hq0 : q ≠ 0) (M N u M' N' : ℕ) (a : Fin 3 → ℤ)
    (hM' : (M : ℤ) + a 0 = (M' : ℤ)) (hN' : (N : ℤ) + ((u : ℤ) - a 0) = (N' : ℤ)) (m n : ℤ) :
    let c₁ : ℤ := a 1 - a 0
    let c₂ : ℤ := a 2 - a 0
    let C : ℤ := -(c₁ * c₂) -
      (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0) + u * (a 0 + a 1 + a 2) - (u : ℤ) ^ 2)
    q ^ C * (q ^ (m ^ 2 - m * n + n ^ 2 + (a 0 + a 1 + a 2 - u) * m +
          (2 * (u : ℤ) - (a 0 + a 1 + a 2)) * n)
      * TauCeti.qPochhammer q q (m + n + u).toNat
      * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
      * (∏ i : Fin 3, invQPoch q (m + a i) * invQPoch q (n + ((u : ℤ) - a i)))) =
    q ^ ((m + a 0) ^ 2 - (m + a 0) * (n + ((u : ℤ) - a 0)) + (n + ((u : ℤ) - a 0)) ^ 2 +
          (c₁ + c₂) * ((m + a 0) - (n + ((u : ℤ) - a 0))))
      * TauCeti.qPochhammer q q ((m + a 0) + (n + ((u : ℤ) - a 0))).toNat
      * invQPoch q ((M' : ℤ) - (m + a 0)) * invQPoch q ((N' : ℤ) - (n + ((u : ℤ) - a 0)))
      * invQPoch q (m + a 0) * invQPoch q (n + ((u : ℤ) - a 0))
      * invQPoch q ((m + a 0) + c₁) * invQPoch q ((n + ((u : ℤ) - a 0)) - c₁)
      * invQPoch q ((m + a 0) + c₂) * invQPoch q ((n + ((u : ℤ) - a 0)) - c₂) := by
  intro c₁ c₂ C
  have hpow :
      q ^ C * q ^ (m ^ 2 - m * n + n ^ 2 + (a 0 + a 1 + a 2 - u) * m +
          (2 * (u : ℤ) - (a 0 + a 1 + a 2)) * n)
      = q ^ ((m + a 0) ^ 2 - (m + a 0) * (n + ((u : ℤ) - a 0)) + (n + ((u : ℤ) - a 0)) ^ 2 +
          (c₁ + c₂) * ((m + a 0) - (n + ((u : ℤ) - a 0)))) := by
    rw [← zpow_add₀ hq0]; congr 1; simp only [C, c₁, c₂]; ring
  rw [show (m + a 0) + (n + ((u : ℤ) - a 0)) = m + n + u by omega,
    show (M' : ℤ) - (m + a 0) = (M : ℤ) - m by omega,
    show (N' : ℤ) - (n + ((u : ℤ) - a 0)) = (N : ℤ) - n by omega,
    show (m + a 0) + c₁ = m + a 1 by simp only [c₁]; omega,
    show (n + ((u : ℤ) - a 0)) - c₁ = n + ((u : ℤ) - a 1) by simp only [c₁]; omega,
    show (m + a 0) + c₂ = m + a 2 by simp only [c₂]; omega,
    show (n + ((u : ℤ) - a 0)) - c₂ = n + ((u : ℤ) - a 2) by simp only [c₂]; omega,
    Fin.prod_univ_three]
  linear_combination
    (TauCeti.qPochhammer q q (m + n + u).toNat *
      invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n) *
      invQPoch q (m + a 0) * invQPoch q (n + ((u : ℤ) - a 0)) *
      invQPoch q (m + a 1) * invQPoch q (n + ((u : ℤ) - a 1)) *
      invQPoch q (m + a 2) * invQPoch q (n + ((u : ℤ) - a 2))) * hpow

/-- General shifted three-parameter $\mathrm{A}_2^{(1)}$ master double-sum identity over an
arbitrary field `K`: for all `M N u : ℕ` and `a : Fin 3 → ℤ` satisfying `∃ i, a i ≤ 0` and
`∃ j, (u : ℤ) - a j ≤ 0`,
$$\sum_{m=0}^{M} \sum_{n=0}^{N} q^{m^2 - mn + n^2 + (A - u) m + (2u - A) n}
    \frac{(q)_{m+n+u}}{(q)_{M-m} (q)_{N-n}}
    \prod_{i=0}^{2} \frac{1}{(q)_{m+a_i} (q)_{n+u-a_i}}
  = q^{e} (q)_{M+N+u} \prod_{i=0}^{2} \frac{1}{(q)_{M+a_i} (q)_{N+u-a_i}},$$
where $A = a_0 + a_1 + a_2$ and $e = -(a_0 a_1 + a_1 a_2 + a_2 a_0) + u A - u^2$. -/
theorem master_a2_bailey {q : K} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (M N u : ℕ) (a : Fin 3 → ℤ)
    (ha : ∃ i : Fin 3, a i ≤ 0) (hb : ∃ j : Fin 3, (u : ℤ) - a j ≤ 0) :
    ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N,
      q ^ (m ^ 2 - m * n + n ^ 2 + (a 0 + a 1 + a 2 - u) * m +
            (2 * (u : ℤ) - (a 0 + a 1 + a 2)) * n)
        * TauCeti.qPochhammer q q (m + n + u).toNat
        * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
        * (∏ i : Fin 3, invQPoch q (m + a i) * invQPoch q (n + ((u : ℤ) - a i)))
    = q ^ (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0) + u * (a 0 + a 1 + a 2) - (u : ℤ) ^ 2)
        * TauCeti.qPochhammer q q (M + N + u)
        * (∏ i : Fin 3, invQPoch q ((M : ℤ) + a i) * invQPoch q ((N : ℤ) + ((u : ℤ) - a i))) := by
  by_cases hM0 : (M : ℤ) + a 0 < 0
  · rw [Fin.prod_univ_three, invQPoch_of_neg q hM0]; simp only [zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Fin.prod_univ_three, invQPoch_of_neg q (n := m + a 0) (by omega)]; simp
  by_cases hN0 : (N : ℤ) + ((u : ℤ) - a 0) < 0
  · rw [Fin.prod_univ_three, invQPoch_of_neg q hN0]; simp only [mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [Fin.prod_univ_three, invQPoch_of_neg q (n := n + ((u : ℤ) - a 0)) (by omega)]; simp
  push Not at hM0 hN0
  obtain ⟨M', hM'⟩ : ∃ M' : ℕ, (M : ℤ) + a 0 = (M' : ℤ) := ⟨((M : ℤ) + a 0).toNat, by omega⟩
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, (N : ℤ) + ((u : ℤ) - a 0) = (N' : ℤ) :=
    ⟨((N : ℤ) + ((u : ℤ) - a 0)).toNat, by omega⟩
  set c₁ : ℤ := a 1 - a 0; set c₂ : ℤ := a 2 - a 0
  set C : ℤ := -(c₁ * c₂) -
    (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0) + u * (a 0 + a 1 + a 2) - (u : ℤ) ^ 2)
  have hMN' : M' + N' = M + N + u := by omega
  apply mul_left_cancel₀ (zpow_ne_zero C hq0)
  have hrhs_eq :
      q ^ C * (q ^ (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0) + u * (a 0 + a 1 + a 2) - (u : ℤ) ^ 2)
        * TauCeti.qPochhammer q q (M + N + u)
        * (∏ i : Fin 3, invQPoch q ((M : ℤ) + a i) * invQPoch q ((N : ℤ) + ((u : ℤ) - a i))))
      = q ^ (-(c₁ * c₂))
        * TauCeti.qPochhammer q q (M' + N') * invQPoch q M' * invQPoch q N'
        * invQPoch q ((M' : ℤ) + c₁) * invQPoch q ((N' : ℤ) - c₁)
        * invQPoch q ((M' : ℤ) + c₂) * invQPoch q ((N' : ℤ) - c₂) := by
    have hpow : q ^ C *
        q ^ (-(a 0 * a 1 + a 1 * a 2 + a 2 * a 0) + u * (a 0 + a 1 + a 2) - (u : ℤ) ^ 2) =
        q ^ (-(c₁ * c₂)) := by rw [← zpow_add₀ hq0]; congr 1; simp only [C]; ring
    rw [hMN', show (M' : ℤ) + c₁ = (M : ℤ) + a 1 by simp only [c₁]; omega,
      show (M' : ℤ) + c₂ = (M : ℤ) + a 2 by simp only [c₂]; omega,
      show (N' : ℤ) - c₁ = (N : ℤ) + ((u : ℤ) - a 1) by simp only [c₁]; omega,
      show (N' : ℤ) - c₂ = (N : ℤ) + ((u : ℤ) - a 2) by simp only [c₂]; omega,
      ← hM', ← hN', Fin.prod_univ_three]
    linear_combination
      (TauCeti.qPochhammer q q (M + N + u) *
        (invQPoch q ((M : ℤ) + a 0) * invQPoch q ((N : ℤ) + ((u : ℤ) - a 0)) *
          (invQPoch q ((M : ℤ) + a 1) * invQPoch q ((N : ℤ) + ((u : ℤ) - a 1))) *
          (invQPoch q ((M : ℤ) + a 2) * invQPoch q ((N : ℤ) + ((u : ℤ) - a 2))))) * hpow
  rw [hrhs_eq, ← master_a2_bailey_two_param hq0 hq M' N' c₁ c₂, Finset.mul_sum]
  let F : ℤ → ℤ → K := fun m n ↦
    q ^ C * (q ^ (m ^ 2 - m * n + n ^ 2 + (a 0 + a 1 + a 2 - u) * m +
          (2 * (u : ℤ) - (a 0 + a 1 + a 2)) * n)
      * TauCeti.qPochhammer q q (m + n + u).toNat
      * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
      * (∏ i : Fin 3, invQPoch q (m + a i) * invQPoch q (n + ((u : ℤ) - a i))))
  have hF_zero : ∀ m n : ℤ,
      (m < 0 ∨ n < 0 ∨ m + a 0 < 0 ∨ n + ((u : ℤ) - a 0) < 0) → F m n = 0 := fun m n h ↦ by
    have hprod : ∏ k : Fin 3, invQPoch q (m + a k) * invQPoch q (n + ((u : ℤ) - a k)) = 0 := by
      rcases h with hm | hn | hma | hnb
      · obtain ⟨i, hi⟩ := ha
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [invQPoch_of_neg q (n := m + a i) (by omega), zero_mul])
      · obtain ⟨j, hj⟩ := hb
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (by rw [invQPoch_of_neg q (n := n + ((u : ℤ) - a j)) (by omega), mul_zero])
      · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [invQPoch_of_neg q hma, zero_mul])
      · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [invQPoch_of_neg q hnb, mul_zero])
    simp only [F, hprod, mul_zero]
  let loM : ℤ := min 0 (-a 0); let loN : ℤ := min 0 (a 0 - (u : ℤ))
  calc
    ∑ m ∈ Finset.Icc (0 : ℤ) M, q ^ C * ∑ n ∈ Finset.Icc (0 : ℤ) N,
        q ^ (m ^ 2 - m * n + n ^ 2 + (a 0 + a 1 + a 2 - u) * m +
              (2 * (u : ℤ) - (a 0 + a 1 + a 2)) * n)
          * TauCeti.qPochhammer q q (m + n + u).toNat
          * invQPoch q ((M : ℤ) - m) * invQPoch q ((N : ℤ) - n)
          * (∏ i : Fin 3, invQPoch q (m + a i) * invQPoch q (n + ((u : ℤ) - a i)))
      = ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc (0 : ℤ) N, F m n :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
    _ = ∑ m ∈ Finset.Icc loM M, ∑ n ∈ Finset.Icc loN N, F m n := by
          trans ∑ m ∈ Finset.Icc (0 : ℤ) M, ∑ n ∈ Finset.Icc loN N, F m n
          · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_subset
              (Finset.Icc_subset_Icc_left (min_le_left _ _)) fun n hn hn0 ↦ by
                rw [Finset.mem_Icc] at hn hn0; exact hF_zero m n (Or.inr (Or.inl (by omega)))
          · refine Finset.sum_subset (Finset.Icc_subset_Icc_left (min_le_left _ _))
              fun m hm hm0 ↦ Finset.sum_eq_zero fun n _ ↦ by
                rw [Finset.mem_Icc] at hm hm0; exact hF_zero m n (Or.inl (by omega))
    _ = ∑ m ∈ Finset.Icc (-a 0) M, ∑ n ∈ Finset.Icc (a 0 - (u : ℤ)) N, F m n := by
          symm; trans ∑ m ∈ Finset.Icc (-a 0) M, ∑ n ∈ Finset.Icc loN N, F m n
          · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_subset
              (Finset.Icc_subset_Icc_left (min_le_right _ _)) fun n hn hn0 ↦ by
                rw [Finset.mem_Icc] at hn hn0
                exact hF_zero m n (Or.inr (Or.inr (Or.inr (by omega))))
          · refine Finset.sum_subset (Finset.Icc_subset_Icc_left (min_le_right _ _))
              fun m hm hm0 ↦ Finset.sum_eq_zero fun n _ ↦ by
                rw [Finset.mem_Icc] at hm hm0
                exact hF_zero m n (Or.inr (Or.inr (Or.inl (by omega))))
    _ = _ := by
          refine Finset.sum_nbij' (fun m ↦ m + a 0) (fun m' ↦ m' - a 0)
            (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
            (fun m' hm' ↦ by rw [Finset.mem_Icc] at hm' ⊢; omega)
            (fun m _ ↦ by omega) (fun m' _ ↦ by omega) fun m _ ↦ ?_
          refine Finset.sum_nbij' (fun n ↦ n + ((u : ℤ) - a 0))
            (fun n' ↦ n' - ((u : ℤ) - a 0))
            (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
            (fun n' hn' ↦ by rw [Finset.mem_Icc] at hn' ⊢; omega)
            (fun n _ ↦ by omega) (fun n' _ ↦ by omega) fun n _ ↦
              master_a2_shift_eq hq0 M N u M' N' a hM' hN' m n

end MasterIdentity

section Witnesses

/-- Over `ℚ`, `1 - (1 / 2) ^ (n + 1) ≠ 0` for every `n : ℕ`. -/
theorem rat_one_sub_half_pow_ne_zero (n : ℕ) : (1 : ℚ) - (1 / 2 : ℚ) ^ (n + 1) ≠ 0 := by
  have hlt : (1 / 2 : ℚ) ^ (n + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  exact sub_ne_zero.mpr hlt.ne'

/-- Concrete non-vanishing witness for `invQPoch` over `ℚ` at `q = 1 / 2`, `n = 2`. -/
theorem invQPoch_rat_half_two_ne_zero : invQPoch (1 / 2 : ℚ) 2 ≠ 0 :=
  invQPoch_ne_zero_of_nonneg rat_one_sub_half_pow_ne_zero (by decide)

/-- Concrete vanishing witness for `invQPoch` over `ℚ` at `q = 1 / 2`, `n = -1`. -/
theorem invQPoch_rat_half_neg_one : invQPoch (1 / 2 : ℚ) (-1) = 0 :=
  invQPoch_of_neg (1 / 2 : ℚ) (by decide)

/-- Concrete non-vacuity witness instantiating `master_a2_bailey_two_param` over `ℚ` at
`q = 1 / 2`, `M = 1`, `N = 1`, `c₁ = 0`, `c₂ = 1`, with explicit nonzero common value `16`. -/
theorem master_a2_bailey_two_param_rat_witness :
    (∑ m ∈ Finset.Icc (0 : ℤ) (1 : ℕ), ∑ n ∈ Finset.Icc (0 : ℤ) (1 : ℕ),
      (1 / 2 : ℚ) ^ (m ^ 2 - m * n + n ^ 2 + (0 + 1 : ℤ) * (m - n))
        * TauCeti.qPochhammer (1 / 2 : ℚ) (1 / 2 : ℚ) (m + n).toNat
        * invQPoch (1 / 2 : ℚ) ((1 : ℕ) - m) * invQPoch (1 / 2 : ℚ) ((1 : ℕ) - n)
        * invQPoch (1 / 2 : ℚ) m * invQPoch (1 / 2 : ℚ) n
        * invQPoch (1 / 2 : ℚ) (m + 0) * invQPoch (1 / 2 : ℚ) (n - 0)
        * invQPoch (1 / 2 : ℚ) (m + 1) * invQPoch (1 / 2 : ℚ) (n - 1)) = 16 := by
  rw [master_a2_bailey_two_param (by norm_num) rat_one_sub_half_pow_ne_zero 1 1 0 1]
  norm_num [invQPoch_def, TauCeti.qPochhammer_def, Finset.prod_range_succ]

/-- Concrete non-vacuity witness instantiating the general shifted `master_a2_bailey` over `ℚ` at
`q = 1 / 2`, `M = 1`, `N = 1`, `u = 1`, `a = ![0, 1, 0]`, with explicit nonzero value. -/
theorem master_a2_bailey_rat_witness :
    let a : Fin 3 → ℤ := ![0, 1, 0]
    (∑ m ∈ Finset.Icc (0 : ℤ) (1 : ℕ), ∑ n ∈ Finset.Icc (0 : ℤ) (1 : ℕ),
      (1 / 2 : ℚ) ^ (m ^ 2 - m * n + n ^ 2 + (a 0 + a 1 + a 2 - (1 : ℕ)) * m +
            (2 * ((1 : ℕ) : ℤ) - (a 0 + a 1 + a 2)) * n)
        * TauCeti.qPochhammer (1 / 2 : ℚ) (1 / 2 : ℚ) (m + n + (1 : ℕ)).toNat
        * invQPoch (1 / 2 : ℚ) ((1 : ℕ) - m) * invQPoch (1 / 2 : ℚ) ((1 : ℕ) - n)
        * (∏ i : Fin 3, invQPoch (1 / 2 : ℚ) (m + a i) *
            invQPoch (1 / 2 : ℚ) (n + (((1 : ℕ) : ℤ) - a i)))) ≠ 0 := by
  intro a
  have ha : ∃ i : Fin 3, a i ≤ 0 := ⟨0, by decide⟩
  have hb : ∃ j : Fin 3, ((1 : ℕ) : ℤ) - a j ≤ 0 := ⟨1, by decide⟩
  rw [master_a2_bailey (by norm_num) rat_one_sub_half_pow_ne_zero 1 1 1 a ha hb]
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
    (qPochhammer_self_ne_zero rat_one_sub_half_pow_ne_zero _)) ?_
  rw [Fin.prod_univ_three]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact mul_ne_zero (invQPoch_ne_zero_of_nonneg rat_one_sub_half_pow_ne_zero (by decide))
      (invQPoch_ne_zero_of_nonneg rat_one_sub_half_pow_ne_zero (by decide))
  · exact mul_ne_zero (invQPoch_ne_zero_of_nonneg rat_one_sub_half_pow_ne_zero (by decide))
      (invQPoch_ne_zero_of_nonneg rat_one_sub_half_pow_ne_zero (by decide))
  · exact mul_ne_zero (invQPoch_ne_zero_of_nonneg rat_one_sub_half_pow_ne_zero (by decide))
      (invQPoch_ne_zero_of_nonneg rat_one_sub_half_pow_ne_zero (by decide))

end Witnesses

end QSeries.A2Bailey

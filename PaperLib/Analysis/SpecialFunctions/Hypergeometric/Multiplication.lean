module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Pochhammer Multiplication Formula and Higher Hypergeometric Summability

Gauss's `k`-multiplication identity for rising Pochhammer symbols over characteristic-zero fields,
`k = 3` (`₄F₃`) and `k = 4` (`₅F₄`) coefficient bridges and shift/index identities, lower-tuple
non-resonance criteria, Pochhammer norm bounds, and Stirling/Gamma asymptotics and `z = 1`
absolute summability.

## Main declarations

* `Hypergeometric`: `pow_mul_prod_range_ascPochhammer_add_div`,
  `prod_three_ascPochhammer_div_three`, `prod_four_ascPochhammer_div_four`,
  `generalizedCoeff_four_three_mul_three`, `generalizedCoeff_five_four_mul_four`,
  `generalizedCoeff_four_three_shift`, `succ_mul_generalizedCoeff_four_three`,
  `generalizedCoeff_five_four_shift`, `succ_mul_generalizedCoeff_five_four`,
  `succ_pow_mul_generalizedCoeff_four_three_one`, `succ_mul_generalizedCoeff_four_three_one`,
  `succ_sq_mul_generalizedCoeff_four_three_one`, `succ_pow_mul_generalizedCoeff_five_four_one`,
  `succ_mul_generalizedCoeff_five_four_one`, `succ_sq_mul_generalizedCoeff_five_four_one`,
  `generalizedCoeff_four_three_div_succ`, `generalizedCoeff_five_four_div_succ`,
  `nonResonantLower_three_iff`, `nonResonantLower_four_iff`.
* `Complex`: `ascPochhammer_eval_nonneg_of_nonneg`,
  `norm_ascPochhammer_add_div_le`, `norm_generalizedCoeff_four_three_le`,
  `norm_generalizedCoeff_five_four_le`, `isEquivalent_ascPochhammer_mul_div`,
  `summable_norm_rpow_mul_ascPochhammer_mul_div`,
  `summable_norm_rpow_mul_generalizedCoeff_four_three_one`,
  `summable_norm_generalizedCoeff_four_three_one`, `summable_generalizedCoeff_four_three_one`,
  `summable_norm_rpow_mul_generalizedCoeff_five_four_one`,
  `summable_norm_generalizedCoeff_five_four_one`, `summable_generalizedCoeff_five_four_one`,
  `summable_norm_rpow_mul_generalizedCoeff_four_three_one_real`,
  `summable_norm_generalizedCoeff_four_three_one_real`,
  `summable_generalizedCoeff_four_three_one_real`,
  `summable_norm_rpow_mul_generalizedCoeff_five_four_one_real`,
  `summable_norm_generalizedCoeff_five_four_one_real`,
  `summable_generalizedCoeff_five_four_one_real`.

## References

* K. Chandrasekran, D. J. Prabhakaran, *Univalent Functions involving Generalized Hypergeometric
  Series*, arXiv:2308.04165 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

/-! ### 1. Pochhammer `k`-Multiplication and Generalized Series Bridges -/

namespace Hypergeometric

section Multiplication

/-- **Cleared-denominator Pochhammer `k`-multiplication formula** over `[Field K] [CharZero K]`:
`k ^ (k * n) * ∏ j ∈ Finset.range k, ((b + j) / k)_n = (b)_{k * n}` for `k ≠ 0`. -/
theorem pow_mul_prod_range_ascPochhammer_add_div {K : Type*} [Field K] [CharZero K]
    (k n : ℕ) (hk : k ≠ 0) (b : K) :
    (k : K) ^ (k * n) *
        ∏ j ∈ range k, (ascPochhammer K n).eval ((b + (j : K)) / (k : K)) =
      (ascPochhammer K (k * n)).eval b := by
  rw [TauCeti.prod_ascPochhammer_eval_div b k n, Nat.mul_comm n k,
    mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hk))]

/-- **Cubic (`k = 3`) Pochhammer multiplication identity** over `[Field K] [CharZero K]`. -/
theorem prod_three_ascPochhammer_div_three {K : Type*} [Field K] [CharZero K] (b : K) (n : ℕ) :
    (ascPochhammer K n).eval (b / 3) * (ascPochhammer K n).eval ((b + 1) / 3) *
        (ascPochhammer K n).eval ((b + 2) / 3) =
      (ascPochhammer K (3 * n)).eval b / (3 : K) ^ (3 * n) := by
  have h := TauCeti.prod_ascPochhammer_eval_div (K := K) b 3 n
  rw [Nat.mul_comm n 3, prod_range_succ, prod_range_succ, prod_range_one] at h; simpa using h

/-- **Quartic (`k = 4`) Pochhammer multiplication identity** over `[Field K] [CharZero K]`. -/
theorem prod_four_ascPochhammer_div_four {K : Type*} [Field K] [CharZero K] (b : K) (n : ℕ) :
    (ascPochhammer K n).eval (b / 4) * (ascPochhammer K n).eval ((b + 1) / 4) *
        (ascPochhammer K n).eval ((b + 2) / 4) * (ascPochhammer K n).eval ((b + 3) / 4) =
      (ascPochhammer K (4 * n)).eval b / (4 : K) ^ (4 * n) := by
  have h := TauCeti.prod_ascPochhammer_eval_div (K := K) b 4 n
  rw [Nat.mul_comm n 4, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_one] at h
  simpa using h

/-- Unconditional `₄F₃` cubic Pochhammer bridge over `[Field K] [CharZero K]`. -/
@[simp]
theorem generalizedCoeff_four_three_mul_three {K : Type*} [Field K] [CharZero K]
    (a b c z : K) (n : ℕ) :
    generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] z n =
      ((ascPochhammer K n).eval a * (ascPochhammer K (3 * n)).eval b) /
        ((n ! : K) * (ascPochhammer K (3 * n)).eval c) * z ^ n := by
  have h3 : (3 : K) ^ (3 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (ascPochhammer K n).eval a * (ascPochhammer K n).eval (b / 3) *
        (ascPochhammer K n).eval ((b + 1) / 3) * (ascPochhammer K n).eval ((b + 2) / 3) =
        (ascPochhammer K n).eval a * ((ascPochhammer K n).eval (b / 3) *
          (ascPochhammer K n).eval ((b + 1) / 3) * (ascPochhammer K n).eval ((b + 2) / 3)) by ring,
    prod_three_ascPochhammer_div_three b n, prod_three_ascPochhammer_div_three c n,
    mul_div_assoc', div_mul_eq_mul_div, mul_div_assoc' (n ! : K),
    div_div_div_cancel_right₀ h3, ← div_mul_eq_mul_div]

/-- Unconditional `₅F₄` quartic Pochhammer bridge over `[Field K] [CharZero K]`. -/
@[simp]
theorem generalizedCoeff_five_four_mul_four {K : Type*} [Field K] [CharZero K]
    (a b c z : K) (n : ℕ) :
    generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] z n =
      ((ascPochhammer K n).eval a * (ascPochhammer K (4 * n)).eval b) /
        ((n ! : K) * (ascPochhammer K (4 * n)).eval c) * z ^ n := by
  have h4 : (4 : K) ^ (4 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [generalizedCoeff_def, Fin.prod_univ_five, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  rw [show (ascPochhammer K n).eval a * (ascPochhammer K n).eval (b / 4) *
        (ascPochhammer K n).eval ((b + 1) / 4) * (ascPochhammer K n).eval ((b + 2) / 4) *
        (ascPochhammer K n).eval ((b + 3) / 4) =
        (ascPochhammer K n).eval a * ((ascPochhammer K n).eval (b / 4) *
          (ascPochhammer K n).eval ((b + 1) / 4) * (ascPochhammer K n).eval ((b + 2) / 4) *
          (ascPochhammer K n).eval ((b + 3) / 4)) by ring,
    prod_four_ascPochhammer_div_four b n, prod_four_ascPochhammer_div_four c n,
    mul_div_assoc', div_mul_eq_mul_div, mul_div_assoc' (n ! : K),
    div_div_div_cancel_right₀ h4, ← div_mul_eq_mul_div]

end Multiplication

section Shifts

private lemma ascPochhammer_eval_three {R : Type*} [CommSemiring R] (x : R) :
    (ascPochhammer R 3).eval x = x * (x + 1) * (x + 2) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; push_cast; rfl

private lemma ascPochhammer_eval_four {R : Type*} [CommSemiring R] (x : R) :
    (ascPochhammer R 4).eval x = x * (x + 1) * (x + 2) * (x + 3) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_three]; push_cast; rfl

private lemma ascPochhammer_mul_k_shift {K : Type*} [Field K] (k n : ℕ) (a b c z : K) :
    ((ascPochhammer K (n + 1)).eval a * (ascPochhammer K (k * (n + 1))).eval b) /
        (((n + 1)! : K) * (ascPochhammer K (k * (n + 1))).eval c) * z ^ (n + 1) =
      ((a * (ascPochhammer K k).eval b) / (((n : K) + 1) * (ascPochhammer K k).eval c)) * z *
        (((ascPochhammer K n).eval (a + 1) * (ascPochhammer K (k * n)).eval (b + k)) /
          ((n ! : K) * (ascPochhammer K (k * n)).eval (c + k)) * z ^ n) := by
  rw [TauCeti.ascPochhammer_succ_eval_left n a, show k * (n + 1) = k + k * n by ring,
    TauCeti.ascPochhammer_add_eval b k (k * n), TauCeti.ascPochhammer_add_eval c k (k * n),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show (a * (ascPochhammer K n).eval (a + 1) *
        ((ascPochhammer K k).eval b * (ascPochhammer K (k * n)).eval (b + k))) /
      (((n : K) + 1) * (n ! : K) *
        ((ascPochhammer K k).eval c * (ascPochhammer K (k * n)).eval (c + k))) =
      ((a * (ascPochhammer K k).eval b) *
        ((ascPochhammer K n).eval (a + 1) * (ascPochhammer K (k * n)).eval (b + k))) /
      ((((n : K) + 1) * (ascPochhammer K k).eval c) *
        ((n ! : K) * (ascPochhammer K (k * n)).eval (c + k))) by ring_nf, ← div_mul_div_comm]; ring

/-- Unconditional index-shift identity for the cubic `₄F₃` coefficient at `n + 1`. -/
theorem generalizedCoeff_four_three_shift {K : Type*} [Field K] [CharZero K]
    (a b c z : K) (n : ℕ) :
    generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] z (n + 1) =
      ((a * b * (b + 1) * (b + 2)) / (((n : K) + 1) * (c * (c + 1) * (c + 2)))) * z *
        generalizedCoeff ![a + 1, (b + 3) / 3, (b + 3 + 1) / 3, (b + 3 + 2) / 3]
          ![(c + 3) / 3, (c + 3 + 1) / 3, (c + 3 + 2) / 3] z n := by
  simp only [generalizedCoeff_four_three_mul_three]
  simpa only [ascPochhammer_eval_three, Nat.cast_ofNat, mul_assoc] using
    ascPochhammer_mul_k_shift 3 n a b c z

/-- Cleared-`(n + 1)` index-shift identity for the cubic `₄F₃` coefficient at `n + 1`. -/
theorem succ_mul_generalizedCoeff_four_three {K : Type*} [Field K] [CharZero K]
    (a b c z : K) (n : ℕ) :
    ((n : K) + 1) *
        generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] z (n + 1) =
      (a * b * (b + 1) * (b + 2)) / (c * (c + 1) * (c + 2)) * z *
        generalizedCoeff ![a + 1, (b + 3) / 3, (b + 3 + 1) / 3, (b + 3 + 2) / 3]
          ![(c + 3) / 3, (c + 3 + 1) / 3, (c + 3 + 2) / 3] z n := by
  have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [generalizedCoeff_four_three_shift, mul_assoc _ z, mul_assoc _ z, ← mul_assoc,
    mul_div_assoc', mul_div_mul_left _ _ hn1]

/-- Unconditional index-shift identity for the quartic `₅F₄` coefficient at `n + 1`. -/
theorem generalizedCoeff_five_four_shift {K : Type*} [Field K] [CharZero K]
    (a b c z : K) (n : ℕ) :
    generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] z (n + 1) =
      ((a * b * (b + 1) * (b + 2) * (b + 3)) /
          (((n : K) + 1) * (c * (c + 1) * (c + 2) * (c + 3)))) * z *
        generalizedCoeff ![a + 1, (b + 4) / 4, (b + 4 + 1) / 4, (b + 4 + 2) / 4, (b + 4 + 3) / 4]
          ![(c + 4) / 4, (c + 4 + 1) / 4, (c + 4 + 2) / 4, (c + 4 + 3) / 4] z n := by
  simp only [generalizedCoeff_five_four_mul_four]
  simpa only [ascPochhammer_eval_four, Nat.cast_ofNat, mul_assoc] using
    ascPochhammer_mul_k_shift 4 n a b c z

/-- Cleared-`(n + 1)` index-shift identity for the quartic `₅F₄` coefficient at `n + 1`. -/
theorem succ_mul_generalizedCoeff_five_four {K : Type*} [Field K] [CharZero K]
    (a b c z : K) (n : ℕ) :
    ((n : K) + 1) *
        generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] z (n + 1) =
      (a * b * (b + 1) * (b + 2) * (b + 3)) / (c * (c + 1) * (c + 2) * (c + 3)) * z *
        generalizedCoeff ![a + 1, (b + 4) / 4, (b + 4 + 1) / 4, (b + 4 + 2) / 4, (b + 4 + 3) / 4]
          ![(c + 4) / 4, (c + 4 + 1) / 4, (c + 4 + 2) / 4, (c + 4 + 3) / 4] z n := by
  have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [generalizedCoeff_five_four_shift, mul_assoc _ z, mul_assoc _ z, ← mul_assoc,
    mul_div_assoc', mul_div_mul_left _ _ hn1]

private def fwdDiffPowCoeff {K : Type*} [Field K] (a : K) (m j : ℕ) : K :=
  (j ! : K)⁻¹ * ∑ i ∈ range (j + 1), (-1 : K) ^ i * (j.choose i : K) * (1 - a - i) ^ m

private lemma fwdDiffPowCoeff_zero {K : Type*} [Field K] (a : K) (m : ℕ) :
    fwdDiffPowCoeff a (m + 1) 0 = (1 - a) * fwdDiffPowCoeff a m 0 := by
  simp [fwdDiffPowCoeff, pow_succ]; ring

private lemma fwdDiffPowCoeff_succ {K : Type*} [Field K] [CharZero K] (a : K) (m r : ℕ) :
    fwdDiffPowCoeff a (m + 1) (r + 1) =
      (1 - a - ((r + 1 : ℕ) : K)) * fwdDiffPowCoeff a m (r + 1) + fwdDiffPowCoeff a m r := by
  have hr1 : ((r + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hrf : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hr1f : ((r + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (r + 1).factorial_ne_zero
  have hsum : ∑ i ∈ range (r + 2), (-1 : K) ^ i * ((r + 1).choose i : K) * (1 - a - i) ^ (m + 1) =
      (1 - a - ((r + 1 : ℕ) : K)) *
          (∑ i ∈ range (r + 2), (-1 : K) ^ i * ((r + 1).choose i : K) * (1 - a - i) ^ m) +
        ((r + 1 : ℕ) : K) *
          (∑ i ∈ range (r + 1), (-1 : K) ^ i * (r.choose i : K) * (1 - a - i) ^ m) := by
    have hsplit : ∑ i ∈ range (r + 2),
          (-1 : K) ^ i * ((r + 1).choose i : K) * (1 - a - i) ^ (m + 1) =
        (∑ i ∈ range (r + 2), (1 - a - ((r + 1 : ℕ) : K)) *
          ((-1 : K) ^ i * ((r + 1).choose i : K) * (1 - a - i) ^ m)) +
        ∑ i ∈ range (r + 2), (((r + 1 - i : ℕ) : K) *
          ((-1 : K) ^ i * ((r + 1).choose i : K) * (1 - a - i) ^ m)) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hi)), pow_succ']; ring
    rw [hsplit, ← mul_sum]; congr 1
    rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hcomb : (((r + 1 - i : ℕ) : K) * ((r + 1).choose i : K)) =
        ((r + 1 : ℕ) : K) * (r.choose i : K) := by
      exact_mod_cast (show (r + 1 - i) * (r + 1).choose i = (r + 1) * r.choose i by
        linarith [Nat.choose_mul_succ_eq r i])
    linear_combination ((-1 : K) ^ i * (1 - a - i) ^ m) * hcomb
  simp only [fwdDiffPowCoeff, hsum, Nat.factorial_succ, Nat.cast_mul]; field_simp [hr1, hrf, hr1f]

private lemma fwdDiffPowCoeff_eq_zero_of_lt {K : Type*} [Field K] [CharZero K]
    (a : K) {m j : ℕ} (hmj : m < j) : fwdDiffPowCoeff a m j = 0 := by
  induction m generalizing j with
  | zero =>
    have hbin : ∑ i ∈ range (j + 1), (-1 : K) ^ i * (j.choose i : K) = 0 := by
      have h := add_pow (-1 : K) 1 j; rw [neg_add_cancel, zero_pow hmj.ne'] at h
      simpa only [one_pow, mul_one] using h.symm
    simp only [fwdDiffPowCoeff, pow_zero, mul_one, hbin, mul_zero]
  | succ m ih =>
    rcases j with _ | r
    · omega
    · rw [fwdDiffPowCoeff_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

private lemma succ_pow_eq_sum_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (a x : K) :
    (x + 1) ^ m =
      ∑ j ∈ range (m + 1), fwdDiffPowCoeff a m j * (ascPochhammer K j).eval (a + x) := by
  induction m with
  | zero => simp [fwdDiffPowCoeff]
  | succ m ih =>
    have hstep : (x + 1) ^ (m + 1) =
        (∑ j ∈ range (m + 1), fwdDiffPowCoeff a m j * (ascPochhammer K (j + 1)).eval (a + x)) +
          ∑ j ∈ range (m + 1),
            (1 - a - (j : K)) * fwdDiffPowCoeff a m j * (ascPochhammer K j).eval (a + x) := by
      rw [pow_succ', ih, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [ascPochhammer_succ_eval]; ring
    have h1 : ∑ j ∈ range (m + 1), fwdDiffPowCoeff a m j * (ascPochhammer K (j + 1)).eval (a + x) =
        ∑ j ∈ range (m + 2),
          (match j with | 0 => 0 | r + 1 => fwdDiffPowCoeff a m r) *
            (ascPochhammer K j).eval (a + x) := by
      rw [sum_range_succ' _ (m + 1), zero_mul, add_zero]
    have h2 : ∑ j ∈ range (m + 1),
          (1 - a - (j : K)) * fwdDiffPowCoeff a m j * (ascPochhammer K j).eval (a + x) =
        ∑ j ∈ range (m + 2),
          (1 - a - (j : K)) * fwdDiffPowCoeff a m j * (ascPochhammer K j).eval (a + x) := by
      symm; rw [sum_range_succ, fwdDiffPowCoeff_eq_zero_of_lt a (Nat.lt_succ_self m),
        mul_zero, zero_mul, add_zero]
    rw [hstep, h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero => simp [fwdDiffPowCoeff_zero]
    | succ r => rw [fwdDiffPowCoeff_succ]; push_cast; ring

private lemma succ_pow_mul_pochhammer_ratio {K : Type*} [Field K] [CharZero K]
    (k m n : ℕ) (a b c : K) :
    ((n : K) + 1) ^ m *
        (((ascPochhammer K n).eval a * (ascPochhammer K (k * n)).eval b) /
          ((n ! : K) * (ascPochhammer K (k * n)).eval c)) =
      ∑ j ∈ range (m + 1),
        (fwdDiffPowCoeff a m j * (ascPochhammer K j).eval a) *
          (((ascPochhammer K n).eval (a + j) * (ascPochhammer K (k * n)).eval b) /
            ((n ! : K) * (ascPochhammer K (k * n)).eval c)) := by
  rw [succ_pow_eq_sum_ascPochhammer m a (n : K), sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  have hp : (ascPochhammer K j).eval (a + (n : K)) * (ascPochhammer K n).eval a =
      (ascPochhammer K j).eval a * (ascPochhammer K n).eval (a + (j : K)) := by
    rw [mul_comm, ← TauCeti.ascPochhammer_add_eval a n j, Nat.add_comm n j,
      TauCeti.ascPochhammer_add_eval a j n]
  rw [mul_assoc, mul_div_assoc', mul_div_assoc', ← mul_assoc ((ascPochhammer K j).eval (a + n)),
    hp]; ring

private lemma succ_mul_pochhammer_ratio {K : Type*} [Field K] [CharZero K]
    (k n : ℕ) (a b c : K) :
    ((n : K) + 1) *
        (((ascPochhammer K n).eval a * (ascPochhammer K (k * n)).eval b) /
          ((n ! : K) * (ascPochhammer K (k * n)).eval c)) =
      a * (((ascPochhammer K n).eval (a + 1) * (ascPochhammer K (k * n)).eval b) /
          ((n ! : K) * (ascPochhammer K (k * n)).eval c)) +
        (1 - a) * (((ascPochhammer K n).eval a * (ascPochhammer K (k * n)).eval b) /
          ((n ! : K) * (ascPochhammer K (k * n)).eval c)) := by
  have h := succ_pow_mul_pochhammer_ratio k 1 n a b c
  rw [pow_one, sum_range_succ, sum_range_one] at h
  simp only [Nat.cast_zero, add_zero, fwdDiffPowCoeff, Nat.factorial_zero, Nat.cast_one, inv_one,
    Nat.choose_zero_right, pow_zero, one_mul, sub_zero, pow_one, ascPochhammer_zero, eval_one,
    mul_one, Nat.factorial_one, sum_range_succ, Nat.choose_self, ascPochhammer_one, eval_X] at h
  rw [h]; ring

private lemma succ_sq_mul_pochhammer_ratio {K : Type*} [Field K] [CharZero K]
    (k n : ℕ) (a b c : K) :
    ((n : K) + 1) ^ 2 *
        (((ascPochhammer K n).eval a * (ascPochhammer K (k * n)).eval b) /
          ((n ! : K) * (ascPochhammer K (k * n)).eval c)) =
      a * (a + 1) * (((ascPochhammer K n).eval (a + 2) * (ascPochhammer K (k * n)).eval b) /
          ((n ! : K) * (ascPochhammer K (k * n)).eval c)) +
        a * (1 - 2 * a) * (((ascPochhammer K n).eval (a + 1) * (ascPochhammer K (k * n)).eval b) /
          ((n ! : K) * (ascPochhammer K (k * n)).eval c)) +
        (1 - a) ^ 2 * (((ascPochhammer K n).eval a * (ascPochhammer K (k * n)).eval b) /
          ((n ! : K) * (ascPochhammer K (k * n)).eval c)) := by
  have h1 := succ_mul_pochhammer_ratio k n a b c
  have h2 := succ_mul_pochhammer_ratio k n (a + 1) b c
  rw [show (a + 1 : K) + 1 = a + 2 by ring] at h2
  linear_combination ((n : K) + 1) * h1 + a * h2 + (1 - a) * h1

/-- General `((n + 1 : K) ^ m)` expansion for the cubic `₄F₃(1)` coefficient. -/
theorem succ_pow_mul_generalizedCoeff_four_three_one {K : Type*} [Field K] [CharZero K]
    (m n : ℕ) (a b c : K) :
    ((n : K) + 1) ^ m *
        generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n =
      ∑ j ∈ range (m + 1),
        (((j ! : K)⁻¹ * ∑ i ∈ range (j + 1),
            (-1 : K) ^ i * (j.choose i : K) * (1 - a - i) ^ m) *
          (ascPochhammer K j).eval a) *
        generalizedCoeff ![a + j, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n := by
  simp only [generalizedCoeff_four_three_mul_three, one_pow, mul_one]
  exact succ_pow_mul_pochhammer_ratio 3 m n a b c

/-- Linear `(n + 1)` expansion for the cubic `₄F₃(1)` coefficient. -/
theorem succ_mul_generalizedCoeff_four_three_one {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a b c : K) :
    ((n : K) + 1) *
        generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n =
      a * generalizedCoeff ![a + 1, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n +
        (1 - a) * generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n := by
  simp only [generalizedCoeff_four_three_mul_three, one_pow, mul_one]
  exact succ_mul_pochhammer_ratio 3 n a b c

/-- Quadratic `(n + 1) ^ 2` expansion for the cubic `₄F₃(1)` coefficient. -/
theorem succ_sq_mul_generalizedCoeff_four_three_one {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a b c : K) :
    ((n : K) + 1) ^ 2 *
        generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n =
      a * (a + 1) * generalizedCoeff ![a + 2, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n +
        a * (1 - 2 * a) * generalizedCoeff ![a + 1, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n +
        (1 - a) ^ 2 * generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n := by
  simp only [generalizedCoeff_four_three_mul_three, one_pow, mul_one]
  exact succ_sq_mul_pochhammer_ratio 3 n a b c

/-- General `((n + 1 : K) ^ m)` expansion for the quartic `₅F₄(1)` coefficient. -/
theorem succ_pow_mul_generalizedCoeff_five_four_one {K : Type*} [Field K] [CharZero K]
    (m n : ℕ) (a b c : K) :
    ((n : K) + 1) ^ m *
        generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n =
      ∑ j ∈ range (m + 1),
        (((j ! : K)⁻¹ * ∑ i ∈ range (j + 1),
            (-1 : K) ^ i * (j.choose i : K) * (1 - a - i) ^ m) *
          (ascPochhammer K j).eval a) *
        generalizedCoeff ![a + j, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n := by
  simp only [generalizedCoeff_five_four_mul_four, one_pow, mul_one]
  exact succ_pow_mul_pochhammer_ratio 4 m n a b c

/-- Linear `(n + 1)` expansion for the quartic `₅F₄(1)` coefficient. -/
theorem succ_mul_generalizedCoeff_five_four_one {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a b c : K) :
    ((n : K) + 1) *
        generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n =
      a * generalizedCoeff ![a + 1, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n +
        (1 - a) * generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n := by
  simp only [generalizedCoeff_five_four_mul_four, one_pow, mul_one]
  exact succ_mul_pochhammer_ratio 4 n a b c

/-- Quadratic `(n + 1) ^ 2` expansion for the quartic `₅F₄(1)` coefficient. -/
theorem succ_sq_mul_generalizedCoeff_five_four_one {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a b c : K) :
    ((n : K) + 1) ^ 2 *
        generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n =
      a * (a + 1) * generalizedCoeff ![a + 2, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n +
        a * (1 - 2 * a) *
          generalizedCoeff ![a + 1, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
            ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n +
        (1 - a) ^ 2 * generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n := by
  simp only [generalizedCoeff_five_four_mul_four, one_pow, mul_one]
  exact succ_sq_mul_pochhammer_ratio 4 n a b c

private lemma pochhammer_mul_k_div_succ {K : Type*} [Field K] [CharZero K] (k n : ℕ)
    {a b c : K} (ha : a - 1 ≠ 0) (hb : (ascPochhammer K k).eval (b - k) ≠ 0)
    (hc : (ascPochhammer K k).eval (c - k) ≠ 0) :
    ((ascPochhammer K n).eval a * (ascPochhammer K (k * n)).eval b) /
        ((n ! : K) * (ascPochhammer K (k * n)).eval c) / ((n : K) + 1) =
      ((ascPochhammer K k).eval (c - k) / ((a - 1) * (ascPochhammer K k).eval (b - k))) *
        (((ascPochhammer K (n + 1)).eval (a - 1) *
            (ascPochhammer K (k * (n + 1))).eval (b - k)) /
          (((n + 1)! : K) * (ascPochhammer K (k * (n + 1))).eval (c - k))) := by
  have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hs := ascPochhammer_mul_k_shift k n (a - 1) (b - k) (c - k) 1
  simp only [sub_add_cancel, one_pow, mul_one] at hs
  rw [hs]; field_simp [ha, hb, hc, hn1]

/-- Dividing the `n`-th cubic `₄F₃(1)` coefficient by `n + 1` expressed as the `(n + 1)`-th
shifted coefficient at `(a - 1, b - 3, c - 3)`. -/
theorem generalizedCoeff_four_three_div_succ {K : Type*} [Field K] [CharZero K]
    {a b c : K} (ha : a - 1 ≠ 0) (hb : (ascPochhammer K 3).eval (b - 3) ≠ 0)
    (hc : (ascPochhammer K 3).eval (c - 3) ≠ 0) (n : ℕ) :
    generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n / ((n : K) + 1) =
      ((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1)))) *
        generalizedCoeff ![a - 1, (b - 3) / 3, (b - 3 + 1) / 3, (b - 3 + 2) / 3]
          ![(c - 3) / 3, (c - 3 + 1) / 3, (c - 3 + 2) / 3] 1 (n + 1) := by
  simp only [generalizedCoeff_four_three_mul_three, one_pow, mul_one]
  simpa only [ascPochhammer_eval_three, show b - 3 + 1 = b - 2 by ring,
    show b - 3 + 2 = b - 1 by ring, show c - 3 + 1 = c - 2 by ring,
    show c - 3 + 2 = c - 1 by ring, Nat.cast_ofNat] using pochhammer_mul_k_div_succ 3 n ha hb hc

/-- Dividing the `n`-th quartic `₅F₄(1)` coefficient by `n + 1` expressed as the `(n + 1)`-th
shifted coefficient at `(a - 1, b - 4, c - 4)`. -/
theorem generalizedCoeff_five_four_div_succ {K : Type*} [Field K] [CharZero K]
    {a b c : K} (ha : a - 1 ≠ 0) (hb : (ascPochhammer K 4).eval (b - 4) ≠ 0)
    (hc : (ascPochhammer K 4).eval (c - 4) ≠ 0) (n : ℕ) :
    generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n / ((n : K) + 1) =
      ((c - 4) * (c - 3) * (c - 2) * (c - 1) /
          ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) *
        generalizedCoeff ![a - 1, (b - 4) / 4, (b - 4 + 1) / 4, (b - 4 + 2) / 4, (b - 4 + 3) / 4]
          ![(c - 4) / 4, (c - 4 + 1) / 4, (c - 4 + 2) / 4, (c - 4 + 3) / 4] 1 (n + 1) := by
  simp only [generalizedCoeff_five_four_mul_four, one_pow, mul_one]
  simpa only [ascPochhammer_eval_four, show b - 4 + 1 = b - 3 by ring,
    show b - 4 + 2 = b - 2 by ring, show b - 4 + 3 = b - 1 by ring,
    show c - 4 + 1 = c - 3 by ring, show c - 4 + 2 = c - 2 by ring,
    show c - 4 + 3 = c - 1 by ring, Nat.cast_ofNat] using pochhammer_mul_k_div_succ 4 n ha hb hc

end Shifts

section NonResonant

private lemma nonResonantLower_add_div_iff {k : ℕ} (hk : k ≠ 0) (c : ℂ) :
    NonResonantLower (fun j : Fin k ↦ (c + (j : ℂ)) / (k : ℂ)) ↔ ∀ m : ℕ, c + (m : ℂ) ≠ 0 := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [nonResonantLower_iff]
  constructor
  · intro h m
    have h0 := h ⟨m % k, Nat.mod_lt m (Nat.pos_of_ne_zero hk)⟩ (m / k)
    have hcast : (m : ℂ) = (k : ℂ) * ((m / k : ℕ) : ℂ) + ((m % k : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod m k).symm
    have heq : c + (m : ℂ) =
        (k : ℂ) * ((c + ((m % k : ℕ) : ℂ)) / (k : ℂ) + ((m / k : ℕ) : ℂ)) := by
      rw [hcast]; field_simp [hk_ne]; ring
    rw [heq]; exact mul_ne_zero hk_ne h0
  · intro h j q h0; apply h (k * q + j.val)
    have heq : c + ((k * q + j.val : ℕ) : ℂ) =
        (k : ℂ) * ((c + (j : ℂ)) / (k : ℂ) + (q : ℂ)) := by
      push_cast; field_simp [hk_ne]; ring
    rw [heq, h0, mul_zero]

/-- Characterization of `NonResonantLower` for `![c / 3, (c + 1) / 3, (c + 2) / 3]`. -/
theorem nonResonantLower_three_iff (c : ℂ) :
    NonResonantLower ![c / 3, (c + 1) / 3, (c + 2) / 3] ↔ ∀ m : ℕ, c + (m : ℂ) ≠ 0 := by
  rw [show (![c / 3, (c + 1) / 3, (c + 2) / 3] : Fin 3 → ℂ) =
      fun j : Fin 3 ↦ (c + (j : ℂ)) / (3 : ℂ) by funext j; fin_cases j <;> simp]
  exact nonResonantLower_add_div_iff (by norm_num) c

/-- Characterization of `NonResonantLower` for `![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4]`. -/
theorem nonResonantLower_four_iff (c : ℂ) :
    NonResonantLower ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] ↔
      ∀ m : ℕ, c + (m : ℂ) ≠ 0 := by
  rw [show (![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] : Fin 4 → ℂ) =
      fun j : Fin 4 ↦ (c + (j : ℂ)) / (4 : ℂ) by funext j; fin_cases j <;> simp]
  exact nonResonantLower_add_div_iff (by norm_num) c

end NonResonant

end Hypergeometric

/-! ### 2. Pochhammer Norm Bounds and `k`-Multiplication Summability at `z = 1` -/

namespace Complex

section NormBounds

/-- Nonnegativity of `(ascPochhammer ℝ n).eval x` for `0 ≤ x`. -/
theorem ascPochhammer_eval_nonneg_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)

/-- Norm bound for shifted-quotient Pochhammer symbols `(ascPochhammer ℂ n).eval ((a + j) / k)`
for `k ≠ 0`. -/
theorem norm_ascPochhammer_add_div_le (n k j : ℕ) (hk : k ≠ 0) (a : ℂ) :
    ‖(ascPochhammer ℂ n).eval ((a + (j : ℂ)) / (k : ℂ))‖ ≤
      (ascPochhammer ℝ n).eval ((‖a‖ + (j : ℝ)) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  refine TauCeti.norm_ascPochhammer_eval_le_of_norm_le n ?_
  rw [norm_div, Complex.norm_natCast]
  have hnum : ‖a + (j : ℂ)‖ ≤ ‖a‖ + (j : ℝ) := by
    simpa only [Complex.norm_natCast] using norm_add_le a (j : ℂ)
  exact div_le_div_of_nonneg_right hnum hk_pos.le

private lemma ofReal_ascPochhammer_eval (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma norm_pochhammer_ratio_le (k n : ℕ) (a b : ℂ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ‖((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b) /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval (c : ℂ)) * z ^ n‖ ≤
      ((ascPochhammer ℝ n).eval ‖a‖ * (ascPochhammer ℝ (k * n)).eval ‖b‖) /
        ((n ! : ℝ) * (ascPochhammer ℝ (k * n)).eval c) * ‖z‖ ^ n := by
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
    ← ofReal_ascPochhammer_eval, Complex.norm_real,
    Real.norm_of_nonneg (ascPochhammer_pos (k * n) c hc).le]
  have ha_le := TauCeti.norm_ascPochhammer_eval_le n a
  have hb_le := TauCeti.norm_ascPochhammer_eval_le (k * n) b
  have ha0 := ascPochhammer_eval_nonneg_of_nonneg n (norm_nonneg a)
  have hden := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n !))
    (ascPochhammer_pos (k * n) c hc).le
  gcongr

/-- Majorization of the complex cubic `₄F₃` coefficient by the real `₄F₃` coefficient at
`(‖a‖, ‖b‖, c, ‖z‖)` for `0 < c`. -/
theorem norm_generalizedCoeff_four_three_le (a b : ℂ) {c : ℝ} (hc : 0 < c) (z : ℂ) (n : ℕ) :
    ‖Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![(c : ℂ) / 3, ((c : ℂ) + 1) / 3, ((c : ℂ) + 2) / 3] z n‖ ≤
      Hypergeometric.generalizedCoeff ![‖a‖, ‖b‖ / 3, (‖b‖ + 1) / 3, (‖b‖ + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] ‖z‖ n := by
  rw [Hypergeometric.generalizedCoeff_four_three_mul_three,
    Hypergeometric.generalizedCoeff_four_three_mul_three]
  exact norm_pochhammer_ratio_le 3 n a b hc z

/-- Majorization of the complex quartic `₅F₄` coefficient by the real `₅F₄` coefficient at
`(‖a‖, ‖b‖, c, ‖z‖)` for `0 < c`. -/
theorem norm_generalizedCoeff_five_four_le (a b : ℂ) {c : ℝ} (hc : 0 < c) (z : ℂ) (n : ℕ) :
    ‖Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![(c : ℂ) / 4, ((c : ℂ) + 1) / 4, ((c : ℂ) + 2) / 4, ((c : ℂ) + 3) / 4] z n‖ ≤
      Hypergeometric.generalizedCoeff ![‖a‖, ‖b‖ / 4, (‖b‖ + 1) / 4, (‖b‖ + 2) / 4, (‖b‖ + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] ‖z‖ n := by
  rw [Hypergeometric.generalizedCoeff_five_four_mul_four,
    Hypergeometric.generalizedCoeff_five_four_mul_four]
  exact norm_pochhammer_ratio_le 4 n a b hc z

end NormBounds

section Summability

private lemma tendsto_mul_natCast_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ le_trans hn (Nat.le_mul_of_pos_left n hk)⟩

/-- **Stirling/Gamma asymptotic for `k`-multiplication Pochhammer ratios**: for `1 ≤ k` and
`a, b, c : ℂ` with `a, b, c ∉ -ℕ`,
`((a)_n * (b)_{k * n}) / (n! * (c)_{k * n}) ~[atTop]`
`(Γ(c) / (Γ(a) * Γ(b))) * k ^ (b - c) * n ^ (a + b - c - 1)`. -/
theorem isEquivalent_ascPochhammer_mul_div {k : ℕ} (hk : 1 ≤ k) {a b c : ℂ}
    (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c)) ~[atTop]
      fun n : ℕ ↦ (Gamma c / (Gamma a * Gamma b)) * (k : ℂ) ^ (b - c) *
        (n : ℂ) ^ (a + b - c - 1) := by
  have hc' : ∀ m : ℕ, c ≠ -(m : ℂ) := fun m hm ↦ hc m (by linear_combination hm)
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero ha
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero hb
  have hGc : Gamma c ≠ 0 := Gamma_ne_zero hc'
  have hmul_tend := tendsto_mul_natCast_atTop hk
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
      Gamma c / (Gamma a * Gamma b))).mul
    (((isEquivalent_Gamma_natCast_add_one_add (a - 1)).mul
        ((isEquivalent_Gamma_natCast_add_one_add (b - 1)).comp_tendsto hmul_tend)).div
      ((isEquivalent_Gamma_natCast_add_one_add 0).mul
        ((isEquivalent_Gamma_natCast_add_one_add (c - 1)).comp_tendsto hmul_tend)))
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hGckn_ne : Gamma (c + ((k * n : ℕ) : ℂ)) ≠ 0 := Gamma_ne_zero fun m hm ↦
      hc (k * n + m) (by rw [Nat.cast_add]; linear_combination hm)
    simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply]
    rw [add_zero, Gamma_nat_eq_factorial, show (n : ℂ) + 1 + (a - 1) = a + n by ring,
      show ((k * n : ℕ) : ℂ) + 1 + (b - 1) = b + ((k * n : ℕ) : ℂ) by ring,
      show ((k * n : ℕ) : ℂ) + 1 + (c - 1) = c + ((k * n : ℕ) : ℂ) by ring,
      ← Gamma_add_nat_div_Gamma_eq a ha, ← Gamma_add_nat_div_Gamma_eq b hb,
      ← Gamma_add_nat_div_Gamma_eq c hc']
    field_simp [hGa, hGb, hGc, hGckn_ne, Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hfn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hfkn_ne : ((k * n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k * n).factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply, cpow_zero, one_mul, Nat.cast_mul]
    rw [natCast_mul_cpow k (n : ℂ) (b - 1), natCast_mul_cpow k (n : ℂ) (c - 1)]
    have hcancel : (n : ℂ) ^ (a - 1) * (n ! : ℂ) *
          (((k : ℂ) ^ (b - 1) * (n : ℂ) ^ (b - 1)) * ((k * n)! : ℂ)) /
        ((n ! : ℂ) * (((k : ℂ) ^ (c - 1) * (n : ℂ) ^ (c - 1)) * ((k * n)! : ℂ))) =
        ((k : ℂ) ^ (b - 1) / (k : ℂ) ^ (c - 1)) *
          ((n : ℂ) ^ (a - 1) * (n : ℂ) ^ (b - 1) / (n : ℂ) ^ (c - 1)) := by
      field_simp [hfn_ne, hfkn_ne]
    rw [hcancel, ← cpow_sub _ _ hk_ne, ← cpow_add _ _ hn_ne, ← cpow_sub _ _ hn_ne,
      show (b - 1) - (c - 1) = b - c by ring,
      show (a - 1) + (b - 1) - (c - 1) = a + b - c - 1 by ring]
    ring

/-- **Weighted absolute summability of `k`-multiplication hypergeometric coefficients** at `z = 1`:
for `1 ≤ k`, `m : ℝ`, and `a, b, c : ℂ` with `c + j ≠ 0` (`∀ j : ℕ`) and `m < (c - a - b).re`,
the sequence `n ↦ (n + 1) ^ m * ‖(a)_n * (b)_{k * n} / (n! * (c)_{k * n})‖` is summable. -/
theorem summable_norm_rpow_mul_ascPochhammer_mul_div {k : ℕ} (hk : 1 ≤ k) {m : ℝ} {a b c : ℂ}
    (hc : ∀ j : ℕ, c + (j : ℂ) ≠ 0) (hre : m < (c - a - b).re) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m *
      ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c)‖) := by
  by_cases hab : (∃ j : ℕ, a = -(j : ℂ)) ∨ ∃ j : ℕ, b = -(j : ℂ)
  · rcases hab with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine summable_of_ne_finset_zero (s := range (j + 1)) fun n hn ↦ ?_
      have hj : j < n := by rw [mem_range, not_lt] at hn; omega
      simp [ascPochhammer_eval_neg_natCast_of_lt hj]
    · refine summable_of_ne_finset_zero (s := range (j + 1)) fun n hn ↦ ?_
      have hj : j < k * n := lt_of_lt_of_le (by rw [mem_range, not_lt] at hn; omega)
        (Nat.le_mul_of_pos_left n hk)
      simp [ascPochhammer_eval_neg_natCast_of_lt hj]
  push Not at hab
  let C : ℂ := (Gamma c / (Gamma a * Gamma b)) * (k : ℂ) ^ (b - c)
  have hnorm_O : (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ (k * n)).eval b /
        ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval c)‖) =O[atTop]
      fun n : ℕ ↦ ‖C‖ * (n : ℝ) ^ (a + b - c - 1).re := by
    refine (isEquivalent_ascPochhammer_mul_div hk hab.1 hab.2 hc).isBigO.norm_left.trans
      (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    change ‖C * (n : ℂ) ^ (a + b - c - 1)‖ ≤ 1 * ‖‖C‖ * (n : ℝ) ^ (a + b - c - 1).re‖
    rw [one_mul, norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg C) (Real.rpow_nonneg hn_pos.le _))]
  have hpow_O : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ m := by
    refine Asymptotics.IsBigO.of_bound (max ((2 : ℝ) ^ m) 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn1_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    rcases le_total 0 m with hm | hm
    · calc ((n : ℝ) + 1) ^ m ≤ (2 * (n : ℝ)) ^ m := Real.rpow_le_rpow hn1_pos.le (by linarith) hm
        _ = (2 : ℝ) ^ m * (n : ℝ) ^ m := Real.mul_rpow (by norm_num) hn_pos.le
        _ ≤ max ((2 : ℝ) ^ m) 1 * (n : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)
    · exact (Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) hm).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) (le_max_right _ _))
  have hexp : m + (a + b - c - 1).re < -1 := by
    simp only [sub_re, add_re, one_re] at hre ⊢; linarith
  refine summable_of_isBigO_nat ((Real.summable_nat_rpow.mpr hexp).mul_left ‖C‖)
    ((hpow_O.mul hnorm_O).trans (Asymptotics.IsBigO.of_bound 1 ?_))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (mul_nonneg (norm_nonneg C) (Real.rpow_nonneg hn_pos.le _))),
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg C) (Real.rpow_nonneg hn_pos.le _)),
    mul_left_comm, ← Real.rpow_add hn_pos]

/-- Weighted absolute summability at `z = 1` for the cubic `₄F₃` series (`m < (c - a - b).re`). -/
theorem summable_norm_rpow_mul_generalizedCoeff_four_three_one {m : ℝ} {a b c : ℂ}
    (hc : ∀ j : ℕ, c + (j : ℂ) ≠ 0) (hre : m < (c - a - b).re) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m *
      ‖Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n‖) := by
  simpa only [Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one] using
    summable_norm_rpow_mul_ascPochhammer_mul_div (k := 3) (by norm_num) hc hre

/-- Absolute summability at `z = 1` for the cubic `₄F₃` series (`0 < (c - a - b).re`). -/
theorem summable_norm_generalizedCoeff_four_three_one {a b c : ℂ}
    (hc : ∀ j : ℕ, c + (j : ℂ) ≠ 0) (hre : 0 < (c - a - b).re) :
    Summable (fun n : ℕ ↦
      ‖Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n‖) := by
  simpa using summable_norm_rpow_mul_generalizedCoeff_four_three_one (m := 0) hc hre

/-- Summability at `z = 1` for the cubic `₄F₃` series over `ℂ` (`0 < (c - a - b).re`). -/
theorem summable_generalizedCoeff_four_three_one {a b c : ℂ}
    (hc : ∀ j : ℕ, c + (j : ℂ) ≠ 0) (hre : 0 < (c - a - b).re) :
    Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) :=
  (summable_norm_generalizedCoeff_four_three_one hc hre).of_norm

/-- Weighted absolute summability at `z = 1` for the quartic `₅F₄` series (`m < (c - a - b).re`). -/
theorem summable_norm_rpow_mul_generalizedCoeff_five_four_one {m : ℝ} {a b c : ℂ}
    (hc : ∀ j : ℕ, c + (j : ℂ) ≠ 0) (hre : m < (c - a - b).re) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m *
      ‖Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n‖) := by
  simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
    summable_norm_rpow_mul_ascPochhammer_mul_div (k := 4) (by norm_num) hc hre

/-- Absolute summability at `z = 1` for the quartic `₅F₄` series (`0 < (c - a - b).re`). -/
theorem summable_norm_generalizedCoeff_five_four_one {a b c : ℂ}
    (hc : ∀ j : ℕ, c + (j : ℂ) ≠ 0) (hre : 0 < (c - a - b).re) :
    Summable (fun n : ℕ ↦
      ‖Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n‖) := by
  simpa using summable_norm_rpow_mul_generalizedCoeff_five_four_one (m := 0) hc hre

/-- Summability at `z = 1` for the quartic `₅F₄` series over `ℂ` (`0 < (c - a - b).re`). -/
theorem summable_generalizedCoeff_five_four_one {a b c : ℂ}
    (hc : ∀ j : ℕ, c + (j : ℂ) ≠ 0) (hre : 0 < (c - a - b).re) :
    Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) :=
  (summable_norm_generalizedCoeff_five_four_one hc hre).of_norm

private lemma ofReal_add_natCast_ne_zero_of_pos {c : ℝ} (hc : 0 < c) (j : ℕ) :
    (c : ℂ) + (j : ℂ) ≠ 0 := by
  intro h; have hr : c + (j : ℝ) = 0 := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Real-parameter weighted absolute summability at `z = 1` for the cubic `₄F₃` series. -/
theorem summable_norm_rpow_mul_generalizedCoeff_four_three_one_real {m a b c : ℝ}
    (hc : 0 < c) (hre : m < c - a - b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m *
      ‖Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n‖) := by
  refine (summable_norm_rpow_mul_ascPochhammer_mul_div (k := 3) (by norm_num) (m := m)
    (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (ofReal_add_natCast_ne_zero_of_pos hc) (by simpa using hre)).congr fun n ↦ ?_
  rw [Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one,
    ← ofReal_ascPochhammer_eval n a, ← ofReal_ascPochhammer_eval (3 * n) b,
    ← ofReal_ascPochhammer_eval (3 * n) c, ← ofReal_natCast (n !), ← ofReal_mul, ← ofReal_mul,
    ← ofReal_div, Complex.norm_real]

/-- Real-parameter absolute summability at `z = 1` for the cubic `₄F₃` series. -/
theorem summable_norm_generalizedCoeff_four_three_one_real {a b c : ℝ}
    (hc : 0 < c) (hre : 0 < c - a - b) :
    Summable (fun n : ℕ ↦
      ‖Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n‖) := by
  simpa using summable_norm_rpow_mul_generalizedCoeff_four_three_one_real (m := 0) hc hre

/-- Real-parameter summability at `z = 1` for the cubic `₄F₃` series. -/
theorem summable_generalizedCoeff_four_three_one_real {a b c : ℝ}
    (hc : 0 < c) (hre : 0 < c - a - b) :
    Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n) :=
  (summable_norm_generalizedCoeff_four_three_one_real hc hre).of_norm

/-- Real-parameter weighted absolute summability at `z = 1` for the quartic `₅F₄` series. -/
theorem summable_norm_rpow_mul_generalizedCoeff_five_four_one_real {m a b c : ℝ}
    (hc : 0 < c) (hre : m < c - a - b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m *
      ‖Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n‖) := by
  refine (summable_norm_rpow_mul_ascPochhammer_mul_div (k := 4) (by norm_num) (m := m)
    (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (ofReal_add_natCast_ne_zero_of_pos hc) (by simpa using hre)).congr fun n ↦ ?_
  rw [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one,
    ← ofReal_ascPochhammer_eval n a, ← ofReal_ascPochhammer_eval (4 * n) b,
    ← ofReal_ascPochhammer_eval (4 * n) c, ← ofReal_natCast (n !), ← ofReal_mul, ← ofReal_mul,
    ← ofReal_div, Complex.norm_real]

/-- Real-parameter absolute summability at `z = 1` for the quartic `₅F₄` series. -/
theorem summable_norm_generalizedCoeff_five_four_one_real {a b c : ℝ}
    (hc : 0 < c) (hre : 0 < c - a - b) :
    Summable (fun n : ℕ ↦
      ‖Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n‖) := by
  simpa using summable_norm_rpow_mul_generalizedCoeff_five_four_one_real (m := 0) hc hre

/-- Real-parameter summability at `z = 1` for the quartic `₅F₄` series. -/
theorem summable_generalizedCoeff_five_four_one_real {a b c : ℝ}
    (hc : 0 < c) (hre : 0 < c - a - b) :
    Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) :=
  (summable_norm_generalizedCoeff_five_four_one_real hc hre).of_norm

end Summability

end Complex

end

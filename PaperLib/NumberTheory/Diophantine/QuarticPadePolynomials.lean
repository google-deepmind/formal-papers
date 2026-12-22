module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Binomial

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.Binomial

/-!
# Diagonal Quartic Padé Polynomials for `(1 - z) ^ (1 / 4)`

This module constructs the fourth-root binomial series `(1 - z) ^ (1 / 4)` and its diagonal
`(r, r)` Padé numerator and denominator polynomials over `ℚ` and `ℤ[i]`, establishes their
self-contained Padé approximation order, `2`-adic integrality, diagonal Wronskian determinant, and
Gaussian-integer non-vanishing, without contour integrals or complex branch cuts.

## Main declarations

- `NumberTheory.QuarticPade.fourthRootSeries`, `NumberTheory.QuarticPade.fourthRootSeries_def`,
  `NumberTheory.QuarticPade.fourthRootSeries_pow_four`,
  `NumberTheory.QuarticPade.norm_fourthRootSeries_sub_one_le`: the power series
  `∑' n, (-1) ^ n * ((Ring.choose (1 / 4 : ℚ) n : ℚ) : ℂ) * z ^ n`, its fourth-power identity
  `1 - z` on the open unit disk, and its linear approximation bound on `‖z‖ ≤ 1 / 2`.
- `NumberTheory.QuarticPade.padeNumQ`, `NumberTheory.QuarticPade.padeDenQ`,
  `NumberTheory.QuarticPade.coeff_padeNumQ`, `NumberTheory.QuarticPade.coeff_padeDenQ`: the
  diagonal `(r, r)` Padé numerator and denominator polynomials for `(1 - X) ^ (1 / 4)` over `ℚ`.
- `NumberTheory.QuarticPade.pade_order`,
  `NumberTheory.QuarticPade.sum_diagPade_neg_int_eq_zero`: the `X ^ (2 * r + 1)` Padé
  approximation order for `(1 - X) ^ (1 / 4)` and vanishing of the negative-integer remainder
  sums for `1 ≤ s ≤ r`.
- `NumberTheory.QuarticPade.padeNumQ_coeff_int`, `NumberTheory.QuarticPade.padeDenQ_coeff_int`,
  `NumberTheory.QuarticPade.padeNumInt`, `NumberTheory.QuarticPade.padeDenInt`,
  `NumberTheory.QuarticPade.padeNumInt_toComplex`, `NumberTheory.QuarticPade.padeDenInt_toComplex`:
  `2`-adic integrality of `(4 ^ r * 2 ^ k) * coeff k` and the resulting Gaussian-integer
  evaluations at `z = 2 / A`.
- `NumberTheory.QuarticPade.pade_wronskian`, `NumberTheory.QuarticPade.exists_linear_ne_zero`:
  exact diagonal Wronskian identity and non-vanishing of consecutive Gaussian-integer linear
  combinations `U * padeDenInt m A - V * padeNumInt m A`.
-/

public section

open Finset
open scoped Polynomial

namespace NumberTheory.QuarticPade

/-! ### Helper identities for generalized binomial coefficients -/

private lemma smeval_descPochhammer_rat (x : ℚ) :
    ∀ k : ℕ, (descPochhammer ℤ k).smeval x = ∏ j ∈ range k, (x - (j : ℚ))
  | 0 => by simp
  | k + 1 => by
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, smeval_descPochhammer_rat x k,
      prod_range_succ, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

/-- Product-over-factorial formula for rational binomial coefficients `Ring.choose x k`. -/
theorem ringChoose_eq_prod (x : ℚ) (k : ℕ) :
    Ring.choose x k = ((k.factorial : ℚ)⁻¹) * ∏ j ∈ range k, (x - (j : ℚ)) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, smeval_descPochhammer_rat]

/-- Step-right recurrence for rational binomial coefficients `Ring.choose x (k + 1)`. -/
theorem ringChoose_succ_right (x : ℚ) (k : ℕ) :
    Ring.choose x (k + 1) = Ring.choose x k * (x - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) := by
  rw [ringChoose_eq_prod, ringChoose_eq_prod, prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]

private lemma ringChoose_add_one_succ (x : ℚ) (k : ℕ) :
    Ring.choose (x + 1) (k + 1) = ((x + 1) / ((k + 1 : ℕ) : ℚ)) * Ring.choose x k := by
  rw [ringChoose_eq_prod, ringChoose_eq_prod, prod_range_succ', Nat.factorial_succ, Nat.cast_mul]
  have hprod : (∏ j ∈ range k, (x + 1 - ((j + 1 : ℕ) : ℚ))) = ∏ j ∈ range k, (x - (j : ℚ)) :=
    prod_congr rfl fun j _ ↦ by push_cast; ring
  rw [hprod]
  simp only [Nat.cast_zero, sub_zero]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]

private lemma abs_ringChoose_quarter_le_quarter :
    ∀ n : ℕ, 1 ≤ n → |Ring.choose (1 / 4 : ℚ) n| ≤ 1 / 4
  | 0, h => by omega
  | 1, _ => by rw [ringChoose_eq_prod]; norm_num
  | n + 2, _ => by
    have ih := abs_ringChoose_quarter_le_quarter (n + 1) (by omega)
    rw [ringChoose_succ_right, abs_div, abs_mul]
    have hnum : |(1 / 4 : ℚ) - ((n + 1 : ℕ) : ℚ)| ≤ ((n + 2 : ℕ) : ℚ) := by
      rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
    have hden_pos : (0 : ℚ) < ((n + 2 : ℕ) : ℚ) := by positivity
    rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    exact mul_le_mul ih hnum (abs_nonneg _) (by norm_num)

private lemma abs_ringChoose_quarter_le_one (n : ℕ) : |Ring.choose (1 / 4 : ℚ) n| ≤ 1 := by
  rcases n with _ | n
  · simp
  · exact (abs_ringChoose_quarter_le_quarter (n + 1) (by omega)).trans (by norm_num)

/-! ### The fourth-root binomial series `(1 - z) ^ (1 / 4)` -/

/-- The binomial power series `∑' n, (-1) ^ n * ((Ring.choose (1 / 4 : ℚ) n : ℚ) : ℂ) * z ^ n`
for `(1 - z) ^ (1 / 4)` on the open unit disk `‖z‖ < 1`. -/
noncomputable def fourthRootSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * ((Ring.choose (1 / 4 : ℚ) n : ℚ) : ℂ) * z ^ n

/-- Definitional formula for `fourthRootSeries`. -/
theorem fourthRootSeries_def (z : ℂ) :
    fourthRootSeries z =
      ∑' n : ℕ, (-1 : ℂ) ^ n * ((Ring.choose (1 / 4 : ℚ) n : ℚ) : ℂ) * z ^ n := by
  rfl

private lemma norm_fourthRoot_term_le (z : ℂ) (n : ℕ) :
    ‖(-1 : ℂ) ^ n * ((Ring.choose (1 / 4 : ℚ) n : ℚ) : ℂ) * z ^ n‖ ≤ ‖z‖ ^ n := by
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Complex.norm_ratCast]
  have h1 : |((Ring.choose (1 / 4 : ℚ) n : ℚ) : ℝ)| ≤ 1 := by
    have h := Rat.cast_le (K := ℝ).mpr (abs_ringChoose_quarter_le_one n)
    rwa [Rat.cast_abs, Rat.cast_one] at h
  calc |((Ring.choose (1 / 4 : ℚ) n : ℚ) : ℝ)| * ‖z‖ ^ n
      ≤ 1 * ‖z‖ ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ‖z‖ ^ n := one_mul _

/-- Absolute summability of the fourth-root binomial series on the open unit disk `‖z‖ < 1`. -/
theorem summable_norm_fourthRoot_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(-1 : ℂ) ^ n * ((Ring.choose (1 / 4 : ℚ) n : ℚ) : ℂ) * z ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_fourthRoot_term_le z)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)

/-- For every `z : ℂ` with `‖z‖ < 1`, the fourth power of `fourthRootSeries z` equals `1 - z`. -/
theorem fourthRootSeries_pow_four {z : ℂ} (hz : ‖z‖ < 1) :
    fourthRootSeries z ^ 4 = 1 - z := by
  set φ : PowerSeries ℚ := PowerSeries.binomialSeries ℚ (1 / 4 : ℚ)
  set c : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * ((PowerSeries.coeff n φ : ℚ) : ℂ) * z ^ n
  have hseries : fourthRootSeries z = ∑' n, c n := by
    rw [fourthRootSeries_def]
    refine tsum_congr fun n ↦ ?_
    simp [c, φ, PowerSeries.binomialSeries_coeff]
  have hc_norm : Summable fun n ↦ ‖c n‖ := by
    simpa [c, φ, PowerSeries.binomialSeries_coeff] using summable_norm_fourthRoot_term hz
  have hmul_step : ∀ (ψ₁ ψ₂ : PowerSeries ℚ),
      (Summable fun n ↦ ‖(-1 : ℂ) ^ n * ((PowerSeries.coeff n ψ₁ : ℚ) : ℂ) * z ^ n‖) →
      (Summable fun n ↦ ‖(-1 : ℂ) ^ n * ((PowerSeries.coeff n ψ₂ : ℚ) : ℂ) * z ^ n‖) →
      ((∑' n, (-1 : ℂ) ^ n * ((PowerSeries.coeff n ψ₁ : ℚ) : ℂ) * z ^ n) *
        (∑' n, (-1 : ℂ) ^ n * ((PowerSeries.coeff n ψ₂ : ℚ) : ℂ) * z ^ n) =
        ∑' n, (-1 : ℂ) ^ n * ((PowerSeries.coeff n (ψ₁ * ψ₂) : ℚ) : ℂ) * z ^ n) ∧
      (Summable fun n ↦ ‖(-1 : ℂ) ^ n * ((PowerSeries.coeff n (ψ₁ * ψ₂) : ℚ) : ℂ) * z ^ n‖) := by
    intro ψ₁ ψ₂ h₁ h₂
    have hcoeff : ∀ n, (∑ ij ∈ antidiagonal n,
        ((-1 : ℂ) ^ ij.1 * ((PowerSeries.coeff ij.1 ψ₁ : ℚ) : ℂ) * z ^ ij.1) *
        ((-1 : ℂ) ^ ij.2 * ((PowerSeries.coeff ij.2 ψ₂ : ℚ) : ℂ) * z ^ ij.2)) =
        (-1 : ℂ) ^ n * ((PowerSeries.coeff n (ψ₁ * ψ₂) : ℚ) : ℂ) * z ^ n := by
      intro n
      rw [PowerSeries.coeff_mul, Rat.cast_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun ij hij ↦ ?_
      rw [← mem_antidiagonal.mp hij, pow_add, pow_add, Rat.cast_mul]; ring
    refine ⟨?_, ?_⟩
    · rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁ h₂]
      exact tsum_congr hcoeff
    · simpa only [hcoeff] using summable_norm_sum_mul_antidiagonal_of_summable_norm h₁ h₂
  obtain ⟨hsq_eq, hsq_sum⟩ := hmul_step φ φ hc_norm hc_norm
  obtain ⟨hfour_eq, _⟩ := hmul_step (φ * φ) (φ * φ) hsq_sum hsq_sum
  have hpow4 : (φ * φ) * (φ * φ) = 1 + PowerSeries.X := by
    have h2 : φ * φ = PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) := by
      dsimp [φ]; rw [← PowerSeries.binomialSeries_add]; norm_num
    rw [h2, ← PowerSeries.binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      PowerSeries.binomialSeries_nat]
    simp
  rw [show fourthRootSeries z ^ 4 = ((∑' n, c n) * (∑' n, c n)) * ((∑' n, c n) * (∑' n, c n)) by
      rw [hseries]; ring,
    hsq_eq, hfour_eq, hpow4, tsum_eq_sum (s := range 2) fun n hn ↦ ?_]
  · simp [Finset.sum_range_succ, PowerSeries.coeff_one, PowerSeries.coeff_X]; ring
  · rw [mem_range] at hn
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- Quantitative deviation bound `‖fourthRootSeries z - 1‖ ≤ ‖z‖ / 2` for `‖z‖ ≤ 1 / 2`. -/
theorem norm_fourthRootSeries_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖fourthRootSeries z - 1‖ ≤ ‖z‖ / 2 := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hsum_norm := summable_norm_fourthRoot_term hz1
  have hsplit : fourthRootSeries z - 1 =
      ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * ((Ring.choose (1 / 4 : ℚ) (k + 1) : ℚ) : ℂ) * z ^ (k + 1) := by
    rw [fourthRootSeries_def, hsum_norm.of_norm.tsum_eq_zero_add]; simp
  rw [hsplit]
  have htail_norm : Summable fun k : ℕ ↦
      ‖(-1 : ℂ) ^ (k + 1) * ((Ring.choose (1 / 4 : ℚ) (k + 1) : ℚ) : ℂ) * z ^ (k + 1)‖ :=
    (summable_nat_add_iff 1).mpr hsum_norm
  have hgeom : Summable fun k : ℕ ↦ ((1 / 4 : ℝ) * ‖z‖) * ‖z‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left _
  have hle : ∀ k : ℕ,
      ‖(-1 : ℂ) ^ (k + 1) * ((Ring.choose (1 / 4 : ℚ) (k + 1) : ℚ) : ℂ) * z ^ (k + 1)‖ ≤
        ((1 / 4 : ℝ) * ‖z‖) * ‖z‖ ^ k := by
    intro k
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_ratCast, pow_succ']
    have hq : |((Ring.choose (1 / 4 : ℚ) (k + 1) : ℚ) : ℝ)| ≤ 1 / 4 := by
      have h := Rat.cast_le (K := ℝ).mpr (abs_ringChoose_quarter_le_quarter (k + 1) (by omega))
      rw [Rat.cast_abs] at h
      simpa using h
    calc |((Ring.choose (1 / 4 : ℚ) (k + 1) : ℚ) : ℝ)| * (‖z‖ * ‖z‖ ^ k)
        ≤ (1 / 4 : ℝ) * (‖z‖ * ‖z‖ ^ k) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = ((1 / 4 : ℝ) * ‖z‖) * ‖z‖ ^ k := by ring
  calc ‖∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * ((Ring.choose (1 / 4 : ℚ) (k + 1) : ℚ) : ℂ) * z ^ (k + 1)‖
      ≤ ∑' k : ℕ, ‖(-1 : ℂ) ^ (k + 1) * ((Ring.choose (1 / 4 : ℚ) (k + 1) : ℚ) : ℂ) * z ^ (k +
        1)‖ :=
        norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' k : ℕ, ((1 / 4 : ℝ) * ‖z‖) * ‖z‖ ^ k := htail_norm.tsum_le_tsum hle hgeom
    _ = ((1 / 4 : ℝ) * ‖z‖) * (1 - ‖z‖)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz1]
    _ ≤ ‖z‖ / 2 := by
        have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        nlinarith [norm_nonneg z]

/-! ### Self-contained Jacobi binomial Padé order -/

private noncomputable def jacobiTrunc (N : ℕ) (ν : ℚ) : Polynomial ℚ :=
  ∑ n ∈ range (N + 1), Polynomial.C (Ring.choose ν n) * Polynomial.X ^ n

private noncomputable def jacobiPadeNum (p q : ℕ) (ν : ℚ) : Polynomial ℚ :=
  ∑ k ∈ range (p + 1),
    Polynomial.C (((p + q - k).choose q : ℚ) * Ring.choose (q + ν) k) * Polynomial.X ^ k

private noncomputable def jacobiPadeDen (p q : ℕ) (ν : ℚ) : Polynomial ℚ :=
  ∑ k ∈ range (q + 1),
    Polynomial.C (((p + q - k).choose p : ℚ) * Ring.choose (p - ν) k) * Polynomial.X ^ k

private lemma jacobiPadeDen_eq_num_neg (p q : ℕ) (ν : ℚ) :
    jacobiPadeDen p q ν = jacobiPadeNum q p (-ν) := by
  dsimp only [jacobiPadeDen, jacobiPadeNum]
  exact sum_congr rfl fun k _ ↦ by rw [Nat.add_comm q p, sub_eq_add_neg]

private lemma coeff_jacobiTrunc (N : ℕ) (ν : ℚ) (n : ℕ) :
    (jacobiTrunc N ν).coeff n = if n ≤ N then Ring.choose ν n else 0 := by
  dsimp only [jacobiTrunc]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n ≤ N
  · have hmem : n ∈ range (N + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single n (fun k _ hkn ↦ by simp [hkn.symm]) (fun h ↦ (h hmem).elim)]
    simp [hn]
  · simp only [hn, ↓reduceIte]
    exact sum_eq_zero fun k hk ↦ by simp [show n ≠ k by rw [mem_range] at hk; omega]

private lemma coeff_jacobiPadeNum (p q : ℕ) (ν : ℚ) (k : ℕ) :
    (jacobiPadeNum p q ν).coeff k =
      if k ≤ p then ((p + q - k).choose q : ℚ) * Ring.choose (q + ν) k else 0 := by
  dsimp only [jacobiPadeNum]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ p
  · have hmem : k ∈ range (p + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ (h hmem).elim)]
    simp [hk]
  · simp only [hk, ↓reduceIte]
    exact sum_eq_zero fun j hj ↦ by simp [show k ≠ j by rw [mem_range] at hj; omega]

private lemma coeff_jacobiPadeDen (p q : ℕ) (ν : ℚ) (k : ℕ) :
    (jacobiPadeDen p q ν).coeff k =
      if k ≤ q then ((p + q - k).choose p : ℚ) * Ring.choose (p - ν) k else 0 := by
  rw [jacobiPadeDen_eq_num_neg, coeff_jacobiPadeNum, Nat.add_comm q p, sub_eq_add_neg]

private lemma coeff_jacobiTrunc_eq_powerSeries (N : ℕ) (ν : ℚ) {n : ℕ} (hn : n ≤ N) :
    (jacobiTrunc N ν).coeff n = PowerSeries.coeff n (PowerSeries.binomialSeries ℚ ν) := by
  rw [coeff_jacobiTrunc, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  simp [hn]

private lemma X_pow_dvd_jacobiTrunc_mul_neg_sub_one (N : ℕ) (ν : ℚ) :
    Polynomial.X ^ (N + 1) ∣ jacobiTrunc N ν * jacobiTrunc N (-ν) - 1 := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  have hn_le : n ≤ N := by omega
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul]
  have hsum : (∑ x ∈ antidiagonal n,
      (jacobiTrunc N ν).coeff x.1 * (jacobiTrunc N (-ν)).coeff x.2) =
      PowerSeries.coeff n (PowerSeries.binomialSeries ℚ ν * PowerSeries.binomialSeries ℚ (-ν)) := by
    rw [PowerSeries.coeff_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    have hij_eq := mem_antidiagonal.mp hij
    rw [coeff_jacobiTrunc_eq_powerSeries N ν (by omega),
      coeff_jacobiTrunc_eq_powerSeries N (-ν) (by omega)]
  rw [hsum, ← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero,
    Polynomial.coeff_one, PowerSeries.coeff_one, sub_self]

private lemma jacobiPadeNum_pascal (p q : ℕ) (ν : ℚ) :
    jacobiPadeNum (p + 1) (q + 1) ν =
      jacobiPadeNum p (q + 1) ν + jacobiPadeNum (p + 1) q ν +
        Polynomial.X * jacobiPadeNum p q ν := by
  ext k
  rw [coeff_jacobiPadeNum]
  simp only [Polynomial.coeff_add, coeff_jacobiPadeNum]
  rcases k with _ | k
  · simp only [zero_le, ↓reduceIte, Polynomial.coeff_X_mul_zero, add_zero, Ring.choose_zero_right,
      mul_one, Nat.sub_zero]
    have hp : (p + 1 + (q + 1)).choose (q + 1) =
        (p + (q + 1)).choose (q + 1) + (p + 1 + q).choose q := by
      rw [show p + 1 + (q + 1) = (p + q + 1) + 1 by omega,
        show p + (q + 1) = p + q + 1 by omega,
        show p + 1 + q = p + q + 1 by omega, Nat.choose_succ_succ, add_comm]
    exact_mod_cast hp
  · rw [Polynomial.coeff_X_mul, coeff_jacobiPadeNum]
    by_cases hk : k + 1 ≤ p + 1
    · have hkp : k ≤ p := by omega
      have hshift : ((q + 1 : ℕ) : ℚ) + ν = ((q : ℚ) + ν) + 1 := by push_cast; ring
      have hrc : Ring.choose (((q + 1 : ℕ) : ℚ) + ν) (k + 1) =
          Ring.choose ((q : ℚ) + ν) k + Ring.choose ((q : ℚ) + ν) (k + 1) := by
        rw [hshift, Ring.choose_succ_succ]
      by_cases hk_eq : k = p
      · subst hk_eq
        have hlt : ¬ k + 1 ≤ k := by omega
        simp only [le_refl, hlt, ↓reduceIte, zero_add]
        have h1 : k + 1 + (q + 1) - (k + 1) = q + 1 := by omega
        have h2 : k + 1 + q - (k + 1) = q := by omega
        have h3 : k + q - k = q := by omega
        rw [h1, h2, h3, Nat.choose_self, Nat.choose_self, hrc]; push_cast; ring
      · have hkp1 : k + 1 ≤ p := by omega
        simp only [hk, hkp1, hkp, ↓reduceIte]
        have hc : (p + 1 + (q + 1) - (k + 1)).choose (q + 1) =
            (p + (q + 1) - (k + 1)).choose (q + 1) + (p + 1 + q - (k + 1)).choose q := by
          have e1 : p + 1 + (q + 1) - (k + 1) = (p + q - k) + 1 := by omega
          have e2 : p + (q + 1) - (k + 1) = p + q - k := by omega
          have e3 : p + 1 + q - (k + 1) = p + q - k := by omega
          rw [e1, e2, e3, Nat.choose_succ_succ, add_comm]
        have hc2 : p + 1 + q - (k + 1) = p + q - k := by omega
        rw [hrc, show ((p + 1 + (q + 1) - (k + 1)).choose (q + 1) : ℚ) =
          ((p + (q + 1) - (k + 1)).choose (q + 1) : ℚ) +
            ((p + 1 + q - (k + 1)).choose q : ℚ) by exact_mod_cast hc, hc2]
        ring
    · have hkp : ¬ k ≤ p := by omega
      have hkp1 : ¬ k + 1 ≤ p := by omega
      simp [hk, hkp, hkp1]

private lemma jacobiPadeDen_pascal (p q : ℕ) (ν : ℚ) :
    jacobiPadeDen (p + 1) (q + 1) ν =
      jacobiPadeDen p (q + 1) ν + jacobiPadeDen (p + 1) q ν +
        Polynomial.X * jacobiPadeDen p q ν := by
  rw [jacobiPadeDen_eq_num_neg, jacobiPadeDen_eq_num_neg p (q + 1),
    jacobiPadeDen_eq_num_neg (p + 1) q, jacobiPadeDen_eq_num_neg p q,
    jacobiPadeNum_pascal q p (-ν)]
  ring

private lemma one_add_X_pow_mul_jacobiPadeDen_nat :
    ∀ s : ℕ, ∀ p q r : ℕ, p + q = s → r ≤ p →
      (1 + Polynomial.X) ^ r * jacobiPadeDen p q (r : ℚ) = jacobiPadeNum p q (r : ℚ)
  | _, p, 0, r, _, hr => by
    have hden : jacobiPadeDen p 0 (r : ℚ) = 1 := by
      ext k; rw [coeff_jacobiPadeDen]
      rcases k with _ | k <;> simp [Polynomial.coeff_one]
    rw [hden, mul_one]
    ext k
    rw [coeff_jacobiPadeNum, Polynomial.coeff_one_add_X_pow]
    simp only [Nat.cast_zero, zero_add, Ring.choose_natCast]
    by_cases hk : k ≤ p
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (n := r) (k := k) (by omega), Nat.cast_zero]
  | _, p, q + 1, r, _, hr => by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · have hden : jacobiPadeDen r (q + 1) (r : ℚ) = Polynomial.C ((r + (q + 1)).choose r : ℚ) := by
        ext k
        rw [coeff_jacobiPadeDen, Polynomial.coeff_C]
        rcases k with _ | k
        · simp
        · simp [sub_self, Ring.choose_zero_succ]
      rw [hden, mul_comm]
      ext k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow, coeff_jacobiPadeNum]
      by_cases hk : k ≤ r
      · simp only [hk, ↓reduceIte]
        have hrc : Ring.choose (((q + 1 : ℕ) : ℚ) + (r : ℚ)) k = ((q + 1 + r).choose k : ℚ) := by
          rw [← Nat.cast_add, Ring.choose_natCast]
        rw [hrc]
        have hcomb : (r + (q + 1)).choose r * r.choose k =
            (r + (q + 1) - k).choose (q + 1) * (q + 1 + r).choose k := by
          have h1 := Nat.choose_mul (n := r + (q + 1)) (k := r) (s := k) (by omega)
          have hsymm : (r + (q + 1) - k).choose (r - k) = (r + (q + 1) - k).choose (q + 1) :=
            Nat.choose_symm_of_eq_add (by omega)
          have heq : (r + (q + 1)).choose k = (q + 1 + r).choose k := by congr 1; omega
          rw [hsymm, heq, mul_comm ((q + 1 + r).choose k)] at h1
          exact h1
        exact_mod_cast hcomb
      · simp only [hk, ↓reduceIte]
        rw [Nat.choose_eq_zero_of_lt (n := r) (k := k) (by omega), Nat.cast_zero, mul_zero]
    · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have hr' : r ≤ p' := by omega
      have ih1 := one_add_X_pow_mul_jacobiPadeDen_nat (p' + (q + 1)) p' (q + 1) r rfl hr'
      have ih2 := one_add_X_pow_mul_jacobiPadeDen_nat (p' + 1 + q) (p' + 1) q r rfl hr
      have ih3 := one_add_X_pow_mul_jacobiPadeDen_nat (p' + q) p' q r rfl hr'
      rw [jacobiPadeDen_pascal, jacobiPadeNum_pascal]
      linear_combination ih1 + ih2 + Polynomial.X * ih3

private lemma X_pow_dvd_jacobiPade_sub_int (p q : ℕ) {z : ℤ}
    (hz_low : -(q : ℤ) ≤ z) (hz_high : z ≤ (p : ℤ)) :
    Polynomial.X ^ (p + q + 1) ∣
      jacobiPadeNum p q (z : ℚ) - jacobiTrunc (p + q) (z : ℚ) * jacobiPadeDen p q (z : ℚ) := by
  have htrunc (m : ℕ) :
      Polynomial.X ^ (p + q + 1) ∣ (1 + Polynomial.X) ^ m - jacobiTrunc (p + q) (m : ℚ) := by
    rw [Polynomial.X_pow_dvd_iff]; intro n hn
    have hn_le : n ≤ p + q := by omega
    rw [Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow, coeff_jacobiTrunc]
    simp [hn_le, Ring.choose_natCast]
  by_cases hz0 : 0 ≤ z
  · lift z to ℕ using hz0
    have hexact := one_add_X_pow_mul_jacobiPadeDen_nat (p + q) p q z rfl (by omega)
    rw [Int.cast_natCast, ← hexact]
    convert dvd_mul_of_dvd_left (htrunc z) (jacobiPadeDen p q (z : ℚ)) using 1; ring
  · push Not at hz0
    set s : ℕ := (-z).toNat
    have hs_eq : z = -(s : ℤ) := by omega
    rw [hs_eq, Int.cast_neg, Int.cast_natCast]
    have hnum_eq := (jacobiPadeDen_eq_num_neg q p (s : ℚ)).symm
    have hden_eq : jacobiPadeDen p q (-(s : ℚ)) = jacobiPadeNum q p (s : ℚ) := by
      rw [jacobiPadeDen_eq_num_neg, neg_neg]
    have hexact := one_add_X_pow_mul_jacobiPadeDen_nat (q + p) q p s rfl (by omega)
    have hinv := X_pow_dvd_jacobiTrunc_mul_neg_sub_one (p + q) (s : ℚ)
    have hprod :
        Polynomial.X ^ (p + q + 1) ∣ jacobiTrunc (p + q) (-(s : ℚ)) * (1 + Polynomial.X) ^ s - 1 :=
      by
        rw [show jacobiTrunc (p + q) (-(s : ℚ)) * (1 + Polynomial.X) ^ s - 1 =
          jacobiTrunc (p + q) (-(s : ℚ)) * ((1 + Polynomial.X) ^ s - jacobiTrunc (p + q) (s : ℚ)) +
            (jacobiTrunc (p + q) (s : ℚ) * jacobiTrunc (p + q) (-(s : ℚ)) - 1) by ring]
        exact dvd_add (dvd_mul_of_dvd_right (htrunc s) _) hinv
    rw [hnum_eq, hden_eq, ← hexact, show jacobiPadeDen q p (s : ℚ) -
      jacobiTrunc (p + q) (-(s : ℚ)) * ((1 + Polynomial.X) ^ s * jacobiPadeDen q p (s : ℚ)) =
      (jacobiTrunc (p + q) (-(s : ℚ)) * (1 + Polynomial.X) ^ s - 1) * (-jacobiPadeDen q p (s : ℚ))
        by ring]
    exact dvd_mul_of_dvd_left hprod _

/-- Degree preservation under composition with a linear polynomial `C a * X + C b`. -/
theorem natDegree_comp_linear_le (P : Polynomial ℚ) (a b : ℚ) :
    (P.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree ≤ P.natDegree :=
  (Polynomial.natDegree_comp_le).trans ((Nat.mul_le_mul_left P.natDegree
    ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp)) (by simp)))).trans
    (Nat.mul_one _).le)

private lemma X_pow_dvd_jacobiPade_sub (p q : ℕ) (ν : ℚ) :
    Polynomial.X ^ (p + q + 1) ∣
      jacobiPadeNum p q ν - jacobiTrunc (p + q) ν * jacobiPadeDen p q ν := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  have heval (k : ℕ) (x : ℚ) :
      (Ring.choose (Polynomial.X : Polynomial ℚ) k).eval x = Ring.choose x k := by
    simpa using Ring.map_choose (Polynomial.evalRingHom x) Polynomial.X k
  have hdeg (k : ℕ) : (Ring.choose (Polynomial.X : Polynomial ℚ) k).natDegree ≤ k := by
    have hsmeval : (descPochhammer ℤ k).smeval (Polynomial.X : Polynomial ℚ) =
        descPochhammer ℚ k := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul, ih,
          Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
        simp
    have hsmul := Ring.descPochhammer_eq_factorial_smul_choose (Polynomial.X : Polynomial ℚ) k
    rw [nsmul_eq_mul, ← Polynomial.C_eq_natCast] at hsmul
    rw [← Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr k.factorial_ne_zero), ← hsmul, hsmeval]
    exact (descPochhammer_natDegree ℚ k).le
  let F_num : Polynomial ℚ :=
    if n ≤ p then
      Polynomial.C (((p + q - n).choose q : ℚ)) *
        (Ring.choose (Polynomial.X : Polynomial ℚ) n).comp
          (Polynomial.C 1 * Polynomial.X + Polynomial.C (q : ℚ))
    else 0
  let F_den : Polynomial ℚ :=
    ∑ ij ∈ antidiagonal n,
      if ij.2 ≤ q then
        Polynomial.C (((p + q - ij.2).choose p : ℚ)) *
          (Ring.choose (Polynomial.X : Polynomial ℚ) ij.1 *
            (Ring.choose (Polynomial.X : Polynomial ℚ) ij.2).comp
              (Polynomial.C (-1) * Polynomial.X + Polynomial.C (p : ℚ)))
      else 0
  let F : Polynomial ℚ := F_num - F_den
  have hF_eval (x : ℚ) :
      F.eval x = (jacobiPadeNum p q x - jacobiTrunc (p + q) x * jacobiPadeDen p q x).coeff n := by
    rw [Polynomial.coeff_sub, coeff_jacobiPadeNum, Polynomial.coeff_mul]
    simp only [F, F_num, F_den, Polynomial.eval_sub, Polynomial.eval_finsetSum]
    congr 1
    · split_ifs with hnp
      · simp [heval, add_comm]
      · simp
    · refine sum_congr rfl fun ij hij ↦ ?_
      have hij_eq := mem_antidiagonal.mp hij
      have h1 : ij.1 ≤ p + q := by omega
      rw [coeff_jacobiTrunc, coeff_jacobiPadeDen]
      simp only [h1, ↓reduceIte]
      split_ifs with h2
      · simp [heval, sub_eq_add_neg, add_comm]; ring
      · simp
  have hF_deg : F.natDegree ≤ p + q := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · dsimp only [F_num]
      split_ifs with hnp
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_comp_linear_le _ _ _)).trans
          ((hdeg n).trans (by omega))
      · simp
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun ij hij ↦ ?_⟩
      dsimp only [Function.comp_apply]
      split_ifs with h2
      · refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
        have hd1 := hdeg ij.1
        have hd2 :=
          (natDegree_comp_linear_le (Ring.choose (Polynomial.X : Polynomial ℚ) ij.2) (-1)
            (p : ℚ)).trans (hdeg ij.2)
        have hsum := mem_antidiagonal.mp hij
        omega
      · simp
  let Z : Finset ℚ := (Finset.Icc (-(q : ℤ)) (p : ℤ)).image Int.cast
  have hZ_card : Z.card = p + q + 1 := by
    rw [card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hF_zero : F = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' F Z (fun x hx ↦ ?_) (by omega)
    rcases mem_image.mp hx with ⟨z, hz, rfl⟩
    rcases mem_Icc.mp hz with ⟨hz1, hz2⟩
    rw [hF_eval]
    exact (Polynomial.X_pow_dvd_iff.mp (X_pow_dvd_jacobiPade_sub_int p q hz1 hz2)) n hn
  rw [← hF_eval ν, hF_zero, Polynomial.eval_zero]

/-! ### Diagonal Padé polynomials for `(1 - X) ^ (1 / 4)` -/

/-- Diagonal `(r, r)` Padé numerator polynomial for `(1 - X) ^ (1 / 4)` over `ℚ`. -/
noncomputable def padeNumQ (r : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (r + 1),
    Polynomial.C ((-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) + 1 / 4) k) *
      Polynomial.X ^ k

/-- Definitional formula for `padeNumQ`. -/
theorem padeNumQ_def (r : ℕ) :
    padeNumQ r =
      ∑ k ∈ range (r + 1),
        Polynomial.C
            ((-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) + 1 / 4) k) *
          Polynomial.X ^ k := by
  rfl

/-- Diagonal `(r, r)` Padé denominator polynomial for `(1 - X) ^ (1 / 4)` over `ℚ`. -/
noncomputable def padeDenQ (r : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (r + 1),
    Polynomial.C ((-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) - 1 / 4) k) *
      Polynomial.X ^ k

/-- Definitional formula for `padeDenQ`. -/
theorem padeDenQ_def (r : ℕ) :
    padeDenQ r =
      ∑ k ∈ range (r + 1),
        Polynomial.C
            ((-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) - 1 / 4) k) *
          Polynomial.X ^ k := by
  rfl

private lemma coeff_comp_neg_X (P : Polynomial ℚ) (k : ℕ) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : ℚ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]; ring
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_pow,
      show (-1 : Polynomial ℚ) ^ n = Polynomial.C ((-1 : ℚ) ^ n) by simp,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp [mul_comm]
    · simp [h]

private lemma padeNumQ_eq_comp (r : ℕ) :
    padeNumQ r = (jacobiPadeNum r r (1 / 4)).comp (-Polynomial.X) := by
  ext k
  rw [padeNumQ_def, Polynomial.finsetSum_coeff, coeff_comp_neg_X, coeff_jacobiPadeNum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ r
  · have hmem : k ∈ range (r + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ (h hmem).elim)]
    simp only [hk, ↓reduceIte, mul_one, two_mul]; ring
  · simp only [hk, ↓reduceIte, mul_zero]
    exact sum_eq_zero fun j hj ↦ by simp [show k ≠ j by rw [mem_range] at hj; omega]

private lemma padeDenQ_eq_comp (r : ℕ) :
    padeDenQ r = (jacobiPadeDen r r (1 / 4)).comp (-Polynomial.X) := by
  ext k
  rw [padeDenQ_def, Polynomial.finsetSum_coeff, coeff_comp_neg_X, coeff_jacobiPadeDen]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ r
  · have hmem : k ∈ range (r + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ (h hmem).elim)]
    simp only [hk, ↓reduceIte, mul_one, two_mul]; ring
  · simp only [hk, ↓reduceIte, mul_zero]
    exact sum_eq_zero fun j hj ↦ by simp [show k ≠ j by rw [mem_range] at hj; omega]

/-- Coefficient formula for `padeNumQ`. -/
@[simp] theorem coeff_padeNumQ (r k : ℕ) :
    (padeNumQ r).coeff k =
      if k ≤ r then
        (-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) + 1 / 4) k
      else 0 := by
  rw [padeNumQ_eq_comp, coeff_comp_neg_X, coeff_jacobiPadeNum]
  split_ifs with hk
  · rw [two_mul]; ring
  · simp

/-- Coefficient formula for `padeDenQ`. -/
@[simp] theorem coeff_padeDenQ (r k : ℕ) :
    (padeDenQ r).coeff k =
      if k ≤ r then
        (-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) - 1 / 4) k
      else 0 := by
  rw [padeDenQ_eq_comp, coeff_comp_neg_X, coeff_jacobiPadeDen]
  split_ifs with hk
  · rw [two_mul]; ring
  · simp

/-- Degree bound `(padeNumQ r).natDegree ≤ r`. -/
theorem natDegree_padeNumQ_le (r : ℕ) : (padeNumQ r).natDegree ≤ r := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn; rw [coeff_padeNumQ]; simp [show ¬ n ≤ r by omega]

/-- Degree bound `(padeDenQ r).natDegree ≤ r`. -/
theorem natDegree_padeDenQ_le (r : ℕ) : (padeDenQ r).natDegree ≤ r := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn; rw [coeff_padeDenQ]; simp [show ¬ n ≤ r by omega]

private lemma X_pow_dvd_comp_neg_X {N : ℕ} {P : Polynomial ℚ}
    (h : Polynomial.X ^ N ∣ P) : Polynomial.X ^ N ∣ P.comp (-Polynomial.X) := by
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro k hk; rw [coeff_comp_neg_X, h k hk, mul_zero]

/-- **Diagonal quartic Padé approximation order**: for every `r : ℕ`, `X ^ (2 * r + 1)` divides
`padeNumQ r - (∑ n ∈ range (2 * r + 1), C ((-1) ^ n * Ring.choose (1 / 4) n) * X ^ n) *
padeDenQ r`. -/
theorem pade_order (r : ℕ) :
    Polynomial.X ^ (2 * r + 1) ∣
      padeNumQ r -
        (∑ n ∈ range (2 * r + 1),
          Polynomial.C ((-1 : ℚ) ^ n * Ring.choose (1 / 4 : ℚ) n) * Polynomial.X ^ n) *
        padeDenQ r := by
  have htrunc :
      (∑ n ∈ range (2 * r + 1),
          Polynomial.C ((-1 : ℚ) ^ n * Ring.choose (1 / 4 : ℚ) n) * Polynomial.X ^ n) =
        (jacobiTrunc (2 * r) (1 / 4)).comp (-Polynomial.X) := by
    ext k
    rw [Polynomial.finsetSum_coeff, coeff_comp_neg_X, coeff_jacobiTrunc]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k ≤ 2 * r
    · have hmem : k ∈ range (2 * r + 1) := mem_range.mpr (by omega)
      rw [sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ (h hmem).elim)]
      simp [hk]
    · simp only [hk, ↓reduceIte, mul_zero]
      exact sum_eq_zero fun j hj ↦ by simp [show k ≠ j by rw [mem_range] at hj; omega]
  have h0 : Polynomial.X ^ (2 * r + 1) ∣
      jacobiPadeNum r r (1 / 4) - jacobiTrunc (2 * r) (1 / 4) * jacobiPadeDen r r (1 / 4) := by
    simpa [two_mul] using X_pow_dvd_jacobiPade_sub r r (1 / 4)
  simpa only [Polynomial.sub_comp, Polynomial.mul_comp, padeNumQ_eq_comp, padeDenQ_eq_comp, htrunc]
    using X_pow_dvd_comp_neg_X h0

/-- Vanishing of the diagonal Padé remainder sum at negative integers `-s` (`1 ≤ s ≤ r`):
for every `r, m, s : ℕ` with `1 ≤ s ≤ r`, the sum
`∑ k ∈ range (r + 1), ((2 * r - k).choose r : ℚ) * Ring.choose (-s) (2 * r + 1 + m - k) *
Ring.choose (r + s) k` vanishes. -/
theorem sum_diagPade_neg_int_eq_zero (r m s : ℕ) (hs : s ≤ r) :
    ∑ k ∈ range (r + 1),
      ((2 * r - k).choose r : ℚ) * Ring.choose (-(s : ℚ)) (2 * r + 1 + m - k) *
        Ring.choose ((r : ℚ) - -(s : ℚ)) k = 0 := by
  set n : ℕ := 2 * r + 1 + m
  set P := jacobiPadeDen r r (s : ℚ)
  set Q := jacobiPadeNum r r (s : ℚ)
  have hPQ_eq : (1 + Polynomial.X) ^ s * P = Q :=
    one_add_X_pow_mul_jacobiPadeDen_nat (r + r) r r s rfl hs
  have hps_eq : PowerSeries.binomialSeries ℚ (-(s : ℚ)) * (Q : PowerSeries ℚ) =
      (P : PowerSeries ℚ) := by
    have hcoe : (Q : PowerSeries ℚ) =
        PowerSeries.binomialSeries ℚ (s : ℚ) * (P : PowerSeries ℚ) := by
      rw [← hPQ_eq, Polynomial.coe_mul, PowerSeries.binomialSeries_nat]; push_cast; rfl
    rw [hcoe, ← mul_assoc, ← PowerSeries.binomialSeries_add, neg_add_cancel,
      PowerSeries.binomialSeries_zero, one_mul]
  have hcoeff_n := congrArg (PowerSeries.coeff n) hps_eq
  rw [Polynomial.coeff_coe, coeff_jacobiPadeDen] at hcoeff_n
  simp only [show ¬ n ≤ r by omega, ↓reduceIte] at hcoeff_n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff_n
  dsimp only at hcoeff_n
  have hsum_eq : (∑ j ∈ range (n + 1),
      PowerSeries.coeff j (PowerSeries.binomialSeries ℚ (-(s : ℚ))) *
        PowerSeries.coeff (n - j) (Q : PowerSeries ℚ)) =
      ∑ k ∈ range (r + 1),
        ((2 * r - k).choose r : ℚ) * Ring.choose (-(s : ℚ)) (n - k) *
          Ring.choose ((r : ℚ) - -(s : ℚ)) k := by
    rw [← Finset.sum_range_reflect (fun j ↦
      PowerSeries.coeff j (PowerSeries.binomialSeries ℚ (-(s : ℚ))) *
        PowerSeries.coeff (n - j) (Q : PowerSeries ℚ))]
    have h1 : (∑ k ∈ range (n + 1),
        PowerSeries.coeff (n + 1 - 1 - k) (PowerSeries.binomialSeries ℚ (-(s : ℚ))) *
          PowerSeries.coeff (n - (n + 1 - 1 - k)) (Q : PowerSeries ℚ)) =
        ∑ k ∈ range (n + 1),
          PowerSeries.coeff (n - k) (PowerSeries.binomialSeries ℚ (-(s : ℚ))) *
            PowerSeries.coeff k (Q : PowerSeries ℚ) :=
      sum_congr rfl fun k hk ↦ by
        have hkn : k ≤ n := by rw [mem_range] at hk; omega
        simp [Nat.sub_sub_self hkn]
    rw [h1]
    have h2 : (∑ k ∈ range (n + 1),
        PowerSeries.coeff (n - k) (PowerSeries.binomialSeries ℚ (-(s : ℚ))) *
          PowerSeries.coeff k (Q : PowerSeries ℚ)) =
        ∑ k ∈ range (r + 1),
          PowerSeries.coeff (n - k) (PowerSeries.binomialSeries ℚ (-(s : ℚ))) *
            PowerSeries.coeff k (Q : PowerSeries ℚ) :=
      (Finset.sum_subset (range_mono (by omega : r + 1 ≤ n + 1)) fun k _ hk ↦ by
        rw [mem_range] at hk
        rw [Polynomial.coeff_coe, coeff_jacobiPadeNum]
        simp [show ¬ k ≤ r by omega]).symm
    rw [h2]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := by rw [mem_range] at hk; omega
    rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Polynomial.coeff_coe,
      coeff_jacobiPadeNum, sub_neg_eq_add]
    simp only [hkr, ↓reduceIte, two_mul]; ring
  rwa [hsum_eq] at hcoeff_n

/-! ### `2`-adic integrality and Gaussian-integer Padé evaluations -/

private lemma dvd_prod_range_sub (m : ℤ) (f g : ℕ → ℤ) :
    ∀ k : ℕ, (∀ j ∈ range k, m ∣ f j - g j) → m ∣ (∏ j ∈ range k, f j) - ∏ j ∈ range k, g j
  | 0, _ => by simp
  | r + 1, hfg => by
    rw [prod_range_succ, prod_range_succ]
    have h1 := dvd_prod_range_sub m f g r fun j hj ↦
      hfg j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self r)))
    have h2 := hfg r (self_mem_range_succ r)
    rw [show (∏ x ∈ range r, f x) * f r - (∏ x ∈ range r, g x) * g r =
        ((∏ x ∈ range r, f x) - ∏ x ∈ range r, g x) * f r +
          (∏ x ∈ range r, g x) * (f r - g r) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private lemma intCast_descFactorial_eq_prod (u : ℕ) :
    ∀ k : ℕ, ((u.descFactorial k : ℕ) : ℤ) = ∏ j ∈ range k, ((u : ℤ) - j)
  | 0 => by simp
  | r + 1 => by
    rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, intCast_descFactorial_eq_prod u r,
      mul_comm]
    by_cases hru : r ≤ u
    · rw [Nat.cast_sub hru]
    · rw [show u - r = 0 by omega, Nat.cast_zero, mul_zero,
        Finset.prod_eq_zero (mem_range.mpr (by omega)) (sub_self (u : ℤ)), zero_mul]

private lemma eight_pow_mul_ringChoose_quarter_mem_int (k : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((8 ^ k : ℕ) : ℚ) * Ring.choose (1 / 4 : ℚ) k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨1, by simp⟩
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set P : ℤ := ∏ j ∈ range k, (1 - 4 * (j : ℤ))
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by omega
  have hchoose_eq : Ring.choose (1 / 4 : ℚ) k = (P : ℚ) / ((4 : ℚ) ^ k * (k.factorial : ℚ)) := by
    rw [ringChoose_eq_prod]
    have hprod : (∏ j ∈ range k, ((1 / 4 : ℚ) - (j : ℚ))) = (P : ℚ) / (4 : ℚ) ^ k := by
      have hterm : ∀ j ∈ range k,
          (1 / 4 : ℚ) - (j : ℚ) = ((1 - 4 * (j : ℤ) : ℤ) : ℚ) / 4 := fun j _ ↦ by push_cast; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, card_range,
        ← Int.cast_prod]
    rw [hprod]
    field_simp [(Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial : ℚ) ≠ 0)]
  have hrhs_ne : 2 ^ k * P.natAbs ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by norm_num)) (Int.natAbs_ne_zero.mpr hP_ne)
  have hdvd_nat : k.factorial ∣ 2 ^ k * P.natAbs := by
    rw [← Nat.factorization_prime_le_iff_dvd k.factorial_ne_zero hrhs_ne]
    intro ℓ hℓ
    set e : ℕ := k.factorial.factorization ℓ
    rw [← hℓ.pow_dvd_iff_le_factorization hrhs_ne]
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      have he_le : e ≤ k := by
        have hlt := Nat.sub_one_mul_padicValNat_factorial_lt hℓ hk_pos
        have he_eq : e = padicValNat 2 k.factorial := by
          dsimp [e]; rw [Nat.factorization_def _ hℓ, Nat.padicValNat_def]
        omega
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 he_le) _
    · have hℓ4 : ¬ ℓ ∣ 4 := fun hdvd ↦ hℓ2 <|
        (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
          (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using hdvd))
      have hcop : Nat.Coprime 4 (ℓ ^ e) := (hℓ.coprime_iff_not_dvd.mpr hℓ4).symm.pow_right e
      let m : ℕ := ℓ ^ e
      have hm_pos : 0 < m := pow_pos hℓ.pos e
      let u₀ : ℤ := Nat.gcdA 4 m
      have hu₀_bez : (4 : ℤ) * u₀ + (m : ℤ) * Nat.gcdB 4 m = 1 := by
        have h := (Nat.gcd_eq_gcd_ab 4 m).symm
        rwa [hcop.gcd_eq_one, Nat.cast_one] at h
      let t : ℤ := max 0 (k - u₀) + 1
      let u : ℕ := (u₀ + t * (m : ℤ)).toNat
      have hu_cast : (u : ℤ) = u₀ + t * (m : ℤ) := Int.toNat_of_nonneg (by
        have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm_pos
        have ht1 : 1 ≤ t := by dsimp [t]; linarith [le_max_left (0 : ℤ) (k - u₀)]
        have ht2 : (k : ℤ) - u₀ < t := by dsimp [t]; linarith [le_max_right (0 : ℤ) (k - u₀)]
        nlinarith)
      have hdu_mod : (m : ℤ) ∣ (4 : ℤ) * (u : ℤ) - 1 :=
        ⟨(4 : ℤ) * t - Nat.gcdB 4 m, by rw [hu_cast]; linear_combination hu₀_bez⟩
      have hprod_mod : (m : ℤ) ∣ (u : ℤ) ^ k * P - ∏ j ∈ range k, ((u : ℤ) - j) := by
        have heq : (u : ℤ) ^ k * P = ∏ j ∈ range k, ((u : ℤ) - (j : ℤ) * ((4 : ℤ) * u)) := by
          rw [show (u : ℤ) ^ k = ∏ _j ∈ range k, (u : ℤ) by simp, ← Finset.prod_mul_distrib]
          exact prod_congr rfl fun j _ ↦ by ring
        rw [heq]
        refine dvd_prod_range_sub (m : ℤ) _ _ k fun j _ ↦ ?_
        obtain ⟨q_m, hq_m⟩ := hdu_mod
        exact ⟨-(j : ℤ) * q_m, by linear_combination -(j : ℤ) * hq_m⟩
      have hdesc_eq : (∏ j ∈ range k, ((u : ℤ) - j)) = (k.factorial * u.choose k : ℤ) := by
        exact_mod_cast (intCast_descFactorial_eq_prod u k).symm.trans
          (congrArg Nat.cast (Nat.descFactorial_eq_factorial_mul_choose u k))
      have hm_dvd_fac : (m : ℤ) ∣ (k.factorial * u.choose k : ℤ) :=
        dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr
          ((hℓ.pow_dvd_iff_le_factorization k.factorial_ne_zero).mpr le_rfl)) _
      have hm_dvd_uP : (m : ℤ) ∣ (u : ℤ) ^ k * P := by
        rw [hdesc_eq] at hprod_mod; simpa using dvd_add hprod_mod hm_dvd_fac
      have hcop_mu : IsCoprime (m : ℤ) (u : ℤ) := by
        obtain ⟨q_m, hq_m⟩ := hdu_mod; exact ⟨-q_m, 4, by linear_combination hq_m⟩
      have hm_dvd_P : (m : ℤ) ∣ P := hcop_mu.pow_right.dvd_of_dvd_mul_left hm_dvd_uP
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hm_dvd_P) _
  obtain ⟨z, hz⟩ : (k.factorial : ℤ) ∣ (2 : ℤ) ^ k * P := by
    rw [← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow]
    exact Int.ofNat_dvd.mpr (by simpa using hdvd_nat)
  refine ⟨z, ?_⟩
  rw [hchoose_eq]
  have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hzQ : ((2 : ℚ) ^ k * (P : ℚ)) = (k.factorial : ℚ) * (z : ℚ) := by exact_mod_cast hz
  calc (z : ℚ) = ((4 : ℚ) ^ k * ((2 : ℚ) ^ k * (P : ℚ))) / ((4 : ℚ) ^ k * (k.factorial : ℚ)) := by
        rw [hzQ]; field_simp [hfac_ne]
    _ = ((8 ^ k : ℕ) : ℚ) * ((P : ℚ) / ((4 : ℚ) ^ k * (k.factorial : ℚ))) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℚ) = 4 * 2 by norm_num, mul_pow]; ring

/-- Dyadic integrality of shifted quarter-integer binomial coefficients: for every `m : ℤ` and
`k : ℕ`, both `8 ^ k * Ring.choose (m + 1 / 4) k` and `8 ^ k * Ring.choose (m - 1 / 4) k` are
integers. -/
theorem eight_pow_mul_ringChoose_shift_mem_int (m : ℤ) (k : ℕ) :
    (∃ z : ℤ, (z : ℚ) = ((8 ^ k : ℕ) : ℚ) * Ring.choose ((m : ℚ) + 1 / 4) k) ∧
      (∃ z : ℤ, (z : ℚ) = ((8 ^ k : ℕ) : ℚ) * Ring.choose ((m : ℚ) - 1 / 4) k) := by
  let D : ℕ := 8 ^ k
  have hD_ne : (D : ℚ) ≠ 0 := by positivity
  let A : AddSubgroup ℚ := AddSubgroup.zmultiples ((1 : ℚ) / (D : ℚ))
  have hmem_iff (x : ℚ) : x ∈ A ↔ ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x := by
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hz, zsmul_eq_mul]; field_simp [hD_ne]⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, by rw [zsmul_eq_mul, hz]; field_simp [hD_ne]⟩⟩
  have hbase : ∀ j ≤ k, Ring.choose (1 / 4 : ℚ) j ∈ A := by
    intro j hj
    rw [hmem_iff]
    obtain ⟨z, hz⟩ := eight_pow_mul_ringChoose_quarter_mem_int j
    refine ⟨(8 : ℤ) ^ (k - j) * z, ?_⟩
    push_cast [D]
    rw [hz, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  have hpos : Ring.choose ((1 / 4 : ℚ) + (m : ℚ)) k ∈ A :=
    TauCeti.Ring.choose_add_intCast_mem hbase m
  have hneg : Ring.choose (-(1 / 4 : ℚ) + (m : ℚ)) k ∈ A :=
    TauCeti.Ring.choose_add_intCast_mem
      (fun j hj ↦ TauCeti.Ring.choose_neg_mem fun l hl ↦ hbase l (hl.trans hj)) m
  exact ⟨(hmem_iff _).mp (by rwa [add_comm] at hpos),
    (hmem_iff _).mp (by rwa [sub_eq_add_neg, add_comm])⟩

/-- For `k ≤ r`, the scaled Padé numerator coefficient `4 ^ r * 2 ^ k * (padeNumQ r).coeff k` is
an integer. -/
theorem padeNumQ_coeff_int (r k : ℕ) (hk : k ≤ r) :
    ∃ c : ℤ, (4 : ℚ) ^ r * 2 ^ k * (padeNumQ r).coeff k = (c : ℚ) := by
  obtain ⟨z, hz⟩ := (eight_pow_mul_ringChoose_shift_mem_int (r : ℤ) k).1
  refine ⟨(-1 : ℤ) ^ k * ((2 * r - k).choose r : ℤ) * (4 : ℤ) ^ (r - k) * z, ?_⟩
  rw [coeff_padeNumQ]; simp only [hk, ↓reduceIte]
  have h48 : (4 : ℚ) ^ r * 2 ^ k = (4 : ℚ) ^ (r - k) * ((8 ^ k : ℕ) : ℚ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℚ) = 4 * 2 by norm_num, mul_pow, ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel hk]
  push_cast at hz ⊢
  calc (4 : ℚ) ^ r * 2 ^ k *
        ((-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) + 1 / 4) k)
      = (-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * (4 : ℚ) ^ (r - k) *
          (((8 : ℚ) ^ k) * Ring.choose ((r : ℚ) + 1 / 4) k) := by rw [h48]; push_cast; ring
    _ = (-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * (4 : ℚ) ^ (r - k) * (z : ℚ) := by rw [← hz]

/-- For `k ≤ r`, the scaled Padé denominator coefficient `4 ^ r * 2 ^ k * (padeDenQ r).coeff k` is
an integer. -/
theorem padeDenQ_coeff_int (r k : ℕ) (hk : k ≤ r) :
    ∃ c : ℤ, (4 : ℚ) ^ r * 2 ^ k * (padeDenQ r).coeff k = (c : ℚ) := by
  obtain ⟨z, hz⟩ := (eight_pow_mul_ringChoose_shift_mem_int (r : ℤ) k).2
  refine ⟨(-1 : ℤ) ^ k * ((2 * r - k).choose r : ℤ) * (4 : ℤ) ^ (r - k) * z, ?_⟩
  rw [coeff_padeDenQ]; simp only [hk, ↓reduceIte]
  have h48 : (4 : ℚ) ^ r * 2 ^ k = (4 : ℚ) ^ (r - k) * ((8 ^ k : ℕ) : ℚ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℚ) = 4 * 2 by norm_num, mul_pow, ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel hk]
  push_cast at hz ⊢
  calc (4 : ℚ) ^ r * 2 ^ k *
        ((-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) - 1 / 4) k)
      = (-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * (4 : ℚ) ^ (r - k) *
          (((8 : ℚ) ^ k) * Ring.choose ((r : ℚ) - 1 / 4) k) := by rw [h48]; push_cast; ring
    _ = (-1 : ℚ) ^ k * ((2 * r - k).choose r : ℚ) * (4 : ℚ) ^ (r - k) * (z : ℚ) := by rw [← hz]

/-- Gaussian-integer evaluation `(4 * A) ^ r * padeNumQ r (2 / A)` of the diagonal Padé
numerator. -/
noncomputable def padeNumInt (r : ℕ) (A : GaussianInt) : GaussianInt :=
  ∑ k ∈ range (r + 1), (((4 : ℚ) ^ r * 2 ^ k * (padeNumQ r).coeff k).num : GaussianInt) *
    A ^ (r - k)

/-- Definitional formula for `padeNumInt`. -/
theorem padeNumInt_def (r : ℕ) (A : GaussianInt) :
    padeNumInt r A =
      ∑ k ∈ range (r + 1), (((4 : ℚ) ^ r * 2 ^ k * (padeNumQ r).coeff k).num : GaussianInt) *
        A ^ (r - k) := by
  rfl

/-- Gaussian-integer evaluation `(4 * A) ^ r * padeDenQ r (2 / A)` of the diagonal Padé
denominator. -/
noncomputable def padeDenInt (r : ℕ) (A : GaussianInt) : GaussianInt :=
  ∑ k ∈ range (r + 1), (((4 : ℚ) ^ r * 2 ^ k * (padeDenQ r).coeff k).num : GaussianInt) *
    A ^ (r - k)

/-- Definitional formula for `padeDenInt`. -/
theorem padeDenInt_def (r : ℕ) (A : GaussianInt) :
    padeDenInt r A =
      ∑ k ∈ range (r + 1), (((4 : ℚ) ^ r * 2 ^ k * (padeDenQ r).coeff k).num : GaussianInt) *
        A ^ (r - k) := by
  rfl

/-- Finite-sum evaluation formula for a rational polynomial `P` of degree at most `r` at `z : ℂ`. -/
theorem aeval_eq_sum_range_of_natDegree_le {P : Polynomial ℚ} {r : ℕ}
    (hdeg : P.natDegree ≤ r) (z : ℂ) :
    Polynomial.aeval z P = ∑ k ∈ range (r + 1), (P.coeff k : ℂ) * z ^ k := by
  rw [Polynomial.aeval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self r))]
  exact sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def]

/-- Complex embedding of `padeNumInt r A` as `4 ^ r * A ^ r * padeNumQ r (2 / A)` for `A ≠ 0`. -/
theorem padeNumInt_toComplex (r : ℕ) {A : GaussianInt} (hA : (A : ℂ) ≠ 0) :
    (padeNumInt r A : ℂ) =
      (4 : ℂ) ^ r * (A : ℂ) ^ r * Polynomial.aeval (2 / (A : ℂ)) (padeNumQ r) := by
  rw [padeNumInt_def, map_sum, aeval_eq_sum_range_of_natDegree_le (natDegree_padeNumQ_le r),
    mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := by rw [mem_range] at hk; omega
  obtain ⟨c, hc⟩ := padeNumQ_coeff_int r k hkr
  have hnum : ((4 : ℚ) ^ r * 2 ^ k * (padeNumQ r).coeff k).num = c := by rw [hc, Rat.num_intCast]
  have hcC : (c : ℂ) = (4 : ℂ) ^ r * 2 ^ k * ((padeNumQ r).coeff k : ℂ) := by
    exact_mod_cast hc.symm
  rw [map_mul, map_intCast, map_pow, hnum, hcC, div_pow,
    show (A : ℂ) ^ r = (A : ℂ) ^ (r - k) * (A : ℂ) ^ k by rw [← pow_add, Nat.sub_add_cancel hkr]]
  field_simp [hA]

/-- Complex embedding of `padeDenInt r A` as `4 ^ r * A ^ r * padeDenQ r (2 / A)` for `A ≠ 0`. -/
theorem padeDenInt_toComplex (r : ℕ) {A : GaussianInt} (hA : (A : ℂ) ≠ 0) :
    (padeDenInt r A : ℂ) =
      (4 : ℂ) ^ r * (A : ℂ) ^ r * Polynomial.aeval (2 / (A : ℂ)) (padeDenQ r) := by
  rw [padeDenInt_def, map_sum, aeval_eq_sum_range_of_natDegree_le (natDegree_padeDenQ_le r),
    mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := by rw [mem_range] at hk; omega
  obtain ⟨c, hc⟩ := padeDenQ_coeff_int r k hkr
  have hnum : ((4 : ℚ) ^ r * 2 ^ k * (padeDenQ r).coeff k).num = c := by rw [hc, Rat.num_intCast]
  have hcC : (c : ℂ) = (4 : ℂ) ^ r * 2 ^ k * ((padeDenQ r).coeff k : ℂ) := by
    exact_mod_cast hc.symm
  rw [map_mul, map_intCast, map_pow, hnum, hcC, div_pow,
    show (A : ℂ) ^ r = (A : ℂ) ^ (r - k) * (A : ℂ) ^ k by rw [← pow_add, Nat.sub_add_cancel hkr]]
  field_simp [hA]

/-! ### Diagonal Wronskian and Gaussian-integer non-vanishing -/

/-- Exact diagonal Wronskian determinant for consecutive Padé approximants to
`(1 - X) ^ (1 / 4)`. -/
theorem pade_wronskian (r : ℕ) :
    padeNumQ r * padeDenQ (r + 1) - padeNumQ (r + 1) * padeDenQ r =
      Polynomial.C ((1 / (2 * ((r + 1 : ℕ) : ℚ))) *
        Ring.choose ((r : ℚ) + 1 / 4) r * Ring.choose ((r : ℚ) - 1 / 4) r) *
        Polynomial.X ^ (2 * r + 1) := by
  set W : Polynomial ℚ := padeNumQ r * padeDenQ (r + 1) - padeNumQ (r + 1) * padeDenQ r
  have hdvd : Polynomial.X ^ (2 * r + 1) ∣ W := by
    let T : Polynomial ℚ := (jacobiTrunc (2 * r + 2) (1 / 4)).comp (-Polynomial.X)
    have h1 : Polynomial.X ^ (2 * r + 1) ∣ padeNumQ r - T * padeDenQ r := by
      have hsub : Polynomial.X ^ (2 * r + 1) ∣
          jacobiTrunc (2 * r + 2) (1 / 4) - jacobiTrunc (2 * r) (1 / 4) := by
        rw [Polynomial.X_pow_dvd_iff]; intro n hn
        rw [Polynomial.coeff_sub, coeff_jacobiTrunc, coeff_jacobiTrunc]
        simp [show n ≤ 2 * r + 2 by omega, show n ≤ 2 * r by omega]
      have h0 : Polynomial.X ^ (2 * r + 1) ∣
          jacobiPadeNum r r (1 / 4) - jacobiTrunc (2 * r) (1 / 4) * jacobiPadeDen r r (1 / 4) := by
        simpa [two_mul] using X_pow_dvd_jacobiPade_sub r r (1 / 4)
      have hcomb : Polynomial.X ^ (2 * r + 1) ∣
          jacobiPadeNum r r (1 / 4) -
            jacobiTrunc (2 * r + 2) (1 / 4) * jacobiPadeDen r r (1 / 4) := by
        rw [show jacobiPadeNum r r (1 / 4) -
            jacobiTrunc (2 * r + 2) (1 / 4) * jacobiPadeDen r r (1 / 4) =
          (jacobiPadeNum r r (1 / 4) -
            jacobiTrunc (2 * r) (1 / 4) * jacobiPadeDen r r (1 / 4)) -
          (jacobiTrunc (2 * r + 2) (1 / 4) - jacobiTrunc (2 * r) (1 / 4)) *
            jacobiPadeDen r r (1 / 4) by ring]
        exact dvd_sub h0 (dvd_mul_of_dvd_left hsub _)
      simpa only [Polynomial.sub_comp, Polynomial.mul_comp, padeNumQ_eq_comp, padeDenQ_eq_comp, T]
        using X_pow_dvd_comp_neg_X hcomb
    have h2 : Polynomial.X ^ (2 * r + 1) ∣ padeNumQ (r + 1) - T * padeDenQ (r + 1) := by
      have h0 : Polynomial.X ^ (2 * r + 3) ∣
          jacobiPadeNum (r + 1) (r + 1) (1 / 4) -
            jacobiTrunc (2 * r + 2) (1 / 4) * jacobiPadeDen (r + 1) (r + 1) (1 / 4) := by
        simpa [show r + 1 + (r + 1) = 2 * r + 2 by omega] using
          X_pow_dvd_jacobiPade_sub (r + 1) (r + 1) (1 / 4)
      simpa only [Polynomial.sub_comp, Polynomial.mul_comp, padeNumQ_eq_comp, padeDenQ_eq_comp, T]
        using X_pow_dvd_comp_neg_X (dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h0)
    rw [show W = (padeNumQ r - T * padeDenQ r) * padeDenQ (r + 1) -
        (padeNumQ (r + 1) - T * padeDenQ (r + 1)) * padeDenQ r by dsimp [W]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have hW_deg : W.natDegree ≤ 2 * r + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans
        (by have := natDegree_padeNumQ_le r; have := natDegree_padeDenQ_le (r + 1); omega))
      (Polynomial.natDegree_mul_le.trans
        (by have := natDegree_padeNumQ_le (r + 1); have := natDegree_padeDenQ_le r; omega)))
  ext n; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases lt_trichotomy n (2 * r + 1) with hlt | rfl | hgt
  · simp [hlt.ne, (Polynomial.X_pow_dvd_iff.mp hdvd) n hlt]
  · simp only [↓reduceIte, mul_one]; dsimp only [W]
    have hc1 : (padeNumQ r * padeDenQ (r + 1)).coeff (2 * r + 1) =
        (padeNumQ r).coeff r * (padeDenQ (r + 1)).coeff (r + 1) := by
      rw [show 2 * r + 1 = r + (r + 1) by omega]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (natDegree_padeNumQ_le r)
        (natDegree_padeDenQ_le (r + 1))
    have hc2 : (padeNumQ (r + 1) * padeDenQ r).coeff (2 * r + 1) =
        (padeNumQ (r + 1)).coeff (r + 1) * (padeDenQ r).coeff r := by
      rw [show 2 * r + 1 = (r + 1) + r by omega]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (natDegree_padeNumQ_le (r + 1))
        (natDegree_padeDenQ_le r)
    rw [Polynomial.coeff_sub, hc1, hc2, coeff_padeNumQ, coeff_padeDenQ, coeff_padeNumQ,
      coeff_padeDenQ]
    simp only [le_refl, ↓reduceIte, show 2 * r - r = r by omega,
      show 2 * (r + 1) - (r + 1) = r + 1 by omega, Nat.choose_self, Nat.cast_one, mul_one,
      show ((r + 1 : ℕ) : ℚ) + 1 / 4 = ((r : ℚ) + 1 / 4) + 1 by push_cast; ring,
      show ((r + 1 : ℕ) : ℚ) - 1 / 4 = ((r : ℚ) - 1 / 4) + 1 by push_cast; ring,
      ringChoose_add_one_succ]
    have hneg : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (r + 1) = -1 := by
      rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_succ, pow_mul]; norm_num
    have hden_ne : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    calc (-1 : ℚ) ^ r * Ring.choose ((r : ℚ) + 1 / 4) r *
          ((-1 : ℚ) ^ (r + 1) *
            ((((r : ℚ) - 1 / 4 + 1) / ((r + 1 : ℕ) : ℚ)) * Ring.choose ((r : ℚ) - 1 / 4) r)) -
          (-1 : ℚ) ^ (r + 1) *
            ((((r : ℚ) + 1 / 4 + 1) / ((r + 1 : ℕ) : ℚ)) * Ring.choose ((r : ℚ) + 1 / 4) r) *
            ((-1 : ℚ) ^ r * Ring.choose ((r : ℚ) - 1 / 4) r)
        = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ (r + 1)) *
            ((((r : ℚ) - 1 / 4 + 1) / ((r + 1 : ℕ) : ℚ)) -
              (((r : ℚ) + 1 / 4 + 1) / ((r + 1 : ℕ) : ℚ))) *
            Ring.choose ((r : ℚ) + 1 / 4) r * Ring.choose ((r : ℚ) - 1 / 4) r := by ring
      _ = 1 / (2 * ((r + 1 : ℕ) : ℚ)) * Ring.choose ((r : ℚ) + 1 / 4) r *
            Ring.choose ((r : ℚ) - 1 / 4) r := by rw [hneg]; field_simp [hden_ne]; ring
  · simp [hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hW_deg hgt)]

/-- Positivity of `Ring.choose (r + 1 / 4) k` for `k ≤ r`. -/
theorem ringChoose_add_quarter_pos (r k : ℕ) (hk : k ≤ r) :
    0 < Ring.choose ((r : ℚ) + 1 / 4) k := by
  rw [ringChoose_eq_prod]
  refine mul_pos (inv_pos.mpr (by positivity)) (prod_pos fun j hj ↦ ?_)
  have : (j : ℚ) < (r : ℚ) := by exact_mod_cast lt_of_lt_of_le (mem_range.mp hj) hk
  linarith

/-- Positivity of `Ring.choose (r - 1 / 4) k` for `k ≤ r`. -/
theorem ringChoose_sub_quarter_pos (r k : ℕ) (hk : k ≤ r) :
    0 < Ring.choose ((r : ℚ) - 1 / 4) k := by
  rw [ringChoose_eq_prod]
  refine mul_pos (inv_pos.mpr (by positivity)) (prod_pos fun j hj ↦ ?_)
  have : (j : ℚ) + 1 ≤ (r : ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le (mem_range.mp hj) hk)
  linarith

/-- Non-vanishing of consecutive linear combinations over `GaussianInt`: for any nonzero
`A : GaussianInt` and `(U, V) ≠ (0, 0)`, at least one of `m ∈ {r, r + 1}` satisfies
`U * padeDenInt m A - V * padeNumInt m A ≠ 0`. -/
theorem exists_linear_ne_zero (r : ℕ) {A U V : GaussianInt} (hA : A ≠ 0)
    (hUV : U ≠ 0 ∨ V ≠ 0) :
    ∃ m ∈ ({r, r + 1} : Finset ℕ), U * padeDenInt m A - V * padeNumInt m A ≠ 0 := by
  by_contra hall
  push Not at hall
  have hr : U * padeDenInt r A - V * padeNumInt r A = 0 := hall r (by simp)
  have hr1 : U * padeDenInt (r + 1) A - V * padeNumInt (r + 1) A = 0 := hall (r + 1) (by simp)
  set D : GaussianInt :=
    padeNumInt r A * padeDenInt (r + 1) A - padeNumInt (r + 1) A * padeDenInt r A
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hAC : (A : ℂ) ≠ 0 := by rwa [ne_eq, GaussianInt.toComplex_eq_zero]
    have hDC : (D : ℂ) = 0 := by rw [hD0, GaussianInt.toComplex_zero]
    have hDC_eq : (D : ℂ) =
        (4 : ℂ) ^ r * (A : ℂ) ^ r * ((4 : ℂ) ^ (r + 1) * (A : ℂ) ^ (r + 1)) *
          Polynomial.aeval (2 / (A : ℂ))
            (padeNumQ r * padeDenQ (r + 1) - padeNumQ (r + 1) * padeDenQ r) := by
      dsimp [D]
      rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul, GaussianInt.toComplex_mul,
        padeNumInt_toComplex r hAC, padeDenInt_toComplex (r + 1) hAC,
        padeNumInt_toComplex (r + 1) hAC, padeDenInt_toComplex r hAC, map_sub, map_mul, map_mul]
      ring
    rw [pade_wronskian, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] at hDC_eq
    have hcoeff_pos : (0 : ℚ) < (1 / (2 * ((r + 1 : ℕ) : ℚ))) *
        Ring.choose ((r : ℚ) + 1 / 4) r * Ring.choose ((r : ℚ) - 1 / 4) r :=
      mul_pos (mul_pos (by positivity) (ringChoose_add_quarter_pos r r le_rfl))
        (ringChoose_sub_quarter_pos r r le_rfl)
    have hprod_ne : (4 : ℂ) ^ r * (A : ℂ) ^ r * ((4 : ℂ) ^ (r + 1) * (A : ℂ) ^ (r + 1)) *
        (((algebraMap ℚ ℂ) ((1 / (2 * ((r + 1 : ℕ) : ℚ))) *
          Ring.choose ((r : ℚ) + 1 / 4) r * Ring.choose ((r : ℚ) - 1 / 4) r)) *
          (2 / (A : ℂ)) ^ (2 * r + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hAC))
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hAC)))
        (mul_ne_zero (by simpa using Rat.cast_ne_zero (α := ℂ).mpr hcoeff_pos.ne')
          (pow_ne_zero _ (div_ne_zero (by norm_num) hAC)))
    exact hprod_ne (hDC_eq.symm.trans hDC)
  have hUD : U * D = 0 := by
    dsimp [D]; linear_combination padeNumInt r A * hr1 - padeNumInt (r + 1) A * hr
  have hVD : V * D = 0 := by
    dsimp [D]; linear_combination padeDenInt r A * hr1 - padeDenInt (r + 1) A * hr
  rcases hUV with hU | hV
  · exact hU ((mul_eq_zero.mp hUD).resolve_right hD_ne)
  · exact hV ((mul_eq_zero.mp hVD).resolve_right hD_ne)

end NumberTheory.QuarticPade

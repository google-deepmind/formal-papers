module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Terminating Gauss Contiguous Relations and Gamma-Weighted Bridges

Algebraic contiguous relations for terminating Gauss ordinary hypergeometric polynomials
`₂F₁(-n, b; c; z)` over topological fields, real Gamma-ratio bridges, Chu–Vandermonde summation in
Gamma form, and the pole-free Gamma-weighted convolution polynomial
`Hypergeometric.gammaConvolutionPoly`.

1. **Finite-sum evaluation**: over any topological field `K`, `ordinaryHypergeometric (-n) b c z`
   collapses to a finite sum over `Finset.range (n + 1)` in coefficient and (under `[CharZero K]`)
   signed binomial forms.
2. **Gauss contiguous relation**: over any characteristic-zero topological field `K`, assuming
   `(c)_n ≠ 0` and `(c - 1)_n ≠ 0`,
   `(c + n - 1) * ₂F₁(-n, b + 1; c; z) - n * (1 - z) * ₂F₁(1 - n, b + 1; c; z) =`
   `(c - 1) * ₂F₁(-n, b; c - 1; z)`.
3. **Real Gamma-ratio bridges**: Gamma-quotient formulas for `(α)_k`, `(-n)_k`, and `(1 - n - t)_k`,
   sharp nonvanishing for `(1 - n - t)_k` and `(2 - n - t)_k`, and Gamma-form Chu–Vandermonde at
   `z = 1`.
4. **Gamma-weighted convolution polynomial**: `gammaConvolutionPoly s t n z` bridges directly to
   `₂F₁(-n, s; 1 - n - t; z)`, yields a `k`-weighted bridge to
   `₂F₁(1 - n, s + 1; 2 - n - t; z)` for `1 ≤ n`, satisfies a pole-free contiguous identity for all
   `0 < s`, `0 < t` (including `t = 1`), and specializes to the literal `₂F₁` relation for `t ≠ 1`.
5. **Non-vacuity and sharpness witnesses**: concrete evaluations on `ℚ` and `ℝ`, including a
   positive witness at `t = 1` and negative witnesses for the `(c - 1)_n ≠ 0` pole condition and
   shifting the first lower parameter from `2 - n - t` to `1 - n - t`.

## Main declarations

* `Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_contiguous`.
* `Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div`,
  `Hypergeometric.ascPochhammer_eval_neg_natCast_eq_Gamma_div`,
  `Hypergeometric.ascPochhammer_eval_one_sub_nat_sub_eq_Gamma_div`,
  `Hypergeometric.ascPochhammer_eval_one_sub_nat_sub_ne_zero`,
  `Hypergeometric.ascPochhammer_eval_two_sub_nat_sub_ne_zero_of_lt`,
  `Hypergeometric.ascPochhammer_eval_two_sub_nat_sub_ne_zero`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_one_gamma`.
* `Hypergeometric.gammaConvolutionPoly`, `Hypergeometric.gammaConvolutionPoly_def`,
  `Hypergeometric.gammaConvolutionPoly_zero_nat`, `Hypergeometric.gammaConvolutionPoly_eval_zero`,
  `Hypergeometric.gammaConvolutionPoly_eq_ordinaryHypergeometric`,
  `Hypergeometric.gammaConvolutionPoly_one`,
  `Hypergeometric.sum_mul_gamma_div_gamma_mul_pow_eq_ordinaryHypergeometric`,
  `Hypergeometric.gammaConvolutionPoly_contiguous_identity`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_contiguous_gamma`.
* `Hypergeometric.ordinaryHypergeometric_neg_natCast_contiguous_witness_rat`,
  `Hypergeometric.gammaConvolutionPoly_contiguous_witness_one`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_contiguous_pole_counterexample`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_contiguous_shift_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat

/-! ### 1. Finite-Sum Evaluation of Terminating `₂F₁(-n, b; c; z)` -/
section FiniteSum

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]

/-- Finite-sum evaluation of a terminating ordinary hypergeometric series `₂F₁(-n, b; c; z)` in
terms of `ordinaryHypergeometricCoefficient`. -/
theorem ordinaryHypergeometric_neg_natCast_eq_sum (n : ℕ) (b c z : K) :
    ordinaryHypergeometric (-(n : K)) b c z =
      ∑ k ∈ range (n + 1), ordinaryHypergeometricCoefficient (-(n : K)) b c k * z ^ k := by
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_sum (s := range (n + 1))]
  · exact sum_congr rfl fun k _ ↦ by simp only [ordinaryHypergeometricCoefficient, smul_eq_mul]
  · intro k hk
    have hlt : n < k := by rw [mem_range, not_lt] at hk; omega
    simp [ascPochhammer_eval_neg_natCast_of_lt hlt]

/-- Signed binomial finite-sum representation of terminating `₂F₁(-n, b; c; z)` in characteristic
zero. -/
theorem ordinaryHypergeometric_neg_natCast_eq_sum_choose [CharZero K] (n : ℕ) (b c z : K) :
    ordinaryHypergeometric (-(n : K)) b c z =
      ∑ k ∈ range (n + 1),
        (-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval b / (ascPochhammer K k).eval c) * z ^ k := by
  rw [ordinaryHypergeometric_neg_natCast_eq_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hneg := ascPochhammer_eval_neg_natCast_div_factorial (K := K) n k
  simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv] at hneg ⊢; rw [← hneg]; ring

end FiniteSum

/-! ### 2. Gauss Contiguous Relation for Terminating `₂F₁(-n, b; c; z)` -/
section GaussContiguous

private lemma contiguous_coeff_step {K : Type*} [Field K] (m j : ℕ) (b c : K) (hjm : j ≤ m)
    (hc : (ascPochhammer K (m + 1)).eval c ≠ 0)
    (hc1 : (ascPochhammer K (m + 1)).eval (c - 1) ≠ 0) :
    (c + (m + 1 : ℕ) - 1) * ((-1 : K) ^ (j + 1) * ((m + 1).choose (j + 1) : K) *
        ((ascPochhammer K (j + 1)).eval (b + 1) / (ascPochhammer K (j + 1)).eval c)) -
      ((m + 1 : ℕ) : K) * ((-1 : K) ^ (j + 1) * (m.choose (j + 1) : K) *
        ((ascPochhammer K (j + 1)).eval (b + 1) / (ascPochhammer K (j + 1)).eval c)) +
      ((m + 1 : ℕ) : K) * ((-1 : K) ^ j * (m.choose j : K) *
        ((ascPochhammer K j).eval (b + 1) / (ascPochhammer K j).eval c)) =
      (c - 1) * ((-1 : K) ^ (j + 1) * ((m + 1).choose (j + 1) : K) *
        ((ascPochhammer K (j + 1)).eval b / (ascPochhammer K (j + 1)).eval (c - 1))) := by
  have hcj : (ascPochhammer K j).eval c ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero_of_le (by omega) hc
  have hcj1 : (ascPochhammer K (j + 1)).eval c ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero_of_le (by omega) hc
  have hc1j1 : (ascPochhammer K (j + 1)).eval (c - 1) ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero_of_le (by omega) hc1
  have hcs : (ascPochhammer K (j + 1)).eval c = (ascPochhammer K j).eval c * (c + j) :=
    ascPochhammer_succ_eval j c
  have hbin1 : ((m + 1 : ℕ) : K) * (m.choose j : K) =
      ((j + 1 : ℕ) : K) * ((m + 1).choose (j + 1) : K) := by
    have h : (m + 1) * m.choose j = (j + 1) * (m + 1).choose (j + 1) := by
      rw [mul_comm (j + 1)]; exact Nat.add_one_mul_choose_eq m j
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → K) h
  have hbin2 : ((m + 1 : ℕ) : K) * (m.choose (j + 1) : K) =
      ((m : K) - j) * ((m + 1).choose (j + 1) : K) := by
    have hpas : ((m + 1).choose (j + 1) : K) = (m.choose j : K) + (m.choose (j + 1) : K) := by
      simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_succ m j)
    push_cast at hbin1 ⊢; linear_combination -((m : K) + 1) * hpas - hbin1
  have hratio : (c + j) / (ascPochhammer K (j + 1)).eval c =
      (c - 1) / (ascPochhammer K (j + 1)).eval (c - 1) := by
    rw [div_eq_div_iff hcj1 hc1j1]
    have hL := TauCeti.ascPochhammer_succ_eval_left (R := K) (j + 1) (c - 1)
    have hR : (ascPochhammer K (j + 2)).eval (c - 1) =
        (ascPochhammer K (j + 1)).eval (c - 1) * (c + j) := by
      rw [ascPochhammer_succ_eval]; push_cast; ring
    rw [sub_add_cancel] at hL; linear_combination hR.symm.trans hL
  have hinv : (ascPochhammer K j).eval (b + 1) / (ascPochhammer K j).eval c =
      (ascPochhammer K j).eval (b + 1) * (c + j) / (ascPochhammer K (j + 1)).eval c := by
    rw [hcs]; field_simp [hcj, right_ne_zero_of_mul (hcs ▸ hcj1)]
  calc _ = ((c + (m : K)) * ((m + 1).choose (j + 1) : K) -
              ((m + 1 : ℕ) : K) * (m.choose (j + 1) : K)) *
            ((-1 : K) ^ (j + 1) * ((ascPochhammer K (j + 1)).eval (b + 1) /
              (ascPochhammer K (j + 1)).eval c)) +
            (((m + 1 : ℕ) : K) * (m.choose j : K)) *
              ((-1 : K) ^ j * ((ascPochhammer K j).eval (b + 1) /
                (ascPochhammer K j).eval c)) := by push_cast; ring
    _ = ((c + (m : K)) - ((m : K) - j)) * ((m + 1).choose (j + 1) : K) *
            ((-1 : K) ^ (j + 1) * ((ascPochhammer K j).eval (b + 1) * (b + 1 + j) /
              (ascPochhammer K (j + 1)).eval c)) +
          ((j + 1 : ℕ) : K) * ((m + 1).choose (j + 1) : K) *
            ((-1 : K) ^ j * ((ascPochhammer K j).eval (b + 1) * (c + j) /
              (ascPochhammer K (j + 1)).eval c)) := by
          rw [hbin1, hbin2, ascPochhammer_succ_eval j (b + 1), hinv]; ring
    _ = (-1 : K) ^ (j + 1) * ((m + 1).choose (j + 1) : K) *
            (b * (ascPochhammer K j).eval (b + 1)) *
            ((c + j) / (ascPochhammer K (j + 1)).eval c) := by
          rw [pow_succ (-1 : K) j]; push_cast; ring
    _ = _ := by rw [hratio, ← TauCeti.ascPochhammer_succ_eval_left j b]; ring

/-- **Gauss contiguous relation for terminating `₂F₁(-n, b; c; z)`**: over any topological field
`K` of characteristic zero, assuming `(c)_n ≠ 0` and `(c - 1)_n ≠ 0`,
`(c + n - 1) * ₂F₁(-n, b + 1; c; z) - n * (1 - z) * ₂F₁(1 - n, b + 1; c; z) =`
`(c - 1) * ₂F₁(-n, b; c - 1; z)`. -/
theorem ordinaryHypergeometric_neg_natCast_contiguous {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (n : ℕ) (b c z : K)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hc1 : (ascPochhammer K n).eval (c - 1) ≠ 0) :
    (c + n - 1) * ordinaryHypergeometric (-(n : K)) (b + 1) c z -
        (n : K) * (1 - z) * ordinaryHypergeometric (1 - (n : K)) (b + 1) c z =
      (c - 1) * ordinaryHypergeometric (-(n : K)) b (c - 1) z := by
  cases n with
  | zero =>
    rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose 0,
      ordinaryHypergeometric_neg_natCast_eq_sum_choose 0]; simp
  | succ m =>
    rw [show (1 : K) - ((m + 1 : ℕ) : K) = -(m : K) by push_cast; ring,
      ordinaryHypergeometric_neg_natCast_eq_sum_choose (m + 1) (b + 1) c z,
      ordinaryHypergeometric_neg_natCast_eq_sum_choose m (b + 1) c z,
      ordinaryHypergeometric_neg_natCast_eq_sum_choose (m + 1) b (c - 1) z]
    let f : ℕ → K := fun k ↦ (-1 : K) ^ k * ((m + 1).choose k : K) *
      ((ascPochhammer K k).eval (b + 1) / (ascPochhammer K k).eval c)
    let g : ℕ → K := fun k ↦ (-1 : K) ^ k * (m.choose k : K) *
      ((ascPochhammer K k).eval (b + 1) / (ascPochhammer K k).eval c)
    let h : ℕ → K := fun k ↦ (-1 : K) ^ k * ((m + 1).choose k : K) *
      ((ascPochhammer K k).eval b / (ascPochhammer K k).eval (c - 1))
    change (c + (m + 1 : ℕ) - 1) * (∑ k ∈ range (m + 2), f k * z ^ k) -
        ((m + 1 : ℕ) : K) * (1 - z) * (∑ k ∈ range (m + 1), g k * z ^ k) =
      (c - 1) * ∑ k ∈ range (m + 2), h k * z ^ k
    have hg_ext : ∑ k ∈ range (m + 1), g k * z ^ k = ∑ k ∈ range (m + 2), g k * z ^ k := by
      symm; rw [sum_range_succ]; simp [g]
    have hshift : z * (∑ k ∈ range (m + 1), g k * z ^ k) =
        ∑ k ∈ range (m + 2), (match k with | 0 => 0 | j + 1 => g j) * z ^ k := by
      rw [sum_range_succ' _ (m + 1), zero_mul, add_zero, mul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    have hsplit : (c + (m + 1 : ℕ) - 1) * (∑ k ∈ range (m + 2), f k * z ^ k) -
        ((m + 1 : ℕ) : K) * (1 - z) * (∑ k ∈ range (m + 1), g k * z ^ k) =
        (c + (m + 1 : ℕ) - 1) * (∑ k ∈ range (m + 2), f k * z ^ k) -
        ((m + 1 : ℕ) : K) * (∑ k ∈ range (m + 2), g k * z ^ k) +
        ((m + 1 : ℕ) : K) * (z * ∑ k ∈ range (m + 1), g k * z ^ k) := by rw [← hg_ext]; ring
    rw [hsplit, hshift, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, f, g, h, Nat.choose_zero_right, Nat.cast_one,
        ascPochhammer_zero, eval_one, div_one]; push_cast; ring
    | succ j =>
      linear_combination z ^ (j + 1) * contiguous_coeff_step m j b c (by
        rw [mem_range] at hk; omega) hc hc1

end GaussContiguous

/-! ### 3. Real Gamma-Ratio and Pochhammer Bridges -/
section GammaBridges

/-- For positive real `α`, `(α)_k = Γ(α + k) / Γ(α)`. -/
theorem ascPochhammer_eval_pos_eq_Gamma_div {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (ascPochhammer ℝ k).eval α = Real.Gamma (α + k) / Real.Gamma α :=
  (Real.Gamma_add_nat_div_Gamma_eq α fun j h ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]).symm

/-- Negative-integer Pochhammer symbol in terms of `Real.Gamma`: for `k ≤ n`,
`(-n)_k = (-1)^k * Γ(n + 1) / Γ(n - k + 1)`. -/
theorem ascPochhammer_eval_neg_natCast_eq_Gamma_div {n k : ℕ} (hkn : k ≤ n) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) =
      (-1 : ℝ) ^ k * Real.Gamma (n + 1) / Real.Gamma ((n : ℝ) - k + 1) := by
  have hfac : ((n.choose k * k ! * (n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hfac
  have hgnk : Real.Gamma ((n : ℝ) - k + 1) = ((n - k)! : ℝ) := by
    rw [show (n : ℝ) - k + 1 = ((n - k : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hkn]]
    exact Real.Gamma_nat_eq_factorial (n - k)
  rw [Real.Gamma_nat_eq_factorial n, hgnk,
    eq_div_iff (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero),
    (div_eq_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mp
      (ascPochhammer_eval_neg_natCast_div_factorial (K := ℝ) n k), ← hfac]
  ring

/-- Reflected Pochhammer symbol at `1 - n - t` in terms of `Real.Gamma`: for `0 < t` and `k ≤ n`,
`(1 - n - t)_k = (-1)^k * Γ(n + t) / Γ(n - k + t)`. -/
theorem ascPochhammer_eval_one_sub_nat_sub_eq_Gamma_div {t : ℝ} (ht : 0 < t) {n k : ℕ}
    (hkn : k ≤ n) :
    (ascPochhammer ℝ k).eval (1 - (n : ℝ) - t) =
      (-1 : ℝ) ^ k * Real.Gamma (n + t) / Real.Gamma ((n : ℝ) - k + t) := by
  have hpos : 0 < (n : ℝ) - k + t := by have : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn; linarith
  have href := TauCeti.ascPochhammer_eval_neg_sub_add_one ((n : ℝ) - k + t) k
  rw [show -((n : ℝ) - k + t) - k + 1 = 1 - (n : ℝ) - t by ring,
    ascPochhammer_eval_pos_eq_Gamma_div hpos k,
    show (n : ℝ) - k + t + k = n + t by ring, ← mul_div_assoc] at href
  exact href

/-- Nonvanishing of `(1 - n - t)_k` for all `0 < t` and `k ≤ n`. -/
theorem ascPochhammer_eval_one_sub_nat_sub_ne_zero {t : ℝ} (ht : 0 < t) {n k : ℕ} (hkn : k ≤ n) :
    (ascPochhammer ℝ k).eval (1 - (n : ℝ) - t) ≠ 0 := by
  rw [ascPochhammer_eval_one_sub_nat_sub_eq_Gamma_div ht hkn]
  have h2 : (0 : ℝ) < (n : ℝ) - k + t := by have : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn; linarith
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero k (by norm_num)) (Real.Gamma_pos_of_pos (by positivity)).ne')
    (Real.Gamma_pos_of_pos h2).ne'

/-- Unconditional nonvanishing of `(2 - n - t)_k` for `0 < t` and `k < n` (including `t = 1`). -/
theorem ascPochhammer_eval_two_sub_nat_sub_ne_zero_of_lt {t : ℝ} (ht : 0 < t) {n k : ℕ}
    (hkn : k < n) : (ascPochhammer ℝ k).eval (2 - (n : ℝ) - t) ≠ 0 := by
  rw [show 2 - (n : ℝ) - t = 1 - ((n - 1 : ℕ) : ℝ) - t by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring]
  exact ascPochhammer_eval_one_sub_nat_sub_ne_zero ht (by omega)

/-- Nonvanishing of `(2 - n - t)_k` for `0 < t`, `t ≠ 1`, and `k ≤ n`. -/
theorem ascPochhammer_eval_two_sub_nat_sub_ne_zero {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) {n k : ℕ}
    (hkn : k ≤ n) : (ascPochhammer ℝ k).eval (2 - (n : ℝ) - t) ≠ 0 := by
  rcases hkn.lt_or_eq with hlt | rfl
  · exact ascPochhammer_eval_two_sub_nat_sub_ne_zero_of_lt ht hlt
  · cases k with
    | zero => simp
    | succ m =>
      rw [ascPochhammer_succ_eval]
      have hprev : (ascPochhammer ℝ m).eval (2 - ((m + 1 : ℕ) : ℝ) - t) ≠ 0 := by
        rw [show 2 - ((m + 1 : ℕ) : ℝ) - t = 1 - (m : ℝ) - t by push_cast; ring]
        exact ascPochhammer_eval_one_sub_nat_sub_ne_zero ht le_rfl
      exact mul_ne_zero hprev (by push_cast; intro h; exact ht1 (by linarith))

/-- **Gamma-form Chu–Vandermonde summation**: for `0 < s`, `0 < t`, and all `n : ℕ`,
`₂F₁(-n, s; 1 - n - t; 1) = Γ(t) * Γ(n + s + t) / (Γ(s + t) * Γ(n + t))`. -/
theorem ordinaryHypergeometric_neg_natCast_one_gamma {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (n : ℕ) :
    ordinaryHypergeometric (-(n : ℝ)) s (1 - (n : ℝ) - t) 1 =
      Real.Gamma t * Real.Gamma (n + s + t) / (Real.Gamma (s + t) * Real.Gamma (n + t)) := by
  rw [ordinaryHypergeometric_neg_natCast_one n s fun k hk ↦ by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith]
  have hst : 0 < s + t := add_pos hs ht
  have hnum : (ascPochhammer ℝ n).eval (1 - (n : ℝ) - t - s) =
      (-1 : ℝ) ^ n * Real.Gamma (n + s + t) / Real.Gamma (s + t) := by
    simpa only [show 1 - (n : ℝ) - (s + t) = 1 - (n : ℝ) - t - s by ring,
      show (n : ℝ) + (s + t) = n + s + t by ring,
      show (n : ℝ) - n + (s + t) = s + t by ring] using
      ascPochhammer_eval_one_sub_nat_sub_eq_Gamma_div hst (n := n) (k := n) le_rfl
  have hden : (ascPochhammer ℝ n).eval (1 - (n : ℝ) - t) =
      (-1 : ℝ) ^ n * Real.Gamma (n + t) / Real.Gamma t := by
    simpa [sub_self] using
      ascPochhammer_eval_one_sub_nat_sub_eq_Gamma_div ht (n := n) (k := n) le_rfl
  rw [hnum, hden]
  field_simp [pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0), (Real.Gamma_pos_of_pos ht).ne',
    (Real.Gamma_pos_of_pos hst).ne', (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + t)).ne']

end GammaBridges

/-! ### 4. Gamma-Weighted Convolution Polynomial and Pole-Free Contiguous Identity -/
section GammaConvolution

/-- Pole-free Gamma-weighted convolution polynomial of degree `≤ n`:
`∑_{k=0}^{n} (Γ(k + s) / Γ(k + 1)) * (Γ(n - k + t) / Γ(n - k + 1)) * z ^ k`. -/
def gammaConvolutionPoly (s t : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (Real.Gamma (k + s) / Real.Gamma (k + 1)) *
      (Real.Gamma ((n : ℝ) - k + t) / Real.Gamma ((n : ℝ) - k + 1)) * z ^ k

/-- Definitional expansion of `Hypergeometric.gammaConvolutionPoly`. -/
theorem gammaConvolutionPoly_def (s t : ℝ) (n : ℕ) (z : ℝ) :
    gammaConvolutionPoly s t n z =
      ∑ k ∈ range (n + 1),
        (Real.Gamma (k + s) / Real.Gamma (k + 1)) *
          (Real.Gamma ((n : ℝ) - k + t) / Real.Gamma ((n : ℝ) - k + 1)) * z ^ k := rfl

@[simp]
theorem gammaConvolutionPoly_zero_nat (s t z : ℝ) :
    gammaConvolutionPoly s t 0 z = Real.Gamma s * Real.Gamma t := by
  simp [gammaConvolutionPoly_def]

@[simp]
theorem gammaConvolutionPoly_eval_zero (s t : ℝ) (n : ℕ) :
    gammaConvolutionPoly s t n 0 =
      Real.Gamma s * (Real.Gamma (n + t) / Real.Gamma (n + 1)) := by
  rw [gammaConvolutionPoly_def, sum_range_succ']; simp

/-- Bridge between `Hypergeometric.gammaConvolutionPoly` and terminating Gauss `₂F₁`:
for `0 < s`, `0 < t`, and all `n : ℕ`, `z : ℝ`,
`gammaConvolutionPoly s t n z = (Γ(s) * Γ(n + t) / Γ(n + 1)) * ₂F₁(-n, s; 1 - n - t; z)`. -/
theorem gammaConvolutionPoly_eq_ordinaryHypergeometric {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (n : ℕ) (z : ℝ) :
    gammaConvolutionPoly s t n z =
      (Real.Gamma s * Real.Gamma (n + t) / Real.Gamma (n + 1)) *
        ordinaryHypergeometric (-(n : ℝ)) s (1 - (n : ℝ) - t) z := by
  rw [gammaConvolutionPoly_def, TauCeti.ordinaryHypergeometric_neg_nat_eq_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkn' : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
  rw [smul_eq_mul, ascPochhammer_eval_neg_natCast_eq_Gamma_div hkn,
    ascPochhammer_eval_pos_eq_Gamma_div hs k,
    ascPochhammer_eval_one_sub_nat_sub_eq_Gamma_div ht hkn,
    (Real.Gamma_nat_eq_factorial k).symm, show s + (k : ℝ) = k + s by ring]
  field_simp [(Real.Gamma_pos_of_pos hs).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 1)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + t)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) - k + t)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) - k + 1)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + 1)).ne',
    pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]

/-- Closed-form evaluation of `Hypergeometric.gammaConvolutionPoly` at `z = 1` via Gamma-form
Chu–Vandermonde summation. -/
theorem gammaConvolutionPoly_one {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    gammaConvolutionPoly s t n 1 =
      Real.Gamma s * Real.Gamma t * Real.Gamma (n + s + t) /
        (Real.Gamma (s + t) * Real.Gamma (n + 1)) := by
  rw [gammaConvolutionPoly_eq_ordinaryHypergeometric hs ht n 1,
    ordinaryHypergeometric_neg_natCast_one_gamma hs ht n]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + t)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 1)).ne',
    (Real.Gamma_pos_of_pos (add_pos hs ht)).ne']

/-- Index-weighted (`k`-moment) bridge for `1 ≤ n`, `0 < s`, and `0 < t` (valid even at `t = 1`):
`∑_{k=0}^{n} k * (Γ(k + s) / Γ(k + 1)) * (Γ(n - k + t) / Γ(n - k + 1)) * z ^ k =`
`z * (Γ(s + 1) * Γ(n - 1 + t) / Γ(n)) * ₂F₁(1 - n, s + 1; 2 - n - t; z)`. -/
theorem sum_mul_gamma_div_gamma_mul_pow_eq_ordinaryHypergeometric {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    ∑ k ∈ range (n + 1),
        (k : ℝ) * (Real.Gamma (k + s) / Real.Gamma (k + 1)) *
          (Real.Gamma ((n : ℝ) - k + t) / Real.Gamma ((n : ℝ) - k + 1)) * z ^ k =
      z * (Real.Gamma (s + 1) * Real.Gamma ((n : ℝ) - 1 + t) / Real.Gamma n) *
        ordinaryHypergeometric (1 - (n : ℝ)) (s + 1) (2 - (n : ℝ) - t) z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hshift : ∑ k ∈ range (m + 1 + 1),
      (k : ℝ) * (Real.Gamma (k + s) / Real.Gamma (k + 1)) *
        (Real.Gamma (((m + 1 : ℕ) : ℝ) - k + t) / Real.Gamma (((m + 1 : ℕ) : ℝ) - k + 1)) *
        z ^ k = z * gammaConvolutionPoly (s + 1) t m z := by
    rw [sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero,
      gammaConvolutionPoly_def, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [show Real.Gamma (((j + 1 : ℕ) : ℝ) + 1) = ((j : ℝ) + 1) * Real.Gamma (j + 1) by
          push_cast; rw [Real.Gamma_add_one hj1],
      show ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) + t = (m : ℝ) - j + t by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 = (m : ℝ) - j + 1 by push_cast; ring,
      show ((j + 1 : ℕ) : ℝ) + s = (j : ℝ) + (s + 1) by push_cast; ring, pow_succ]
    push_cast; field_simp [hj1, (Real.Gamma_pos_of_pos (by positivity : 0 < (j : ℝ) + 1)).ne']
  rw [hshift, gammaConvolutionPoly_eq_ordinaryHypergeometric (by linarith : 0 < s + 1) ht m z,
    show (((m + 1 : ℕ) : ℝ) - 1 + t) = (m : ℝ) + t by push_cast; ring,
    show (1 : ℝ) - ((m + 1 : ℕ) : ℝ) = -(m : ℝ) by push_cast; ring,
    show (2 : ℝ) - ((m + 1 : ℕ) : ℝ) - t = 1 - (m : ℝ) - t by push_cast; ring,
    show (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 by push_cast; ring, mul_assoc]

/-- **Pole-free Gamma-weighted contiguous identity**: valid for all `0 < s`, `0 < t` (including
the pole `t = 1` of the corresponding `₂F₁`), all `n : ℕ`, and all `z : ℝ`. -/
theorem gammaConvolutionPoly_contiguous_identity {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (n : ℕ) (z : ℝ) :
    s * gammaConvolutionPoly s t n z +
        (1 - t) * (∑ k ∈ range (n + 1),
          (k : ℝ) / ((n - k + 1 : ℕ) : ℝ) *
            (Real.Gamma (k + s) / Real.Gamma (k + 1)) *
            (Real.Gamma ((n : ℝ) - k + t) / Real.Gamma ((n : ℝ) - k + 1)) * z ^ k) -
        (1 - z) * (∑ k ∈ range (n + 1),
          (k : ℝ) * (Real.Gamma (k + s) / Real.Gamma (k + 1)) *
            (Real.Gamma ((n : ℝ) - k + t) / Real.Gamma ((n : ℝ) - k + 1)) * z ^ k) -
        (Real.Gamma (n + 1 + s) * Real.Gamma t / Real.Gamma (n + 1)) * z ^ (n + 1) =
      s * (1 - z) * gammaConvolutionPoly s t n z := by
  let a : ℕ → ℝ := fun k ↦
    (Real.Gamma (k + s) / Real.Gamma (k + 1)) *
      (Real.Gamma ((n : ℝ) - k + t) / Real.Gamma ((n : ℝ) - k + 1))
  have hB : ∑ k ∈ range (n + 1), (k : ℝ) / ((n - k + 1 : ℕ) : ℝ) *
        (Real.Gamma (k + s) / Real.Gamma (k + 1)) *
        (Real.Gamma ((n : ℝ) - k + t) / Real.Gamma ((n : ℝ) - k + 1)) * z ^ k =
      ∑ k ∈ range (n + 1), (k : ℝ) / ((n - k + 1 : ℕ) : ℝ) * a k * z ^ k :=
    sum_congr rfl fun _ _ ↦ by dsimp only [a]; ring
  have hC : ∑ k ∈ range (n + 1), (k : ℝ) * (Real.Gamma (k + s) / Real.Gamma (k + 1)) *
        (Real.Gamma ((n : ℝ) - k + t) / Real.Gamma ((n : ℝ) - k + 1)) * z ^ k =
      ∑ k ∈ range (n + 1), (k : ℝ) * a k * z ^ k :=
    sum_congr rfl fun _ _ ↦ by dsimp only [a]; ring
  rw [hB, hC]
  have h1 : s * z * gammaConvolutionPoly s t n z +
      z * (∑ k ∈ range (n + 1), (k : ℝ) * a k * z ^ k) =
      ∑ k ∈ range (n + 1), ((k : ℝ) + s) * a k * z ^ (k + 1) := by
    rw [gammaConvolutionPoly_def]
    change s * z * (∑ k ∈ range (n + 1), a k * z ^ k) + _ = _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
  have h2 : (1 - t) * (∑ k ∈ range (n + 1),
        (k : ℝ) / ((n - k + 1 : ℕ) : ℝ) * a k * z ^ k) -
      ∑ k ∈ range (n + 1), (k : ℝ) * a k * z ^ k =
      -(∑ j ∈ range n, ((j : ℝ) + s) * a j * z ^ (j + 1)) := by
    rw [mul_sum, ← sum_sub_distrib, sum_range_succ', Nat.cast_zero, zero_div, zero_mul,
      zero_mul, mul_zero, sub_self, add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := mem_range.mp hj
    have hnj : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hnk : (0 : ℝ) < (n : ℝ) - (j + 1 : ℕ) + 1 := by push_cast; linarith
    have hcast : ((n - (j + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (j + 1 : ℕ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_one]
    have hstep : ((j + 1 : ℕ) : ℝ) * (((n : ℝ) - (j + 1 : ℕ) + t) /
        ((n - (j + 1) + 1 : ℕ) : ℝ)) * a (j + 1) = ((j : ℝ) + s) * a j := by
      dsimp only [a]
      rw [show ((j + 1 : ℕ) : ℝ) + s = ((j : ℝ) + s) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity : (j : ℝ) + s ≠ 0),
        show ((j + 1 : ℕ) : ℝ) + 1 = ((j : ℝ) + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one hj1.ne',
        show (n : ℝ) - j + t = ((n : ℝ) - (j + 1 : ℕ) + t) + 1 by push_cast; ring,
        Real.Gamma_add_one (by push_cast; linarith : (n : ℝ) - (j + 1 : ℕ) + t ≠ 0),
        show (n : ℝ) - j + 1 = ((n : ℝ) - (j + 1 : ℕ) + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one hnk.ne', hcast]
      push_cast
      field_simp [hj1.ne', hnk.ne', (Real.Gamma_pos_of_pos hj1).ne',
        (Real.Gamma_pos_of_pos hnk).ne']
    have hcoef : (1 - t) * (((j + 1 : ℕ) : ℝ) / ((n - (j + 1) + 1 : ℕ) : ℝ)) -
        ((j + 1 : ℕ) : ℝ) =
        -((j + 1 : ℕ) : ℝ) * (((n : ℝ) - (j + 1 : ℕ) + t) / ((n - (j + 1) + 1 : ℕ) : ℝ)) := by
      rw [hcast]; field_simp [hnk.ne']; ring
    linear_combination a (j + 1) * z ^ (j + 1) * hcoef - z ^ (j + 1) * hstep
  have htop : ((n : ℝ) + s) * a n =
      Real.Gamma (n + 1 + s) * Real.Gamma t / Real.Gamma (n + 1) := by
    have hns : (n : ℝ) + s ≠ 0 := by positivity
    dsimp only [a]
    rw [sub_self, zero_add, zero_add, Real.Gamma_one, div_one,
      show (n : ℝ) + 1 + s = ((n : ℝ) + s) + 1 by ring, Real.Gamma_add_one hns]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) + 1)).ne']
  have htele : (∑ k ∈ range (n + 1), ((k : ℝ) + s) * a k * z ^ (k + 1)) -
      (∑ j ∈ range n, ((j : ℝ) + s) * a j * z ^ (j + 1)) =
      (Real.Gamma (n + 1 + s) * Real.Gamma t / Real.Gamma (n + 1)) * z ^ (n + 1) := by
    rw [sum_range_succ, add_sub_cancel_left, htop]
  linear_combination h1 + h2 + htele

/-- Specialization of `Hypergeometric.ordinaryHypergeometric_neg_natCast_contiguous` at
`b = s` and `c = 2 - n - t` for real `s`, `0 < t`, and `t ≠ 1`. -/
theorem ordinaryHypergeometric_neg_natCast_contiguous_gamma (s : ℝ) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≠ 1) (n : ℕ) (z : ℝ) :
    (1 - t) * ordinaryHypergeometric (-(n : ℝ)) (1 + s) (2 - (n : ℝ) - t) z -
        (n : ℝ) * (1 - z) * ordinaryHypergeometric (1 - (n : ℝ)) (1 + s) (2 - (n : ℝ) - t) z =
      -(n + t - 1) * ordinaryHypergeometric (-(n : ℝ)) s (1 - (n : ℝ) - t) z := by
  have hc1 : (ascPochhammer ℝ n).eval ((2 - (n : ℝ) - t) - 1) ≠ 0 := by
    rw [show (2 - (n : ℝ) - t) - 1 = 1 - (n : ℝ) - t by ring]
    exact ascPochhammer_eval_one_sub_nat_sub_ne_zero ht le_rfl
  simpa only [show (2 - (n : ℝ) - t) + n - 1 = 1 - t by ring,
    show (2 - (n : ℝ) - t) - 1 = 1 - (n : ℝ) - t by ring, show s + 1 = 1 + s by ring,
    show (1 - (n : ℝ) - t) = -((n : ℝ) + t - 1) by ring] using
    ordinaryHypergeometric_neg_natCast_contiguous n s (2 - (n : ℝ) - t) z
      (ascPochhammer_eval_two_sub_nat_sub_ne_zero ht ht1 le_rfl) hc1

end GammaConvolution

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/
section Witnesses

private lemma ordinaryHypergeometric_one_sub_one {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (b c z : K) :
    ordinaryHypergeometric (1 - ((1 : ℕ) : K)) b c z = 1 := by
  rw [show (1 : K) - ((1 : ℕ) : K) = -((0 : ℕ) : K) by simp,
    ordinaryHypergeometric_neg_natCast_eq_sum_choose 0]; simp

/-- Positive non-vacuity witness on `ℚ` for `ordinaryHypergeometric_neg_natCast_contiguous`:
at `n = 1, b = 1, c = -1/2, z = 1/2`, the nonvanishing hypotheses hold and both sides equal `-2`. -/
theorem ordinaryHypergeometric_neg_natCast_contiguous_witness_rat :
    (ascPochhammer ℚ 1).eval (-1 / 2 : ℚ) ≠ 0 ∧
      (ascPochhammer ℚ 1).eval ((-1 / 2 : ℚ) - 1) ≠ 0 ∧
      ((-1 / 2 : ℚ) + (1 : ℕ) - 1) *
          ordinaryHypergeometric (-((1 : ℕ) : ℚ)) (1 + 1) (-1 / 2) (1 / 2 : ℚ) -
        ((1 : ℕ) : ℚ) * (1 - 1 / 2) *
          ordinaryHypergeometric (1 - ((1 : ℕ) : ℚ)) (1 + 1) (-1 / 2) (1 / 2 : ℚ) = -2 ∧
      ((-1 / 2 : ℚ) - 1) *
          ordinaryHypergeometric (-((1 : ℕ) : ℚ)) 1 ((-1 / 2 : ℚ) - 1) (1 / 2 : ℚ) = -2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose 1, ordinaryHypergeometric_one_sub_one]
    simp [sum_range_succ]; norm_num
  · rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose 1]; simp [sum_range_succ]; norm_num

/-- Positive non-vacuity witness on `ℝ` at the pole `t = 1` (`s = 1, t = 1, n = 1, z = 1/2`):
both sides of `gammaConvolutionPoly_contiguous_identity` equal `3/4` where the literal `₂F₁`
relation has a pole. -/
theorem gammaConvolutionPoly_contiguous_witness_one :
    (1 : ℝ) * gammaConvolutionPoly 1 1 1 (1 / 2) +
        (1 - 1) * (∑ k ∈ range 2,
          (k : ℝ) / ((1 - k + 1 : ℕ) : ℝ) * (Real.Gamma (k + 1) / Real.Gamma (k + 1)) *
            (Real.Gamma ((1 : ℝ) - k + 1) / Real.Gamma ((1 : ℝ) - k + 1)) * (1 / 2 : ℝ) ^ k) -
        (1 - 1 / 2) * (∑ k ∈ range 2,
          (k : ℝ) * (Real.Gamma (k + 1) / Real.Gamma (k + 1)) *
            (Real.Gamma ((1 : ℝ) - k + 1) / Real.Gamma ((1 : ℝ) - k + 1)) * (1 / 2 : ℝ) ^ k) -
        (Real.Gamma ((1 : ℕ) + 1 + 1) * Real.Gamma 1 / Real.Gamma ((1 : ℕ) + 1)) *
          (1 / 2 : ℝ) ^ 2 = 3 / 4 ∧
      (1 : ℝ) * (1 - 1 / 2) * gammaConvolutionPoly 1 1 1 (1 / 2) = 3 / 4 := by
  have hrhs : (1 : ℝ) * (1 - 1 / 2) * gammaConvolutionPoly 1 1 1 (1 / 2) = 3 / 4 := by
    rw [gammaConvolutionPoly_def, sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, zero_add, sub_zero, Nat.cast_one, pow_zero, mul_one, pow_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) - 1 + 1 = 1 by norm_num,
      Real.Gamma_one, Real.Gamma_two]; norm_num
  have hid := gammaConvolutionPoly_contiguous_identity (s := 1) (t := 1) one_pos one_pos 1 (1 / 2)
  exact ⟨by simpa only [Nat.cast_one] using hid.trans hrhs, hrhs⟩

/-- Negative witness showing the `(c - 1)_n ≠ 0` hypothesis in
`ordinaryHypergeometric_neg_natCast_contiguous` cannot be dropped: at `n = 1, b = 1, c = 1`,
`z = 1/2`, `(c)_1 = 1 ≠ 0` holds, `(c - 1)_1 = 0`, and LHS (`-1/2`) differs from RHS (`0`). -/
theorem ordinaryHypergeometric_neg_natCast_contiguous_pole_counterexample :
    (ascPochhammer ℝ 1).eval (1 : ℝ) ≠ 0 ∧
      ((1 : ℝ) + (1 : ℕ) - 1) * ordinaryHypergeometric (-((1 : ℕ) : ℝ)) (1 + 1) 1 (1 / 2 : ℝ) -
        ((1 : ℕ) : ℝ) * (1 - 1 / 2) *
          ordinaryHypergeometric (1 - ((1 : ℕ) : ℝ)) (1 + 1) 1 (1 / 2 : ℝ) ≠
      ((1 : ℝ) - 1) * ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 ((1 : ℝ) - 1) (1 / 2 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose 1, ordinaryHypergeometric_one_sub_one]
  simp [sum_range_succ]; norm_num

/-- Negative witness at `n = 1, s = 1, t = 3/2, z = 1/2`: shifting the lower parameter in the first
term of `ordinaryHypergeometric_neg_natCast_contiguous_gamma` from `2 - n - t` to `1 - n - t`
breaks the identity (`-4/3 ≠ -2`). -/
theorem ordinaryHypergeometric_neg_natCast_contiguous_shift_counterexample :
    (1 - (3 / 2 : ℝ)) *
        ordinaryHypergeometric (-((1 : ℕ) : ℝ)) (1 + 1) (1 - ((1 : ℕ) : ℝ) - 3 / 2) (1 / 2 : ℝ) -
      ((1 : ℕ) : ℝ) * (1 - 1 / 2) *
        ordinaryHypergeometric (1 - ((1 : ℕ) : ℝ)) (1 + 1)
          (2 - ((1 : ℕ) : ℝ) - 3 / 2) (1 / 2 : ℝ) ≠
    -(((1 : ℕ) : ℝ) + 3 / 2 - 1) *
      ordinaryHypergeometric (-((1 : ℕ) : ℝ)) 1 (1 - ((1 : ℕ) : ℝ) - 3 / 2) (1 / 2 : ℝ) := by
  rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose 1,
    ordinaryHypergeometric_neg_natCast_eq_sum_choose 1, ordinaryHypergeometric_one_sub_one]
  simp [sum_range_succ]; norm_num

end Witnesses

end Hypergeometric

end

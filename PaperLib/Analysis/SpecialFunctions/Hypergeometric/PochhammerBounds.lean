module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Pochhammer Nonvanishing, Duplication, Quantitative Bounds, and Conjugate Pairing

Analytic and algebraic estimates for rising Pochhammer symbols `(ascPochhammer ℂ n).eval u`,
power-polynomial series summability, and conjugation-invariant Gamma multisets:

1. **Pochhammer nonvanishing, duplication, and Gamma ratios**: nonvanishing in the open right
   half-plane (`Hypergeometric.ascPochhammer_eval_ne_zero`,
   `Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos`, shifted `natCast` forms), complex
   Gamma-quotient representations (`Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer`,
   `Hypergeometric.ascPochhammer_eval_eq_Gamma_div`,
   `Hypergeometric.ascPochhammer_eval_eq_Gamma_div_of_re_pos`), the characteristic-zero
   duplication formula (`Hypergeometric.ascPochhammer_two_mul_eq`,
   `Hypergeometric.factorial_two_mul_complex`), and the reciprocal central binomial bound
   `Hypergeometric.centralBinom_div_four_pow_le`.
2. **Quantitative Pochhammer bounds**: right-half-plane factorial lower bound
   `Hypergeometric.le_norm_ascPochhammer`, reciprocal bound
   `Hypergeometric.inv_norm_ascPochhammer_le`, Bernoulli-telescoping factorial-polynomial upper
   bounds `Hypergeometric.norm_ascPochhammer_div_factorial_le`,
   `Hypergeometric.norm_ascPochhammer_le`, `Hypergeometric.norm_ascPochhammer_add_sub_le`,
   `Hypergeometric.norm_ascPochhammer_add_natCast_sub_le`, and the uniform shifted ratio bound
   `Hypergeometric.norm_ascPochhammer_add_div_le` (with its `v + k`, `u + k` variant
   `Hypergeometric.norm_ascPochhammer_add_natCast_div_le`).
3. **Power-polynomial series and Multiset conjugate pairing**: convergence of
   `∑' n, (1 + n)^σ * ‖ρ‖^n` (`‖ρ‖ < 1`) and `∑' n, (1 + n)^σ * R^n / n!` (`0 ≤ R`), squared
   modulus factorization `Hypergeometric.normSq_prod_Gamma_add_mul_I_eq_of_conj`, and canonical
   conjugate-pair decompositions for 2-, 3-, and 4-element conjugation-invariant multisets in the
   open right half-plane (`Hypergeometric.exists_conj_pair`,
   `Hypergeometric.exists_conj_pair_triple`, `Hypergeometric.exists_conj_pair_quad`).
4. **Non-vacuity and sharpness witnesses**: concrete modulus checks and counterexamples verifying
   the necessity of `1 ≤ j`, `0 < u.re`, `max (u.re⁻¹) 1`, and the global non-pole hypothesis in
   `Hypergeometric.ascPochhammer_eval_eq_Gamma_div`.

## Main declarations

* `Hypergeometric.ascPochhammer_eval_ne_zero`,
  `Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos`,
  `Hypergeometric.ascPochhammer_eval_natCast_add_ne_zero_of_re_pos`,
  `Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos`,
  `Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer`,
  `Hypergeometric.ascPochhammer_eval_eq_Gamma_div`,
  `Hypergeometric.ascPochhammer_eval_eq_Gamma_div_of_re_pos`,
  `Hypergeometric.ascPochhammer_two_mul_eq`, `Hypergeometric.factorial_two_mul_complex`,
  `Hypergeometric.centralBinom_div_four_pow_le`.
* `Hypergeometric.le_norm_ascPochhammer`, `Hypergeometric.inv_norm_ascPochhammer_le`,
  `Hypergeometric.norm_ascPochhammer_div_factorial_le`, `Hypergeometric.norm_ascPochhammer_le`,
  `Hypergeometric.norm_ascPochhammer_add_sub_le`,
  `Hypergeometric.norm_ascPochhammer_add_natCast_sub_le`,
  `Hypergeometric.norm_ascPochhammer_add_div_le`,
  `Hypergeometric.norm_ascPochhammer_add_natCast_div_le`.
* `Hypergeometric.summable_one_add_nat_rpow_mul_pow`,
  `Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial`,
  `Hypergeometric.normSq_prod_Gamma_add_mul_I_eq_of_conj`,
  `Hypergeometric.exists_conj_pair`, `Hypergeometric.exists_conj_pair_triple`,
  `Hypergeometric.exists_conj_pair_quad`.
* `Hypergeometric.norm_ascPochhammer_div_factorial_le_witness`,
  `Hypergeometric.ascPochhammer_eval_zero_one`,
  `Hypergeometric.ascPochhammer_eval_neg_one_two`,
  `Hypergeometric.not_le_norm_ascPochhammer_zero_index`,
  `Hypergeometric.ascPochhammer_eval_eq_Gamma_div_pole`,
  `Hypergeometric.not_norm_ascPochhammer_add_div_le_without_inv`,
  `Hypergeometric.exists_conj_pair_triple_witness`.

## References

* Michael A. Baeder, Howard S. Cohl, Hans Volkmer, *Generalizations of generating functions for
  higher continuous hypergeometric orthogonal polynomials in the Askey scheme*, arXiv:1405.1918
  (2014) (source licensed under CC-PDDC).
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open Polynomial
open scoped Nat

/-! ### 1. Pochhammer Nonvanishing, Duplication, and Gamma Ratio -/
section NonvanishingAndGamma

/-- Over an integral domain `R`, if `u + (m : R) ≠ 0` for all `m < n`, then
`(ascPochhammer R n).eval u ≠ 0`. -/
theorem ascPochhammer_eval_ne_zero {R : Type*} [Ring R] [IsDomain R] {u : R} {n : ℕ}
    (hu : ∀ m : ℕ, m < n → u + (m : R) ≠ 0) : (ascPochhammer R n).eval u ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, hm, hmu⟩
  exact hu m hm (by rw [hmu, add_neg_cancel])

/-- If `0 < u.re`, then `(ascPochhammer ℂ n).eval u ≠ 0` for every `n : ℕ`. -/
theorem ascPochhammer_eval_ne_zero_of_re_pos {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    (ascPochhammer ℂ n).eval u ≠ 0 := by
  refine ascPochhammer_eval_ne_zero fun m _ h0 ↦ ?_
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- If `0 < u.re`, then `(ascPochhammer ℂ n).eval ((k : ℂ) + u) ≠ 0` for all `k n : ℕ`. -/
theorem ascPochhammer_eval_natCast_add_ne_zero_of_re_pos {u : ℂ} (hu : 0 < u.re) (k n : ℕ) :
    (ascPochhammer ℂ n).eval ((k : ℂ) + u) ≠ 0 :=
  ascPochhammer_eval_ne_zero_of_re_pos
    (by rw [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]) n

/-- If `0 < u.re`, then `(ascPochhammer ℂ n).eval (u + (k : ℂ)) ≠ 0` for all `k n : ℕ`. -/
theorem ascPochhammer_eval_add_natCast_ne_zero_of_re_pos {u : ℂ} (hu : 0 < u.re) (k n : ℕ) :
    (ascPochhammer ℂ n).eval (u + (k : ℂ)) ≠ 0 := by
  rw [add_comm]
  exact ascPochhammer_eval_natCast_add_ne_zero_of_re_pos hu k n

/-- Multiplicative Gamma-Pochhammer identity: if `u + (m : ℂ) ≠ 0` for all `m < n`, then
`Complex.Gamma (u + n) = Complex.Gamma u * (ascPochhammer ℂ n).eval u`. -/
theorem Gamma_add_natCast_eq_Gamma_mul_ascPochhammer {u : ℂ} {n : ℕ}
    (hu : ∀ m : ℕ, m < n → u + (m : ℂ) ≠ 0) :
    Complex.Gamma (u + n) = Complex.Gamma u * (ascPochhammer ℂ n).eval u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hun : u + (n : ℂ) ≠ 0 := hu n (Nat.lt_succ_self n)
    have hadd : u + ((n + 1 : ℕ) : ℂ) = (u + n) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one (u + n) hun, ih fun m hm ↦ hu m (Nat.lt_succ_of_lt hm),
      ascPochhammer_succ_eval]
    ring

/-- Gamma-quotient formula for the rising Pochhammer symbol: if `u + (m : ℂ) ≠ 0` for all `m : ℕ`
(so that `Complex.Gamma u ≠ 0`), then
`(ascPochhammer ℂ n).eval u = Complex.Gamma (u + n) / Complex.Gamma u`. -/
theorem ascPochhammer_eval_eq_Gamma_div {u : ℂ} (hu : ∀ m : ℕ, u + (m : ℂ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval u = Complex.Gamma (u + n) / Complex.Gamma u :=
  (Complex.Gamma_add_nat_div_Gamma_eq u fun m hm ↦ hu m (by rw [hm, neg_add_cancel])).symm

/-- For `0 < u.re` and `n : ℕ`,
`(ascPochhammer ℂ n).eval u = Complex.Gamma (u + n) / Complex.Gamma u`. -/
theorem ascPochhammer_eval_eq_Gamma_div_of_re_pos {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    (ascPochhammer ℂ n).eval u = Complex.Gamma (u + n) / Complex.Gamma u :=
  ascPochhammer_eval_eq_Gamma_div (fun m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]) n

/-- Duplication formula for the rising Pochhammer symbol over any characteristic-zero field `K`:
`(ascPochhammer K (2 * k)).eval u =`
`(4 : K) ^ k * (ascPochhammer K k).eval (u / 2) * (ascPochhammer K k).eval ((u + 1) / 2)`. -/
theorem ascPochhammer_two_mul_eq {K : Type*} [Field K] [CharZero K] (k : ℕ) (u : K) :
    (ascPochhammer K (2 * k)).eval u =
      (4 : K) ^ k * (ascPochhammer K k).eval (u / 2) * (ascPochhammer K k).eval ((u + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, pow_succ,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    push_cast
    field_simp [h2]
    ring

/-- Complex double-factorial duplication identity:
`((2 * k)! : ℂ) = (4 : ℂ) ^ k * (k ! : ℂ) * (ascPochhammer ℂ k).eval (1 / 2)`. -/
theorem factorial_two_mul_complex (k : ℕ) :
    ((2 * k)! : ℂ) = (4 : ℂ) ^ k * (k ! : ℂ) * (ascPochhammer ℂ k).eval (1 / 2) := by
  have h := ascPochhammer_two_mul_eq k (1 : ℂ)
  rw [ascPochhammer_eval_one, show ((1 : ℂ) + 1) / 2 = 1 by norm_num, ascPochhammer_eval_one] at h
  rw [h]
  ring

/-- Reciprocal normalized central binomial upper bound:
`(4 : ℝ) ^ k * (k ! : ℝ) ^ 2 / ((2 * k)! : ℝ) ≤ 2 * (1 + (k : ℝ))`. -/
theorem centralBinom_div_four_pow_le (k : ℕ) :
    (4 : ℝ) ^ k * (k ! : ℝ) ^ 2 / ((2 * k)! : ℝ) ≤ 2 * (1 + (k : ℝ)) := by
  have hfac_nat : (2 * k).choose k * k ! * k ! = (2 * k)! := by
    simpa [Nat.two_mul, Nat.add_sub_cancel] using
      Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have hfac : ((2 * k)! : ℝ) = ((2 * k).choose k : ℝ) * (k ! : ℝ) ^ 2 := by
    have hcast : (((2 * k).choose k * k ! * k ! : ℕ) : ℝ) = ((2 * k)! : ℝ) := by
      exact_mod_cast hfac_nat
    push_cast at hcast
    rw [sq, ← mul_assoc]
    exact hcast.symm
  have hcb_pos : (0 : ℝ) < ((2 * k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos k)
  have hkf_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfour : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    have hnat : 4 ^ k ≤ (2 * k + 1) * (2 * k).choose k :=
      Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
    exact_mod_cast hnat
  have hdiv : (4 : ℝ) ^ k / ((2 * k).choose k : ℝ) ≤ 2 * (k : ℝ) + 1 :=
    (div_le_iff₀ hcb_pos).mpr hfour
  rw [hfac, show (4 : ℝ) ^ k * (k ! : ℝ) ^ 2 / (((2 * k).choose k : ℝ) * (k ! : ℝ) ^ 2) =
      (4 : ℝ) ^ k / ((2 * k).choose k : ℝ) by field_simp [hkf_ne]]
  linarith

end NonvanishingAndGamma

/-! ### 2. Quantitative Pochhammer Bounds -/
section QuantitativeBounds

/-- Lower norm bound in the open right half-plane: for `u : ℂ` with `0 < u.re` and `1 ≤ j`,
`u.re * ((j - 1)! : ℝ) ≤ ‖(ascPochhammer ℂ j).eval u‖`. -/
theorem le_norm_ascPochhammer {u : ℂ} (hu : 0 < u.re) {j : ℕ} (hj : 1 ≤ j) :
    u.re * ((j - 1)! : ℝ) ≤ ‖(ascPochhammer ℂ j).eval u‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => simpa using Complex.re_le_norm u
  | succ m ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul]
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ‖u + ((m + 1 : ℕ) : ℂ)‖ := by
      have hre : ((m + 1 : ℕ) : ℝ) ≤ (u + ((m + 1 : ℕ) : ℂ)).re := by
        rw [Complex.add_re, Complex.natCast_re]
        linarith
      exact hre.trans (Complex.re_le_norm _)
    calc u.re * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ))
        = (u.re * (m ! : ℝ)) * ((m + 1 : ℕ) : ℝ) := by ring
      _ ≤ ‖(ascPochhammer ℂ (m + 1)).eval u‖ * ‖u + ((m + 1 : ℕ) : ℂ)‖ :=
          mul_le_mul ih hm_le (by positivity) (norm_nonneg _)

/-- Reciprocal norm upper bound in the open right half-plane: for `u : ℂ` with `0 < u.re` and
`n : ℕ`, `(‖(ascPochhammer ℂ n).eval u‖)⁻¹ ≤ max 1 (u.re⁻¹) * (1 + (n : ℝ)) / (n ! : ℝ)`. -/
theorem inv_norm_ascPochhammer_le {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    (‖(ascPochhammer ℂ n).eval u‖)⁻¹ ≤ max 1 (u.re⁻¹) * (1 + (n : ℝ)) / (n ! : ℝ) := by
  cases n with
  | zero =>
    simp only [ascPochhammer_zero, eval_one, norm_one, inv_one, Nat.cast_zero, add_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, le_max_iff]
    exact Or.inl le_rfl
  | succ m =>
    have hlow := le_norm_ascPochhammer hu (Nat.succ_pos m)
    rw [Nat.succ_sub_one] at hlow
    have hpos : 0 < u.re * (m ! : ℝ) := mul_pos hu (Nat.cast_pos.mpr m.factorial_pos)
    have hinv : (‖(ascPochhammer ℂ (m + 1)).eval u‖)⁻¹ ≤ (u.re * (m ! : ℝ))⁻¹ :=
      inv_anti₀ hpos hlow
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfac : ((m + 1 : ℕ)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hstep : (u.re * (m ! : ℝ))⁻¹ = u.re⁻¹ * ((m : ℝ) + 1) / ((m + 1 : ℕ)! : ℝ) := by
      rw [hfac, mul_inv]
      field_simp [hm1_pos.ne', (Nat.cast_pos.mpr m.factorial_pos).ne', hu.ne']
    have hle1 : u.re⁻¹ ≤ max 1 (u.re⁻¹) := le_max_right 1 _
    have hle2 : (m : ℝ) + 1 ≤ 1 + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    refine hinv.trans ?_
    rw [hstep]
    gcongr

private lemma add_div_succ_le_rpow (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (r + (m : ℝ)) / ((m : ℝ) + 1) ≤ (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ r := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hratio_eq : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
    field_simp [hm1_pos.ne']
    ring
  rcases le_total r 1 with hr1 | hr1
  · have hle1 : (r + (m : ℝ)) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hm1_pos]
      linarith
    have hone_le : 1 ≤ ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
      rw [le_div_iff₀ hm1_pos, one_mul]
      linarith
    exact hle1.trans (Real.one_le_rpow hone_le hr)
  · have hstep : (r + (m : ℝ)) / ((m : ℝ) + 1) ≤ 1 + r * (1 / ((m : ℝ) + 1)) := by
      rw [mul_one_div, one_add_div hm1_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) hm1_pos.le
    have hs : (-1 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]
    have hbern := one_add_mul_self_le_rpow_one_add hs hr1
    rw [← hratio_eq] at hbern
    exact hstep.trans hbern

/-- Factorial-normalized growth bound for rising Pochhammer symbols: for every `v : ℂ` and
`n : ℕ`, `‖(ascPochhammer ℂ n).eval v‖ / (n ! : ℝ) ≤ (1 + (n : ℝ)) ^ ‖v‖`. -/
theorem norm_ascPochhammer_div_factorial_le (v : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval v‖ / (n ! : ℝ) ≤ (1 + (n : ℝ)) ^ ‖v‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have htri : ‖v + (m : ℂ)‖ ≤ ‖v‖ + (m : ℝ) := by
      calc ‖v + (m : ℂ)‖ ≤ ‖v‖ + ‖(m : ℂ)‖ := norm_add_le v (m : ℂ)
        _ = ‖v‖ + (m : ℝ) := by rw [Complex.norm_natCast]
    have hfac : ((m + 1 : ℕ)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hmul : ‖(ascPochhammer ℂ (m + 1)).eval v‖ / ((m + 1 : ℕ)! : ℝ) =
        (‖(ascPochhammer ℂ m).eval v‖ / (m ! : ℝ)) * (‖v + (m : ℂ)‖ / ((m : ℝ) + 1)) := by
      rw [ascPochhammer_succ_eval, norm_mul, hfac]
      field_simp [hm1_pos.ne', (Nat.cast_pos.mpr m.factorial_pos).ne']
    have hrpow : (1 + (m : ℝ)) ^ ‖v‖ * (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ ‖v‖ =
        (1 + ((m + 1 : ℕ) : ℝ)) ^ ‖v‖ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp [hm1_pos.ne']
      ring
    rw [hmul]
    calc (‖(ascPochhammer ℂ m).eval v‖ / (m ! : ℝ)) * (‖v + (m : ℂ)‖ / ((m : ℝ) + 1))
        ≤ (1 + (m : ℝ)) ^ ‖v‖ * ((‖v‖ + (m : ℝ)) / ((m : ℝ) + 1)) := by
          gcongr
      _ ≤ (1 + (m : ℝ)) ^ ‖v‖ * (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ ‖v‖ := by
          gcongr
          exact add_div_succ_le_rpow m (norm_nonneg v)
      _ = (1 + ((m + 1 : ℕ) : ℝ)) ^ ‖v‖ := hrpow

/-- Factorial-polynomial upper bound for rising Pochhammer symbols: for every `v : ℂ` and
`n : ℕ`, `‖(ascPochhammer ℂ n).eval v‖ ≤ (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖v‖`. -/
theorem norm_ascPochhammer_le (v : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval v‖ ≤ (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖v‖ := by
  have h := (div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos : (0 : ℝ) < n !)).mp
    (norm_ascPochhammer_div_factorial_le v n)
  linarith [mul_comm ((1 + (n : ℝ)) ^ ‖v‖) (n ! : ℝ)]

/-- Shifted tail Pochhammer growth bound: for `v : ℂ` and `k ≤ n`,
`‖(ascPochhammer ℂ (n - k)).eval ((k : ℂ) + v)‖ ≤ (1 + (n : ℝ)) ^ ‖v‖ * ((n ! : ℝ) / (k ! : ℝ))`.
-/
theorem norm_ascPochhammer_add_sub_le (v : ℂ) {k n : ℕ} (hk : k ≤ n) :
    ‖(ascPochhammer ℂ (n - k)).eval ((k : ℂ) + v)‖ ≤
      (1 + (n : ℝ)) ^ ‖v‖ * ((n ! : ℝ) / (k ! : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero =>
    simp only [Nat.add_zero, ascPochhammer_zero, eval_one, norm_one]
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [div_self hkf, mul_one]
    exact Real.one_le_rpow (by linarith) (norm_nonneg v)
  | succ m ih =>
    have htri : ‖(k : ℂ) + v + (m : ℂ)‖ ≤ ‖v‖ + ((k + m : ℕ) : ℝ) := by
      rw [show (k : ℂ) + v + (m : ℂ) = v + ((k + m : ℕ) : ℂ) by push_cast; ring]
      calc ‖v + ((k + m : ℕ) : ℂ)‖ ≤ ‖v‖ + ‖((k + m : ℕ) : ℂ)‖ := norm_add_le v _
        _ = ‖v‖ + ((k + m : ℕ) : ℝ) := by rw [Complex.norm_natCast]
    have hstep := add_div_succ_le_rpow (k + m) (norm_nonneg v)
    have hkm1_pos : (0 : ℝ) < ((k + m : ℕ) : ℝ) + 1 := by positivity
    have hfac : ((k + (m + 1) : ℕ)! : ℝ) = (((k + m : ℕ) : ℝ) + 1) * ((k + m : ℕ)! : ℝ) := by
      rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
    have hrpow : (1 + ((k + m : ℕ) : ℝ)) ^ ‖v‖ *
          ((((k + m : ℕ) : ℝ) + 2) / (((k + m : ℕ) : ℝ) + 1)) ^ ‖v‖ =
        (1 + ((k + (m + 1) : ℕ) : ℝ)) ^ ‖v‖ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp [hkm1_pos.ne']
      ring
    rw [ascPochhammer_succ_eval, norm_mul]
    calc ‖(ascPochhammer ℂ m).eval ((k : ℂ) + v)‖ * ‖(k : ℂ) + v + (m : ℂ)‖
        ≤ ((1 + ((k + m : ℕ) : ℝ)) ^ ‖v‖ * (((k + m : ℕ)! : ℝ) / (k ! : ℝ))) *
            (‖v‖ + ((k + m : ℕ) : ℝ)) :=
          mul_le_mul ih htri (norm_nonneg _) (by positivity)
      _ = (1 + ((k + m : ℕ) : ℝ)) ^ ‖v‖ *
            ((‖v‖ + ((k + m : ℕ) : ℝ)) / (((k + m : ℕ) : ℝ) + 1)) *
            ((k + (m + 1) : ℕ)! : ℝ) / (k ! : ℝ) := by
          rw [hfac]
          field_simp [hkm1_pos.ne', (Nat.cast_pos.mpr k.factorial_pos).ne']
      _ ≤ (1 + ((k + m : ℕ) : ℝ)) ^ ‖v‖ *
            ((((k + m : ℕ) : ℝ) + 2) / (((k + m : ℕ) : ℝ) + 1)) ^ ‖v‖ *
            ((k + (m + 1) : ℕ)! : ℝ) / (k ! : ℝ) := by
          gcongr
      _ = (1 + ((k + (m + 1) : ℕ) : ℝ)) ^ ‖v‖ * (((k + (m + 1) : ℕ)! : ℝ) / (k ! : ℝ)) := by
          rw [hrpow]
          ring

/-- Shifted tail Pochhammer growth bound (`v + k` argument order): for `v : ℂ` and `k ≤ n`,
`‖(ascPochhammer ℂ (n - k)).eval (v + (k : ℂ))‖ ≤ (1 + (n : ℝ)) ^ ‖v‖ * ((n ! : ℝ) / (k ! : ℝ))`.
-/
theorem norm_ascPochhammer_add_natCast_sub_le (v : ℂ) {k n : ℕ} (hk : k ≤ n) :
    ‖(ascPochhammer ℂ (n - k)).eval (v + (k : ℂ))‖ ≤
      (1 + (n : ℝ)) ^ ‖v‖ * ((n ! : ℝ) / (k ! : ℝ)) := by
  rw [add_comm v (k : ℂ)]
  exact norm_ascPochhammer_add_sub_le v hk

private lemma norm_ascPochhammer_add_div_le_of_pos {u : ℂ} (hu : 0 < u.re) (v : ℂ)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval ((k : ℂ) + v) / (ascPochhammer ℂ n).eval ((k : ℂ) + u)‖ ≤
      (1 + (n : ℝ)) ^ (1 + ‖v‖) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hkm_pos : (0 : ℝ) < (k + m : ℝ) := by exact_mod_cast (show 0 < k + m by omega)
    have hnum_le : ‖(k : ℂ) + v + (m : ℂ)‖ ≤ (k + m : ℝ) + ‖v‖ := by
      rw [show (k : ℂ) + v + (m : ℂ) = ((k + m : ℕ) : ℂ) + v by push_cast; ring]
      calc ‖((k + m : ℕ) : ℂ) + v‖ ≤ ‖((k + m : ℕ) : ℂ)‖ + ‖v‖ := norm_add_le _ v
        _ = (k + m : ℝ) + ‖v‖ := by rw [Complex.norm_natCast]; push_cast; rfl
    have hden_ge : (k + m : ℝ) ≤ ‖(k : ℂ) + u + (m : ℂ)‖ := by
      have hre : (k + m : ℝ) ≤ ((k : ℂ) + u + (m : ℂ)).re := by
        simp only [Complex.add_re, Complex.natCast_re]
        linarith
      exact hre.trans (Complex.re_le_norm _)
    have hfac_le : ‖(k : ℂ) + v + (m : ℂ)‖ / ‖(k : ℂ) + u + (m : ℂ)‖ ≤
        (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (1 + ‖v‖) := by
      have hdiv1 : ‖(k : ℂ) + v + (m : ℂ)‖ / ‖(k : ℂ) + u + (m : ℂ)‖ ≤
          ((k + m : ℝ) + ‖v‖) / (k + m : ℝ) :=
        div_le_div₀ (by positivity) hnum_le hkm_pos hden_ge
      have hdiv2 : ((k + m : ℝ) + ‖v‖) / (k + m : ℝ) ≤ 1 + (1 + ‖v‖) * (1 / ((m : ℝ) + 1)) := by
        have hkm_ge : (m : ℝ) + 1 ≤ k + m := by exact_mod_cast (show m + 1 ≤ k + m by omega)
        calc ((k + m : ℝ) + ‖v‖) / (k + m : ℝ)
            = 1 + ‖v‖ / (k + m : ℝ) := by field_simp [hkm_pos.ne']
          _ ≤ 1 + ‖v‖ / ((m : ℝ) + 1) := by gcongr
          _ ≤ 1 + (1 + ‖v‖) * (1 / ((m : ℝ) + 1)) := by
              rw [mul_one_div]; gcongr; linarith
      have hs : (-1 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
        linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]
      have hbern := one_add_mul_self_le_rpow_one_add hs (by linarith [norm_nonneg v] : 1 ≤ 1 + ‖v‖)
      have hratio_eq : 1 + 1 / ((m : ℝ) + 1) = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
        field_simp [hm1_pos.ne']
        ring
      rw [hratio_eq] at hbern
      exact (hdiv1.trans hdiv2).trans hbern
    have hrpow : (1 + (m : ℝ)) ^ (1 + ‖v‖) * (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (1 + ‖v‖) =
        (1 + ((m + 1 : ℕ) : ℝ)) ^ (1 + ‖v‖) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp [hm1_pos.ne']
      ring
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_div, norm_mul, norm_mul,
      ← div_mul_div_comm]
    rw [norm_div] at ih
    calc (‖(ascPochhammer ℂ m).eval ((k : ℂ) + v)‖ / ‖(ascPochhammer ℂ m).eval ((k : ℂ) + u)‖) *
          (‖(k : ℂ) + v + (m : ℂ)‖ / ‖(k : ℂ) + u + (m : ℂ)‖)
        ≤ (1 + (m : ℝ)) ^ (1 + ‖v‖) * (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (1 + ‖v‖) :=
          mul_le_mul ih hfac_le (by positivity) (by positivity)
      _ = (1 + ((m + 1 : ℕ) : ℝ)) ^ (1 + ‖v‖) := hrpow

/-- Uniform ratio bound for shifted rising Pochhammer symbols: for `{u : ℂ}` with `0 < u.re`,
`v : ℂ`, and `k n : ℕ`,
`‖(ascPochhammer ℂ n).eval ((k : ℂ) + v) / (ascPochhammer ℂ n).eval ((k : ℂ) + u)‖ ≤`
`max (u.re⁻¹) 1 * (1 + (n : ℝ)) ^ (1 + ‖v‖)`. -/
theorem norm_ascPochhammer_add_div_le {u : ℂ} (hu : 0 < u.re) (v : ℂ) (k n : ℕ) :
    ‖(ascPochhammer ℂ n).eval ((k : ℂ) + v) / (ascPochhammer ℂ n).eval ((k : ℂ) + u)‖ ≤
      max (u.re⁻¹) 1 * (1 + (n : ℝ)) ^ (1 + ‖v‖) := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_add, zero_add, norm_div, div_eq_mul_inv]
    have hnum := norm_ascPochhammer_le v n
    have hden := inv_norm_ascPochhammer_le hu n
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_pos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    calc ‖(ascPochhammer ℂ n).eval v‖ * (‖(ascPochhammer ℂ n).eval u‖)⁻¹
        ≤ ((n ! : ℝ) * (1 + (n : ℝ)) ^ ‖v‖) * (max 1 (u.re⁻¹) * (1 + (n : ℝ)) / (n ! : ℝ)) :=
          mul_le_mul hnum hden (by positivity) (by positivity)
      _ = max (u.re⁻¹) 1 * ((1 + (n : ℝ)) ^ (1 : ℝ) * (1 + (n : ℝ)) ^ ‖v‖) := by
          rw [max_comm 1 (u.re⁻¹), Real.rpow_one]
          field_simp [hnf]
      _ = max (u.re⁻¹) 1 * (1 + (n : ℝ)) ^ (1 + ‖v‖) := by
          rw [← Real.rpow_add hn1_pos]
  | succ m =>
    have h1 := norm_ascPochhammer_add_div_le_of_pos hu v (Nat.succ_pos m) n
    exact h1.trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

/-- Uniform ratio bound for shifted rising Pochhammer symbols (`v + k`, `u + k` argument order):
for `{u : ℂ}` with `0 < u.re`, `v : ℂ`, and `k n : ℕ`,
`‖(ascPochhammer ℂ n).eval (v + (k : ℂ)) / (ascPochhammer ℂ n).eval (u + (k : ℂ))‖ ≤`
`max (u.re⁻¹) 1 * (1 + (n : ℝ)) ^ (1 + ‖v‖)`. -/
theorem norm_ascPochhammer_add_natCast_div_le {u : ℂ} (hu : 0 < u.re) (v : ℂ) (k n : ℕ) :
    ‖(ascPochhammer ℂ n).eval (v + (k : ℂ)) / (ascPochhammer ℂ n).eval (u + (k : ℂ))‖ ≤
      max (u.re⁻¹) 1 * (1 + (n : ℝ)) ^ (1 + ‖v‖) := by
  rw [add_comm v (k : ℂ), add_comm u (k : ℂ)]
  exact norm_ascPochhammer_add_div_le hu v k n

end QuantitativeBounds

/-! ### 3. Power-Polynomial Series Summability and Multiset Conjugate Pairing -/
section SeriesAndMultiset

/-- For any real exponent `σ : ℝ` and `ρ : ℂ` with `‖ρ‖ < 1`, the power-polynomial geometric
series `n ↦ (1 + (n : ℝ)) ^ σ * ‖ρ‖ ^ n` is summable on `ℕ`. -/
theorem summable_one_add_nat_rpow_mul_pow (σ : ℝ) {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ σ * ‖ρ‖ ^ n) := by
  set k : ℕ := ⌈σ⌉₊
  have hk : σ ≤ (k : ℝ) := Nat.le_ceil σ
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ) ^ k * ((n : ℝ) ^ k * ‖ρ‖ ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one k (r := ‖ρ‖) (by simpa using hρ)).mul_left _
  rw [← summable_nat_add_iff 1] at hgeom ⊢
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hbase : 1 + ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
  have hpow : (1 + ((n + 1 : ℕ) : ℝ)) ^ σ ≤ (2 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k := by
    calc (1 + ((n + 1 : ℕ) : ℝ)) ^ σ
        ≤ (1 + ((n + 1 : ℕ) : ℝ)) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hk
      _ = (1 + ((n + 1 : ℕ) : ℝ)) ^ k := Real.rpow_natCast _ k
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = (2 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k := mul_pow _ _ _
  calc (1 + ((n + 1 : ℕ) : ℝ)) ^ σ * ‖ρ‖ ^ (n + 1)
      ≤ ((2 : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ k) * ‖ρ‖ ^ (n + 1) := by gcongr
    _ = (2 : ℝ) ^ k * (((n + 1 : ℕ) : ℝ) ^ k * ‖ρ‖ ^ (n + 1)) := by ring

/-- For any real exponent `σ : ℝ` and `R : ℝ` with `0 ≤ R`, the power-polynomial exponential
series `n ↦ (1 + (n : ℝ)) ^ σ * R ^ n / (n ! : ℝ)` is summable on `ℕ`. -/
theorem summable_one_add_nat_rpow_mul_div_factorial (σ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ σ * R ^ n / (n ! : ℝ)) := by
  set k : ℕ := ⌈σ⌉₊
  have hk : σ ≤ (k : ℝ) := Nat.le_ceil σ
  have htwo : ∀ n : ℕ, 1 + (n : ℝ) ≤ (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ']
      linarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ k * R))
  have hpow : (1 + (n : ℝ)) ^ σ ≤ ((2 : ℝ) ^ k) ^ n := by
    calc (1 + (n : ℝ)) ^ σ
        ≤ (1 + (n : ℝ)) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hk
      _ = (1 + (n : ℝ)) ^ k := Real.rpow_natCast _ k
      _ ≤ ((2 : ℝ) ^ n) ^ k := pow_le_pow_left₀ (by positivity) (htwo n) k
      _ = ((2 : ℝ) ^ k) ^ n := by rw [← pow_mul, mul_comm n k, pow_mul]
  rw [mul_pow]
  gcongr

/-- Squared-modulus factorization for a conjugation-invariant Gamma product: for any
`s : Multiset ℂ` with `s.map (starRingEnd ℂ) = s` and any `x : ℝ`,
`((‖(s.map fun z ↦ Complex.Gamma (z + Complex.I * x)).prod‖ ^ 2 : ℝ) : ℂ) =`
`(s.map fun z ↦ Complex.Gamma (z + Complex.I * x) * Complex.Gamma (z - Complex.I * x)).prod`. -/
theorem normSq_prod_Gamma_add_mul_I_eq_of_conj {s : Multiset ℂ}
    (hs : s.map (starRingEnd ℂ) = s) (x : ℝ) :
    ((‖(s.map fun z ↦ Complex.Gamma (z + Complex.I * x)).prod‖ ^ 2 : ℝ) : ℂ) =
      (s.map fun z ↦
        Complex.Gamma (z + Complex.I * x) * Complex.Gamma (z - Complex.I * x)).prod := by
  set w : ℂ := (s.map fun z ↦ Complex.Gamma (z + Complex.I * x)).prod
  have hsq : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hconj : (starRingEnd ℂ) w = (s.map fun z ↦ Complex.Gamma (z - Complex.I * x)).prod := by
    dsimp only [w]
    rw [map_multiset_prod, Multiset.map_map]
    have hfn : (starRingEnd ℂ ∘ fun z : ℂ ↦ Complex.Gamma (z + Complex.I * x)) =
        (fun z : ℂ ↦ Complex.Gamma (z - Complex.I * x)) ∘ starRingEnd ℂ := by
      funext z
      simp only [Function.comp_apply, ← Complex.Gamma_conj, map_add, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      ring_nf
    rw [hfn, ← Multiset.map_map, hs]
  rw [hsq, hconj, ← Multiset.prod_map_mul]

/-- Canonical pairing for a 2-element conjugation-invariant multiset in the open right half-plane:
if `0 < a.re`, `0 < b.re`, and `Multiset.map (starRingEnd ℂ) {a, b} = {a, b}`, then there exist
`u : ℝ` (`0 < u`) and `z : ℂ` with `|z.re| < u`, `(z.im = 0 ∨ z.re = 0)`, and
`({a, b} : Multiset ℂ) = {(u : ℂ) + z, (u : ℂ) - z}`. -/
theorem exists_conj_pair {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hconj : Multiset.map (starRingEnd ℂ) ({a, b} : Multiset ℂ) = {a, b}) :
    ∃ u : ℝ, ∃ z : ℂ, 0 < u ∧ |z.re| < u ∧ (z.im = 0 ∨ z.re = 0) ∧
      ({a, b} : Multiset ℂ) = {(u : ℂ) + z, (u : ℂ) - z} := by
  have hmem : starRingEnd ℂ a ∈ ({a, b} : Multiset ℂ) := by
    rw [← hconj]
    exact Multiset.mem_map_of_mem _ (by simp)
  rcases Multiset.mem_cons.mp hmem with hca | hmem'
  · have haim : a.im = 0 := (Complex.conj_eq_iff_im).mp hca
    have hsing : ({starRingEnd ℂ b} : Multiset ℂ) = {b} := by
      refine (Multiset.cons_inj_right a).mp ?_
      simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hca] using
        hconj
    have hcb : starRingEnd ℂ b = b := Multiset.singleton_inj.mp hsing
    have hbim : b.im = 0 := (Complex.conj_eq_iff_im).mp hcb
    refine ⟨(a.re + b.re) / 2, (((a.re - b.re) / 2 : ℝ) : ℂ), by linarith, ?_,
      Or.inl (Complex.ofReal_im _), ?_⟩
    · simp only [Complex.ofReal_re, abs_lt]
      constructor <;> linarith
    · have ha_eq : (((a.re + b.re) / 2 : ℝ) : ℂ) + (((a.re - b.re) / 2 : ℝ) : ℂ) = a := by
        apply Complex.ext <;> simp [haim]; ring
      have hb_eq : (((a.re + b.re) / 2 : ℝ) : ℂ) - (((a.re - b.re) / 2 : ℝ) : ℂ) = b := by
        apply Complex.ext <;> simp [hbim]; ring
      rw [ha_eq, hb_eq]
  · have hcb : starRingEnd ℂ a = b := Multiset.mem_singleton.mp hmem'
    refine ⟨a.re, (a.im : ℂ) * Complex.I, ha, by simp [ha], Or.inr (by simp), ?_⟩
    have ha_eq : (a.re : ℂ) + (a.im : ℂ) * Complex.I = a := by
      apply Complex.ext <;> simp
    have hb_eq : (a.re : ℂ) - (a.im : ℂ) * Complex.I = b := by
      rw [← hcb]
      apply Complex.ext <;> simp
    rw [ha_eq, hb_eq]

private lemma exists_conj_pair_triple_of_conj_eq {a x y : ℂ} (ha : 0 < a.re) (hx : 0 < x.re)
    (hy : 0 < y.re) (hconj : Multiset.map (starRingEnd ℂ) ({a, x, y} : Multiset ℂ) = {a, x, y})
    (hax : starRingEnd ℂ a = x) :
    ∃ p u : ℝ, ∃ z : ℂ, 0 < p ∧ 0 < u ∧ |z.re| < u ∧ (z.im = 0 ∨ z.re = 0) ∧
      ({a, x, y} : Multiset ℂ) = {(p : ℂ), (u : ℂ) + z, (u : ℂ) - z} := by
  have hperm : ({a, x, y} : Multiset ℂ) = y ::ₘ ({a, x} : Multiset ℂ) := by
    rw [show ({a, x, y} : Multiset ℂ) = a ::ₘ x ::ₘ y ::ₘ 0 from rfl,
      show y ::ₘ ({a, x} : Multiset ℂ) = y ::ₘ a ::ₘ x ::ₘ 0 from rfl,
      Multiset.cons_swap x y 0, Multiset.cons_swap a y (x ::ₘ 0)]
  have hpair_map : Multiset.map (starRingEnd ℂ) ({a, x} : Multiset ℂ) = {a, x} := by
    have hxa : starRingEnd ℂ x = a := by rw [← hax, starRingEnd_self_apply]
    calc Multiset.map (starRingEnd ℂ) ({a, x} : Multiset ℂ)
        = {starRingEnd ℂ a, starRingEnd ℂ x} := by
          simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      _ = {x, a} := by rw [hax, hxa]
      _ = {a, x} := Multiset.pair_comm x a
  have hcy_eq : starRingEnd ℂ y = y := by
    have h1 : starRingEnd ℂ y ::ₘ ({a, x} : Multiset ℂ) = y ::ₘ ({a, x} : Multiset ℂ) := by
      calc starRingEnd ℂ y ::ₘ ({a, x} : Multiset ℂ)
          = Multiset.map (starRingEnd ℂ) (y ::ₘ ({a, x} : Multiset ℂ)) := by
            rw [Multiset.map_cons, hpair_map]
        _ = y ::ₘ ({a, x} : Multiset ℂ) := by rw [← hperm, hconj]
    exact (Multiset.cons_inj_left ({a, x} : Multiset ℂ)).mp h1
  have hyim : y.im = 0 := (Complex.conj_eq_iff_im).mp hcy_eq
  obtain ⟨u, z, hu, hzu, hzor, hpair⟩ := exists_conj_pair ha hx hpair_map
  refine ⟨y.re, u, z, hy, hu, hzu, hzor, ?_⟩
  have hy_eq : (y.re : ℂ) = y := by apply Complex.ext <;> simp [hyim]
  rw [hperm, hpair, hy_eq]
  rfl

/-- Canonical pairing for a 3-element conjugation-invariant multiset in the open right half-plane:
if `0 < a.re`, `0 < b.re`, `0 < c.re`, and `Multiset.map (starRingEnd ℂ) {a, b, c} = {a, b, c}`,
then there exist `p u : ℝ` (`0 < p`, `0 < u`) and `z : ℂ` with `|z.re| < u`,
`(z.im = 0 ∨ z.re = 0)`, and
`({a, b, c} : Multiset ℂ) = {(p : ℂ), (u : ℂ) + z, (u : ℂ) - z}`. -/
theorem exists_conj_pair_triple {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re)
    (hconj : Multiset.map (starRingEnd ℂ) ({a, b, c} : Multiset ℂ) = {a, b, c}) :
    ∃ p u : ℝ, ∃ z : ℂ, 0 < p ∧ 0 < u ∧ |z.re| < u ∧ (z.im = 0 ∨ z.re = 0) ∧
      ({a, b, c} : Multiset ℂ) = {(p : ℂ), (u : ℂ) + z, (u : ℂ) - z} := by
  have hmem : starRingEnd ℂ a ∈ ({a, b, c} : Multiset ℂ) := by
    rw [← hconj]
    exact Multiset.mem_map_of_mem _ (by simp)
  rcases Multiset.mem_cons.mp hmem with hca | hmem1
  · have haim : a.im = 0 := (Complex.conj_eq_iff_im).mp hca
    have hbc_map : Multiset.map (starRingEnd ℂ) ({b, c} : Multiset ℂ) = {b, c} := by
      refine (Multiset.cons_inj_right a).mp ?_
      simpa only [Multiset.insert_eq_cons, Multiset.map_cons, hca] using hconj
    obtain ⟨u, z, hu, hzu, hzor, hpair⟩ := exists_conj_pair hb hc hbc_map
    refine ⟨a.re, u, z, ha, hu, hzu, hzor, ?_⟩
    have ha_eq : (a.re : ℂ) = a := by apply Complex.ext <;> simp [haim]
    rw [ha_eq]
    exact congrArg (Multiset.cons a) hpair
  · rcases Multiset.mem_cons.mp hmem1 with hcb | hmem2
    · exact exists_conj_pair_triple_of_conj_eq ha hb hc hconj hcb
    · have hcc : starRingEnd ℂ a = c := Multiset.mem_singleton.mp hmem2
      have hperm : ({a, b, c} : Multiset ℂ) = {a, c, b} := by
        rw [show ({a, b, c} : Multiset ℂ) = a ::ₘ b ::ₘ c ::ₘ 0 from rfl,
          show ({a, c, b} : Multiset ℂ) = a ::ₘ c ::ₘ b ::ₘ 0 from rfl,
          Multiset.cons_swap b c 0]
      rw [hperm] at hconj ⊢
      exact exists_conj_pair_triple_of_conj_eq ha hc hb hconj hcc

private lemma exists_conj_pair_quad_of_conj_eq {a x y w : ℂ} (ha : 0 < a.re) (hx : 0 < x.re)
    (hy : 0 < y.re) (hw : 0 < w.re)
    (hconj : Multiset.map (starRingEnd ℂ) ({a, x, y, w} : Multiset ℂ) = {a, x, y, w})
    (hax : starRingEnd ℂ a = x) :
    ∃ u₁ u₂ : ℝ, ∃ z₁ z₂ : ℂ, 0 < u₁ ∧ 0 < u₂ ∧ |z₁.re| < u₁ ∧ |z₂.re| < u₂ ∧
      (z₁.im = 0 ∨ z₁.re = 0) ∧ (z₂.im = 0 ∨ z₂.re = 0) ∧
      ({a, x, y, w} : Multiset ℂ) =
        {(u₁ : ℂ) + z₁, (u₁ : ℂ) - z₁, (u₂ : ℂ) + z₂, (u₂ : ℂ) - z₂} := by
  have hsplit : ({a, x, y, w} : Multiset ℂ) = ({a, x} : Multiset ℂ) + ({y, w} : Multiset ℂ) := by
    rfl
  have hax_map : Multiset.map (starRingEnd ℂ) ({a, x} : Multiset ℂ) = {a, x} := by
    have hxa : starRingEnd ℂ x = a := by rw [← hax, starRingEnd_self_apply]
    calc Multiset.map (starRingEnd ℂ) ({a, x} : Multiset ℂ)
        = {starRingEnd ℂ a, starRingEnd ℂ x} := by
          simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      _ = {x, a} := by rw [hax, hxa]
      _ = {a, x} := Multiset.pair_comm x a
  have hyw_map : Multiset.map (starRingEnd ℂ) ({y, w} : Multiset ℂ) = {y, w} := by
    apply add_left_cancel (a := ({a, x} : Multiset ℂ))
    calc ({a, x} : Multiset ℂ) + Multiset.map (starRingEnd ℂ) {y, w}
        = Multiset.map (starRingEnd ℂ) ({a, x} + {y, w}) := by
          rw [Multiset.map_add, hax_map]
      _ = ({a, x} : Multiset ℂ) + {y, w} := by rw [← hsplit, hconj]
  obtain ⟨u₁, z₁, hu₁, hzu₁, hzor₁, hpair₁⟩ := exists_conj_pair ha hx hax_map
  obtain ⟨u₂, z₂, hu₂, hzu₂, hzor₂, hpair₂⟩ := exists_conj_pair hy hw hyw_map
  refine ⟨u₁, u₂, z₁, z₂, hu₁, hu₂, hzu₁, hzu₂, hzor₁, hzor₂, ?_⟩
  rw [hsplit, hpair₁, hpair₂]
  rfl

/-- Canonical pairing for a 4-element conjugation-invariant multiset in the open right half-plane:
if `0 < a.re`, `0 < b.re`, `0 < c.re`, `0 < d.re`, and
`Multiset.map (starRingEnd ℂ) {a, b, c, d} = {a, b, c, d}`, then there exist `u₁ u₂ : ℝ`
(`0 < u₁`, `0 < u₂`) and `z₁ z₂ : ℂ` with `|z₁.re| < u₁`, `|z₂.re| < u₂`,
`(z₁.im = 0 ∨ z₁.re = 0)`, `(z₂.im = 0 ∨ z₂.re = 0)`, and
`({a, b, c, d} : Multiset ℂ) = {(u₁ : ℂ) + z₁, (u₁ : ℂ) - z₁, (u₂ : ℂ) + z₂, (u₂ : ℂ) - z₂}`. -/
theorem exists_conj_pair_quad {a b c d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re)
    (hd : 0 < d.re)
    (hconj : Multiset.map (starRingEnd ℂ) ({a, b, c, d} : Multiset ℂ) = {a, b, c, d}) :
    ∃ u₁ u₂ : ℝ, ∃ z₁ z₂ : ℂ, 0 < u₁ ∧ 0 < u₂ ∧ |z₁.re| < u₁ ∧ |z₂.re| < u₂ ∧
      (z₁.im = 0 ∨ z₁.re = 0) ∧ (z₂.im = 0 ∨ z₂.re = 0) ∧
      ({a, b, c, d} : Multiset ℂ) =
        {(u₁ : ℂ) + z₁, (u₁ : ℂ) - z₁, (u₂ : ℂ) + z₂, (u₂ : ℂ) - z₂} := by
  have hmem : starRingEnd ℂ a ∈ ({a, b, c, d} : Multiset ℂ) := by
    rw [← hconj]
    exact Multiset.mem_map_of_mem _ (by simp)
  rcases Multiset.mem_cons.mp hmem with hca | hmem1
  · have haim : a.im = 0 := (Complex.conj_eq_iff_im).mp hca
    have hbcd_map : Multiset.map (starRingEnd ℂ) ({b, c, d} : Multiset ℂ) = {b, c, d} := by
      refine (Multiset.cons_inj_right a).mp ?_
      simpa only [Multiset.insert_eq_cons, Multiset.map_cons, hca] using hconj
    obtain ⟨p, u₂, z₂, hp, hu₂, hzu₂, hzor₂, htri⟩ := exists_conj_pair_triple hb hc hd hbcd_map
    have hap_map : Multiset.map (starRingEnd ℂ) ({a, (p : ℂ)} : Multiset ℂ) = {a, (p : ℂ)} := by
      simp [Multiset.insert_eq_cons, hca, Complex.conj_ofReal]
    have hp_re : 0 < ((p : ℂ)).re := by simpa using hp
    obtain ⟨u₁, z₁, hu₁, hzu₁, hzor₁, hpair₁⟩ := exists_conj_pair ha hp_re hap_map
    refine ⟨u₁, u₂, z₁, z₂, hu₁, hu₂, hzu₁, hzu₂, hzor₁, hzor₂, ?_⟩
    have hjoin : ({a, b, c, d} : Multiset ℂ) =
        ({a, (p : ℂ)} : Multiset ℂ) + ({(u₂ : ℂ) + z₂, (u₂ : ℂ) - z₂} : Multiset ℂ) := by
      calc ({a, b, c, d} : Multiset ℂ)
          = a ::ₘ ({b, c, d} : Multiset ℂ) := rfl
        _ = a ::ₘ ({(p : ℂ), (u₂ : ℂ) + z₂, (u₂ : ℂ) - z₂} : Multiset ℂ) := by rw [htri]
        _ = ({a, (p : ℂ)} : Multiset ℂ) + ({(u₂ : ℂ) + z₂, (u₂ : ℂ) - z₂} : Multiset ℂ) := rfl
    rw [hjoin, hpair₁]
    rfl
  · rcases Multiset.mem_cons.mp hmem1 with hcb | hmem2
    · exact exists_conj_pair_quad_of_conj_eq ha hb hc hd hconj hcb
    · rcases Multiset.mem_cons.mp hmem2 with hcc | hmem3
      · have hperm : ({a, b, c, d} : Multiset ℂ) = {a, c, b, d} := by
          rw [show ({a, b, c, d} : Multiset ℂ) = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 from rfl,
            show ({a, c, b, d} : Multiset ℂ) = a ::ₘ c ::ₘ b ::ₘ d ::ₘ 0 from rfl,
            Multiset.cons_swap b c (d ::ₘ 0)]
        rw [hperm] at hconj ⊢
        exact exists_conj_pair_quad_of_conj_eq ha hc hb hd hconj hcc
      · have hcd : starRingEnd ℂ a = d := Multiset.mem_singleton.mp hmem3
        have hperm : ({a, b, c, d} : Multiset ℂ) = {a, d, b, c} := by
          rw [show ({a, b, c, d} : Multiset ℂ) = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 from rfl,
            show ({a, d, b, c} : Multiset ℂ) = a ::ₘ d ::ₘ b ::ₘ c ::ₘ 0 from rfl,
            Multiset.cons_swap c d 0, Multiset.cons_swap b d (c ::ₘ 0)]
        rw [hperm] at hconj ⊢
        exact exists_conj_pair_quad_of_conj_eq ha hd hb hc hconj hcd

end SeriesAndMultiset

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/
section Witnesses

/-- Concrete evaluation witness for `Hypergeometric.norm_ascPochhammer_div_factorial_le` at
`v = 2 * Complex.I` and `n = 2`: `‖(2i)_2‖ / 2! = √5 ≤ 9 = (1 + 2) ^ ‖2i‖`. -/
theorem norm_ascPochhammer_div_factorial_le_witness :
    ‖(ascPochhammer ℂ 2).eval (2 * Complex.I)‖ / (2 ! : ℝ) = Real.sqrt 5 ∧
      (1 + (2 : ℝ)) ^ ‖2 * Complex.I‖ = 9 ∧
      ‖(ascPochhammer ℂ 2).eval (2 * Complex.I)‖ / (2 ! : ℝ) ≤ (1 + (2 : ℝ)) ^ ‖2 * Complex.I‖ := by
  have hnorm : ‖2 * Complex.I‖ = 2 := by simp
  have heval : (ascPochhammer ℂ 2).eval (2 * Complex.I) = -4 + 2 * Complex.I := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 4 * hI2
  have hlhs : ‖(ascPochhammer ℂ 2).eval (2 * Complex.I)‖ / (2 ! : ℝ) = Real.sqrt 5 := by
    rw [heval, show (-4 : ℂ) + 2 * Complex.I = ((-4 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_add_mul_I]
    have h20 : Real.sqrt ((-4 : ℝ) ^ 2 + (2 : ℝ) ^ 2) = 2 * Real.sqrt 5 := by
      rw [show (-4 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h20, Nat.factorial_two, Nat.cast_ofNat]
    ring
  have hrhs : (1 + (2 : ℝ)) ^ ‖2 * Complex.I‖ = 9 := by
    rw [hnorm]
    norm_num
  exact ⟨hlhs, hrhs, norm_ascPochhammer_div_factorial_le (2 * Complex.I) 2⟩

/-- Sharpness witness for `Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos`: at the boundary
`u = 0` (`u.re = 0`), `(ascPochhammer ℂ 1).eval 0 = 0`. -/
theorem ascPochhammer_eval_zero_one : (ascPochhammer ℂ 1).eval (0 : ℂ) = 0 := by
  simp

/-- Sharpness witness for `Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos` and
`Hypergeometric.le_norm_ascPochhammer`: at `u = -1`, `(ascPochhammer ℂ 2).eval (-1) = 0`, so the
right-half-plane lower bound `‖u‖ * ((2 - 1)! : ℝ) ≤ ‖(u)_2‖` fails (`1 > 0`). -/
theorem ascPochhammer_eval_neg_one_two :
    (ascPochhammer ℂ 2).eval (-1 : ℂ) = 0 ∧
      ‖(ascPochhammer ℂ 2).eval (-1 : ℂ)‖ < ‖(-1 : ℂ)‖ * (((2 - 1)! : ℕ) : ℝ) := by
  have hz : (ascPochhammer ℂ 2).eval (-1 : ℂ) = 0 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    norm_num
  refine ⟨hz, ?_⟩
  rw [hz, norm_zero, norm_neg, norm_one]
  norm_num

/-- Sharpness witness showing `1 ≤ j` cannot be omitted in `Hypergeometric.le_norm_ascPochhammer`:
for `u = 2` (`0 < u.re`) and `j = 0`, `‖(2)_0‖ = 1 < 2 = u.re * ((0 - 1)! : ℝ)`. -/
theorem not_le_norm_ascPochhammer_zero_index :
    ‖(ascPochhammer ℂ 0).eval (2 : ℂ)‖ < (2 : ℂ).re * (((0 - 1)! : ℕ) : ℝ) := by
  norm_num

/-- Sharpness witness showing the global non-pole condition `∀ m : ℕ, u + m ≠ 0` in
`Hypergeometric.ascPochhammer_eval_eq_Gamma_div` cannot be weakened to `∀ m < n, u + m ≠ 0`:
at `u = -1` and `n = 1`, `u + 0 = -1 ≠ 0`, yet `(ascPochhammer ℂ 1).eval (-1) = -1 ≠ 0 =`
`Complex.Gamma (-1 + 1) / Complex.Gamma (-1)`. -/
theorem ascPochhammer_eval_eq_Gamma_div_pole :
    (∀ m : ℕ, m < 1 → (-1 : ℂ) + (m : ℂ) ≠ 0) ∧
      (ascPochhammer ℂ 1).eval (-1 : ℂ) ≠
        Complex.Gamma ((-1 : ℂ) + 1) / Complex.Gamma (-1 : ℂ) := by
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · have hm0 : m = 0 := Nat.lt_one_iff.mp hm
    subst hm0
    norm_num
  · simp

/-- Sharpness witness showing the `u.re⁻¹` dependence in `max (u.re⁻¹) 1` cannot be dropped from
`Hypergeometric.norm_ascPochhammer_add_div_le`: at `u = 1 / 10`, `v = 1`, `k = 0`, `n = 1`, the
ratio norm equals `10 > 4 = (1 + 1) ^ (1 + ‖(1 : ℂ)‖)`. -/
theorem not_norm_ascPochhammer_add_div_le_without_inv :
    (1 + (1 : ℝ)) ^ (1 + ‖(1 : ℂ)‖) <
      ‖(ascPochhammer ℂ 1).eval ((0 : ℂ) + 1) / (ascPochhammer ℂ 1).eval ((0 : ℂ) + 1 / 10)‖ := by
  norm_num

/-- Concrete non-vacuity witness for `Hypergeometric.exists_conj_pair_triple` on the
conjugation-invariant multiset `{2, 1 + Complex.I, 1 - Complex.I}`. -/
theorem exists_conj_pair_triple_witness :
    ∃ p u : ℝ, ∃ z : ℂ, 0 < p ∧ 0 < u ∧ |z.re| < u ∧ (z.im = 0 ∨ z.re = 0) ∧
      ({(2 : ℂ), 1 + Complex.I, 1 - Complex.I} : Multiset ℂ) =
        {(p : ℂ), (u : ℂ) + z, (u : ℂ) - z} := by
  refine exists_conj_pair_triple (a := 2) (b := 1 + Complex.I) (c := 1 - Complex.I)
    (by norm_num) (by norm_num) (by norm_num) ?_
  have h1 : starRingEnd ℂ (1 + Complex.I) = 1 - Complex.I := by
    simp [map_add, Complex.conj_I, sub_eq_add_neg]
  have h2 : starRingEnd ℂ (1 - Complex.I) = 1 + Complex.I := by
    simp [map_sub, Complex.conj_I, sub_neg_eq_add]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, map_ofNat, h1, h2]
  rw [show ((1 : ℂ) - Complex.I) ::ₘ {(1 : ℂ) + Complex.I} =
      ((1 : ℂ) + Complex.I) ::ₘ {(1 : ℂ) - Complex.I} from Multiset.pair_comm _ _]

end Witnesses

end Hypergeometric

end

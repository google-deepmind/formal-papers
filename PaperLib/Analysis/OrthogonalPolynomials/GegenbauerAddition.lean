/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Topology.Algebra.Polynomial

/-!
# Gegenbauer Addition Formula and Product Formula

Establishes the algebraic parameter-shift identities for `Polynomial.gegenbauerPoly` over any
characteristic-zero field `K`, defines the Gegenbauer addition coefficients
`Polynomial.gegenbauerAdditionCoeff` and associated trigonometric polynomials
`Polynomial.gegenbauerAssocTrig` for `1 / 2 < lam`, and proves Gegenbauer's addition theorem
(in algebraic circle-parameterized, trigonometric, and radical forms), the Gegenbauer product
formula on `[-1, 1]`, and the sharpness counterexample at `lam = 1 / 2`.

## Main declarations

* Parameter-shift identities over any `[Field K] [CharZero K]`:
  `Polynomial.C_add_mul_gegenbauerPoly`, `Polynomial.C_add_mul_gegenbauerPoly_add_two`,
  `Polynomial.add_mul_eval_gegenbauerPoly`, `Polynomial.add_mul_eval_gegenbauerPoly_add_two`,
  `Polynomial.C_add_two_mul_gegenbauerPoly`, `Polynomial.C_add_two_mul_gegenbauerPoly_succ`,
  `Polynomial.add_two_mul_eval_gegenbauerPoly`,
  `Polynomial.add_two_mul_eval_gegenbauerPoly_succ`,
  `Polynomial.one_sub_X_sq_mul_gegenbauerPoly_add_one`,
  `Polynomial.one_sub_sq_mul_eval_gegenbauerPoly_add_one`.
* Addition coefficients and associated trigonometric basis:
  `Polynomial.gegenbauerAdditionCoeff`, `Polynomial.gegenbauerAdditionCoeff_def`,
  `Polynomial.gegenbauerAdditionCoeff_of_lt`, `Polynomial.gegenbauerAdditionCoeff_of_le`,
  `Polynomial.gegenbauerAdditionCoeff_zero_right`, `Polynomial.gegenbauerAdditionCoeff_pos`,
  `Polynomial.gegenbauerAdditionCoeff_nonneg`, `Polynomial.gegenbauerAdditionCoeff_eq_zero_iff`,
  `Polynomial.gegenbauerAssocTrig`, `Polynomial.gegenbauerAssocTrig_def`,
  `Polynomial.gegenbauerAssocTrig_zero`, `Polynomial.gegenbauerAssocTrig_self`,
  `Polynomial.gegenbauerAssocTrig_zero_angle_of_ne_zero`,
  `Polynomial.gegenbauerAssocTrig_neg`, `Polynomial.gegenbauerAssocTrig_pi_sub`.
* Gegenbauer addition theorem and product formula (`1 / 2 < lam`):
  `Polynomial.gegenbauerPoly_eval_mul_add_mul`,
  `Polynomial.gegenbauerPoly_eval_cos_mul_cos_add`,
  `Polynomial.gegenbauerPoly_eval_mul_add_sqrt`,
  `Polynomial.integral_gegenbauerPoly_mul_add_mul`,
  `Polynomial.integral_gegenbauerPoly_cos_mul_cos_add`.
* Sharpness counterexample at `lam = 1 / 2` and concrete witnesses:
  `Polynomial.not_gegenbauer_addition_at_half`,
  `Polynomial.not_exists_gegenbauer_addition_at_half`,
  `Polynomial.gegenbauerAdditionCoeff_one_one_one`,
  `Polynomial.gegenbauerAdditionCoeff_quarter_one_one_neg`.

## References

* Martin Buhmann, Yuan Xu, *Positive definite functions on a regular domain*, arXiv:2204.05696
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Polynomial

section ParameterShifts

variable {K : Type*} [Field K] [CharZero K]

private lemma gegenbauer_core_of_shift (mu : K) (k : ℕ)
    (hA1 : C (((k + 1 : ℕ) : K) + mu) * gegenbauerPoly K mu (k + 1) =
      C mu * (gegenbauerPoly K (mu + 1) (k + 1) -
        if k + 1 < 2 then 0 else gegenbauerPoly K (mu + 1) (k + 1 - 2)))
    (hB0 : C ((k : K) + 2 * mu) * gegenbauerPoly K mu k =
      C (2 * mu) * (gegenbauerPoly K (mu + 1) k -
        if k = 0 then 0 else X * gegenbauerPoly K (mu + 1) (k - 1))) :
    C ((k : K) + 2) * gegenbauerPoly K mu (k + 2) =
      C (2 * mu) * (X * gegenbauerPoly K (mu + 1) (k + 1) - gegenbauerPoly K (mu + 1) k) := by
  have hrec := gegenbauerPoly_recurrence K mu k
  rw [smul_eq_C_mul] at hrec
  have hstep : C (2 * ((k : K) + 1 + mu)) * X * gegenbauerPoly K mu (k + 1) =
      C 2 * X * (C (((k + 1 : ℕ) : K) + mu) * gegenbauerPoly K mu (k + 1)) := by
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]; ring
  rw [hrec, hstep, hA1, hB0]
  rcases k with _ | k'
  · simp only [Nat.zero_add, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
      gegenbauerPoly_zero, map_mul, map_ofNat]; ring
  · simp only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
      show k' + 1 + 1 - 2 = k' by omega, Nat.succ_ne_zero,
      show k' + 1 - 1 = k' by omega, map_mul, map_ofNat]; ring

private lemma gegenbauer_shift_identities_aux (mu : K) (n : ℕ) :
    (C ((n : K) + mu) * gegenbauerPoly K mu n =
      C mu * (gegenbauerPoly K (mu + 1) n -
        if n < 2 then 0 else gegenbauerPoly K (mu + 1) (n - 2))) ∧
    (C ((n : K) + 2 * mu) * gegenbauerPoly K mu n =
      C (2 * mu) * (gegenbauerPoly K (mu + 1) n -
        if n = 0 then 0 else X * gegenbauerPoly K (mu + 1) (n - 1))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => constructor <;> simp
    | 1 =>
      constructor
      · simp only [Nat.cast_one, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
          gegenbauerPoly_one, map_add, map_mul, map_ofNat, map_one]; ring
      · simp only [Nat.cast_one, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, gegenbauerPoly_one,
          gegenbauerPoly_zero, mul_one, map_add, map_mul, map_ofNat, map_one]; ring
    | k + 2 =>
      have hn2 : (C ((k : K) + 2) : K[X]) ≠ 0 := by
        rw [Ne, C_eq_zero]; exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hrec1 := gegenbauerPoly_recurrence K (mu + 1) k
      rw [smul_eq_C_mul] at hrec1
      have hcore := gegenbauer_core_of_shift mu k (ih (k + 1) (by omega)).1 (ih k (by omega)).2
      constructor
      · simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel,
          show ((k + 2 : ℕ) : K) + mu = (k : K) + 2 + mu by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : K) + 2) * (gegenbauerPoly K (mu + 1) (k + 2) -
            gegenbauerPoly K (mu + 1) k) =
            C (2 * ((k : K) + 2 + mu)) * (X * gegenbauerPoly K (mu + 1) (k + 1) -
              gegenbauerPoly K (mu + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        simp only [map_mul, map_add, map_ofNat] at hcore hdiff ⊢
        linear_combination (C (k : K) + 2 + C mu) * hcore - C mu * hdiff
      · simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
          show ((k + 2 : ℕ) : K) + 2 * mu = (k : K) + 2 + 2 * mu by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : K) + 2) * (gegenbauerPoly K (mu + 1) (k + 2) -
            X * gegenbauerPoly K (mu + 1) (k + 1)) =
            C ((k : K) + 2 + 2 * mu) * (X * gegenbauerPoly K (mu + 1) (k + 1) -
              gegenbauerPoly K (mu + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        linear_combination C ((k : K) + 2 + 2 * mu) * hcore - C (2 * mu) * hdiff

private lemma gegenbauer_core_shift_aux (mu : K) (k : ℕ) :
    C ((k : K) + 2) * gegenbauerPoly K mu (k + 2) =
      C (2 * mu) * (X * gegenbauerPoly K (mu + 1) (k + 1) - gegenbauerPoly K (mu + 1) k) :=
  gegenbauer_core_of_shift mu k (gegenbauer_shift_identities_aux mu (k + 1)).1
    (gegenbauer_shift_identities_aux mu k).2

/-- First parameter-shift identity for classical Gegenbauer polynomials over a characteristic-zero
field `K`: `(m + μ) C_m^μ = μ (C_m^{μ + 1} - C_{m - 2}^{μ + 1})` (with the convention
`C_{m - 2}^{μ + 1} = 0` when `m < 2`). -/
theorem C_add_mul_gegenbauerPoly (mu : K) (m : ℕ) :
    C ((m : K) + mu) * gegenbauerPoly K mu m =
      C mu * (gegenbauerPoly K (mu + 1) m -
        if m < 2 then 0 else gegenbauerPoly K (mu + 1) (m - 2)) :=
  (gegenbauer_shift_identities_aux mu m).1

/-- Clean `m + 2` form of the first parameter-shift identity for `gegenbauerPoly`:
`(m + 2 + μ) C_{m + 2}^μ = μ (C_{m + 2}^{μ + 1} - C_m^{μ + 1})`. -/
theorem C_add_mul_gegenbauerPoly_add_two (mu : K) (m : ℕ) :
    C ((m : K) + 2 + mu) * gegenbauerPoly K mu (m + 2) =
      C mu * (gegenbauerPoly K (mu + 1) (m + 2) - gegenbauerPoly K (mu + 1) m) := by
  have h := C_add_mul_gegenbauerPoly mu (m + 2)
  simpa [show ¬(m + 2 < 2) by omega, Nat.cast_add, Nat.cast_ofNat, add_assoc] using h

/-- Pointwise evaluation form of `C_add_mul_gegenbauerPoly`. -/
theorem add_mul_eval_gegenbauerPoly (mu : K) (m : ℕ) (x : K) :
    ((m : K) + mu) * (gegenbauerPoly K mu m).eval x =
      mu * ((gegenbauerPoly K (mu + 1) m).eval x -
        if m < 2 then 0 else (gegenbauerPoly K (mu + 1) (m - 2)).eval x) := by
  have h := congrArg (eval x) (C_add_mul_gegenbauerPoly mu m)
  by_cases hm : m < 2 <;> simpa [hm] using h

/-- Pointwise `m + 2` form of `C_add_mul_gegenbauerPoly_add_two`. -/
theorem add_mul_eval_gegenbauerPoly_add_two (mu : K) (m : ℕ) (x : K) :
    ((m : K) + 2 + mu) * (gegenbauerPoly K mu (m + 2)).eval x =
      mu * ((gegenbauerPoly K (mu + 1) (m + 2)).eval x -
        (gegenbauerPoly K (mu + 1) m).eval x) := by
  have h := congrArg (eval x) (C_add_mul_gegenbauerPoly_add_two mu m)
  simpa [eval_mul, eval_sub, eval_C] using h

/-- Second parameter-shift identity for classical Gegenbauer polynomials over a characteristic-zero
field `K`: `(m + 2μ) C_m^μ = 2μ (C_m^{μ + 1} - X C_{m - 1}^{μ + 1})` (with the convention
`C_{-1}^{μ + 1} = 0` when `m = 0`). -/
theorem C_add_two_mul_gegenbauerPoly (mu : K) (m : ℕ) :
    C ((m : K) + 2 * mu) * gegenbauerPoly K mu m =
      C (2 * mu) * (gegenbauerPoly K (mu + 1) m -
        if m = 0 then 0 else X * gegenbauerPoly K (mu + 1) (m - 1)) :=
  (gegenbauer_shift_identities_aux mu m).2

/-- Clean `m + 1` form of the second parameter-shift identity for `gegenbauerPoly`:
`(m + 1 + 2μ) C_{m + 1}^μ = 2μ (C_{m + 1}^{μ + 1} - X C_m^{μ + 1})`. -/
theorem C_add_two_mul_gegenbauerPoly_succ (mu : K) (m : ℕ) :
    C ((m : K) + 1 + 2 * mu) * gegenbauerPoly K mu (m + 1) =
      C (2 * mu) * (gegenbauerPoly K (mu + 1) (m + 1) - X * gegenbauerPoly K (mu + 1) m) := by
  have h := C_add_two_mul_gegenbauerPoly mu (m + 1)
  simpa [Nat.succ_ne_zero, Nat.cast_add, Nat.cast_one, add_assoc] using h

/-- Pointwise evaluation form of `C_add_two_mul_gegenbauerPoly`. -/
theorem add_two_mul_eval_gegenbauerPoly (mu : K) (m : ℕ) (x : K) :
    ((m : K) + 2 * mu) * (gegenbauerPoly K mu m).eval x =
      2 * mu * ((gegenbauerPoly K (mu + 1) m).eval x -
        if m = 0 then 0 else x * (gegenbauerPoly K (mu + 1) (m - 1)).eval x) := by
  have h := congrArg (eval x) (C_add_two_mul_gegenbauerPoly mu m)
  by_cases hm : m = 0
  · simp [hm]
  · simpa [hm] using h

/-- Pointwise `m + 1` form of `C_add_two_mul_gegenbauerPoly_succ`. -/
theorem add_two_mul_eval_gegenbauerPoly_succ (mu : K) (m : ℕ) (x : K) :
    ((m : K) + 1 + 2 * mu) * (gegenbauerPoly K mu (m + 1)).eval x =
      2 * mu * ((gegenbauerPoly K (mu + 1) (m + 1)).eval x -
        x * (gegenbauerPoly K (mu + 1) m).eval x) := by
  have h := congrArg (eval x) (C_add_two_mul_gegenbauerPoly_succ mu m)
  simpa [eval_mul, eval_sub, eval_C, eval_X] using h

/-- Downward `(1 - X^2)` parameter-shift identity for classical Gegenbauer polynomials over any
characteristic-zero field `K`:
`4μ(m + 1 + μ)(1 - X^2) C_m^{μ + 1} = (m + 2μ)(m + 2μ + 1) C_m^μ - (m + 1)(m + 2) C_{m + 2}^μ`. -/
theorem one_sub_X_sq_mul_gegenbauerPoly_add_one (mu : K) (m : ℕ) :
    C (4 * mu * ((m : K) + 1 + mu)) * (1 - X ^ 2) * gegenbauerPoly K (mu + 1) m =
      C (((m : K) + 2 * mu) * ((m : K) + 2 * mu + 1)) * gegenbauerPoly K mu m -
        C (((m : K) + 1) * ((m : K) + 2)) * gegenbauerPoly K mu (m + 2) := by
  have hcore := gegenbauer_core_shift_aux mu m
  have hsucc := C_add_two_mul_gegenbauerPoly_succ mu m
  have hrec := gegenbauerPoly_recurrence K mu m
  rw [smul_eq_C_mul] at hrec
  simp only [map_mul, map_add, map_ofNat, map_one] at hcore hsucc hrec ⊢
  have hX : 2 * C mu * (1 - X ^ 2) * gegenbauerPoly K (mu + 1) m =
      (C (m : K) + 1 + 2 * C mu) * X * gegenbauerPoly K mu (m + 1) -
        (C (m : K) + 2) * gegenbauerPoly K mu (m + 2) := by
    linear_combination hcore - X * hsucc
  linear_combination 2 * (C (m : K) + 1 + C mu) * hX -
    (C (m : K) + 1 + 2 * C mu) * hrec

/-- Pointwise evaluation form of `one_sub_X_sq_mul_gegenbauerPoly_add_one`. -/
theorem one_sub_sq_mul_eval_gegenbauerPoly_add_one (mu : K) (m : ℕ) (x : K) :
    4 * mu * ((m : K) + 1 + mu) * (1 - x ^ 2) * (gegenbauerPoly K (mu + 1) m).eval x =
      ((m : K) + 2 * mu) * ((m : K) + 2 * mu + 1) * (gegenbauerPoly K mu m).eval x -
        ((m : K) + 1) * ((m : K) + 2) * (gegenbauerPoly K mu (m + 2)).eval x := by
  have h := congrArg (eval x) (one_sub_X_sq_mul_gegenbauerPoly_add_one mu m)
  simpa [eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one] using h

end ParameterShifts

section AdditionCoeffAndAssocTrig

/-- Coefficients in Gegenbauer's addition formula for `C_n^λ` (`1 / 2 < λ`), defined to vanish for
`n < k` and given for `k ≤ n` by
`(n - k)! * 4^k * ((λ)_k)^2 * (2λ - 1 + 2k) / ((2λ)_{n + k} * (2λ - 1))`. -/
def gegenbauerAdditionCoeff (lam : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    ((n - k)! : ℝ) * (4 : ℝ) ^ k * ((ascPochhammer ℝ k).eval lam) ^ 2 *
        (2 * lam - 1 + 2 * (k : ℝ)) /
      ((ascPochhammer ℝ (n + k)).eval (2 * lam) * (2 * lam - 1))
  else 0

/-- Definitional expansion of `Polynomial.gegenbauerAdditionCoeff`. -/
theorem gegenbauerAdditionCoeff_def (lam : ℝ) (n k : ℕ) :
    gegenbauerAdditionCoeff lam n k =
      if k ≤ n then
        ((n - k)! : ℝ) * (4 : ℝ) ^ k * ((ascPochhammer ℝ k).eval lam) ^ 2 *
            (2 * lam - 1 + 2 * (k : ℝ)) /
          ((ascPochhammer ℝ (n + k)).eval (2 * lam) * (2 * lam - 1))
      else 0 := rfl

/-- Vanishing of `gegenbauerAdditionCoeff lam n k` above the diagonal (`n < k`). -/
@[simp, grind =]
theorem gegenbauerAdditionCoeff_of_lt (lam : ℝ) {n k : ℕ} (hkn : n < k) :
    gegenbauerAdditionCoeff lam n k = 0 := by
  rw [gegenbauerAdditionCoeff_def]; simp [not_le.mpr hkn]

/-- Closed-form expression for `gegenbauerAdditionCoeff lam n k` when `k ≤ n`. -/
theorem gegenbauerAdditionCoeff_of_le (lam : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    gegenbauerAdditionCoeff lam n k =
      ((n - k)! : ℝ) * (4 : ℝ) ^ k * ((ascPochhammer ℝ k).eval lam) ^ 2 *
          (2 * lam - 1 + 2 * (k : ℝ)) /
        ((ascPochhammer ℝ (n + k)).eval (2 * lam) * (2 * lam - 1)) := by
  rw [gegenbauerAdditionCoeff_def]; simp [hkn]

/-- Bottom (`k = 0`) addition coefficient `gegenbauerAdditionCoeff lam n 0 = (C_n^λ(1))⁻¹` for
`1 / 2 < lam`. -/
theorem gegenbauerAdditionCoeff_zero_right {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ) :
    gegenbauerAdditionCoeff lam n 0 = ((gegenbauerPoly ℝ lam n).eval 1)⁻¹ := by
  rw [gegenbauerAdditionCoeff_of_le lam (Nat.zero_le n)]
  have h1 : (n ! : ℝ) * Ring.choose ((n : ℝ) + 2 * lam - 1) n =
      (ascPochhammer ℝ n).eval (2 * lam) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (2 * lam) n
    rw [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      add_comm (2 * lam) (n : ℝ)] at h
    exact h
  have hpoch_ne : (ascPochhammer ℝ n).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos n (2 * lam) (by linarith)).ne'
  have h2l_ne : 2 * lam - 1 ≠ 0 := by linarith
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eval_one_gegenbauerPoly]
  simp only [Nat.sub_zero, pow_zero, mul_one, ascPochhammer_zero, eval_one, one_pow,
    Nat.cast_zero, mul_zero, add_zero]
  have hchoose : Ring.choose ((n : ℝ) + 2 * lam - 1) n =
      (ascPochhammer ℝ n).eval (2 * lam) / (n ! : ℝ) :=
    (eq_div_iff hn_ne).mpr (by linear_combination h1)
  rw [hchoose, inv_div]
  field_simp [hpoch_ne, h2l_ne, hn_ne]

/-- Strict positivity of `gegenbauerAdditionCoeff lam n k` for `1 / 2 < lam` and `k ≤ n`. -/
theorem gegenbauerAdditionCoeff_pos {lam : ℝ} (hlam : 1 / 2 < lam) {n k : ℕ} (hkn : k ≤ n) :
    0 < gegenbauerAdditionCoeff lam n k := by
  rw [gegenbauerAdditionCoeff_of_le lam hkn]
  have hpoch1 : 0 < (ascPochhammer ℝ k).eval lam := ascPochhammer_pos k lam (by linarith)
  have hpoch2 : 0 < (ascPochhammer ℝ (n + k)).eval (2 * lam) :=
    ascPochhammer_pos (n + k) (2 * lam) (by linarith)
  have hnum : 0 < ((n - k)! : ℝ) * (4 : ℝ) ^ k * ((ascPochhammer ℝ k).eval lam) ^ 2 *
      (2 * lam - 1 + 2 * (k : ℝ)) := by
    refine mul_pos (mul_pos (mul_pos ?_ (by positivity)) (sq_pos_of_pos hpoch1)) ?_
    · exact Nat.cast_pos.mpr (Nat.factorial_pos _)
    · linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden : 0 < (ascPochhammer ℝ (n + k)).eval (2 * lam) * (2 * lam - 1) :=
    mul_pos hpoch2 (by linarith)
  exact div_pos hnum hden

/-- Nonnegativity of `gegenbauerAdditionCoeff lam n k` for all `n, k : ℕ` when `1 / 2 < lam`. -/
theorem gegenbauerAdditionCoeff_nonneg {lam : ℝ} (hlam : 1 / 2 < lam) (n k : ℕ) :
    0 ≤ gegenbauerAdditionCoeff lam n k := by
  by_cases hkn : k ≤ n
  · exact (gegenbauerAdditionCoeff_pos hlam hkn).le
  · rw [gegenbauerAdditionCoeff_of_lt lam (not_le.mp hkn)]

/-- Vanishing characterization of `gegenbauerAdditionCoeff lam n k` for `1 / 2 < lam`. -/
theorem gegenbauerAdditionCoeff_eq_zero_iff {lam : ℝ} (hlam : 1 / 2 < lam) (n k : ℕ) :
    gegenbauerAdditionCoeff lam n k = 0 ↔ n < k := by
  constructor
  · intro h0
    by_contra hle
    exact (gegenbauerAdditionCoeff_pos hlam (not_lt.mp hle)).ne' h0
  · exact gegenbauerAdditionCoeff_of_lt lam

/-- Associated trigonometric Gegenbauer basis function
`Q_{k, n}^λ(θ) = (sin θ)^k C_{n - k}^{λ + k}(cos θ)`. -/
def gegenbauerAssocTrig (lam : ℝ) (n k : ℕ) (θ : ℝ) : ℝ :=
  (Real.sin θ) ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval (Real.cos θ)

/-- Definitional formula for `Polynomial.gegenbauerAssocTrig`. -/
theorem gegenbauerAssocTrig_def (lam : ℝ) (n k : ℕ) (θ : ℝ) :
    gegenbauerAssocTrig lam n k θ =
      (Real.sin θ) ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval (Real.cos θ) := rfl

@[simp, grind =]
theorem gegenbauerAssocTrig_zero (lam : ℝ) (n : ℕ) (θ : ℝ) :
    gegenbauerAssocTrig lam n 0 θ = (gegenbauerPoly ℝ lam n).eval (Real.cos θ) := by
  simp [gegenbauerAssocTrig_def]

@[simp, grind =]
theorem gegenbauerAssocTrig_self (lam : ℝ) (n : ℕ) (θ : ℝ) :
    gegenbauerAssocTrig lam n n θ = (Real.sin θ) ^ n := by
  simp [gegenbauerAssocTrig_def]

@[simp, grind =]
theorem gegenbauerAssocTrig_zero_angle_of_ne_zero (lam : ℝ) (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    gegenbauerAssocTrig lam n k 0 = 0 := by
  simp [gegenbauerAssocTrig_def, zero_pow hk]

/-- Parity under angle negation: `Q_{k, n}^λ(-θ) = (-1)^k Q_{k, n}^λ(θ)`. -/
theorem gegenbauerAssocTrig_neg (lam : ℝ) (n k : ℕ) (θ : ℝ) :
    gegenbauerAssocTrig lam n k (-θ) = (-1 : ℝ) ^ k * gegenbauerAssocTrig lam n k θ := by
  rw [gegenbauerAssocTrig_def, gegenbauerAssocTrig_def, Real.sin_neg, Real.cos_neg,
    neg_eq_neg_one_mul, mul_pow]; ring

/-- Reflection under `θ ↦ π - θ` for `k ≤ n`: `Q_{k, n}^λ(π - θ) = (-1)^{n - k} Q_{k, n}^λ(θ)`. -/
theorem gegenbauerAssocTrig_pi_sub (lam : ℝ) {n k : ℕ} (θ : ℝ) :
    gegenbauerAssocTrig lam n k (Real.pi - θ) =
      (-1 : ℝ) ^ (n - k) * gegenbauerAssocTrig lam n k θ := by
  rw [gegenbauerAssocTrig_def, gegenbauerAssocTrig_def, Real.sin_pi_sub, Real.cos_pi_sub,
    gegenbauerPoly_eval_neg]; ring

end AdditionCoeffAndAssocTrig

section AdditionAndProductFormula

private lemma coeff_succ_same {lam : ℝ} (hlam : 1 / 2 < lam) {n k : ℕ} (hk : k ≤ n) :
    gegenbauerAdditionCoeff lam (n + 1) k =
      ((n : ℝ) + 1 - k) / ((n : ℝ) + k + 2 * lam) * gegenbauerAdditionCoeff lam n k := by
  rw [gegenbauerAdditionCoeff_of_le lam (by omega), gegenbauerAdditionCoeff_of_le lam hk]
  have hfac : (((n + 1 - k)! : ℕ) : ℝ) = ((n : ℝ) + 1 - k) * ((n - k)! : ℝ) := by
    rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub hk]; ring
  have hpoch : (ascPochhammer ℝ (n + 1 + k)).eval (2 * lam) =
      (ascPochhammer ℝ (n + k)).eval (2 * lam) * (2 * lam + ((n + k : ℕ) : ℝ)) := by
    rw [show n + 1 + k = (n + k) + 1 by omega, ascPochhammer_succ_eval]
  have hden1 : (ascPochhammer ℝ (n + k)).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos (n + k) (2 * lam) (by linarith)).ne'
  have hden2 : 2 * lam - 1 ≠ 0 := by linarith
  have hden3 : (n : ℝ) + k + 2 * lam ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  rw [hfac, hpoch, Nat.cast_add]; field_simp [hden1, hden2, hden3]; ring

private lemma coeff_add_two_same {lam : ℝ} (hlam : 1 / 2 < lam) {n k : ℕ} (hk : k ≤ n) :
    gegenbauerAdditionCoeff lam (n + 2) k =
      ((n : ℝ) + 1 - k) * ((n : ℝ) + 2 - k) /
          (((n : ℝ) + k + 2 * lam) * ((n : ℝ) + k + 2 * lam + 1)) *
        gegenbauerAdditionCoeff lam n k := by
  rw [coeff_succ_same hlam (show k ≤ n + 1 by omega), coeff_succ_same hlam hk]
  have h1 : (n : ℝ) + k + 2 * lam ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have h2 : (n : ℝ) + k + 2 * lam + 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  rw [Nat.cast_add, Nat.cast_one]; field_simp [h1, h2]; ring

private lemma coeff_succ_pred {lam : ℝ} (hlam : 1 / 2 < lam) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    gegenbauerAdditionCoeff lam (n + 1) (k - 1) =
      ((n : ℝ) + 1 - k) * ((n : ℝ) + 2 - k) * (2 * lam - 3 + 2 * k) /
          (4 * (lam + k - 1) ^ 2 * (2 * lam - 1 + 2 * k)) *
        gegenbauerAdditionCoeff lam n k := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [gegenbauerAdditionCoeff_of_le lam (by omega), gegenbauerAdditionCoeff_of_le lam hkn]
  have hfac : (((n + 1 - j)! : ℕ) : ℝ) =
      ((n : ℝ) + 2 - (j + 1 : ℕ)) * ((n : ℝ) + 1 - (j + 1 : ℕ)) * ((n - (j + 1))! : ℝ) := by
    rw [show n + 1 - j = (n - (j + 1)) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; rw [Nat.cast_sub hkn]; push_cast; ring
  have hpoch : (ascPochhammer ℝ (j + 1)).eval lam =
      (ascPochhammer ℝ j).eval lam * (lam + j) := ascPochhammer_succ_eval j lam
  have hsum : n + 1 + j = n + (j + 1) := by omega
  have hden1 : (ascPochhammer ℝ (n + (j + 1))).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos (n + (j + 1)) (2 * lam) (by linarith)).ne'
  have hden2 : 2 * lam - 1 ≠ 0 := by linarith
  have hden3 : 2 * lam - 1 + 2 * ((j : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hden4 : lam + ((j : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [hfac, hpoch, hsum, pow_succ]
  set P := (ascPochhammer ℝ (n + (j + 1))).eval (2 * lam)
  push_cast
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden1 hden2)
    (mul_ne_zero (mul_ne_zero (by positivity : 4 * (lam + ((j : ℝ) + 1) - 1) ^ 2 ≠ 0) hden3)
      (mul_ne_zero hden1 hden2))]
  ring

private lemma coeff_succ_succ {lam : ℝ} (hlam : 1 / 2 < lam) {n k : ℕ} (hk : k ≤ n) :
    gegenbauerAdditionCoeff lam (n + 1) (k + 1) =
      4 * (lam + k) ^ 2 * (2 * lam + 1 + 2 * k) /
          (((n : ℝ) + k + 2 * lam) * ((n : ℝ) + k + 2 * lam + 1) * (2 * lam - 1 + 2 * k)) *
        gegenbauerAdditionCoeff lam n k := by
  rw [gegenbauerAdditionCoeff_of_le lam (by omega), gegenbauerAdditionCoeff_of_le lam hk]
  have hpoch1 : (ascPochhammer ℝ (k + 1)).eval lam =
      (ascPochhammer ℝ k).eval lam * (lam + k) := ascPochhammer_succ_eval k lam
  have hpoch2 : (ascPochhammer ℝ (n + 1 + (k + 1))).eval (2 * lam) =
      (ascPochhammer ℝ (n + k)).eval (2 * lam) * (2 * lam + ((n + k : ℕ) : ℝ)) *
        (2 * lam + ((n + k + 1 : ℕ) : ℝ)) := by
    rw [show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]
  have hden1 : (ascPochhammer ℝ (n + k)).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos (n + k) (2 * lam) (by linarith)).ne'
  have hden2 : 2 * lam - 1 ≠ 0 := by linarith
  have hden3 : 2 * lam - 1 + 2 * (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden4 : (n : ℝ) + k + 2 * lam ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have hden5 : (n : ℝ) + k + 2 * lam + 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  rw [show n + 1 - (k + 1) = n - k by omega, pow_succ, hpoch1, hpoch2]
  push_cast
  have hden4' : 2 * lam + ((n : ℝ) + k) ≠ 0 := by linarith
  have hden5' : 2 * lam + ((n : ℝ) + k + 1) ≠ 0 := by linarith
  rw [div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hden1 hden4') hden5') hden2)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hden4 hden5) hden3) (mul_ne_zero hden1 hden2))]
  ring

private lemma coeff_diag_step {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ) :
    gegenbauerAdditionCoeff lam (n + 1) (n + 1) =
      2 * (lam + n) ^ 2 / (((n : ℝ) + lam) * (2 * lam - 1 + 2 * n)) *
        gegenbauerAdditionCoeff lam n n := by
  rw [gegenbauerAdditionCoeff_of_le lam le_rfl, gegenbauerAdditionCoeff_of_le lam le_rfl]
  have hpoch1 : (ascPochhammer ℝ (n + 1)).eval lam =
      (ascPochhammer ℝ n).eval lam * (lam + n) := ascPochhammer_succ_eval n lam
  have hpoch2 : (ascPochhammer ℝ (n + 1 + (n + 1))).eval (2 * lam) =
      (ascPochhammer ℝ (n + n)).eval (2 * lam) * (2 * lam + ((n + n : ℕ) : ℝ)) *
        (2 * lam + ((n + n + 1 : ℕ) : ℝ)) := by
    rw [show n + 1 + (n + 1) = (n + n + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]
  have hden1 : (ascPochhammer ℝ (n + n)).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos (n + n) (2 * lam) (by linarith)).ne'
  have hden2 : 2 * lam - 1 ≠ 0 := by linarith
  have hden3 : 2 * lam - 1 + 2 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden4 : (n : ℝ) + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [pow_succ, hpoch1, hpoch2]
  push_cast
  have hden5 : 2 * lam + ((n : ℝ) + n) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden6 : 2 * lam + ((n : ℝ) + n + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hden1 hden5) hden6) hden2)
    (mul_ne_zero (mul_ne_zero hden4 hden3) (mul_ne_zero hden1 hden2))]
  ring

private lemma coeff_diag_prev {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ) :
    gegenbauerAdditionCoeff lam (n + 1) (n + 1) =
      4 * (lam + n) ^ 2 / (2 * lam - 1 + 2 * n) *
        gegenbauerAdditionCoeff lam (n + 1) n := by
  rw [gegenbauerAdditionCoeff_of_le lam le_rfl,
    gegenbauerAdditionCoeff_of_le lam (Nat.le_succ n)]
  have hpoch1 : (ascPochhammer ℝ (n + 1)).eval lam =
      (ascPochhammer ℝ n).eval lam * (lam + n) := ascPochhammer_succ_eval n lam
  have hpoch2 : (ascPochhammer ℝ (n + 1 + (n + 1))).eval (2 * lam) =
      (ascPochhammer ℝ (n + 1 + n)).eval (2 * lam) * (2 * lam + ((n + 1 + n : ℕ) : ℝ)) := by
    rw [show n + 1 + (n + 1) = (n + 1 + n) + 1 by omega, ascPochhammer_succ_eval]
  have hden1 : (ascPochhammer ℝ (n + 1 + n)).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos (n + 1 + n) (2 * lam) (by linarith)).ne'
  have hden2 : 2 * lam - 1 ≠ 0 := by linarith
  have hden3 : 2 * lam - 1 + 2 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Nat.sub_self, show n + 1 - n = 1 by omega, pow_succ, hpoch1, hpoch2]
  push_cast
  have hden4 : 2 * lam + ((n : ℝ) + 1 + n) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hden1 hden4) hden2)
    (mul_ne_zero hden3 (mul_ne_zero hden1 hden2))]
  ring

private lemma eval_gegenbauerPoly_mul_step (lam : ℝ) (m k : ℕ) (hk : k ≤ m + 1) (z : ℝ) :
    2 * ((m : ℝ) + 1 + lam) * z * (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval z =
      ((m : ℝ) + 2 - k) * (gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval z +
        ((m : ℝ) + 2 * lam + k) *
          (if k ≤ m then (gegenbauerPoly ℝ (lam + k) (m - k)).eval z else 0) := by
  by_cases hkm : k ≤ m
  · simp only [hkm, ↓reduceIte]
    have hrec := eval_gegenbauerPoly_recurrence ℝ (lam + k) (m - k) z
    rw [show m - k + 1 = m + 1 - k by omega, show m - k + 2 = m + 2 - k by omega,
      Nat.cast_sub hkm] at hrec
    linear_combination hrec
  · obtain rfl : k = m + 1 := by omega
    simp only [hkm, ↓reduceIte, Nat.sub_self, gegenbauerPoly_zero, eval_one, mul_one,
      show m + 2 - (m + 1) = 1 by omega, gegenbauerPoly_one, eval_mul, eval_C, eval_X]
    push_cast; ring

private lemma eval_gegenbauerPoly_u_step {lam : ℝ} (hlam : 1 / 2 < lam) (j : ℕ) (u : ℝ) :
    u * (gegenbauerPoly ℝ (lam - 1 / 2) j).eval u =
      ((j : ℝ) + 1) / (2 * lam - 1 + 2 * j) *
          (gegenbauerPoly ℝ (lam - 1 / 2) (j + 1)).eval u +
        if j = 0 then 0
        else ((j : ℝ) + 2 * lam - 2) / (2 * lam - 1 + 2 * j) *
          (gegenbauerPoly ℝ (lam - 1 / 2) (j - 1)).eval u := by
  rcases j with _ | r
  · have hden0 : 2 * lam - 1 ≠ 0 := by linarith
    simp only [Nat.cast_zero, zero_add, mul_zero, add_zero, ↓reduceIte,
      gegenbauerPoly_zero, gegenbauerPoly_one, eval_one, eval_mul, eval_C, eval_X, mul_one]
    field_simp [hden0]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrec := eval_gegenbauerPoly_recurrence ℝ (lam - 1 / 2) r u
    have hden' : 2 * lam - 1 + 2 * ((r : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    push_cast at hrec ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden']
    linear_combination hrec

private lemma mode_vanish_interior {lam : ℝ} (hlam : 1 / 2 < lam) (m k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (Ax Ay Bx By : ℝ) :
    ((m : ℝ) + 2) * gegenbauerAdditionCoeff lam (m + 2) k * (Ax * Ay) +
        ((m : ℝ) + 2 * lam) * gegenbauerAdditionCoeff lam m k * (Bx * By) -
        gegenbauerAdditionCoeff lam (m + 1) k / (2 * ((m : ℝ) + 1 + lam)) *
          (((m : ℝ) + 2 - k) * Ax + ((m : ℝ) + 2 * lam + k) * Bx) *
          (((m : ℝ) + 2 - k) * Ay + ((m : ℝ) + 2 * lam + k) * By) -
        2 * gegenbauerAdditionCoeff lam (m + 1) (k - 1) * k * (lam + k - 1) ^ 2 /
          (((m : ℝ) + 1 + lam) * (2 * lam - 3 + 2 * k)) * (Ax - Bx) * (Ay - By) -
        2 * ((m : ℝ) + 1 + lam) * gegenbauerAdditionCoeff lam (m + 1) (k + 1) *
          ((k : ℝ) + 2 * lam - 1) / (2 * k + 2 * lam + 1) *
          (((m : ℝ) + k + 2 * lam) * ((m : ℝ) + k + 2 * lam + 1) * Bx -
            ((m : ℝ) - k + 1) * ((m : ℝ) - k + 2) * Ax) / (4 * (lam + k) * ((m : ℝ) + 1 + lam)) *
          (((m : ℝ) + k + 2 * lam) * ((m : ℝ) + k + 2 * lam + 1) * By -
            ((m : ℝ) - k + 1) * ((m : ℝ) - k + 2) * Ay) /
            (4 * (lam + k) * ((m : ℝ) + 1 + lam)) = 0 := by
  rw [coeff_add_two_same hlam hkm, coeff_succ_same hlam hkm,
    coeff_succ_pred hlam hk1 hkm, coeff_succ_succ hlam hkm]
  have h1 : (m : ℝ) + 1 + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : (m : ℝ) + k + 2 * lam ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have h3 : (m : ℝ) + k + 2 * lam + 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have h4 : 2 * lam - 3 + 2 * (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have h5 : 2 * lam - 1 + 2 * (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h6 : 2 * (k : ℝ) + 2 * lam + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h7 : lam + (k : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have h8 : lam + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp [h1, h2, h3, h4, h5, h6, h7, h8]; ring

private lemma mode_vanish_zero {lam : ℝ} (hlam : 1 / 2 < lam) (m : ℕ) (Ax Ay Bx By : ℝ) :
    ((m : ℝ) + 2) * gegenbauerAdditionCoeff lam (m + 2) 0 * (Ax * Ay) +
        ((m : ℝ) + 2 * lam) * gegenbauerAdditionCoeff lam m 0 * (Bx * By) -
        gegenbauerAdditionCoeff lam (m + 1) 0 / (2 * ((m : ℝ) + 1 + lam)) *
          (((m : ℝ) + 2) * Ax + ((m : ℝ) + 2 * lam) * Bx) *
          (((m : ℝ) + 2) * Ay + ((m : ℝ) + 2 * lam) * By) -
        2 * ((m : ℝ) + 1 + lam) * gegenbauerAdditionCoeff lam (m + 1) 1 *
          (2 * lam - 1) / (2 * lam + 1) *
          (((m : ℝ) + 2 * lam) * ((m : ℝ) + 2 * lam + 1) * Bx -
            ((m : ℝ) + 1) * ((m : ℝ) + 2) * Ax) / (4 * lam * ((m : ℝ) + 1 + lam)) *
          (((m : ℝ) + 2 * lam) * ((m : ℝ) + 2 * lam + 1) * By -
            ((m : ℝ) + 1) * ((m : ℝ) + 2) * Ay) / (4 * lam * ((m : ℝ) + 1 + lam)) = 0 := by
  have h0_1 := coeff_succ_same hlam (Nat.zero_le m)
  have h0_2 := coeff_add_two_same hlam (Nat.zero_le m)
  have h0_s := coeff_succ_succ hlam (Nat.zero_le m)
  simp only [Nat.cast_zero, sub_zero, add_zero, zero_add, mul_zero] at h0_1 h0_2 h0_s
  rw [h0_1, h0_2, h0_s]
  have h1 : (m : ℝ) + 1 + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : (m : ℝ) + 2 * lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : (m : ℝ) + 2 * lam + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h4 : 2 * lam - 1 ≠ 0 := by linarith
  have h5 : 2 * lam + 1 ≠ 0 := by linarith
  have h6 : lam ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4, h5, h6]; ring

private lemma mode_vanish_succ {lam : ℝ} (hlam : 1 / 2 < lam) (m : ℕ) (Ax Ay : ℝ) :
    ((m : ℝ) + 2) * gegenbauerAdditionCoeff lam (m + 2) (m + 1) * (Ax * Ay) -
        gegenbauerAdditionCoeff lam (m + 1) (m + 1) / (2 * ((m : ℝ) + 1 + lam)) *
          (((m : ℝ) + 2 - (m + 1 : ℕ)) * Ax) * (((m : ℝ) + 2 - (m + 1 : ℕ)) * Ay) -
        2 * gegenbauerAdditionCoeff lam (m + 1) m * (m + 1 : ℕ) * (lam + (m + 1 : ℕ) - 1) ^ 2 /
          (((m : ℝ) + 1 + lam) * (2 * lam - 3 + 2 * (m + 1 : ℕ))) * Ax * Ay = 0 := by
  rw [coeff_succ_same hlam (le_refl (m + 1)), coeff_diag_prev hlam m]
  set D1 := (m : ℝ) + 1 + lam
  set D2 := 2 * lam - 1 + 2 * (m : ℝ)
  have hD1 : D1 ≠ 0 := by dsimp only [D1]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hD2 : D2 ≠ 0 := by dsimp only [D2]; linarith [Nat.cast_nonneg (α := ℝ) m]
  push_cast
  rw [show (m : ℝ) + 1 + (m + 1) + 2 * lam = 2 * D1 by dsimp only [D1]; ring,
    show 2 * lam - 3 + 2 * ((m : ℝ) + 1) = D2 by dsimp only [D2]; ring]
  field_simp [hD1, hD2]; ring

private lemma mode_vanish_add_two {lam : ℝ} (hlam : 1 / 2 < lam) (m : ℕ) (Ax Ay : ℝ) :
    ((m : ℝ) + 2) * gegenbauerAdditionCoeff lam (m + 2) (m + 2) * (Ax * Ay) -
        2 * gegenbauerAdditionCoeff lam (m + 1) (m + 1) * (m + 2 : ℕ) *
          (lam + (m + 2 : ℕ) - 1) ^ 2 /
            (((m : ℝ) + 1 + lam) * (2 * lam - 3 + 2 * (m + 2 : ℕ))) * Ax * Ay = 0 := by
  rw [coeff_diag_step hlam (m + 1)]
  have h1 : ((m + 1 : ℕ) : ℝ) + lam ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : 2 * lam - 1 + 2 * ((m + 1 : ℕ) : ℝ) ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : (m : ℝ) + 1 + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h4 : 2 * lam - 3 + 2 * ((m + 2 : ℕ) : ℝ) ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  push_cast at h1 h2 h4 ⊢
  field_simp [h1, h2, h3, h4]; ring

private lemma gegenbauerAddition_shift_up_eval {lam : ℝ} (hlam : 1 / 2 < lam) (m k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2) (z : ℝ) :
    (gegenbauerPoly ℝ (lam + ↑(k - 1)) (m + 1 - (k - 1))).eval z =
      (lam + k - 1) / ((m : ℝ) + 1 + lam) *
        ((gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval z -
          if k ≤ m then (gegenbauerPoly ℝ (lam + k) (m - k)).eval z else 0) := by
  have hsh := add_mul_eval_gegenbauerPoly (lam + (k - 1 : ℕ)) (m + 2 - k) z
  have hlamk : ((m + 2 - k : ℕ) : ℝ) + (lam + ((k - 1 : ℕ) : ℝ)) = (m : ℝ) + 1 + lam := by
    rw [Nat.cast_sub hk2, Nat.cast_sub hk1]; push_cast; ring
  have hden : (m : ℝ) + 1 + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h_eq1 : lam + ((k - 1 : ℕ) : ℝ) + 1 = lam + k := by
    rw [Nat.cast_sub hk1]; push_cast; ring
  have h_eq2 : lam + ((k - 1 : ℕ) : ℝ) = lam + k - 1 := by
    rw [Nat.cast_sub hk1]; push_cast; ring
  rw [hlamk, h_eq1, h_eq2] at hsh
  rw [show m + 1 - (k - 1) = m + 2 - k by omega, h_eq2]
  split_ifs at hsh with hk_lt <;> by_cases hkm : k ≤ m
  · omega
  · simp only [hkm, ↓reduceIte, sub_zero] at hsh ⊢; field_simp [hden]; linear_combination hsh
  · simp only [hkm, ↓reduceIte]; rw [show m + 2 - k - 2 = m - k by omega] at hsh
    field_simp [hden]; linear_combination hsh
  · omega

private lemma gegenbauerAddition_sum_xy {lam : ℝ} (hlam : 1 / 2 < lam) (m : ℕ)
    (x y s t u : ℝ) :
    2 * ((m : ℝ) + 1 + lam) * (x * y) *
        (∑ k ∈ range (m + 2),
          gegenbauerAdditionCoeff lam (m + 1) k * (s ^ k * t ^ k) *
            (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval x *
            (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval y *
            (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u) =
      ∑ k ∈ range (m + 3),
        (s ^ k * t ^ k) * (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u *
          (gegenbauerAdditionCoeff lam (m + 1) k / (2 * ((m : ℝ) + 1 + lam)) *
            (((m : ℝ) + 2 - k) * (gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval x +
              ((m : ℝ) + 2 * lam + k) *
                (if k ≤ m then (gegenbauerPoly ℝ (lam + k) (m - k)).eval x else 0)) *
            (((m : ℝ) + 2 - k) * (gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval y +
              ((m : ℝ) + 2 * lam + k) *
                (if k ≤ m then (gegenbauerPoly ℝ (lam + k) (m - k)).eval y else 0))) := by
  have hmlam : 2 * ((m : ℝ) + 1 + lam) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [mul_sum]
  conv_rhs => rw [show m + 3 = (m + 2) + 1 by omega, sum_range_succ]
  simp only [gegenbauerAdditionCoeff_of_lt lam (by omega : m + 1 < m + 2),
    zero_div, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk1 : k ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hrx := eval_gegenbauerPoly_mul_step lam m k hk1 x
  have hry := eval_gegenbauerPoly_mul_step lam m k hk1 y
  calc 2 * ((m : ℝ) + 1 + lam) * (x * y) * (gegenbauerAdditionCoeff lam (m + 1) k *
          (s ^ k * t ^ k) * (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval x *
          (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval y *
          (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u)
      = (s ^ k * t ^ k) * (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u *
          (gegenbauerAdditionCoeff lam (m + 1) k / (2 * ((m : ℝ) + 1 + lam)) *
            (2 * ((m : ℝ) + 1 + lam) * x * (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval x) *
            (2 * ((m : ℝ) + 1 + lam) * y * (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval y)) := by
        field_simp [hmlam]
    _ = _ := by rw [hrx, hry]

private lemma gegenbauerAddition_sum_u_up {lam : ℝ} (hlam : 1 / 2 < lam) (m : ℕ)
    (x y s t u : ℝ) :
    (∑ j ∈ range (m + 2),
        2 * ((m : ℝ) + 1 + lam) * gegenbauerAdditionCoeff lam (m + 1) j * ((j : ℝ) + 1) /
          (2 * lam - 1 + 2 * j) * (s ^ (j + 1) * t ^ (j + 1)) *
          (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval x *
          (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval y *
          (gegenbauerPoly ℝ (lam - 1 / 2) (j + 1)).eval u) =
      ∑ k ∈ range (m + 3),
        (s ^ k * t ^ k) * (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u *
          (if k = 0 then 0
          else 2 * gegenbauerAdditionCoeff lam (m + 1) (k - 1) * k * (lam + k - 1) ^ 2 /
              (((m : ℝ) + 1 + lam) * (2 * lam - 3 + 2 * k)) *
            ((gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval x -
              if k ≤ m then (gegenbauerPoly ℝ (lam + k) (m - k)).eval x else 0) *
            ((gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval y -
              if k ≤ m then (gegenbauerPoly ℝ (lam + k) (m - k)).eval y else 0)) := by
  conv_rhs => rw [show m + 3 = (m + 2) + 1 by omega, sum_range_succ']
  simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hx_j := gegenbauerAddition_shift_up_eval hlam m (j + 1) (by omega) (by omega) x
  have hy_j := gegenbauerAddition_shift_up_eval hlam m (j + 1) (by omega) (by omega) y
  simp only [Nat.add_sub_cancel] at hx_j hy_j
  rw [hx_j, hy_j]
  have h1 : (m : ℝ) + 1 + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : 2 * lam - 1 + 2 * (j : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h3 : 2 * lam - 3 + 2 * ((j + 1 : ℕ) : ℝ) ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  push_cast at h3 ⊢; field_simp [h1, h2, h3]; ring

private lemma gegenbauerAddition_sum_u_dn {lam : ℝ} (hlam : 1 / 2 < lam) (m : ℕ)
    {x y s t : ℝ} (hxs : x ^ 2 + s ^ 2 = 1) (hyt : y ^ 2 + t ^ 2 = 1) (u : ℝ) :
    (∑ j ∈ range (m + 2),
        if j = 0 then 0
        else 2 * ((m : ℝ) + 1 + lam) * gegenbauerAdditionCoeff lam (m + 1) j *
          ((j : ℝ) + 2 * lam - 2) / (2 * lam - 1 + 2 * j) * (s ^ (j + 1) * t ^ (j + 1)) *
          (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval x *
          (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval y *
          (gegenbauerPoly ℝ (lam - 1 / 2) (j - 1)).eval u) =
      ∑ k ∈ range (m + 3),
        (s ^ k * t ^ k) * (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u *
          (if k ≤ m then
            2 * ((m : ℝ) + 1 + lam) * gegenbauerAdditionCoeff lam (m + 1) (k + 1) *
              ((k : ℝ) + 2 * lam - 1) / (2 * k + 2 * lam + 1) *
              (((m : ℝ) + k + 2 * lam) * ((m : ℝ) + k + 2 * lam + 1) *
                  (gegenbauerPoly ℝ (lam + k) (m - k)).eval x -
                ((m : ℝ) - k + 1) * ((m : ℝ) - k + 2) *
                  (gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval x) /
                (4 * (lam + k) * ((m : ℝ) + 1 + lam)) *
              (((m : ℝ) + k + 2 * lam) * ((m : ℝ) + k + 2 * lam + 1) *
                  (gegenbauerPoly ℝ (lam + k) (m - k)).eval y -
                ((m : ℝ) - k + 1) * ((m : ℝ) - k + 2) *
                  (gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval y) /
                (4 * (lam + k) * ((m : ℝ) + 1 + lam))
          else 0) := by
  have hs2 : s ^ 2 = 1 - x ^ 2 := by linarith
  have ht2 : t ^ 2 = 1 - y ^ 2 := by linarith
  conv_lhs => rw [show m + 2 = (m + 1) + 1 by omega, sum_range_succ']
  simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  conv_rhs =>
    rw [show m + 3 = (m + 1) + 2 by omega, sum_range_succ, sum_range_succ]
    simp only [show ¬(m + 1 + 1 ≤ m) by omega, show ¬(m + 1 ≤ m) by omega, ↓reduceIte,
      mul_zero, add_zero]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [hkm, ↓reduceIte]
  have hx_dn := one_sub_sq_mul_eval_gegenbauerPoly_add_one (lam + k) (m - k) x
  have hy_dn := one_sub_sq_mul_eval_gegenbauerPoly_add_one (lam + k) (m - k) y
  have hdn_ne : 4 * (lam + k) * ((m : ℝ) + 1 + lam) ≠ 0 := by
    have : (0 : ℝ) < lam + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : (0 : ℝ) < (m : ℝ) + 1 + lam := by linarith [Nat.cast_nonneg (α := ℝ) m]
    positivity
  have hlamk_eq : ((m - k : ℕ) : ℝ) + 1 + (lam + k) = (m : ℝ) + 1 + lam := by
    rw [Nat.cast_sub hkm]; ring
  have h2lamk_eq : ((m - k : ℕ) : ℝ) + 2 * (lam + k) = (m : ℝ) + k + 2 * lam := by
    rw [Nat.cast_sub hkm]; ring
  have hmk1_eq : ((m - k : ℕ) : ℝ) + 1 = (m : ℝ) - k + 1 := by rw [Nat.cast_sub hkm]
  have hmk2_eq : ((m - k : ℕ) : ℝ) + 2 = (m : ℝ) - k + 2 := by rw [Nat.cast_sub hkm]
  rw [hlamk_eq, h2lamk_eq, hmk1_eq, hmk2_eq,
    show lam + k + 1 = lam + ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    show m - k + 2 = m + 2 - k by omega] at hx_dn hy_dn
  have h1x_eq : (1 - x ^ 2) * (gegenbauerPoly ℝ (lam + ↑(k + 1)) (m + 1 - (k + 1))).eval x =
      (((m : ℝ) + k + 2 * lam) * ((m : ℝ) + k + 2 * lam + 1) *
          (gegenbauerPoly ℝ (lam + k) (m - k)).eval x -
        ((m : ℝ) - k + 1) * ((m : ℝ) - k + 2) *
          (gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval x) /
        (4 * (lam + k) * ((m : ℝ) + 1 + lam)) := by
    rw [show m + 1 - (k + 1) = m - k by omega]
    field_simp [hdn_ne]; linear_combination hx_dn
  have h1y_eq : (1 - y ^ 2) * (gegenbauerPoly ℝ (lam + ↑(k + 1)) (m + 1 - (k + 1))).eval y =
      (((m : ℝ) + k + 2 * lam) * ((m : ℝ) + k + 2 * lam + 1) *
          (gegenbauerPoly ℝ (lam + k) (m - k)).eval y -
        ((m : ℝ) - k + 1) * ((m : ℝ) - k + 2) *
          (gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval y) /
        (4 * (lam + k) * ((m : ℝ) + 1 + lam)) := by
    rw [show m + 1 - (k + 1) = m - k by omega]
    field_simp [hdn_ne]; linear_combination hy_dn
  have hst_sq : s ^ (k + 1 + 1) * t ^ (k + 1 + 1) =
      (s ^ k * t ^ k) * ((1 - x ^ 2) * (1 - y ^ 2)) := by
    rw [show k + 1 + 1 = k + 2 by omega, pow_add, pow_add, hs2, ht2]; ring
  have hden_k : 2 * (k : ℝ) + 2 * lam + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc 2 * ((m : ℝ) + 1 + lam) * gegenbauerAdditionCoeff lam (m + 1) (k + 1) *
          (((k + 1 : ℕ) : ℝ) + 2 * lam - 2) / (2 * lam - 1 + 2 * ((k + 1 : ℕ) : ℝ)) *
          (s ^ (k + 1 + 1) * t ^ (k + 1 + 1)) *
          (gegenbauerPoly ℝ (lam + ↑(k + 1)) (m + 1 - (k + 1))).eval x *
          (gegenbauerPoly ℝ (lam + ↑(k + 1)) (m + 1 - (k + 1))).eval y *
          (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u
      = (s ^ k * t ^ k) * (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u *
          (2 * ((m : ℝ) + 1 + lam) * gegenbauerAdditionCoeff lam (m + 1) (k + 1) *
            ((k : ℝ) + 2 * lam - 1) / (2 * k + 2 * lam + 1) *
            ((1 - x ^ 2) * (gegenbauerPoly ℝ (lam + ↑(k + 1)) (m + 1 - (k + 1))).eval x) *
            ((1 - y ^ 2) * (gegenbauerPoly ℝ (lam + ↑(k + 1)) (m + 1 - (k + 1))).eval y)) := by
        rw [hst_sq]; push_cast; ring
    _ = _ := by rw [h1x_eq, h1y_eq]; field_simp [hdn_ne, hden_k]

private lemma gegenbauerAddition_recurrence_step {lam : ℝ} (hlam : 1 / 2 < lam)
    (m : ℕ) {x y s t u : ℝ} (hxs : x ^ 2 + s ^ 2 = 1) (hyt : y ^ 2 + t ^ 2 = 1) :
    let S : ℕ → ℝ := fun n ↦
      ∑ k ∈ range (n + 1),
        gegenbauerAdditionCoeff lam n k *
          (s ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval x) *
          (t ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval y) *
          (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u
    ((m : ℝ) + 2) * S (m + 2) =
      2 * ((m : ℝ) + 1 + lam) * (x * y + s * t * u) * S (m + 1) -
        ((m : ℝ) + 2 * lam) * S m := by
  intro S
  let b := gegenbauerAdditionCoeff lam
  let Cu : ℕ → ℝ := fun k ↦ (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u
  let st : ℕ → ℝ := fun k ↦ s ^ k * t ^ k
  let Ax : ℕ → ℝ := fun k ↦ (gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval x
  let Ay : ℕ → ℝ := fun k ↦ (gegenbauerPoly ℝ (lam + k) (m + 2 - k)).eval y
  let Bx : ℕ → ℝ := fun k ↦ if k ≤ m then (gegenbauerPoly ℝ (lam + k) (m - k)).eval x else 0
  let By : ℕ → ℝ := fun k ↦ if k ≤ m then (gegenbauerPoly ℝ (lam + k) (m - k)).eval y else 0
  have hS_eq : ∀ n, S n = ∑ k ∈ range (n + 1),
      b n k * st k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval x *
        (gegenbauerPoly ℝ (lam + k) (n - k)).eval y * Cu k := fun n ↦
    sum_congr rfl fun k _ ↦ by dsimp only [b, st, Cu]; ring
  have hS_m2 : ((m : ℝ) + 2) * S (m + 2) =
      ∑ k ∈ range (m + 3), st k * Cu k * (((m : ℝ) + 2) * b (m + 2) k * (Ax k * Ay k)) := by
    rw [hS_eq (m + 2), mul_sum]
    exact sum_congr rfl fun k _ ↦ by dsimp only [Ax, Ay]; ring
  have hS_m : ((m : ℝ) + 2 * lam) * S m =
      ∑ k ∈ range (m + 3), st k * Cu k * (((m : ℝ) + 2 * lam) * b m k * (Bx k * By k)) := by
    rw [hS_eq m, mul_sum]
    conv_rhs =>
      rw [show m + 3 = (m + 1) + 2 by omega, sum_range_succ, sum_range_succ]
      dsimp only [Bx, By]
      simp only [show ¬(m + 2 ≤ m) by omega, show ¬(m + 1 ≤ m) by omega, ↓reduceIte,
        mul_zero, add_zero]
    exact sum_congr rfl fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      simp only [hkm, ↓reduceIte]; ring
  have hT_u_split : 2 * ((m : ℝ) + 1 + lam) * (s * t * u) * S (m + 1) =
      (∑ j ∈ range (m + 2),
        2 * ((m : ℝ) + 1 + lam) * b (m + 1) j * ((j : ℝ) + 1) / (2 * lam - 1 + 2 * j) *
          st (j + 1) * (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval x *
          (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval y * Cu (j + 1)) +
      (∑ j ∈ range (m + 2),
        if j = 0 then 0
        else 2 * ((m : ℝ) + 1 + lam) * b (m + 1) j * ((j : ℝ) + 2 * lam - 2) /
          (2 * lam - 1 + 2 * j) * st (j + 1) * (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval x *
          (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval y * Cu (j - 1)) := by
    rw [hS_eq (m + 1), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have hu := eval_gegenbauerPoly_u_step hlam j u
    have hstj : s * t * st j = st (j + 1) := by dsimp only [st]; rw [pow_succ, pow_succ]; ring
    split_ifs with hj0
    · subst hj0; simp only [↓reduceIte, add_zero] at hu
      calc 2 * ((m : ℝ) + 1 + lam) * (s * t * u) *
            (b (m + 1) 0 * st 0 * (gegenbauerPoly ℝ (lam + ((0 : ℕ) : ℝ)) (m + 1 - 0)).eval x *
              (gegenbauerPoly ℝ (lam + ((0 : ℕ) : ℝ)) (m + 1 - 0)).eval y * Cu 0)
          = 2 * ((m : ℝ) + 1 + lam) * b (m + 1) 0 * (s * t * st 0) *
              (gegenbauerPoly ℝ (lam + ((0 : ℕ) : ℝ)) (m + 1 - 0)).eval x *
              (gegenbauerPoly ℝ (lam + ((0 : ℕ) : ℝ)) (m + 1 - 0)).eval y * (u * Cu 0) := by ring
        _ = _ := by rw [hstj]; dsimp only [Cu]; rw [hu]; ring
    · simp only [hj0, ↓reduceIte] at hu
      calc 2 * ((m : ℝ) + 1 + lam) * (s * t * u) *
            (b (m + 1) j * st j * (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval x *
              (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval y * Cu j)
          = 2 * ((m : ℝ) + 1 + lam) * b (m + 1) j * (s * t * st j) *
              (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval x *
              (gegenbauerPoly ℝ (lam + j) (m + 1 - j)).eval y * (u * Cu j) := by ring
        _ = _ := by rw [hstj]; dsimp only [Cu]; rw [hu]; ring
  have hT_u_up := gegenbauerAddition_sum_u_up hlam m x y s t u
  have hT_u_dn := gegenbauerAddition_sum_u_dn hlam m hxs hyt u
  suffices hzero :
      ((m : ℝ) + 2) * S (m + 2) + ((m : ℝ) + 2 * lam) * S m -
        2 * ((m : ℝ) + 1 + lam) * (x * y + s * t * u) * S (m + 1) = 0 by
    linear_combination hzero
  rw [show 2 * ((m : ℝ) + 1 + lam) * (x * y + s * t * u) * S (m + 1) =
    2 * ((m : ℝ) + 1 + lam) * (x * y) *
      (∑ k ∈ range (m + 2), b (m + 1) k * st k *
        (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval x *
        (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval y * Cu k) +
    2 * ((m : ℝ) + 1 + lam) * (s * t * u) * S (m + 1) by rw [← hS_eq (m + 1)]; ring]
  rw [hT_u_split, hT_u_up, hT_u_dn]
  have hT_xy : 2 * ((m : ℝ) + 1 + lam) * (x * y) *
      (∑ k ∈ range (m + 2), b (m + 1) k * st k *
        (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval x *
        (gegenbauerPoly ℝ (lam + k) (m + 1 - k)).eval y * Cu k) =
      ∑ k ∈ range (m + 3), st k * Cu k * (b (m + 1) k / (2 * ((m : ℝ) + 1 + lam)) *
        (((m : ℝ) + 2 - k) * Ax k + ((m : ℝ) + 2 * lam + k) * Bx k) *
        (((m : ℝ) + 2 - k) * Ay k + ((m : ℝ) + 2 * lam + k) * By k)) :=
    gegenbauerAddition_sum_xy hlam m x y s t u
  rw [hT_xy, hS_m2, hS_m]
  simp only [sub_add_eq_sub_sub, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ m + 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rcases eq_or_ne k (m + 2) with rfl | hk_ne2
  · dsimp only [b, Ax, Ay, Bx, By, st, Cu]
    have hm2_sub : (m : ℝ) + 2 - ((m + 2 : ℕ) : ℝ) = 0 := by push_cast; ring
    simp only [show m + 2 ≠ 0 by omega, show ¬(m + 2 ≤ m) by omega, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega, hm2_sub,
      gegenbauerAdditionCoeff_of_lt lam (by omega : m < m + 2),
      gegenbauerAdditionCoeff_of_lt lam (by omega : m + 1 < m + 2),
      zero_mul, add_zero, mul_zero, sub_zero, zero_div]
    set w := s ^ (m + 2) * t ^ (m + 2) * (gegenbauerPoly ℝ (lam - 1 / 2) (m + 2)).eval u
    set ax := (gegenbauerPoly ℝ (lam + ↑(m + 2)) (m + 2 - (m + 2))).eval x
    set ay := (gegenbauerPoly ℝ (lam + ↑(m + 2)) (m + 2 - (m + 2))).eval y
    have hz := mode_vanish_add_two hlam m ax ay
    have hfac : w * ((↑m + 2) * gegenbauerAdditionCoeff lam (m + 2) (m + 2) * (ax * ay)) -
        w * (2 * gegenbauerAdditionCoeff lam (m + 1) (m + 1) * ↑(m + 2) *
          (lam + ↑(m + 2) - 1) ^ 2 / ((↑m + 1 + lam) * (2 * lam - 3 + 2 * ↑(m + 2))) *
          ax * ay) =
        w * ((↑m + 2) * gegenbauerAdditionCoeff lam (m + 2) (m + 2) * (ax * ay) -
          2 * gegenbauerAdditionCoeff lam (m + 1) (m + 1) * ↑(m + 2) *
            (lam + ↑(m + 2) - 1) ^ 2 / ((↑m + 1 + lam) * (2 * lam - 3 + 2 * ↑(m + 2))) *
            ax * ay) := by ring
    rw [hfac, hz, mul_zero]
  rcases eq_or_ne k (m + 1) with rfl | hk_ne1
  · dsimp only [b, Ax, Ay, Bx, By, st, Cu]
    simp only [show m + 1 ≠ 0 by omega, show ¬(m + 1 ≤ m) by omega, ↓reduceIte,
      show m + 1 - 1 = m by omega, gegenbauerAdditionCoeff_of_lt lam (by omega : m < m + 1),
      mul_zero, add_zero, sub_zero]
    set w := s ^ (m + 1) * t ^ (m + 1) * (gegenbauerPoly ℝ (lam - 1 / 2) (m + 1)).eval u
    set ax := (gegenbauerPoly ℝ (lam + ↑(m + 1)) (m + 2 - (m + 1))).eval x
    set ay := (gegenbauerPoly ℝ (lam + ↑(m + 1)) (m + 2 - (m + 1))).eval y
    have hz := mode_vanish_succ hlam m ax ay
    have hfac : w * ((↑m + 2) * gegenbauerAdditionCoeff lam (m + 2) (m + 1) * (ax * ay)) -
        w * (gegenbauerAdditionCoeff lam (m + 1) (m + 1) / (2 * (↑m + 1 + lam)) *
          ((↑m + 2 - ↑(m + 1)) * ax) * ((↑m + 2 - ↑(m + 1)) * ay)) -
        w * (2 * gegenbauerAdditionCoeff lam (m + 1) m * ↑(m + 1) *
          (lam + ↑(m + 1) - 1) ^ 2 / ((↑m + 1 + lam) * (2 * lam - 3 + 2 * ↑(m + 1))) *
          ax * ay) =
        w * ((↑m + 2) * gegenbauerAdditionCoeff lam (m + 2) (m + 1) * (ax * ay) -
          gegenbauerAdditionCoeff lam (m + 1) (m + 1) / (2 * (↑m + 1 + lam)) *
            ((↑m + 2 - ↑(m + 1)) * ax) * ((↑m + 2 - ↑(m + 1)) * ay) -
          2 * gegenbauerAdditionCoeff lam (m + 1) m * ↑(m + 1) * (lam + ↑(m + 1) - 1) ^ 2 /
            ((↑m + 1 + lam) * (2 * lam - 3 + 2 * ↑(m + 1))) * ax * ay) := by ring
    rw [hfac, hz, mul_zero]
  have hkm : k ≤ m := by omega
  rcases eq_or_ne k 0 with rfl | hk0
  · dsimp only [b, Ax, Ay, Bx, By]
    simp only [show (0 : ℕ) ≤ m by omega, ↓reduceIte, Nat.cast_zero, sub_zero, add_zero,
      mul_zero]
    set ax := (gegenbauerPoly ℝ lam (m + 2 - 0)).eval x
    set ay := (gegenbauerPoly ℝ lam (m + 2 - 0)).eval y
    set bx := (gegenbauerPoly ℝ lam (m - 0)).eval x
    set by_ := (gegenbauerPoly ℝ lam (m - 0)).eval y
    have hz := mode_vanish_zero hlam m ax ay bx by_
    linear_combination (st 0 * Cu 0) * hz
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    dsimp only [b, Ax, Ay, Bx, By]
    simp only [hkm, hk0, ↓reduceIte]
    set ax := (gegenbauerPoly ℝ (lam + ↑k) (m + 2 - k)).eval x
    set ay := (gegenbauerPoly ℝ (lam + ↑k) (m + 2 - k)).eval y
    set bx := (gegenbauerPoly ℝ (lam + ↑k) (m - k)).eval x
    set by_ := (gegenbauerPoly ℝ (lam + ↑k) (m - k)).eval y
    have hi := mode_vanish_interior hlam m k hk1 hkm ax ay bx by_
    linear_combination (st k * Cu k) * hi

/-- **Gegenbauer's addition theorem** (algebraic circle-parameterized form): for `1 / 2 < lam`,
`n : ℕ`, and `x y s t u : ℝ` with `x ^ 2 + s ^ 2 = 1` and `y ^ 2 + t ^ 2 = 1`,
`C_n^λ(x y + s t u)` equals
`∑ k ∈ range (n + 1), b_{k, n}^λ s^k C_{n - k}^{λ + k}(x) t^k C_{n - k}^{λ + k}(y)`
times `C_k^{λ - 1/2}(u)`.
-/
theorem gegenbauerPoly_eval_mul_add_mul {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ)
    {x y s t u : ℝ} (hxs : x ^ 2 + s ^ 2 = 1) (hyt : y ^ 2 + t ^ 2 = 1) :
    (gegenbauerPoly ℝ lam n).eval (x * y + s * t * u) =
      ∑ k ∈ Finset.range (n + 1),
        gegenbauerAdditionCoeff lam n k *
          (s ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval x) *
          (t ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval y) *
          (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u := by
  let S : ℕ → ℝ := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      gegenbauerAdditionCoeff lam m k *
        (s ^ k * (gegenbauerPoly ℝ (lam + k) (m - k)).eval x) *
        (t ^ k * (gegenbauerPoly ℝ (lam + k) (m - k)).eval y) *
        (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u
  change (gegenbauerPoly ℝ lam n).eval (x * y + s * t * u) = S n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [gegenbauerPoly_zero, eval_one, S, zero_add, range_one, sum_singleton,
        gegenbauerAdditionCoeff_zero_right hlam, inv_one, pow_zero, Nat.cast_zero, add_zero,
        Nat.sub_zero, one_mul]
    | 1 =>
      simp only [gegenbauerPoly_one, eval_mul, eval_C, eval_X, S, sum_range_succ, range_one,
        sum_singleton, gegenbauerAdditionCoeff_zero_right hlam, Nat.cast_one,
        pow_zero, Nat.cast_zero, add_zero, Nat.sub_zero, one_mul, gegenbauerPoly_zero, eval_one,
        mul_one, pow_one, Nat.sub_self, gegenbauerAdditionCoeff_of_le lam (le_refl 1),
        ascPochhammer_one, eval_X]
      have h2l : 2 * lam ≠ 0 := by linarith
      have h2l1 : 2 * lam + 1 ≠ 0 := by linarith
      have h2lm1 : 2 * lam - 1 ≠ 0 := by linarith
      have hpoch2 : (ascPochhammer ℝ (1 + 1)).eval (2 * lam) = 2 * lam * (2 * lam + 1) := by
        rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; push_cast; ring
      rw [hpoch2]; field_simp [h2l, h2l1, h2lm1]; ring
    | m + 2 =>
      have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hrec := eval_gegenbauerPoly_recurrence ℝ lam m (x * y + s * t * u)
      have hSrec := gegenbauerAddition_recurrence_step hlam m hxs hyt (u := u)
      dsimp only at hSrec
      rw [ih (m + 1) (by omega), ih m (by omega)] at hrec
      apply mul_left_cancel₀ hm2
      linear_combination -hrec - hSrec

/-- **Gegenbauer's addition theorem** (trigonometric form on the sharp domain `1 / 2 < lam`):
for `1 / 2 < lam`, `n : ℕ`, and `θ phi u : ℝ`,
`C_n^λ(cos θ cos phi + u sin θ sin phi)` equals
`∑ k ∈ range (n + 1), b_{k, n}^λ Q_{k, n}^λ(θ) Q_{k, n}^λ(phi) C_k^{λ - 1/2}(u)`. -/
theorem gegenbauerPoly_eval_cos_mul_cos_add {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ)
    (θ phi u : ℝ) :
    (gegenbauerPoly ℝ lam n).eval (Real.cos θ * Real.cos phi + u * Real.sin θ * Real.sin phi) =
      ∑ k ∈ Finset.range (n + 1),
        gegenbauerAdditionCoeff lam n k *
          gegenbauerAssocTrig lam n k θ *
          gegenbauerAssocTrig lam n k phi *
          (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u := by
  have h := gegenbauerPoly_eval_mul_add_mul hlam n (Real.cos_sq_add_sin_sq θ)
    (Real.cos_sq_add_sin_sq phi) (u := u)
  rw [show Real.cos θ * Real.cos phi + Real.sin θ * Real.sin phi * u =
    Real.cos θ * Real.cos phi + u * Real.sin θ * Real.sin phi by ring] at h
  simpa [gegenbauerAssocTrig_def] using h

/-- **Gegenbauer's addition theorem** (radical form on `[-1, 1]`): for `1 / 2 < lam`, `n : ℕ`,
`x, y ∈ [-1, 1]`, and `u : ℝ`, `C_n^λ(x y + √(1 - x^2) √(1 - y^2) u)` equals
`∑ k ∈ range (n + 1), b_{k, n}^λ (1 - x^2)^{k/2} C_{n - k}^{λ + k}(x)`
times `(1 - y^2)^{k/2} C_{n - k}^{λ + k}(y) C_k^{λ - 1/2}(u)`. -/
theorem gegenbauerPoly_eval_mul_add_sqrt {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ)
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (u : ℝ) :
    (gegenbauerPoly ℝ lam n).eval (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * u) =
      ∑ k ∈ Finset.range (n + 1),
        gegenbauerAdditionCoeff lam n k *
          ((Real.sqrt (1 - x ^ 2)) ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval x) *
          ((Real.sqrt (1 - y ^ 2)) ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval y) *
          (gegenbauerPoly ℝ (lam - 1 / 2) k).eval u :=
  gegenbauerPoly_eval_mul_add_mul hlam n
    (by rw [Real.sq_sqrt (by nlinarith [hx.1, hx.2])]; ring)
    (by rw [Real.sq_sqrt (by nlinarith [hy.1, hy.2])]; ring)

private lemma intervalIntegrable_gegenbauerPoly_mul_one_sub_sq {mu : ℝ} (hmu : 0 < mu) (k : ℕ) :
    IntervalIntegrable
      (fun u : ℝ ↦ (gegenbauerPoly ℝ mu k).eval u * (1 - u ^ 2) ^ (mu - 1 / 2))
      volume (-1) 1 := by
  refine (intervalIntegrable_jacobiWeight_mul
    (hα := show -1 < mu - 1 / 2 by linarith) (hβ := show -1 < mu - 1 / 2 by linarith)
    (f := fun u ↦ (gegenbauerPoly ℝ mu k).eval u)
    (gegenbauerPoly ℝ mu k).continuous.continuousOn).congr fun u hu ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
    Real.mul_rpow (sub_nonneg.mpr hu.2) (by linarith [hu.1])]; ring

/-- **Gegenbauer product formula** (circle-parameterized form): for `1 / 2 < lam`, `n : ℕ`, and
`x^2 + s^2 = 1`, `y^2 + t^2 = 1`, `∫ u in (-1 : ℝ)..1, C_n^λ(x y + s t u) (1 - u^2)^{λ - 1}`
equals `(∫ u in (-1 : ℝ)..1, (1 - u^2)^{λ - 1}) * (C_n^λ(x) C_n^λ(y) / C_n^λ(1))`. -/
theorem integral_gegenbauerPoly_mul_add_mul {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ)
    {x y s t : ℝ} (hxs : x ^ 2 + s ^ 2 = 1) (hyt : y ^ 2 + t ^ 2 = 1) :
    ∫ u in (-1 : ℝ)..1,
        (gegenbauerPoly ℝ lam n).eval (x * y + s * t * u) * (1 - u ^ 2) ^ (lam - 1) =
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (lam - 1)) *
        ((gegenbauerPoly ℝ lam n).eval x * (gegenbauerPoly ℝ lam n).eval y /
          (gegenbauerPoly ℝ lam n).eval 1) := by
  have hmu : 0 < lam - 1 / 2 := by linarith
  have hmu_exp : lam - 1 / 2 - 1 / 2 = lam - 1 := by ring
  have h_eq :
      (fun u : ℝ ↦ (gegenbauerPoly ℝ lam n).eval (x * y + s * t * u) * (1 - u ^ 2) ^ (lam - 1)) =
      (fun u : ℝ ↦ ∑ k ∈ range (n + 1),
        (gegenbauerAdditionCoeff lam n k *
          (s ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval x) *
          (t ^ k * (gegenbauerPoly ℝ (lam + k) (n - k)).eval y)) *
        ((gegenbauerPoly ℝ (lam - 1 / 2) k).eval u * (1 - u ^ 2) ^ (lam - 1))) := by
    ext u; rw [gegenbauerPoly_eval_mul_add_mul hlam n hxs hyt, sum_mul]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h_eq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [sum_range_succ']
    have hzero : ∀ r ∈ range n,
        gegenbauerAdditionCoeff lam n (r + 1) *
            (s ^ (r + 1) * (gegenbauerPoly ℝ (lam + ↑(r + 1)) (n - (r + 1))).eval x) *
            (t ^ (r + 1) * (gegenbauerPoly ℝ (lam + ↑(r + 1)) (n - (r + 1))).eval y) *
          ∫ u in (-1 : ℝ)..1,
            (gegenbauerPoly ℝ (lam - 1 / 2) (r + 1)).eval u * (1 - u ^ 2) ^ (lam - 1) = 0 := by
      intro r _
      have hort := integral_gegenbauerPoly_mul_eq_zero hmu (Nat.zero_ne_add_one r)
      simp only [gegenbauerPoly_zero, eval_one, mul_one, hmu_exp] at hort
      have hort' : ∫ u in (-1 : ℝ)..1,
          (gegenbauerPoly ℝ (lam - 1 / 2) (r + 1)).eval u * (1 - u ^ 2) ^ (lam - 1) = 0 := by
        simpa [mul_comm] using hort
      rw [hort', mul_zero]
    rw [sum_eq_zero hzero, zero_add]
    simp only [gegenbauerAdditionCoeff_zero_right hlam, pow_zero, Nat.cast_zero, add_zero,
      Nat.sub_zero, one_mul, gegenbauerPoly_zero, eval_one]
    ring
  · intro k _
    simpa only [← hmu_exp] using
      (intervalIntegrable_gegenbauerPoly_mul_one_sub_sq hmu k).const_mul _

/-- **Gegenbauer product formula** (trigonometric form): for `1 / 2 < lam`, `n : ℕ`, and
`θ phi : ℝ`, `∫ u in (-1 : ℝ)..1, C_n^λ(cos θ cos phi + u sin θ sin phi) (1 - u^2)^{λ - 1}`
equals
`(∫ u in (-1 : ℝ)..1, (1 - u^2)^{λ - 1}) * (C_n^λ(cos θ) C_n^λ(cos phi) / C_n^λ(1))`. -/
theorem integral_gegenbauerPoly_cos_mul_cos_add {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ)
    (θ phi : ℝ) :
    ∫ u in (-1 : ℝ)..1,
        (gegenbauerPoly ℝ lam n).eval (Real.cos θ * Real.cos phi + u * Real.sin θ * Real.sin phi) *
          (1 - u ^ 2) ^ (lam - 1) =
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (lam - 1)) *
        ((gegenbauerPoly ℝ lam n).eval (Real.cos θ) *
          (gegenbauerPoly ℝ lam n).eval (Real.cos phi) /
          (gegenbauerPoly ℝ lam n).eval 1) := by
  have h := integral_gegenbauerPoly_mul_add_mul hlam n (Real.cos_sq_add_sin_sq θ)
    (Real.cos_sq_add_sin_sq phi)
  simpa only [show ∀ u : ℝ, Real.cos θ * Real.cos phi + Real.sin θ * Real.sin phi * u =
    Real.cos θ * Real.cos phi + u * Real.sin θ * Real.sin phi from fun u ↦ by ring] using h

end AdditionAndProductFormula

section WitnessesAndSharpness

/-- Sharpness counterexample at `lam = 1 / 2` showing why `1 / 2 < lam` is required in
Gegenbauer's addition theorem: at `n = 1`, `θ = π / 2`, `phi = π / 2`, `u = 1`, the left-hand
side equals `1` while the expansion vanishes for every coefficient sequence `b : ℕ → ℝ`. -/
theorem not_gegenbauer_addition_at_half :
    (gegenbauerPoly ℝ (1 / 2) 1).eval
        (Real.cos (Real.pi / 2) * Real.cos (Real.pi / 2) +
          (1 : ℝ) * Real.sin (Real.pi / 2) * Real.sin (Real.pi / 2)) = 1 ∧
      ∀ b : ℕ → ℝ,
        ∑ k ∈ Finset.range 2,
          b k * gegenbauerAssocTrig (1 / 2) 1 k (Real.pi / 2) *
            gegenbauerAssocTrig (1 / 2) 1 k (Real.pi / 2) *
            (gegenbauerPoly ℝ (1 / 2 - 1 / 2) k).eval 1 = 0 := by
  constructor
  · simp [Real.cos_pi_div_two, Real.sin_pi_div_two, gegenbauerPoly_one]
  · intro b
    rw [sum_range_succ, range_one, sum_singleton]
    simp [Real.cos_pi_div_two, gegenbauerPoly_one]

/-- Corollary of `not_gegenbauer_addition_at_half`: no sequence `b : ℕ → ℝ` can satisfy the
trigonometric Gegenbauer addition expansion at `lam = 1 / 2`. -/
theorem not_exists_gegenbauer_addition_at_half :
    ¬ ∃ b : ℕ → ℝ, ∀ θ phi u : ℝ,
      (gegenbauerPoly ℝ (1 / 2) 1).eval
          (Real.cos θ * Real.cos phi + u * Real.sin θ * Real.sin phi) =
        ∑ k ∈ Finset.range 2,
          b k * gegenbauerAssocTrig (1 / 2) 1 k θ *
            gegenbauerAssocTrig (1 / 2) 1 k phi *
            (gegenbauerPoly ℝ (1 / 2 - 1 / 2) k).eval u := by
  rintro ⟨b, hb⟩
  have hspec := hb (Real.pi / 2) (Real.pi / 2) 1
  rw [not_gegenbauer_addition_at_half.1, not_gegenbauer_addition_at_half.2 b] at hspec
  exact one_ne_zero hspec

/-- Concrete positive witness for `gegenbauerAdditionCoeff`: at `lam = 1`, `n = 1`, `k = 1`,
`gegenbauerAdditionCoeff 1 1 1 = 2 > 0`. -/
theorem gegenbauerAdditionCoeff_one_one_one :
    gegenbauerAdditionCoeff 1 1 1 = 2 := by
  rw [gegenbauerAdditionCoeff_of_le 1 (le_refl 1), ascPochhammer_one, eval_X,
    show (1 + 1 : ℕ) = 2 by rfl, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
  norm_num

/-- Concrete negative witness below `lam = 1 / 2`: at `lam = 1 / 4`, `n = 1`, `k = 1`,
`gegenbauerAdditionCoeff (1 / 4) 1 1 = -1 < 0`, showing why positivity of the addition
coefficients fails in `0 < lam < 1 / 2`. -/
theorem gegenbauerAdditionCoeff_quarter_one_one_neg :
    gegenbauerAdditionCoeff (1 / 4) 1 1 = -1 := by
  rw [gegenbauerAdditionCoeff_of_le (1 / 4) (le_refl 1), ascPochhammer_one, eval_X,
    show (1 + 1 : ℕ) = 2 by rfl, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
  norm_num

end WitnessesAndSharpness

end Polynomial

end

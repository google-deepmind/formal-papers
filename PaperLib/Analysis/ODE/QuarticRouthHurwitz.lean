/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RouthHurwitz

import PaperLib.Algebra.Polynomial.QuarticResolvent
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quartic Routh–Hurwitz Stability Criterion and `4 × 4` Characteristic Polynomials

This module develops explicit `4 × 4` determinants, order-`2` and order-`3` principal minor sums,
and characteristic polynomials over arbitrary commutative rings, Ferrari-based real quadratic
factorization of monic real quartics, the exact quartic Routh–Hurwitz criterion over `ℝ`, the
`4 × 4` matrix Routh–Hurwitz criteria building on `Matrix.IsHurwitzStable`, and positive and
sharpness witnesses isolating every inequality:

1. **Explicit `4 × 4` determinant, trace, principal minor sums, and charpoly**:
   `Matrix.det_fin_four_quartic_routh_hurwitz`, `Matrix.trace_fin_four`,
   `Matrix.principalMinorSum_two_fin_four`, `Matrix.principalMinorSum_three_fin_four`,
   `Matrix.charpoly_fin_four_eq`, `Matrix.charpoly_fin_four`, `Matrix.eval_charpoly_fin_four`,
   and `Matrix.aeval_charpoly_fin_four` over any commutative ring `R`.
2. **Real quartic quadratic factorization and Routh–Hurwitz criterion**:
   depressed real factorization `Polynomial.exists_depressed_quartic_eq_mul_monic_quadratics_real`,
   general monic real quadratic factorization `Polynomial.exists_quartic_eq_mul_monic_quadratics`,
   the algebraic Hurwitz-minor factorization identity `Polynomial.routhHurwitz_quartic_factor_id`,
   full, Hurwitz-minor, and minimal four-inequality quartic Routh–Hurwitz equivalences
   (`Polynomial.forall_re_neg_of_quartic_iff`, `Polynomial.forall_re_neg_of_quartic_iff_hurwitz`,
   `Polynomial.forall_re_neg_of_quartic_iff_minimal`), `aeval`/`eval` forms, and the purely
   imaginary Hopf boundary lemma `Polynomial.exists_purelyImaginary_root_of_quartic_hopf`.
3. **`4 × 4` matrix Routh–Hurwitz stability criteria**:
   `Matrix.isHurwitzStable_fin_four_iff_of_charpoly`,
   `Matrix.isHurwitzStable_fin_four_of_routhHurwitz`,
   `Matrix.isHurwitzStable_fin_four_iff_charpoly`, `Matrix.isHurwitzStable_fin_four_iff`, and
   `Matrix.isHurwitzStable_fin_four_iff_minimal`.
4. **Non-vacuity and sharpness witnesses**:
   positive witnesses (`-1 : Matrix (Fin 4) (Fin 4) ℝ` and a coupled non-triangular `4 × 4` matrix)
   and sharpness counterexamples isolating the exact Hopf boundary (`a₃ * a₂ * a₁ = a₁ ^ 2 +
   a₃ ^ 2 * a₀`), strict third-Hurwitz-minor violation, zero determinant, and vanishing/negative
   `a₁` and `a₃`.

## Main declarations

* `Matrix.det_fin_four_quartic_routh_hurwitz`, `Matrix.trace_fin_four`,
  `Matrix.principalMinorSum_two_fin_four`, `Matrix.principalMinorSum_three_fin_four`,
  `Matrix.charpoly_fin_four_eq`, `Matrix.charpoly_fin_four`, `Matrix.eval_charpoly_fin_four`,
  `Matrix.aeval_charpoly_fin_four`.
* `Polynomial.exists_depressed_quartic_eq_mul_monic_quadratics_real`,
  `Polynomial.exists_quartic_eq_mul_monic_quadratics`, `Polynomial.routhHurwitz_quartic_factor_id`,
  `Polynomial.forall_re_neg_of_quartic_iff`, `Polynomial.forall_re_neg_of_quartic_iff_hurwitz`,
  `Polynomial.forall_re_neg_of_quartic_iff_minimal`,
  `Polynomial.forall_re_neg_of_aeval_quartic_iff`, `Polynomial.forall_re_neg_of_eval_quartic_iff`,
  `Polynomial.exists_purelyImaginary_root_of_quartic_hopf`.
* `Matrix.isHurwitzStable_fin_four_iff_of_charpoly`,
  `Matrix.isHurwitzStable_fin_four_of_routhHurwitz`,
  `Matrix.isHurwitzStable_fin_four_iff_charpoly`, `Matrix.isHurwitzStable_fin_four_iff`,
  `Matrix.isHurwitzStable_fin_four_iff_minimal`.
* `Matrix.exists_isHurwitzStable_fin_four_witnesses`,
  `Matrix.exists_not_isHurwitzStable_fin_four_sharpness`.

## References

* Benjamín A. Itzá-Ortiz, Raúl Villafuerte-Segura, Eduardo Alvarado-Santos, *Delay-dependent and
  delay-independent stability of Cournot duopoly model with tax evasion and time-delay*,
  arXiv:2103.02719 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Polynomial Set

/-! ### 1. Explicit `4 × 4` Determinant, Principal Minor Sums, and Characteristic Polynomial -/

namespace Matrix

section CharpolyFinFour

variable {R : Type*} [CommRing R]

/-- Laplace row-`0` expansion of the determinant of a `4 × 4` matrix over a commutative ring `R`
into its four `3 × 3` cofactors. -/
theorem det_fin_four_quartic_routh_hurwitz (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
        - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
        + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
        - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
        - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
        - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
        + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hsa10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hsa11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hsa12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hsa20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hsa21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hsa22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hsa30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hsa31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hsa32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hp3 : (-1 : R) ^ ((3 : Fin 4) : ℕ) = -1 := by
    change (-1 : R) ^ 3 = -1
    ring
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove_zero,
    pow_zero, one_mul]
  rw [hs2, hsa10, hsa11, hsa12, hsa20, hsa21, hsa22, hsa30, hsa31, hsa32, hp3]
  ring

/-- Explicit entrywise trace of a `4 × 4` matrix over any commutative ring `R`. -/
theorem trace_fin_four (A : Matrix (Fin 4) (Fin 4) R) :
    A.trace = A 0 0 + A 1 1 + A 2 2 + A 3 3 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, add_assoc]

/-- Explicit entrywise characteristic polynomial of a `4 × 4` matrix over an arbitrary commutative
ring `R` (without requiring `[Nontrivial R]`). -/
theorem charpoly_fin_four_eq (M : Matrix (Fin 4) (Fin 4) R) :
    M.charpoly =
      X ^ 4 - C M.trace * X ^ 3 +
        C ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
          (M 0 0 * M 3 3 - M 0 3 * M 3 0) + (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
          (M 1 1 * M 3 3 - M 1 3 * M 3 1) + (M 2 2 * M 3 3 - M 2 3 * M 3 2)) * X ^ 2 -
        C ((M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2
            + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) +
          (M 0 0 * M 1 1 * M 3 3 - M 0 0 * M 1 3 * M 3 1 - M 0 1 * M 1 0 * M 3 3
            + M 0 1 * M 1 3 * M 3 0 + M 0 3 * M 1 0 * M 3 1 - M 0 3 * M 1 1 * M 3 0) +
          (M 0 0 * M 2 2 * M 3 3 - M 0 0 * M 2 3 * M 3 2 - M 0 2 * M 2 0 * M 3 3
            + M 0 2 * M 2 3 * M 3 0 + M 0 3 * M 2 0 * M 3 2 - M 0 3 * M 2 2 * M 3 0) +
          (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3
            + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1)) * X +
        C M.det := by
  change (M.charmatrix).det = _
  rw [Matrix.det_fin_four_quartic_routh_hurwitz, Matrix.trace_fin_four,
    Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 3),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 3),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 3),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 2),
    map_add, map_sub, map_mul]
  ring

/-- The order-`2` principal minor sum `M.principalMinorSum 2` of a `4 × 4` matrix `M` equals the
sum of the six `2 × 2` principal minors `(0, 1)`, `(0, 2)`, `(0, 3)`, `(1, 2)`, `(1, 3)`, and
`(2, 3)`. -/
theorem principalMinorSum_two_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M.principalMinorSum 2 =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 0 0 * M 3 3 - M 0 3 * M 3 0) + (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
        (M 1 1 * M 3 3 - M 1 3 * M 3 1) + (M 2 2 * M 3 3 - M 2 3 * M 3 2) := by
  have hcoeff := M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 2) (by simp)
  rw [Fintype.card_fin] at hcoeff
  have h2 : M.charpoly.coeff 2 = M.principalMinorSum 2 := by
    simpa only [Nat.reduceSub, neg_one_sq, one_mul] using hcoeff
  rw [← h2, charpoly_fin_four_eq]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    mul_ite, mul_one, mul_zero]
  norm_num

/-- The order-`3` principal minor sum `M.principalMinorSum 3` of a `4 × 4` matrix `M` equals the
sum of the four `3 × 3` principal minors `(0, 1, 2)`, `(0, 1, 3)`, `(0, 2, 3)`, and
`(1, 2, 3)`. -/
theorem principalMinorSum_three_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M.principalMinorSum 3 =
      (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2
        + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) +
      (M 0 0 * M 1 1 * M 3 3 - M 0 0 * M 1 3 * M 3 1 - M 0 1 * M 1 0 * M 3 3
        + M 0 1 * M 1 3 * M 3 0 + M 0 3 * M 1 0 * M 3 1 - M 0 3 * M 1 1 * M 3 0) +
      (M 0 0 * M 2 2 * M 3 3 - M 0 0 * M 2 3 * M 3 2 - M 0 2 * M 2 0 * M 3 3
        + M 0 2 * M 2 3 * M 3 0 + M 0 3 * M 2 0 * M 3 2 - M 0 3 * M 2 2 * M 3 0) +
      (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3
        + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) := by
  have hcoeff := M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 3) (by simp)
  rw [Fintype.card_fin] at hcoeff
  have h1 : M.charpoly.coeff 1 = -M.principalMinorSum 3 := by
    simpa only [Nat.reduceSub, show (-1 : R) ^ 3 = -1 by ring, neg_one_mul] using hcoeff
  have hneg : M.principalMinorSum 3 = -M.charpoly.coeff 1 := by linear_combination h1
  rw [hneg, charpoly_fin_four_eq]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_one, coeff_C,
    mul_ite, mul_one, mul_zero]
  norm_num

/-- **Explicit quartic characteristic polynomial (`Fin 4`)**: over any commutative ring `R`,
`M.charpoly = X ^ 4 - C M.trace * X ^ 3 + C (M.principalMinorSum 2) * X ^ 2 -
C (M.principalMinorSum 3) * X + C M.det`. -/
theorem charpoly_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M.charpoly =
      X ^ 4 - C M.trace * X ^ 3 + C (M.principalMinorSum 2) * X ^ 2 -
        C (M.principalMinorSum 3) * X + C M.det := by
  rw [principalMinorSum_two_fin_four, principalMinorSum_three_fin_four]
  exact charpoly_fin_four_eq M

/-- Evaluation of the characteristic polynomial of a `4 × 4` matrix at `r : R`. -/
theorem eval_charpoly_fin_four (M : Matrix (Fin 4) (Fin 4) R) (r : R) :
    M.charpoly.eval r =
      r ^ 4 - M.trace * r ^ 3 + M.principalMinorSum 2 * r ^ 2 -
        M.principalMinorSum 3 * r + M.det := by
  rw [charpoly_fin_four]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]

/-- Algebra evaluation `aeval z M.charpoly` for a `4 × 4` matrix over an `R`-algebra `S`. -/
theorem aeval_charpoly_fin_four {S : Type*} [CommRing S] [Algebra R S]
    (M : Matrix (Fin 4) (Fin 4) R) (z : S) :
    aeval z M.charpoly =
      z ^ 4 - algebraMap R S M.trace * z ^ 3 +
        algebraMap R S (M.principalMinorSum 2) * z ^ 2 -
        algebraMap R S (M.principalMinorSum 3) * z + algebraMap R S M.det := by
  rw [charpoly_fin_four]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]

end CharpolyFinFour

end Matrix

/-! ### 2. Real Quartic Quadratic Factorization and Quartic Routh–Hurwitz Criterion -/

namespace Polynomial

section QuarticRouthHurwitz

/-- Every depressed monic real quartic `X ^ 4 + C p * X ^ 2 + C q * X + C r` factors over `ℝ[X]`
as `(X ^ 2 + C s * X + C c₀) * (X ^ 2 - C s * X + C d₀)`. -/
theorem exists_depressed_quartic_eq_mul_monic_quadratics_real (p q r : ℝ) :
    ∃ s c₀ d₀ : ℝ,
      X ^ 4 + C p * X ^ 2 + C q * X + C r =
        (X ^ 2 + C s * X + C c₀) * (X ^ 2 - C s * X + C d₀) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hdisc : 0 ≤ p ^ 2 - 4 * r
    · set d : ℝ := Real.sqrt (p ^ 2 - 4 * r)
      have hd : d ^ 2 = p ^ 2 - 4 * r := Real.sq_sqrt hdisc
      set a : ℝ := (p - d) / 2
      set b : ℝ := (p + d) / 2
      have hab : a + b = p := by dsimp [a, b]; ring
      have hr : r = a * b := by
        have hsq : a * b = (p ^ 2 - d ^ 2) / 4 := by dsimp [a, b]; ring
        rw [hsq, hd]; ring
      refine ⟨0, a, b, ?_⟩
      rw [← hab, hr, C_add, C_mul]
      simp only [C_0, zero_mul, add_zero, sub_zero]
      ring
    · have hdisc_neg : p ^ 2 - 4 * r < 0 := not_le.mp hdisc
      have hr_pos : 0 < r := by nlinarith [sq_nonneg p]
      set u : ℝ := Real.sqrt r
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hr_pos
      have hu_sq : u ^ 2 = r := Real.sq_sqrt hr_pos.le
      have hsub_pos : 0 < 2 * u - p := by
        have h4u : (2 * u) ^ 2 = 4 * r := by rw [mul_pow, hu_sq]; ring
        nlinarith [sq_nonneg (2 * u - p), sq_nonneg p]
      set s : ℝ := Real.sqrt (2 * u - p)
      have hs_sq : s ^ 2 = 2 * u - p := Real.sq_sqrt hsub_pos.le
      refine ⟨s, u, u, ?_⟩
      have hp_eq : p = 2 * u - s ^ 2 := by linarith
      rw [hp_eq, ← hu_sq]
      simp only [C_0, zero_mul, add_zero, C_sub, C_mul, C_pow, C_ofNat]
      ring
  · let f : ℝ[X] := (ferrariResolventCubic p q r).toPoly
    have hf0 : f.eval 0 = -q ^ 2 := by
      simp only [f, toPoly_ferrariResolventCubic, eval_sub, eval_add, eval_mul, eval_pow,
        eval_X, eval_C]
      ring
    have hq2_pos : 0 < q ^ 2 := sq_pos_of_ne_zero hq
    set M : ℝ := 1 + |2 * p| + |p ^ 2 - 4 * r| + q ^ 2
    have hM_ge : 1 ≤ M := by
      have ha : 0 ≤ |2 * p| := abs_nonneg _
      have hb : 0 ≤ |p ^ 2 - 4 * r| := abs_nonneg _
      linarith
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
    have hfM : 0 < f.eval M := by
      have heval : f.eval M = M ^ 3 + 2 * p * M ^ 2 + (p ^ 2 - 4 * r) * M - q ^ 2 := by
        simp only [f, toPoly_ferrariResolventCubic, eval_sub, eval_add, eval_mul, eval_pow,
          eval_X, eval_C]
      have h1 : -(|2 * p| * M ^ 2) ≤ 2 * p * M ^ 2 := by
        have := neg_abs_le (2 * p)
        nlinarith [sq_nonneg M]
      have h2 : -(|p ^ 2 - 4 * r| * M ^ 2) ≤ (p ^ 2 - 4 * r) * M := by
        have hM_le : M ≤ M ^ 2 := by nlinarith
        have hle : |p ^ 2 - 4 * r| * M ≤ |p ^ 2 - 4 * r| * M ^ 2 :=
          mul_le_mul_of_nonneg_left hM_le (abs_nonneg _)
        have hneg := neg_abs_le (p ^ 2 - 4 * r)
        nlinarith
      have h3 : q ^ 2 ≤ q ^ 2 * M ^ 2 :=
        le_mul_of_one_le_right hq2_pos.le (by nlinarith : 1 ≤ M ^ 2)
      rw [heval]
      nlinarith [sq_nonneg M]
    have hf_cont : Continuous f.eval := by
      have heq : f.eval = fun y : ℝ ↦ y ^ 3 + 2 * p * y ^ 2 + (p ^ 2 - 4 * r) * y - q ^ 2 := by
        funext y
        simp only [f, toPoly_ferrariResolventCubic, eval_sub, eval_add, eval_mul, eval_pow,
          eval_X, eval_C]
      rw [heq]
      exact (((continuous_pow 3).add (continuous_const.mul (continuous_pow 2))).add
        (continuous_const.mul continuous_id)).sub continuous_const
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f.eval 0) (f.eval M) :=
      ⟨by linarith [hf0], hfM.le⟩
    obtain ⟨y, hyIcc, hy_root⟩ :=
      intermediate_value_Icc hM_pos.le hf_cont.continuousOn h0_mem
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0] at hy_root
      dsimp only at hy_root
      rw [hf0] at hy_root
      linarith
    have hy_pos : 0 < y := lt_of_le_of_ne hyIcc.1 hy_ne.symm
    set s : ℝ := Real.sqrt y
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
    have hs_sq : s ^ 2 = y := Real.sq_sqrt hy_pos.le
    refine ⟨s, (s ^ 3 + p * s - q) / (2 * s), (s ^ 3 + p * s + q) / (2 * s), ?_⟩
    exact depressed_quartic_eq_mul_quadratics_of_ferrari_root hs_pos.ne' (hs_sq ▸ hy_root)

/-- Every monic real quartic `X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀` factors over
`ℝ[X]` as a product of two monic real quadratics `(X ^ 2 + C p₁ * X + C q₁) *
(X ^ 2 + C p₂ * X + C q₂)`. -/
theorem exists_quartic_eq_mul_monic_quadratics (a₃ a₂ a₁ a₀ : ℝ) :
    ∃ p₁ q₁ p₂ q₂ : ℝ,
      X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
        (X ^ 2 + C p₁ * X + C q₁) * (X ^ 2 + C p₂ * X + C q₂) := by
  set p : ℝ := a₂ - 3 * a₃ ^ 2 / 8
  set q : ℝ := a₁ - a₃ * a₂ / 2 + a₃ ^ 3 / 8
  set r : ℝ := a₀ - a₃ * a₁ / 4 + a₃ ^ 2 * a₂ / 16 - 3 * a₃ ^ 4 / 256
  obtain ⟨s, c₀, d₀, hfac⟩ := exists_depressed_quartic_eq_mul_monic_quadratics_real p q r
  set c : ℝ := a₃ / 4
  have hcomp := congrArg (fun P : ℝ[X] ↦ P.comp (X + C c))
    ((monic_quartic_comp_X_sub_C_quarter a₃ a₂ a₁ a₀).trans hfac)
  have hlin : (X - C c).comp (X + C c) = X := by
    simp only [sub_comp, X_comp, C_comp]; ring
  rw [Polynomial.comp_assoc, hlin, Polynomial.comp_X] at hcomp
  refine ⟨2 * c + s, c ^ 2 + s * c + c₀, 2 * c - s, c ^ 2 - s * c + d₀, ?_⟩
  rw [hcomp, mul_comp]
  have h1 : (X ^ 2 + C s * X + C c₀).comp (X + C c) =
      X ^ 2 + C (2 * c + s) * X + C (c ^ 2 + s * c + c₀) := by
    simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, C_add, C_mul, C_pow, C_ofNat]
    ring
  have h2 : (X ^ 2 - C s * X + C d₀).comp (X + C c) =
      X ^ 2 + C (2 * c - s) * X + C (c ^ 2 - s * c + d₀) := by
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, C_comp, C_add, C_sub, C_mul,
      C_pow, C_ofNat]
    ring
  rw [h1, h2]

/-- **Algebraic quartic Hurwitz-minor factorization identity**: over any commutative ring `R`, if
`(X ^ 2 + C p₁ * X + C q₁) * (X ^ 2 + C p₂ * X + C q₂) =
X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀`, then the coefficients and third Hurwitz
minor obey `a₃ * a₂ * a₁ - a₁ ^ 2 - a₃ ^ 2 * a₀ = p₁ * p₂ * ((q₁ - q₂) ^ 2 + a₃ * a₁)`. -/
theorem routhHurwitz_quartic_factor_id {R : Type*} [CommRing R]
    {p₁ q₁ p₂ q₂ a₃ a₂ a₁ a₀ : R}
    (hfac : (X ^ 2 + C p₁ * X + C q₁) * (X ^ 2 + C p₂ * X + C q₂) =
      X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) :
    a₃ = p₁ + p₂ ∧
    a₂ = q₁ + q₂ + p₁ * p₂ ∧
    a₁ = p₁ * q₂ + p₂ * q₁ ∧
    a₀ = q₁ * q₂ ∧
    a₃ * a₂ - a₁ = p₁ * p₂ * (p₁ + p₂) + (p₁ * q₁ + p₂ * q₂) ∧
    a₃ * a₂ * a₁ - a₁ ^ 2 - a₃ ^ 2 * a₀ = p₁ * p₂ * ((q₁ - q₂) ^ 2 + a₃ * a₁) := by
  have hexp :
      (X ^ 2 + C p₁ * X + C q₁) * (X ^ 2 + C p₂ * X + C q₂) =
        X ^ 4 + C (p₁ + p₂) * X ^ 3 + C (q₁ + q₂ + p₁ * p₂) * X ^ 2 +
          C (p₁ * q₂ + p₂ * q₁) * X + C (q₁ * q₂) := by
    simp only [C_add, C_mul]
    ring
  rw [hexp] at hfac
  have ha₃ : a₃ = p₁ + p₂ := by
    have hc := congrArg (fun P : R[X] ↦ P.coeff 3) hfac.symm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one,
      mul_zero] at hc
    norm_num at hc
    exact hc
  have ha₂ : a₂ = q₁ + q₂ + p₁ * p₂ := by
    have hc := congrArg (fun P : R[X] ↦ P.coeff 2) hfac.symm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one,
      mul_zero] at hc
    norm_num at hc
    exact hc
  have ha₁ : a₁ = p₁ * q₂ + p₂ * q₁ := by
    have hc := congrArg (fun P : R[X] ↦ P.coeff 1) hfac.symm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one,
      mul_zero] at hc
    norm_num at hc
    exact hc
  have ha₀ : a₀ = q₁ * q₂ := by
    have hc := congrArg (fun P : R[X] ↦ P.coeff 0) hfac.symm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one,
      mul_zero] at hc
    norm_num at hc
    exact hc
  refine ⟨ha₃, ha₂, ha₁, ha₀, ?_, ?_⟩
  · rw [ha₃, ha₂, ha₁]; ring
  · rw [ha₃, ha₂, ha₁, ha₀]; ring

private lemma aeval_quartic_eq_of_factor {p₁ q₁ p₂ q₂ a₃ a₂ a₁ a₀ : ℝ}
    (hfac : (X ^ 2 + C p₁ * X + C q₁) * (X ^ 2 + C p₂ * X + C q₂) =
      X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) (z : ℂ) :
    z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) =
      (z ^ 2 + (p₁ : ℂ) * z + (q₁ : ℂ)) * (z ^ 2 + (p₂ : ℂ) * z + (q₂ : ℂ)) := by
  have h := congrArg (aeval z) hfac.symm
  simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] using h

/-- **Minimal quartic Routh–Hurwitz criterion**: every complex root `z` of the real monic quartic
`z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0` has strictly negative real part if and only
if `0 < a₃`, `0 < a₁`, `0 < a₀`, and `a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁`. -/
theorem forall_re_neg_of_quartic_iff_minimal (a₃ a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 →
        z.re < 0) ↔
      0 < a₃ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  obtain ⟨p₁, q₁, p₂, q₂, hfac⟩ := exists_quartic_eq_mul_monic_quadratics a₃ a₂ a₁ a₀
  have hfac' := hfac.symm
  obtain ⟨ha₃, ha₂, ha₁, ha₀, _, hH₃⟩ := routhHurwitz_quartic_factor_id hfac'
  constructor
  · intro hall
    have hq₁ : ∀ μ : ℂ, μ ^ 2 + (p₁ : ℂ) * μ + (q₁ : ℂ) = 0 → μ.re < 0 := fun μ hμ ↦
      hall μ (by rw [aeval_quartic_eq_of_factor hfac', hμ, zero_mul])
    have hq₂ : ∀ μ : ℂ, μ ^ 2 + (p₂ : ℂ) * μ + (q₂ : ℂ) = 0 → μ.re < 0 := fun μ hμ ↦
      hall μ (by rw [aeval_quartic_eq_of_factor hfac', hμ, mul_zero])
    obtain ⟨hp₁, hq₁_pos⟩ := (ODE.forall_re_neg_of_quadratic_iff p₁ q₁).mp hq₁
    obtain ⟨hp₂, hq₂_pos⟩ := (ODE.forall_re_neg_of_quadratic_iff p₂ q₂).mp hq₂
    have ha₃_pos : 0 < a₃ := by rw [ha₃]; linarith
    have ha₁_pos : 0 < a₁ := by rw [ha₁]; nlinarith
    have ha₀_pos : 0 < a₀ := by rw [ha₀]; exact mul_pos hq₁_pos hq₂_pos
    have hpos_rhs : 0 < p₁ * p₂ * ((q₁ - q₂) ^ 2 + a₃ * a₁) := by
      have hprod : 0 < p₁ * p₂ := mul_pos hp₁ hp₂
      have hinner : 0 < (q₁ - q₂) ^ 2 + a₃ * a₁ := by nlinarith [sq_nonneg (q₁ - q₂)]
      exact mul_pos hprod hinner
    exact ⟨ha₃_pos, ha₁_pos, ha₀_pos, by linarith [hH₃]⟩
  · rintro ⟨ha₃_pos, ha₁_pos, ha₀_pos, hH⟩ z hz
    have hpos_rhs : 0 < p₁ * p₂ * ((q₁ - q₂) ^ 2 + a₃ * a₁) := by linarith [hH₃]
    have hinner_pos : 0 < (q₁ - q₂) ^ 2 + a₃ * a₁ := by nlinarith [sq_nonneg (q₁ - q₂)]
    have hp_prod : 0 < p₁ * p₂ := by nlinarith
    have hp₁ : 0 < p₁ := by nlinarith
    have hp₂ : 0 < p₂ := by nlinarith
    have hq_prod : 0 < q₁ * q₂ := by rwa [← ha₀]
    have hq₁ : 0 < q₁ := by
      by_contra h
      push Not at h
      have hq₁_neg : q₁ < 0 :=
        lt_of_le_of_ne h fun h0 ↦ by rw [h0, zero_mul] at hq_prod; exact lt_irrefl 0 hq_prod
      have hq₂_neg : q₂ < 0 := by nlinarith
      have : a₁ < 0 := by rw [ha₁]; nlinarith
      linarith
    have hq₂ : 0 < q₂ := by nlinarith
    rw [aeval_quartic_eq_of_factor hfac', mul_eq_zero] at hz
    rcases hz with hz₁ | hz₂
    · exact (ODE.forall_re_neg_of_quadratic_iff p₁ q₁).mpr ⟨hp₁, hq₁⟩ z hz₁
    · exact (ODE.forall_re_neg_of_quadratic_iff p₂ q₂).mpr ⟨hp₂, hq₂⟩ z hz₂

/-- **Quartic Routh–Hurwitz criterion (full coefficient form)**: every complex root `z` of
`z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0` has strictly negative real part if and only
if all coefficients `a₃, a₂, a₁, a₀` are positive, `a₁ < a₃ * a₂`, and
`a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁`. -/
theorem forall_re_neg_of_quartic_iff (a₃ a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 →
        z.re < 0) ↔
      0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₁ < a₃ * a₂ ∧ a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  rw [forall_re_neg_of_quartic_iff_minimal]
  refine ⟨fun ⟨h₃, h₁, h₀, hH⟩ ↦ ?_, fun ⟨h₃, _, h₁, h₀, _, hH⟩ ↦ ⟨h₃, h₁, h₀, hH⟩⟩
  have h₂ : 0 < a₂ := by
    by_contra ha₂
    push Not at ha₂
    have hnonpos : a₃ * a₂ * a₁ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h₃.le ha₂) h₁.le
    linarith [sq_nonneg a₁, mul_nonneg (sq_nonneg a₃) h₀.le]
  have h₁₂ : a₁ < a₃ * a₂ := by
    have hsq : a₁ ^ 2 < a₃ * a₂ * a₁ := by nlinarith [sq_nonneg a₃]
    nlinarith
  exact ⟨h₃, h₂, h₁, h₀, h₁₂, hH⟩

/-- **Quartic Routh–Hurwitz criterion (Hurwitz-minor form)**: every complex root `z` of
`z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0` has strictly negative real part if and only
if `0 < a₃`, `0 < a₁`, `0 < a₀`, `0 < a₃ * a₂ - a₁`, and
`0 < a₃ * a₂ * a₁ - a₁ ^ 2 - a₃ ^ 2 * a₀`. -/
theorem forall_re_neg_of_quartic_iff_hurwitz (a₃ a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 →
        z.re < 0) ↔
      0 < a₃ ∧ 0 < a₁ ∧ 0 < a₀ ∧ 0 < a₃ * a₂ - a₁ ∧
        0 < a₃ * a₂ * a₁ - a₁ ^ 2 - a₃ ^ 2 * a₀ := by
  rw [forall_re_neg_of_quartic_iff]
  exact ⟨fun ⟨h₃, _, h₁, h₀, h₁₂, hH⟩ ↦ ⟨h₃, h₁, h₀, sub_pos.mpr h₁₂, by linarith⟩,
    fun ⟨h₃, h₁, h₀, h₁₂, hH⟩ ↦
      ⟨h₃, by nlinarith, h₁, h₀, sub_pos.mp h₁₂, by linarith⟩⟩

/-- Quartic Routh–Hurwitz criterion stated via `Polynomial.aeval` on a real quartic. -/
theorem forall_re_neg_of_aeval_quartic_iff (a₃ a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ, aeval z (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) = 0 →
        z.re < 0) ↔
      0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₁ < a₃ * a₂ ∧ a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  have heq : ∀ z : ℂ,
      aeval z (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) =
        z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := fun z ↦ by
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  simpa only [heq] using forall_re_neg_of_quartic_iff a₃ a₂ a₁ a₀

/-- Quartic Routh–Hurwitz criterion stated via `Polynomial.eval` over `ℂ`. -/
theorem forall_re_neg_of_eval_quartic_iff (a₃ a₂ a₁ a₀ : ℝ) :
    (∀ z : ℂ,
        (X ^ 4 + C (a₃ : ℂ) * X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ)).eval z =
          0 → z.re < 0) ↔
      0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₁ < a₃ * a₂ ∧ a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  have heq : ∀ z : ℂ,
      (X ^ 4 + C (a₃ : ℂ) * X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ)).eval z =
        z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := fun z ↦ by
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  simpa only [heq] using forall_re_neg_of_quartic_iff a₃ a₂ a₁ a₀

/-- **Hopf boundary purely imaginary root for a quartic**: when `0 < a₃`, `0 < a₁`, and the third
Hurwitz minor vanishes (`a₃ * a₂ * a₁ = a₁ ^ 2 + a₃ ^ 2 * a₀`), the quartic
`z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀` has the purely imaginary root `z = i * √(a₁ / a₃)`
with `z.re = 0` and `0 < z.im`. -/
theorem exists_purelyImaginary_root_of_quartic_hopf {a₃ a₂ a₁ a₀ : ℝ} (ha₃ : 0 < a₃)
    (ha₁ : 0 < a₁) (hhopf : a₃ * a₂ * a₁ = a₁ ^ 2 + a₃ ^ 2 * a₀) :
    ∃ z : ℂ, z.re = 0 ∧ 0 < z.im ∧
      z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 := by
  set ω : ℝ := Real.sqrt (a₁ / a₃)
  have hdiv_pos : 0 < a₁ / a₃ := div_pos ha₁ ha₃
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hdiv_pos
  have hω_sq : ω ^ 2 = a₁ / a₃ := Real.sq_sqrt hdiv_pos.le
  have hω_four : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
  have hre : ω ^ 4 - a₂ * ω ^ 2 + a₀ = 0 := by
    rw [hω_four, hω_sq]
    field_simp [ha₃.ne']
    linear_combination -hhopf
  have him : -a₃ * ω ^ 2 + a₁ = 0 := by
    rw [hω_sq]
    field_simp [ha₃.ne']
    ring
  let z : ℂ := (ω : ℂ) * Complex.I
  have hz_re : z.re = 0 := by simp [z]
  have hz_im : z.im = ω := by simp [z]
  refine ⟨z, hz_re, hz_im ▸ hω_pos, ?_⟩
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc
      (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc
      (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; ring
  calc
    z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ)
        = (ω : ℂ) ^ 4 * Complex.I ^ 4 + (a₃ : ℂ) * ((ω : ℂ) ^ 3 * Complex.I ^ 3) +
            (a₂ : ℂ) * ((ω : ℂ) ^ 2 * Complex.I ^ 2) + (a₁ : ℂ) * ((ω : ℂ) * Complex.I) +
            (a₀ : ℂ) := by dsimp [z]; ring
    _ = ((ω ^ 4 - a₂ * ω ^ 2 + a₀ : ℝ) : ℂ) +
          ((((-a₃ * ω ^ 2 + a₁) * ω : ℝ) : ℂ)) * Complex.I := by
        rw [hI4, hI3, hI2]
        push_cast
        ring
    _ = 0 := by rw [hre, him]; simp

end QuarticRouthHurwitz

end Polynomial

/-! ### 3. `4 × 4` Matrix Routh–Hurwitz Stability Criteria (`Matrix`) -/

namespace Matrix

section MatrixQuarticHurwitz

/-- **`4 × 4` matrix Routh–Hurwitz criterion from an explicit charpoly**: if
`M.charpoly = X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀`, then `M` is Hurwitz
stable if and only if `0 < a₃`, `0 < a₂`, `0 < a₁`, `0 < a₀`, `a₁ < a₃ * a₂`, and
`a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁`. -/
theorem isHurwitzStable_fin_four_iff_of_charpoly {M : Matrix (Fin 4) (Fin 4) ℝ}
    {a₃ a₂ a₁ a₀ : ℝ}
    (hchar : M.charpoly = X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) :
    M.IsHurwitzStable ↔
      0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₁ < a₃ * a₂ ∧ a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  rw [isHurwitzStable_iff, hchar, Polynomial.forall_re_neg_of_aeval_quartic_iff]

/-- Implication form of the `4 × 4` Routh–Hurwitz criterion given an explicit monic quartic
characteristic polynomial `M.charpoly = X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀`. -/
theorem isHurwitzStable_fin_four_of_routhHurwitz {M : Matrix (Fin 4) (Fin 4) ℝ}
    {a₃ a₂ a₁ a₀ : ℝ}
    (hchar : M.charpoly = X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀)
    (ha₃ : 0 < a₃) (ha₁ : 0 < a₁) (ha₀ : 0 < a₀) (hH₃ : a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁) :
    M.IsHurwitzStable := by
  rw [isHurwitzStable_iff, hchar]
  intro z hz
  have heq : z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 := by
    simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] using hz
  exact (Polynomial.forall_re_neg_of_quartic_iff_minimal a₃ a₂ a₁ a₀).mpr
    ⟨ha₃, ha₁, ha₀, hH₃⟩ z heq

/-- **`4 × 4` matrix Routh–Hurwitz criterion (charpoly-coefficient form)**: `M` is Hurwitz stable
if and only if `a₃ = -M.trace > 0`, `a₂ = M.principalMinorSum 2 > 0`,
`a₁ = -M.principalMinorSum 3 > 0`, `a₀ = M.det > 0`, `a₁ < a₃ * a₂`, and
`a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁`. -/
theorem isHurwitzStable_fin_four_iff_charpoly (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.IsHurwitzStable ↔
      0 < -M.trace ∧ 0 < M.principalMinorSum 2 ∧ 0 < -M.principalMinorSum 3 ∧ 0 < M.det ∧
        -M.principalMinorSum 3 < -M.trace * M.principalMinorSum 2 ∧
        (-M.principalMinorSum 3) ^ 2 + (-M.trace) ^ 2 * M.det <
          -M.trace * M.principalMinorSum 2 * -M.principalMinorSum 3 := by
  have hchar :
      M.charpoly =
        X ^ 4 + C (-M.trace) * X ^ 3 + C (M.principalMinorSum 2) * X ^ 2 +
          C (-M.principalMinorSum 3) * X + C M.det := by
    rw [charpoly_fin_four, map_neg, map_neg]; ring
  exact isHurwitzStable_fin_four_iff_of_charpoly hchar

/-- **`4 × 4` matrix Routh–Hurwitz criterion (invariant form)**: `M` is Hurwitz stable if and
only if `M.trace < 0`, `0 < M.principalMinorSum 2`, `M.principalMinorSum 3 < 0`, `0 < M.det`,
`M.trace * M.principalMinorSum 2 < M.principalMinorSum 3`, and
`(M.principalMinorSum 3) ^ 2 + M.trace ^ 2 * M.det <
M.trace * M.principalMinorSum 2 * M.principalMinorSum 3`. -/
theorem isHurwitzStable_fin_four_iff (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.IsHurwitzStable ↔
      M.trace < 0 ∧ 0 < M.principalMinorSum 2 ∧ M.principalMinorSum 3 < 0 ∧ 0 < M.det ∧
        M.trace * M.principalMinorSum 2 < M.principalMinorSum 3 ∧
        M.principalMinorSum 3 ^ 2 + M.trace ^ 2 * M.det <
          M.trace * M.principalMinorSum 2 * M.principalMinorSum 3 := by
  rw [isHurwitzStable_fin_four_iff_charpoly]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₁₂, hH⟩
    exact ⟨by linarith, h₂, by linarith, h₄, by linarith, by nlinarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₁₂, hH⟩
    exact ⟨by linarith, h₂, by linarith, h₄, by linarith, by nlinarith⟩

/-- Minimal four-inequality form of the `4 × 4` matrix Routh–Hurwitz criterion
(`M.trace < 0`, `M.principalMinorSum 3 < 0`, `0 < M.det`, and
`M.principalMinorSum 3 ^ 2 + M.trace ^ 2 * M.det <
M.trace * M.principalMinorSum 2 * M.principalMinorSum 3`). -/
theorem isHurwitzStable_fin_four_iff_minimal (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.IsHurwitzStable ↔
      M.trace < 0 ∧ M.principalMinorSum 3 < 0 ∧ 0 < M.det ∧
        M.principalMinorSum 3 ^ 2 + M.trace ^ 2 * M.det <
          M.trace * M.principalMinorSum 2 * M.principalMinorSum 3 := by
  have hchar :
      M.charpoly =
        X ^ 4 + C (-M.trace) * X ^ 3 + C (M.principalMinorSum 2) * X ^ 2 +
          C (-M.principalMinorSum 3) * X + C M.det := by
    rw [charpoly_fin_four, map_neg, map_neg]; ring
  rw [isHurwitzStable_iff, hchar, Polynomial.forall_re_neg_of_aeval_quartic_iff]
  constructor
  · rintro ⟨h₁, _, h₃, h₄, _, hH⟩
    exact ⟨by linarith, by linarith, h₄, by nlinarith⟩
  · rintro ⟨h₁, h₃, h₄, hH⟩
    have h₁' : 0 < -M.trace := by linarith
    have h₃' : 0 < -M.principalMinorSum 3 := by linarith
    have hH' : (-M.principalMinorSum 3) ^ 2 + (-M.trace) ^ 2 * M.det <
        -M.trace * M.principalMinorSum 2 * -M.principalMinorSum 3 := by nlinarith
    have h₂ : 0 < M.principalMinorSum 2 := by
      by_contra ha₂
      push Not at ha₂
      have hnonpos : M.trace * M.principalMinorSum 2 * M.principalMinorSum 3 ≤ 0 := by
        have hpos : 0 ≤ M.trace * M.principalMinorSum 3 :=
          mul_nonneg_of_nonpos_of_nonpos h₁.le h₃.le
        nlinarith [ha₂, hpos]
      linarith [sq_nonneg (M.principalMinorSum 3), mul_nonneg (sq_nonneg M.trace) h₄.le]
    have h₁₂ : -M.principalMinorSum 3 < -M.trace * M.principalMinorSum 2 := by
      have hsq : (-M.principalMinorSum 3) ^ 2 <
          -M.trace * M.principalMinorSum 2 * -M.principalMinorSum 3 := by
        nlinarith [sq_nonneg (-M.trace)]
      nlinarith
    exact ⟨h₁', h₂, h₃', h₄, h₁₂, hH'⟩

end MatrixQuarticHurwitz

/-! ### 4. Non-Vacuity Positive Witnesses and Sharpness Counterexamples -/

section Witnesses

private def companionQuartic (a₃ a₂ a₁ a₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1 | 1, 2 => 1 | 2, 3 => 1
    | 3, 0 => -a₀ | 3, 1 => -a₁ | 3, 2 => -a₂ | 3, 3 => -a₃
    | _, _ => 0

private lemma companionQuartic_invariants (a₃ a₂ a₁ a₀ : ℝ) :
    -(companionQuartic a₃ a₂ a₁ a₀).trace = a₃ ∧
    (companionQuartic a₃ a₂ a₁ a₀).principalMinorSum 2 = a₂ ∧
    -(companionQuartic a₃ a₂ a₁ a₀).principalMinorSum 3 = a₁ ∧
    (companionQuartic a₃ a₂ a₁ a₀).det = a₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trace_fin_four]; simp [companionQuartic]
  · rw [principalMinorSum_two_fin_four]; simp [companionQuartic]
  · rw [principalMinorSum_three_fin_four]; simp [companionQuartic]
  · rw [det_fin_four_quartic_routh_hurwitz]; simp [companionQuartic]

private lemma companionQuartic_not_isHurwitzStable {a₃ a₂ a₁ a₀ : ℝ}
    (hfail : ¬ (0 < a₃ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁)) :
    ¬ (companionQuartic a₃ a₂ a₁ a₀).IsHurwitzStable := by
  obtain ⟨h₃, h₂, h₁, h₀⟩ := companionQuartic_invariants a₃ a₂ a₁ a₀
  have h₃' : (companionQuartic a₃ a₂ a₁ a₀).trace = -a₃ := by linarith
  have h₁' : (companionQuartic a₃ a₂ a₁ a₀).principalMinorSum 3 = -a₁ := by linarith
  rw [isHurwitzStable_fin_four_iff_minimal]
  rintro ⟨htr, hm3, hdet, hH⟩
  rw [h₃', h₂, h₁', h₀] at hH
  exact hfail ⟨by linarith, by linarith, h₀ ▸ hdet, by linarith⟩

/-- Positive `[Nontrivial]` witnesses for `Matrix.IsHurwitzStable` on `Matrix (Fin 4) (Fin 4) ℝ`:
1. The negative identity matrix `-1 : Matrix (Fin 4) (Fin 4) ℝ` (`a₃ = 4`, `a₂ = 6`, `a₁ = 4`,
   `a₀ = 1`).
2. A genuinely coupled (non-diagonal, non-triangular) `4 × 4` Hurwitz-stable matrix with entries
   `[[-2, 1, 0, 0], [0, -2, 1, 0], [0, 0, -2, 1], [-1, 0, 0, -2]]` (`trace = -8`,
   `principalMinorSum 2 = 24`, `principalMinorSum 3 = -32`, `det = 17`), together with
   bijectivity of its `mulVec` action. -/
theorem exists_isHurwitzStable_fin_four_witnesses :
    ((-1 : Matrix (Fin 4) (Fin 4) ℝ).IsHurwitzStable ∧
      (-1 : Matrix (Fin 4) (Fin 4) ℝ).trace = -4 ∧
      (-1 : Matrix (Fin 4) (Fin 4) ℝ).principalMinorSum 2 = 6 ∧
      (-1 : Matrix (Fin 4) (Fin 4) ℝ).principalMinorSum 3 = -4 ∧
      (-1 : Matrix (Fin 4) (Fin 4) ℝ).det = 1) ∧
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      M 0 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 2 3 ≠ 0 ∧ M 3 0 ≠ 0 ∧
      M.trace = -8 ∧ M.principalMinorSum 2 = 24 ∧ M.principalMinorSum 3 = -32 ∧ M.det = 17 ∧
      M.IsHurwitzStable ∧ Function.Bijective M.mulVec) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -2 | 0, 1 => 1 | 1, 1 => -2 | 1, 2 => 1
      | 2, 2 => -2 | 2, 3 => 1 | 3, 0 => -1 | 3, 3 => -2
      | _, _ => 0
  have hM_tr : M.trace = -8 := by rw [trace_fin_four]; norm_num [M]
  have hM_m2 : M.principalMinorSum 2 = 24 := by rw [principalMinorSum_two_fin_four]; norm_num [M]
  have hM_m3 : M.principalMinorSum 3 = -32 := by rw [principalMinorSum_three_fin_four]; norm_num [M]
  have hM_det : M.det = 17 := by rw [det_fin_four_quartic_routh_hurwitz]; norm_num [M]
  have hM_stab : M.IsHurwitzStable := by
    rw [isHurwitzStable_fin_four_iff_minimal, hM_tr, hM_m2, hM_m3, hM_det]; norm_num
  refine ⟨⟨isHurwitzStable_neg_one, ?_, ?_, ?_, ?_⟩,
    ⟨M, by norm_num [M], by norm_num [M], by norm_num [M], by norm_num [M],
      hM_tr, hM_m2, hM_m3, hM_det, hM_stab, hM_stab.mulVec_bijective⟩⟩
  · rw [trace_fin_four]; norm_num
  · rw [principalMinorSum_two_fin_four]; norm_num
  · rw [principalMinorSum_three_fin_four]; norm_num
  · rw [det_fin_four_quartic_routh_hurwitz]; norm_num

/-- Sharpness negative witnesses isolating each of the quartic Routh–Hurwitz inequalities
individually on `Matrix (Fin 4) (Fin 4) ℝ`:
1. **Exact Hopf boundary** (`a₃ = 2`, `a₂ = 3`, `a₁ = 2`, `a₀ = 2`,
   `a₃ * a₂ * a₁ = a₁ ^ 2 + a₃ ^ 2 * a₀`): block matrix with eigenvalues `-1 ± i, ±i`, verifying
   `aeval Complex.I M.charpoly = 0` and `¬M.IsHurwitzStable`.
2. **Strict third-Hurwitz-minor violation** (`0 < a₃`, `0 < a₂`, `0 < a₁`, `0 < a₀`,
   `a₁ < a₃ * a₂`, yet `a₃ * a₂ * a₁ < a₁ ^ 2 + a₃ ^ 2 * a₀`): `(1, 2, 1, 2)`.
3. **Zero determinant boundary** (`0 < a₃`, `0 < a₂`, `0 < a₁`, `a₀ = 0`,
   `a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁`): singular diagonal matrix with root `0`.
4. **Zero and negative `a₁`** (`0 < a₃`, `0 < a₂`, `0 < a₀` with `a₁ = 0` and `a₁ = -1`).
5. **Zero and negative `a₃`** (`0 < a₂`, `0 < a₁`, `0 < a₀` with `a₃ = 0` and `a₃ = -1`). -/
theorem exists_not_isHurwitzStable_fin_four_sharpness :
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      -M.trace = 2 ∧ M.principalMinorSum 2 = 3 ∧ -M.principalMinorSum 3 = 2 ∧ M.det = 2 ∧
      aeval Complex.I M.charpoly = 0 ∧ aeval (-Complex.I) M.charpoly = 0 ∧
      aeval (-1 + Complex.I) M.charpoly = 0 ∧ ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      0 < -M.trace ∧ 0 < M.principalMinorSum 2 ∧ 0 < -M.principalMinorSum 3 ∧ 0 < M.det ∧
      -M.principalMinorSum 3 < -M.trace * M.principalMinorSum 2 ∧
      -M.trace * M.principalMinorSum 2 * -M.principalMinorSum 3 <
        (-M.principalMinorSum 3) ^ 2 + (-M.trace) ^ 2 * M.det ∧
      ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      0 < -M.trace ∧ 0 < M.principalMinorSum 2 ∧ 0 < -M.principalMinorSum 3 ∧ M.det = 0 ∧
      (-M.principalMinorSum 3) ^ 2 + (-M.trace) ^ 2 * M.det <
        -M.trace * M.principalMinorSum 2 * -M.principalMinorSum 3 ∧
      aeval (0 : ℂ) M.charpoly = 0 ∧ ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      0 < -M.trace ∧ 0 < M.principalMinorSum 2 ∧ -M.principalMinorSum 3 = 0 ∧ 0 < M.det ∧
      ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      0 < -M.trace ∧ 0 < M.principalMinorSum 2 ∧ -M.principalMinorSum 3 < 0 ∧ 0 < M.det ∧
      ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      -M.trace = 0 ∧ 0 < M.principalMinorSum 2 ∧ 0 < -M.principalMinorSum 3 ∧ 0 < M.det ∧
      ¬ M.IsHurwitzStable) ∧
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      -M.trace < 0 ∧ 0 < M.principalMinorSum 2 ∧ 0 < -M.principalMinorSum 3 ∧ 0 < M.det ∧
      ¬ M.IsHurwitzStable) := by
  let Mhopf : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -1
      | 2, 3 => 1 | 3, 2 => -1
      | _, _ => 0
  have hHopf_tr : -Mhopf.trace = 2 := by rw [trace_fin_four]; norm_num [Mhopf]
  have hHopf_m2 : Mhopf.principalMinorSum 2 = 3 := by
    rw [principalMinorSum_two_fin_four]; norm_num [Mhopf]
  have hHopf_m3 : -Mhopf.principalMinorSum 3 = 2 := by
    rw [principalMinorSum_three_fin_four]; norm_num [Mhopf]
  have hHopf_det : Mhopf.det = 2 := by rw [det_fin_four_quartic_routh_hurwitz]; norm_num [Mhopf]
  have hHopf_eval (z : ℂ) :
      aeval z Mhopf.charpoly = z ^ 4 + 2 * z ^ 3 + 3 * z ^ 2 + 2 * z + 2 := by
    rw [aeval_charpoly_fin_four, show Mhopf.trace = -2 by linarith, hHopf_m2,
      show Mhopf.principalMinorSum 3 = -2 by linarith, hHopf_det]
    simp only [map_neg, map_ofNat]; ring
  let Mdet0 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal fun i ↦ if i = 3 then 0 else -1
  have hdet0_tr : -Mdet0.trace = 3 := by rw [trace_fin_four]; norm_num [Mdet0]
  have hdet0_m2 : Mdet0.principalMinorSum 2 = 3 := by
    rw [principalMinorSum_two_fin_four]; norm_num [Mdet0]
  have hdet0_m3 : -Mdet0.principalMinorSum 3 = 1 := by
    rw [principalMinorSum_three_fin_four]; norm_num [Mdet0]
  have hdet0_det : Mdet0.det = 0 := by rw [det_fin_four_quartic_routh_hurwitz]; norm_num [Mdet0]
  have h1 := companionQuartic_invariants 1 2 1 2
  have h2 := companionQuartic_invariants 1 1 0 1
  have h3 := companionQuartic_invariants 1 1 (-1) 1
  have h4 := companionQuartic_invariants 0 1 1 1
  have h5 := companionQuartic_invariants (-1) 1 1 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Mhopf, hHopf_tr, hHopf_m2, hHopf_m3, hHopf_det, ?_, ?_, ?_, ?_⟩
    · rw [hHopf_eval,
        show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring,
        show (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I by ring,
        Complex.I_sq]; ring
    · rw [hHopf_eval,
        show (-Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring,
        show (-Complex.I : ℂ) ^ 3 = -(Complex.I ^ 2 * Complex.I) by ring,
        show (-Complex.I : ℂ) ^ 2 = Complex.I ^ 2 by ring,
        Complex.I_sq]; ring
    · rw [hHopf_eval]
      have hsq : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by
        calc
          (-1 + Complex.I) ^ 2 = 1 - 2 * Complex.I + Complex.I ^ 2 := by ring
          _ = 1 - 2 * Complex.I - 1 := by rw [Complex.I_sq]; ring
          _ = -2 * Complex.I := by ring
      have h3p : (-1 + Complex.I) ^ 3 = 2 + 2 * Complex.I := by
        calc
          (-1 + Complex.I) ^ 3 = (-1 + Complex.I) ^ 2 * (-1 + Complex.I) := by ring
          _ = (-2 * Complex.I) * (-1 + Complex.I) := by rw [hsq]
          _ = 2 * Complex.I - 2 * Complex.I ^ 2 := by ring
          _ = 2 + 2 * Complex.I := by rw [Complex.I_sq]; ring
      have h4p : (-1 + Complex.I) ^ 4 = -4 := by
        calc
          (-1 + Complex.I) ^ 4 = ((-1 + Complex.I) ^ 2) ^ 2 := by ring
          _ = (-2 * Complex.I) ^ 2 := by rw [hsq]
          _ = 4 * Complex.I ^ 2 := by ring
          _ = -4 := by rw [Complex.I_sq]; ring
      rw [h4p, h3p, hsq]; ring
    · rw [isHurwitzStable_fin_four_iff_minimal,
        show Mhopf.trace = -2 by linarith, hHopf_m2,
        show Mhopf.principalMinorSum 3 = -2 by linarith, hHopf_det]; norm_num
  · refine ⟨companionQuartic 1 2 1 2, by linarith, by linarith, by linarith,
      (by rw [h1.2.2.2]; exact zero_lt_two), ?_, ?_,
      companionQuartic_not_isHurwitzStable (by norm_num)⟩
    · rw [h1.1, h1.2.1, h1.2.2.1]; norm_num
    · rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]; norm_num
  · refine ⟨Mdet0, by linarith, by linarith, by linarith, hdet0_det, ?_, ?_, ?_⟩
    · rw [hdet0_tr, hdet0_m2, hdet0_m3, hdet0_det]; norm_num
    · rw [aeval_charpoly_fin_four, hdet0_det]; simp
    · rw [isHurwitzStable_fin_four_iff_minimal, hdet0_det]; norm_num
  · exact ⟨companionQuartic 1 1 0 1, by linarith, by linarith, h2.2.2.1, by linarith,
      companionQuartic_not_isHurwitzStable (by norm_num)⟩
  · exact ⟨companionQuartic 1 1 (-1) 1, by linarith, by linarith, by linarith, by linarith,
      companionQuartic_not_isHurwitzStable (by norm_num)⟩
  · exact ⟨companionQuartic 0 1 1 1, h4.1, by linarith, by linarith, by linarith,
      companionQuartic_not_isHurwitzStable (by norm_num)⟩
  · exact ⟨companionQuartic (-1) 1 1 1, by linarith, by linarith, by linarith, by linarith,
      companionQuartic_not_isHurwitzStable (by norm_num)⟩

end Witnesses

end Matrix

end

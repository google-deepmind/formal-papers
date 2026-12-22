module

public import PaperLib.NumberTheory.NumberField.SimplestCubic.Basic
public import Mathlib.NumberTheory.Height.NumberField

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.MahlerMeasure
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.MahlerMeasure

/-!
# Exact Weil Heights for Roots of Shanks's Simplest Cubic Polynomials

This module computes the exact absolute logarithmic Weil height
$h(\lambda_i) = \frac{1}{3} \log(\lambda_0 + 1)$ of the three real roots
$\lambda_0, \lambda_1, \lambda_2$ of Shanks's simplest cubic polynomial
$f_n(X) = X^3 - (n - 1) X^2 - (n + 2) X - 1$ for $n \ge 2$, together with the strict upper
bound $h(\lambda_i) < \log n$.

## Main declarations

* `PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₀_eq`,
  `PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₁_eq`,
  `PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₂_eq`: exact Weil height formula
  $h(\lambda_i) = \frac{1}{3} \log(\lambda_0 + 1)$ for $n \ge 2$.
* `PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₀_lt`,
  `PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₁_lt`,
  `PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₂_lt`: strict bound $h(\lambda_i) < \log n$
  for $n \ge 2$.
* `PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₀_le`,
  `PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₁_le`,
  `PaperLib.NumberField.absLogHeight₁_simplestCubicRoot₂_le`: non-strict bound
  $h(\lambda_i) \le \log n$ for $n \ge 2$.

## References

* Tobias Hilgart, Volker Ziegler, *On a conjecture of Levesque and Waldschmidt*,
  arXiv:2306.11331 (2023) (source licensed under CC BY 4.0).
-/

public section

open Polynomial NumberField

namespace PaperLib.NumberField

private lemma simplestCubicRoot₁_neg_ht {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₁ n < 0 := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hid : -1 / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := neg_div _ _
  linarith [simplestCubicRoot₁_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 2)]

private lemma simplestCubicRoot₂_lt_neg_one_ht {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n < -1 := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  linarith [simplestCubicRoot₂_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1)]

private lemma aeval_simplestCubic_rat_ht (n : ℤ) (x : ℝ) :
    Polynomial.aeval x ((Polynomial.simplestCubic n).map (Int.castRingHom ℚ)) =
      ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map]
  exact congrArg (fun f : ℤ →+* ℝ ↦ Polynomial.eval₂ f x (Polynomial.simplestCubic n))
    (Subsingleton.elim _ _)

private lemma absLogHeight₁_of_simplestCubic_root {n : ℤ} (hn : 2 ≤ n) {x : ℝ}
    (hx : ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval x = 0) :
    absLogHeight₁ x = Real.log (simplestCubicRoot₀ n + 1) / 3 := by
  have hintZ : IsIntegral ℤ x := by
    refine ⟨Polynomial.simplestCubic n, Polynomial.simplestCubic_monic n, ?_⟩
    have h := hx
    rw [Polynomial.eval_map] at h
    exact (congrArg (fun f : ℤ →+* ℝ ↦ Polynomial.eval₂ f x (Polynomial.simplestCubic n))
      (Subsingleton.elim _ _)).trans h
  have hintQ : IsIntegral ℚ x := hintZ.tower_top
  have hminQ : minpoly ℚ x = (Polynomial.simplestCubic n).map (Int.castRingHom ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic
      (Polynomial.irreducible_simplestCubic_rat n) ?_
      ((Polynomial.simplestCubic_monic n).map _)).symm
    rw [aeval_simplestCubic_rat_ht]
    exact hx
  have hdeg : (minpoly ℚ x).natDegree = 3 := by
    rw [hminQ, Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
      Polynomial.simplestCubic_natDegree]
  have hprim : (TauCeti.primitiveMinpoly x).leadingCoeff = 1 := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hintZ]
    exact (minpoly.monic hintZ).leadingCoeff
  have hmapC : (TauCeti.primitiveMinpoly x).map (Int.castRingHom ℂ) =
      (minpoly ℚ x).map (algebraMap ℚ ℂ) := by
    have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, TauCeti.map_primitiveMinpoly hintQ.isAlgebraic, hprim]
    simp
  have hfact : (minpoly ℚ x).map (algebraMap ℚ ℂ) =
      (X - C (simplestCubicRoot₀ n : ℂ)) *
        (X - C (simplestCubicRoot₁ n : ℂ)) *
        (X - C (simplestCubicRoot₂ n : ℂ)) := by
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) =
        (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) := RingHom.ext_int _ _
    rw [hminQ, Polynomial.map_map, hcomp, ← Polynomial.map_map, simplestCubic_map_eq_prod hn]
    simp
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0_gt1 : 1 < simplestCubicRoot₀ n := by
    have h1 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith [simplestCubicRoot₀_gt hn]
  have hr1_neg : simplestCubicRoot₁ n < 0 := simplestCubicRoot₁_neg_ht hn
  have hr1_norm_le : ‖(simplestCubicRoot₁ n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr1_neg]
    have hid : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := neg_div _ _
    have hlt1 : 1 / ((n : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith [simplestCubicRoot₁_gt hn]
  have hr2_lt : simplestCubicRoot₂ n < -1 := simplestCubicRoot₂_lt_neg_one_ht hn
  have hr2_norm_ge : 1 ≤ ‖(simplestCubicRoot₂ n : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hM : TauCeti.mahlerMeasure x = simplestCubicRoot₀ n + 1 := by
    rw [TauCeti.mahlerMeasure_def, hmapC, hfact, Polynomial.mahlerMeasure_mul,
      Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
      Polynomial.mahlerMeasure_X_sub_C, Polynomial.mahlerMeasure_X_sub_C]
    have hm0 : max 1 ‖(simplestCubicRoot₀ n : ℂ)‖ = simplestCubicRoot₀ n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (simplestCubicRoot₀_pos hn)]
      exact max_eq_right hr0_gt1.le
    have hm1 : max 1 ‖(simplestCubicRoot₁ n : ℂ)‖ = 1 := max_eq_left hr1_norm_le
    have hm2 : max 1 ‖(simplestCubicRoot₂ n : ℂ)‖ = -simplestCubicRoot₂ n := by
      rw [max_eq_right hr2_norm_ge, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
    rw [hm0, hm1, hm2, mul_one, simplestCubicRoot₂_def]
    have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
    field_simp
  have hlogM := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ x
  rw [hM, hdeg, Nat.cast_ofNat] at hlogM
  linarith

/-- Exact Weil height formula `absLogHeight₁ (simplestCubicRoot₀ n) =
Real.log (simplestCubicRoot₀ n + 1) / 3` for `n ≥ 2`. -/
theorem absLogHeight₁_simplestCubicRoot₀_eq {n : ℤ} (hn : 2 ≤ n) :
    absLogHeight₁ (simplestCubicRoot₀ n) = Real.log (simplestCubicRoot₀ n + 1) / 3 :=
  absLogHeight₁_of_simplestCubic_root hn (simplestCubicRoot₀_eval hn)

/-- Exact Weil height formula `absLogHeight₁ (simplestCubicRoot₁ n) =
Real.log (simplestCubicRoot₀ n + 1) / 3` for `n ≥ 2`. -/
theorem absLogHeight₁_simplestCubicRoot₁_eq {n : ℤ} (hn : 2 ≤ n) :
    absLogHeight₁ (simplestCubicRoot₁ n) = Real.log (simplestCubicRoot₀ n + 1) / 3 :=
  absLogHeight₁_of_simplestCubic_root hn (simplestCubicRoot₁_eval hn)

/-- Exact Weil height formula `absLogHeight₁ (simplestCubicRoot₂ n) =
Real.log (simplestCubicRoot₀ n + 1) / 3` for `n ≥ 2`. -/
theorem absLogHeight₁_simplestCubicRoot₂_eq {n : ℤ} (hn : 2 ≤ n) :
    absLogHeight₁ (simplestCubicRoot₂ n) = Real.log (simplestCubicRoot₀ n + 1) / 3 :=
  absLogHeight₁_of_simplestCubic_root hn (simplestCubicRoot₂_eval hn)

/-- Strict Weil height bound `absLogHeight₁ (simplestCubicRoot₀ n) < Real.log (n : ℝ)`
for `n ≥ 2`. -/
theorem absLogHeight₁_simplestCubicRoot₀_lt {n : ℤ} (hn : 2 ≤ n) :
    absLogHeight₁ (simplestCubicRoot₀ n) < Real.log (n : ℝ) := by
  rw [absLogHeight₁_simplestCubicRoot₀_eq hn]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn2
  have hlt1 : simplestCubicRoot₀ n + 1 < (n : ℝ) + 2 := by
    linarith [simplestCubicRoot₀_lt hn]
  have hsq : 4 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlt2 : (n : ℝ) + 2 < (n : ℝ) ^ 3 := by nlinarith
  have hlog : Real.log (simplestCubicRoot₀ n + 1) < Real.log ((n : ℝ) ^ 3) :=
    Real.log_lt_log (by linarith [simplestCubicRoot₀_pos hn]) (hlt1.trans hlt2)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Strict Weil height bound `absLogHeight₁ (simplestCubicRoot₁ n) < Real.log (n : ℝ)`
for `n ≥ 2`. -/
theorem absLogHeight₁_simplestCubicRoot₁_lt {n : ℤ} (hn : 2 ≤ n) :
    absLogHeight₁ (simplestCubicRoot₁ n) < Real.log (n : ℝ) := by
  rw [absLogHeight₁_simplestCubicRoot₁_eq hn, ← absLogHeight₁_simplestCubicRoot₀_eq hn]
  exact absLogHeight₁_simplestCubicRoot₀_lt hn

/-- Strict Weil height bound `absLogHeight₁ (simplestCubicRoot₂ n) < Real.log (n : ℝ)`
for `n ≥ 2`. -/
theorem absLogHeight₁_simplestCubicRoot₂_lt {n : ℤ} (hn : 2 ≤ n) :
    absLogHeight₁ (simplestCubicRoot₂ n) < Real.log (n : ℝ) := by
  rw [absLogHeight₁_simplestCubicRoot₂_eq hn, ← absLogHeight₁_simplestCubicRoot₀_eq hn]
  exact absLogHeight₁_simplestCubicRoot₀_lt hn

/-- Weil height upper bound `absLogHeight₁ (simplestCubicRoot₀ n) ≤ Real.log (n : ℝ)`
for `n ≥ 2`. -/
theorem absLogHeight₁_simplestCubicRoot₀_le {n : ℤ} (hn : 2 ≤ n) :
    absLogHeight₁ (simplestCubicRoot₀ n) ≤ Real.log (n : ℝ) :=
  (absLogHeight₁_simplestCubicRoot₀_lt hn).le

/-- Weil height upper bound `absLogHeight₁ (simplestCubicRoot₁ n) ≤ Real.log (n : ℝ)`
for `n ≥ 2`. -/
theorem absLogHeight₁_simplestCubicRoot₁_le {n : ℤ} (hn : 2 ≤ n) :
    absLogHeight₁ (simplestCubicRoot₁ n) ≤ Real.log (n : ℝ) :=
  (absLogHeight₁_simplestCubicRoot₁_lt hn).le

/-- Weil height upper bound `absLogHeight₁ (simplestCubicRoot₂ n) ≤ Real.log (n : ℝ)`
for `n ≥ 2`. -/
theorem absLogHeight₁_simplestCubicRoot₂_le {n : ℤ} (hn : 2 ≤ n) :
    absLogHeight₁ (simplestCubicRoot₂ n) ≤ Real.log (n : ℝ) :=
  (absLogHeight₁_simplestCubicRoot₂_lt hn).le

end PaperLib.NumberField

end

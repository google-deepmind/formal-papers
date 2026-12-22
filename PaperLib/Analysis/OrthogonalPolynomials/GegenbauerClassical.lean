module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Classical Gegenbauer (Ultraspherical) Polynomials

Defines `Polynomial.gegenbauerPoly K lam n` in `K[X]` over any characteristic-zero field `K` via
the canonical three-term recurrence and develops its algebraic identities, derivative shift
formulas, Gegenbauer differential equation, bridge to `Polynomial.jacobiPoly`, real `L²`
orthogonality and polar norms, trigonometric cosine expansion, uniform bound on `[-1, 1]`, and
monomial expansion in the Gegenbauer basis.

## Main declarations

* `Polynomial.gegenbauerPoly`, `Polynomial.gegenbauerPoly_def`,
  `Polynomial.gegenbauerPoly_zero`, `Polynomial.gegenbauerPoly_one`,
  `Polynomial.gegenbauerPoly_add_two`, `Polynomial.gegenbauerPoly_recurrence`,
  `Polynomial.eval_gegenbauerPoly_recurrence`, `Polynomial.eval_gegenbauerPoly_one_eq`,
  `Polynomial.gegenbauerPoly_comp_neg_X`, `Polynomial.gegenbauerPoly_eval_neg`,
  `Polynomial.eval_one_gegenbauerPoly`, `Polynomial.eval_one_gegenbauerPoly_eq_gamma`,
  `Polynomial.eval_one_gegenbauerPoly_pos`, `Polynomial.degree_gegenbauerPoly_le`,
  `Polynomial.natDegree_gegenbauerPoly_le`, `Polynomial.coeff_gegenbauerPoly_self`,
  `Polynomial.natDegree_gegenbauerPoly`, `Polynomial.map_gegenbauerPoly`.
* `Polynomial.derivative_gegenbauerPoly_zero`, `Polynomial.derivative_gegenbauerPoly`,
  `Polynomial.iterate_derivative_gegenbauerPoly`,
  `Polynomial.iterate_derivative_gegenbauerPoly_of_lt`,
  `Polynomial.eval_iterate_derivative_gegenbauerPoly_eq_gamma`,
  `Polynomial.gegenbauerPoly_ode`.
* `Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly`,
  `Polynomial.integral_gegenbauerPoly_mul_eq_zero`, `Polynomial.integral_gegenbauerPoly_sq`,
  `Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_mul_eq_zero`,
  `Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_sq`.
* `Polynomial.gegenbauerPoly_eval_cos_eq_sum`, `Polynomial.abs_gegenbauerPoly_eval_cos_le`,
  `Polynomial.abs_gegenbauerPoly_eval_le_eval_one`.
* `Polynomial.pow_eq_sum_gegenbauerPoly`, `Polynomial.pow_eq_sum_gegenbauerPoly_filter`.
* `Polynomial.gegenbauerPoly_half_two`, `Polynomial.gegenbauerPoly_one_eq_chebyshevU`,
  `Polynomial.gegenbauerPoly_zero_param_succ`.

## References

* Keith Conrad, Ambar N. Sengupta, *Rotational Symmetries in Polynomial Rings*, arXiv:2101.03130
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section Helpers

private lemma succ_mul_choose {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose a (show 1 ≤ k + 1 by omega)

private lemma choose_add_sub_one_eq_gamma {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Ring.choose ((n : ℝ) + s - 1) n = Real.Gamma ((n : ℝ) + s) / ((n ! : ℝ) * Real.Gamma s) := by
  have h1 : (n ! : ℝ) * Ring.choose ((n : ℝ) + s - 1) n = (ascPochhammer ℝ n).eval s := by
    have h : (n ! : ℝ) * Ring.multichoose s n = (ascPochhammer ℕ n).smeval s := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h
  have h2 := Real.Gamma_add_nat_div_Gamma_eq s
    (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (n := n)
  rw [add_comm s (n : ℝ), ← h1] at h2
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn, (Real.Gamma_pos_of_pos hs).ne'] at h2 ⊢; linarith

private lemma choose_add_sub_one_pos {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 < Ring.choose ((n : ℝ) + s - 1) n := by
  rw [choose_add_sub_one_eq_gamma hs]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (mul_pos (Nat.cast_pos.mpr n.factorial_pos) (Real.Gamma_pos_of_pos hs))

end Helpers

section Definition

/-- The classical Gegenbauer (ultraspherical) polynomial $C_n^\lambda(X) \in K[X]$ over a
characteristic-zero field `K`, defined via the canonical three-term recurrence. -/
noncomputable def gegenbauerPoly (K : Type*) [Field K] [CharZero K] (lam : K) : ℕ → K[X]
  | 0 => 1
  | 1 => C (2 * lam) * X
  | n + 2 =>
      C (2 * ((n : K) + 1 + lam) / ((n : K) + 2)) * X * gegenbauerPoly K lam (n + 1) -
      C (((n : K) + 2 * lam) / ((n : K) + 2)) * gegenbauerPoly K lam n

variable (K : Type*) [Field K] [CharZero K]

/-- Definitional case split of `Polynomial.gegenbauerPoly`. -/
theorem gegenbauerPoly_def (lam : K) (n : ℕ) :
    gegenbauerPoly K lam n =
      match n with
      | 0 => 1
      | 1 => C (2 * lam) * X
      | k + 2 =>
          C (2 * ((k : K) + 1 + lam) / ((k : K) + 2)) * X * gegenbauerPoly K lam (k + 1) -
          C (((k : K) + 2 * lam) / ((k : K) + 2)) * gegenbauerPoly K lam k := by
  rcases n with _ | _ | k <;> rfl

@[simp, grind =]
theorem gegenbauerPoly_zero (lam : K) : gegenbauerPoly K lam 0 = 1 := by rfl

@[simp, grind =]
theorem gegenbauerPoly_one (lam : K) : gegenbauerPoly K lam 1 = C (2 * lam) * X := by rfl

/-- Three-term recurrence defining `gegenbauerPoly K lam (n + 2)`. -/
theorem gegenbauerPoly_add_two (lam : K) (n : ℕ) :
    gegenbauerPoly K lam (n + 2) =
      C (2 * ((n : K) + 1 + lam) / ((n : K) + 2)) * X * gegenbauerPoly K lam (n + 1) -
      C (((n : K) + 2 * lam) / ((n : K) + 2)) * gegenbauerPoly K lam n := by rfl

/-- Symmetric three-term recurrence
`(n + 2) • C_{n + 2}^λ = 2(n + 1 + λ) X C_{n + 1}^λ - (n + 2λ) C_n^λ`. -/
theorem gegenbauerPoly_recurrence (lam : K) (n : ℕ) :
    ((n : K) + 2) • gegenbauerPoly K lam (n + 2) =
      C (2 * ((n : K) + 1 + lam)) * X * gegenbauerPoly K lam (n + 1) -
      C ((n : K) + 2 * lam) * gegenbauerPoly K lam n := by
  have hn2 : ((n : K) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [gegenbauerPoly_add_two, smul_eq_C_mul, mul_sub]
  congr 1
  · rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hn2]
  · rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hn2]

/-- Pointwise evaluation form of the three-term recurrence for `gegenbauerPoly`. -/
theorem eval_gegenbauerPoly_recurrence (lam : K) (n : ℕ) (t : K) :
    2 * ((n : K) + 1 + lam) * t * (gegenbauerPoly K lam (n + 1)).eval t =
      ((n : K) + 2) * (gegenbauerPoly K lam (n + 2)).eval t +
      ((n : K) + 2 * lam) * (gegenbauerPoly K lam n).eval t := by
  have h := congrArg (eval t) (gegenbauerPoly_recurrence K lam n)
  simp only [eval_smul, smul_eq_mul, eval_sub, eval_mul, eval_C, eval_X] at h
  linear_combination -h

/-- Degree-zero evaluation recurrence `2 * lam * t * C_0^λ(t) = C_1^λ(t)`. -/
theorem eval_gegenbauerPoly_one_eq (lam : K) (t : K) :
    2 * lam * t * (gegenbauerPoly K lam 0).eval t = (gegenbauerPoly K lam 1).eval t := by
  simp

/-- Parity symmetry `C_n^λ(-X) = (-1)^n • C_n^λ(X)` in `K[X]`. -/
theorem gegenbauerPoly_comp_neg_X (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam n).comp (-X) = (-1 : K) ^ n • gegenbauerPoly K lam n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [gegenbauerPoly_add_two, sub_comp, mul_comp, mul_comp, mul_comp, C_comp, C_comp, X_comp,
        ih (k + 1) (by omega), ih k (by omega)]
      simp only [smul_eq_C_mul, pow_succ, map_mul, map_neg, map_one]; ring

/-- Pointwise parity symmetry `C_n^λ(-t) = (-1)^n * C_n^λ(t)`. -/
theorem gegenbauerPoly_eval_neg (lam : K) (n : ℕ) (t : K) :
    (gegenbauerPoly K lam n).eval (-t) = (-1 : K) ^ n * (gegenbauerPoly K lam n).eval t := by
  simpa [eval_comp, smul_eq_mul] using congrArg (eval t) (gegenbauerPoly_comp_neg_X K lam n)

/-- Value at `1`: `C_n^λ(1) = Ring.choose (n + 2 * lam - 1) n`. -/
@[simp, grind =]
theorem eval_one_gegenbauerPoly (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam n).eval 1 = Ring.choose ((n : K) + 2 * lam - 1) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hn2 : ((k : K) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hrec := eval_gegenbauerPoly_recurrence K lam k 1
      rw [ih (k + 1) (by omega), ih k (by omega), mul_one,
        show ((k + 1 : ℕ) : K) + 2 * lam - 1 = (k : K) + 2 * lam by push_cast; ring] at hrec
      have hch1 := succ_mul_choose ((k : K) + 2 * lam + 1) (k + 1)
      have hch2 := succ_mul_choose ((k : K) + 2 * lam) k
      rw [show (k : K) + 2 * lam + 1 - 1 = (k : K) + 2 * lam by ring,
        show ((k + 1 : ℕ) : K) + 1 = (k : K) + 2 by push_cast; ring] at hch1
      rw [show ((k + 2 : ℕ) : K) + 2 * lam - 1 = (k : K) + 2 * lam + 1 by push_cast; ring]
      apply mul_left_cancel₀ hn2
      linear_combination -hrec + hch2 - hch1

/-- Degree bound `degree (gegenbauerPoly K lam n) ≤ n`. -/
theorem degree_gegenbauerPoly_le (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam n).degree ≤ (n : WithBot ℕ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [gegenbauerPoly_one]
      exact (degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by simp))
    | k + 2 =>
      rw [gegenbauerPoly_add_two]
      refine (degree_sub_le _ _).trans (max_le ?_ ?_)
      · have h1 : (C (2 * ((k : K) + 1 + lam) / ((k : K) + 2)) * X).degree ≤ (1 : WithBot ℕ) :=
          (degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by simp))
        refine (degree_mul_le _ _).trans ((add_le_add h1 (ih (k + 1) (by omega))).trans ?_)
        exact_mod_cast (by omega : 1 + (k + 1) ≤ k + 2)
      · refine (degree_mul_le _ _).trans ((add_le_add degree_C_le (ih k (by omega))).trans ?_)
        rw [zero_add]; exact WithBot.coe_le_coe.mpr (show k ≤ k + 2 by omega)

/-- Natural degree bound `natDegree (gegenbauerPoly K lam n) ≤ n`. -/
theorem natDegree_gegenbauerPoly_le (lam : K) (n : ℕ) : (gegenbauerPoly K lam n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_gegenbauerPoly_le K lam n)

/-- Top coefficient `[X^n] C_n^λ(X) = 2^n * Ring.choose (n + lam - 1) n`. -/
theorem coeff_gegenbauerPoly_self (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam n).coeff n = 2 ^ n * Ring.choose ((n : K) + lam - 1) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hn2 : ((k : K) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have h0 : (gegenbauerPoly K lam k).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_gegenbauerPoly_le K lam k) (by omega))
      rw [gegenbauerPoly_add_two, coeff_sub, coeff_C_mul, h0, mul_zero, sub_zero, mul_assoc,
        coeff_C_mul, coeff_X_mul, ih (k + 1) (by omega),
        show ((k + 1 : ℕ) : K) + lam - 1 = (k : K) + lam by push_cast; ring,
        show ((k + 2 : ℕ) : K) + lam - 1 = (k : K) + 1 + lam by push_cast; ring, pow_succ]
      have hch := succ_mul_choose ((k : K) + 1 + lam) (k + 1)
      rw [show (k : K) + 1 + lam - 1 = (k : K) + lam by ring,
        show ((k + 1 : ℕ) : K) + 1 = (k : K) + 2 by push_cast; ring] at hch
      apply mul_left_cancel₀ hn2
      field_simp [hn2]
      linear_combination -(2 : K) ^ (k + 1) * 2 * hch

end Definition

/-- Value at `1` expressed via the real Gamma function for `0 < lam`:
`C_n^λ(1) = Γ(n + 2λ) / (n! * Γ(2λ))`. -/
theorem eval_one_gegenbauerPoly_eq_gamma {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauerPoly ℝ lam n).eval 1 =
      Real.Gamma ((n : ℝ) + 2 * lam) / ((n ! : ℝ) * Real.Gamma (2 * lam)) := by
  rw [eval_one_gegenbauerPoly, choose_add_sub_one_eq_gamma (by linarith)]

/-- Positivity of `C_n^λ(1)` for real `0 < lam`. -/
theorem eval_one_gegenbauerPoly_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < (gegenbauerPoly ℝ lam n).eval 1 := by
  rw [eval_one_gegenbauerPoly]; exact choose_add_sub_one_pos (by linarith) n

/-- Exact degree `natDegree (gegenbauerPoly ℝ lam n) = n` for real `0 < lam`. -/
theorem natDegree_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauerPoly ℝ lam n).natDegree = n := by
  refine le_antisymm (natDegree_gegenbauerPoly_le ℝ lam n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_gegenbauerPoly_self]
  exact (mul_pos (by positivity) (choose_add_sub_one_pos hlam n)).ne'

/-- Functoriality of `gegenbauerPoly` under ring homomorphisms between characteristic-zero
fields. -/
@[simp]
theorem map_gegenbauerPoly {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam n).map f = gegenbauerPoly L (f lam) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp [map_ofNat]
    | k + 2 =>
      rw [gegenbauerPoly_add_two, gegenbauerPoly_add_two]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        ih (k + 1) (by omega), ih k (by omega), map_div₀, map_add, map_mul, map_natCast,
        map_ofNat, map_one]

section DerivativeAndODE

variable {K : Type*} [Field K] [CharZero K]

private lemma gegenbauer_core_of_shift (lam : K) (k : ℕ)
    (hA1 : C (((k + 1 : ℕ) : K) + lam) * gegenbauerPoly K lam (k + 1) =
      C lam * (gegenbauerPoly K (lam + 1) (k + 1) -
        if k + 1 < 2 then 0 else gegenbauerPoly K (lam + 1) (k + 1 - 2)))
    (hB0 : C ((k : K) + 2 * lam) * gegenbauerPoly K lam k =
      C (2 * lam) * (gegenbauerPoly K (lam + 1) k -
        if k = 0 then 0 else X * gegenbauerPoly K (lam + 1) (k - 1))) :
    C ((k : K) + 2) * gegenbauerPoly K lam (k + 2) =
      C (2 * lam) * (X * gegenbauerPoly K (lam + 1) (k + 1) - gegenbauerPoly K (lam + 1) k) := by
  have hrec := gegenbauerPoly_recurrence K lam k
  rw [smul_eq_C_mul] at hrec
  have hstep : C (2 * ((k : K) + 1 + lam)) * X * gegenbauerPoly K lam (k + 1) =
      C 2 * X * (C (((k + 1 : ℕ) : K) + lam) * gegenbauerPoly K lam (k + 1)) := by
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]; ring
  rw [hrec, hstep, hA1, hB0]
  rcases k with _ | k'
  · simp only [Nat.zero_add, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
      gegenbauerPoly_zero, map_mul, map_ofNat]; ring
  · simp only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
      show k' + 1 + 1 - 2 = k' by omega, Nat.succ_ne_zero,
      show k' + 1 - 1 = k' by omega, map_mul, map_ofNat]; ring

private lemma gegenbauer_shift_identities (lam : K) (n : ℕ) :
    (C ((n : K) + lam) * gegenbauerPoly K lam n =
      C lam * (gegenbauerPoly K (lam + 1) n -
        if n < 2 then 0 else gegenbauerPoly K (lam + 1) (n - 2))) ∧
    (C ((n : K) + 2 * lam) * gegenbauerPoly K lam n =
      C (2 * lam) * (gegenbauerPoly K (lam + 1) n -
        if n = 0 then 0 else X * gegenbauerPoly K (lam + 1) (n - 1))) := by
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
      have hrec1 := gegenbauerPoly_recurrence K (lam + 1) k
      rw [smul_eq_C_mul] at hrec1
      have hcore := gegenbauer_core_of_shift lam k (ih (k + 1) (by omega)).1 (ih k (by omega)).2
      constructor
      · simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel,
          show ((k + 2 : ℕ) : K) + lam = (k : K) + 2 + lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : K) + 2) * (gegenbauerPoly K (lam + 1) (k + 2) -
            gegenbauerPoly K (lam + 1) k) =
            C (2 * ((k : K) + 2 + lam)) * (X * gegenbauerPoly K (lam + 1) (k + 1) -
              gegenbauerPoly K (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        simp only [map_mul, map_add, map_ofNat] at hcore hdiff ⊢
        linear_combination (C (k : K) + 2 + C lam) * hcore - C lam * hdiff
      · simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
          show ((k + 2 : ℕ) : K) + 2 * lam = (k : K) + 2 + 2 * lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : K) + 2) * (gegenbauerPoly K (lam + 1) (k + 2) -
            X * gegenbauerPoly K (lam + 1) (k + 1)) =
            C ((k : K) + 2 + 2 * lam) * (X * gegenbauerPoly K (lam + 1) (k + 1) -
              gegenbauerPoly K (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        linear_combination C ((k : K) + 2 + 2 * lam) * hcore - C (2 * lam) * hdiff

private lemma gegenbauer_core_shift (lam : K) (k : ℕ) :
    C ((k : K) + 2) * gegenbauerPoly K lam (k + 2) =
      C (2 * lam) * (X * gegenbauerPoly K (lam + 1) (k + 1) - gegenbauerPoly K (lam + 1) k) :=
  gegenbauer_core_of_shift lam k (gegenbauer_shift_identities lam (k + 1)).1
    (gegenbauer_shift_identities lam k).2

/-- The derivative of the degree-zero Gegenbauer polynomial `C_0^λ` vanishes. -/
theorem derivative_gegenbauerPoly_zero (lam : K) : (gegenbauerPoly K lam 0).derivative = 0 := by
  simp

/-- Derivative shift identity `(C_{n + 1}^λ)' = 2λ C_n^{λ + 1}` in `K[X]`. -/
theorem derivative_gegenbauerPoly (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam (n + 1)).derivative = C (2 * lam) * gegenbauerPoly K (lam + 1) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | k + 1 =>
      have hn2 : (C ((k : K) + 2) : K[X]) ≠ 0 := by
        rw [Ne, C_eq_zero]; exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hrec := congrArg Polynomial.derivative (gegenbauerPoly_recurrence K lam k)
      rw [smul_eq_C_mul, derivative_C_mul, derivative_sub, derivative_mul, derivative_C_mul,
        derivative_X, mul_one, derivative_C_mul] at hrec
      have hA2 : C (2 * ((k : K) + 1 + lam)) * gegenbauerPoly K lam (k + 1) =
          C (2 * lam) * (gegenbauerPoly K (lam + 1) (k + 1) -
            if k + 1 < 2 then 0 else gegenbauerPoly K (lam + 1) (k + 1 - 2)) := by
        have hA := (gegenbauer_shift_identities lam (k + 1)).1
        rw [show C (2 * ((k : K) + 1 + lam)) * gegenbauerPoly K lam (k + 1) =
          C 2 * (C (((k + 1 : ℕ) : K) + lam) * gegenbauerPoly K lam (k + 1)) by
          simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]; ring,
          hA, ← mul_assoc, ← map_mul]
      apply mul_left_cancel₀ hn2
      rw [hrec, hA2, ih k (by omega)]
      rcases k with _ | k'
      · simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero, gegenbauerPoly_one,
          gegenbauerPoly_zero, derivative_one, mul_zero, Nat.cast_zero, zero_add,
          map_mul, map_add, map_ofNat, map_one]; ring
      · have hrec1 := gegenbauerPoly_recurrence K (lam + 1) k'
        rw [smul_eq_C_mul] at hrec1
        rw [ih k' (by omega)]
        simp only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
          show k' + 1 + 1 - 2 = k' by omega, Nat.cast_add, Nat.cast_one, map_mul, map_add,
          map_ofNat, map_one] at hrec1 ⊢
        linear_combination -(2 * C lam) * hrec1

/-- Iterated derivative shift identity for `r ≤ n`:
`derivative^[r] (C_n^λ) = 2^r * (λ)_r * C_{n - r}^{λ + r}`. -/
theorem iterate_derivative_gegenbauerPoly (lam : K) {n r : ℕ} (hr : r ≤ n) :
    Polynomial.derivative^[r] (gegenbauerPoly K lam n) =
      C ((2 : K) ^ r * (ascPochhammer K r).eval lam) * gegenbauerPoly K (lam + r) (n - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hr), derivative_C_mul,
      show n - r = (n - (r + 1)) + 1 by omega, derivative_gegenbauerPoly, ← mul_assoc,
      ← map_mul, pow_succ, ascPochhammer_succ_eval,
      show lam + (r : K) + 1 = lam + ((r + 1 : ℕ) : K) by push_cast; ring]
    congr 2; ring

/-- Vanishing of the `r`-th derivative of `gegenbauerPoly K lam n` when `n < r`. -/
theorem iterate_derivative_gegenbauerPoly_of_lt (lam : K) {n r : ℕ} (hr : n < r) :
    Polynomial.derivative^[r] (gegenbauerPoly K lam n) = 0 :=
  iterate_derivative_eq_zero (lt_of_le_of_lt (natDegree_gegenbauerPoly_le K lam n) hr)

end DerivativeAndODE

/-- Real Gamma form of the iterated derivative shift identity for `0 < lam` and `r ≤ n`. -/
theorem eval_iterate_derivative_gegenbauerPoly_eq_gamma {lam : ℝ} (hlam : 0 < lam) {n r : ℕ}
    (hr : r ≤ n) (t : ℝ) :
    (Polynomial.derivative^[r] (gegenbauerPoly ℝ lam n)).eval t =
      (2 : ℝ) ^ r * (Real.Gamma (lam + r) / Real.Gamma lam) *
        (gegenbauerPoly ℝ (lam + r) (n - r)).eval t := by
  rw [iterate_derivative_gegenbauerPoly lam hr, eval_mul, eval_C]
  have hne : ∀ k : ℕ, lam ≠ -(k : ℝ) := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.Gamma_add_nat_div_Gamma_eq lam hne (n := r)]

/-- **Gegenbauer second-order differential equation** over any characteristic-zero field `K`:
`(1 - X^2) P'' - (2λ + 1) X P' + n(n + 2λ) P = 0`. -/
theorem gegenbauerPoly_ode (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (1 - X ^ 2) * (gegenbauerPoly K lam n).derivative.derivative -
      C (2 * lam + 1) * X * (gegenbauerPoly K lam n).derivative +
      C ((n : K) * ((n : K) + 2 * lam)) * gegenbauerPoly K lam n = 0 := by
  rcases n with _ | m
  · simp
  · have h1 : (gegenbauerPoly K lam (m + 1)).derivative =
        X * (gegenbauerPoly K lam m).derivative +
          C ((m : K) + 2 * lam) * gegenbauerPoly K lam m := by
      rw [derivative_gegenbauerPoly, (gegenbauer_shift_identities lam m).2]
      rcases m with _ | m'
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, derivative_gegenbauerPoly]
        ring
    have h2 : X * (gegenbauerPoly K lam (m + 1)).derivative -
        (gegenbauerPoly K lam m).derivative =
        C ((m : K) + 1) * gegenbauerPoly K lam (m + 1) := by
      rcases m with _ | m'
      · simp; ring
      · rw [derivative_gegenbauerPoly, derivative_gegenbauerPoly,
          show ((m' + 1 : ℕ) : K) + 1 = (m' : K) + 2 by push_cast; ring,
          gegenbauer_core_shift lam m']; ring
    have hfirst : (1 - X ^ 2) * (gegenbauerPoly K lam (m + 1)).derivative =
        -C ((m : K) + 1) * X * gegenbauerPoly K lam (m + 1) +
          C ((m : K) + 2 * lam) * gegenbauerPoly K lam m := by linear_combination h1 - X * h2
    have hdiff := congrArg Polynomial.derivative hfirst
    rw [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, zero_sub,
      derivative_add, derivative_mul, derivative_mul, derivative_neg, derivative_C, neg_zero,
      zero_mul, derivative_X, mul_one, zero_add, derivative_C_mul,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hdiff
    simp only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat,
      map_one] at hdiff h2 ⊢
    linear_combination hdiff - (C (m : K) + 2 * C lam) * h2

section JacobiAndOrthogonality

open MeasureTheory

/-- Bridge to classical Jacobi polynomials for real `0 < lam`:
`C_n^λ = (C(n + 2λ - 1, n) / C(n + λ - 1/2, n)) * P_n^{(λ - 1/2, λ - 1/2)}`. -/
theorem gegenbauerPoly_eq_C_mul_jacobiPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    gegenbauerPoly ℝ lam n =
      C (Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n) *
        jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n := by
  have hreg : ∀ k < n, (k : ℝ) + (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 ≠ 0 := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hode : (1 - X ^ 2) * (gegenbauerPoly ℝ lam n).derivative.derivative +
      (C ((lam - 1 / 2) - (lam - 1 / 2)) - C ((lam - 1 / 2) + (lam - 1 / 2) + 2) * X) *
        (gegenbauerPoly ℝ lam n).derivative +
      C ((n : ℝ) * ((n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1)) *
        gegenbauerPoly ℝ lam n = 0 := by
    have hg := gegenbauerPoly_ode ℝ lam n
    rw [sub_self, map_zero, zero_sub,
      show (lam - 1 / 2 : ℝ) + (lam - 1 / 2) + 2 = 2 * lam + 1 by ring,
      show (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = (n : ℝ) + 2 * lam by ring]
    linear_combination hg
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := ℝ) (lam - 1 / 2) (lam - 1 / 2) n hreg
    (natDegree_gegenbauerPoly_le ℝ lam n) hode
  have hev := congrArg (eval (1 : ℝ)) huniq
  simp only [eval_mul, eval_C, eval_one_gegenbauerPoly, eval_one_jacobiPoly] at hev
  rw [show lam - 1 / 2 + (n : ℝ) = (n : ℝ) + lam - 1 / 2 by ring] at hev
  have hcho_pos : 0 < Ring.choose ((n : ℝ) + lam - 1 / 2) n := by
    rw [show (n : ℝ) + lam - 1 / 2 = (n : ℝ) + (lam + 1 / 2) - 1 by ring]
    exact choose_add_sub_one_pos (by linarith) n
  rwa [show (gegenbauerPoly ℝ lam n).coeff n /
        (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).coeff n =
      Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n from
    (eq_div_iff hcho_pos.ne').mpr hev.symm] at huniq

private lemma integral_gegenbauerWeight_congr {lam c : ℝ} (f : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) * (c * f t) =
      c * ∫ t in (-1 : ℝ)..1, (1 - t) ^ (lam - 1 / 2) * (1 + t) ^ (lam - 1 / 2) * f t := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne] with t _ ht
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]; ring

/-- Real `L²` orthogonality of distinct Gegenbauer polynomials on `[-1, 1]` against
`(1 - t^2) ^ (lam - 1/2)` for `0 < lam`. -/
theorem integral_gegenbauerPoly_mul_eq_zero {lam : ℝ} (hlam : 0 < lam) {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPoly ℝ lam m).eval t * (gegenbauerPoly ℝ lam n).eval t = 0 := by
  set cm := Ring.choose ((m : ℝ) + 2 * lam - 1) m / Ring.choose ((m : ℝ) + lam - 1 / 2) m
  set cn := Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n
  have h1 : (fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam m).eval t *
      (gegenbauerPoly ℝ lam n).eval t) =
      (fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2) * ((cm * cn) *
        ((jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) m).eval t *
          (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).eval t))) := by
    ext t; rw [gegenbauerPoly_eq_C_mul_jacobiPoly hlam m,
      gegenbauerPoly_eq_C_mul_jacobiPoly hlam n]; simp only [eval_mul, eval_C]; ring
  rw [h1, integral_gegenbauerWeight_congr]
  simp_rw [← mul_assoc]
  rw [integral_jacobiPoly_mul_eq_zero (by linarith) (by linarith) hmn, mul_zero]

/-- Exact `L²` squared norm of `gegenbauerPoly ℝ lam n` on `[-1, 1]` against
`(1 - t^2) ^ (lam - 1/2)` for `0 < lam`. -/
theorem integral_gegenbauerPoly_sq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) * ((gegenbauerPoly ℝ lam n).eval t) ^ 2 =
      Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) /
        ((n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2) := by
  set c := Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n
  have h1 : (fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2) * ((gegenbauerPoly ℝ lam n).eval t) ^ 2) =
      (fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2) *
        (c ^ 2 * ((jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).eval t) ^ 2)) := by
    ext t; rw [gegenbauerPoly_eq_C_mul_jacobiPoly hlam n]; simp only [eval_mul, eval_C]; ring
  rw [h1, integral_gegenbauerWeight_congr,
    integral_jacobiPoly_sq (by linarith) (by linarith) n (Or.inr (by linarith))]
  have hΓlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  have hΓ2lam : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓn2lam : Real.Gamma ((n : ℝ) + 2 * lam) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hΓnhalf : Real.Gamma ((n : ℝ) + lam + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hΓhalf : Real.Gamma (lam + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnlam : (n : ℝ) + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc_dup : c = Real.Gamma ((n : ℝ) + 2 * lam) / Real.Gamma ((n : ℝ) + lam + 1 / 2) *
      ((2 : ℝ) ^ (1 - 2 * lam) * Real.sqrt Real.pi / Real.Gamma lam) := by
    have hratio : Real.Gamma (lam + 1 / 2) / Real.Gamma (2 * lam) =
        (2 : ℝ) ^ (1 - 2 * lam) * Real.sqrt Real.pi / Real.Gamma lam := by
      rw [div_eq_div_iff hΓ2lam hΓlam]; linear_combination Real.Gamma_mul_Gamma_add_half lam
    dsimp only [c]
    rw [choose_add_sub_one_eq_gamma (by linarith : 0 < 2 * lam),
      show (n : ℝ) + lam - 1 / 2 = (n : ℝ) + (lam + 1 / 2) - 1 by ring,
      choose_add_sub_one_eq_gamma (by linarith : 0 < lam + 1 / 2),
      show (n : ℝ) + (lam + 1 / 2) = (n : ℝ) + lam + 1 / 2 by ring, ← hratio]
    field_simp [hnf, hΓ2lam, hΓhalf, hΓnhalf]
  have h2pow : (2 : ℝ) ^ (2 * lam) * ((2 : ℝ) ^ (1 - 2 * lam)) ^ 2 =
      2 * (2 : ℝ) ^ (1 - 2 * lam) := by
    rw [sq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show 2 * lam + (1 - 2 * lam + (1 - 2 * lam)) = 1 + (1 - 2 * lam) by ring,
      Real.rpow_add two_pos, Real.rpow_one]
  rw [hc_dup, show lam - 1 / 2 + (lam - 1 / 2) + 1 = 2 * lam by ring,
    show 2 * (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = 2 * ((n : ℝ) + lam) by ring,
    show (n : ℝ) + (lam - 1 / 2) + 1 = (n : ℝ) + lam + 1 / 2 by ring,
    show (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = (n : ℝ) + 2 * lam by ring]
  calc _ = ((Real.sqrt Real.pi) ^ 2 * ((2 : ℝ) ^ (2 * lam) * ((2 : ℝ) ^ (1 - 2 * lam)) ^ 2) *
            Real.Gamma ((n : ℝ) + 2 * lam)) /
            (2 * ((n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2)) := by
          field_simp [hΓlam, hΓn2lam, hΓnhalf, hnf, hnlam]
    _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le, h2pow]; field_simp [hnf, hnlam, hΓlam]

private lemma integral_sin_rpow_eq_integral_gegenbauerWeight {lam : ℝ} (g : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * lam) * g (Real.cos θ) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) * g t := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
    (g := fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2) * g t)
    Real.continuous_cos.continuousOn (fun θ _ ↦ Real.hasDerivAt_cos θ)
    (fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  rw [show ∫ θ in (0 : ℝ)..Real.pi,
      ((1 - Real.cos θ ^ 2) ^ (lam - 1 / 2) * g (Real.cos θ)) * (-Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi,
        (1 - Real.cos θ ^ 2) ^ (lam - 1 / 2) * Real.sin θ * g (Real.cos θ)) by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    at hsub
  rw [← neg_inj.mp hsub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp] with θ hθpi hθ
  rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθpi)
  have hrpow : (1 - Real.cos θ ^ 2) ^ (lam - 1 / 2) * Real.sin θ = (Real.sin θ) ^ (2 * lam) := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le,
      show (2 : ℕ) * (lam - 1 / 2) = 2 * lam - 1 by push_cast; ring]
    conv_lhs => rhs; rw [← Real.rpow_one (Real.sin θ)]
    rw [← Real.rpow_add hsin, sub_add_cancel]
  rw [hrpow]

/-- Polar orthogonality on `[0, π]` of `C_m^λ(cos θ)` and `C_n^λ(cos θ)` against `(sin θ)^(2λ)`
for `0 < lam` and `m ≠ n`. -/
theorem integral_sin_rpow_mul_gegenbauerPoly_cos_mul_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * lam) *
      (gegenbauerPoly ℝ lam m).eval (Real.cos θ) *
      (gegenbauerPoly ℝ lam n).eval (Real.cos θ) = 0 := by
  have h := integral_sin_rpow_eq_integral_gegenbauerWeight (lam := lam)
    (fun t ↦ (gegenbauerPoly ℝ lam m).eval t * (gegenbauerPoly ℝ lam n).eval t)
  simp_rw [← mul_assoc] at h
  rw [h, integral_gegenbauerPoly_mul_eq_zero hlam hmn]

/-- Polar `L²` squared norm on `[0, π]` of `C_n^λ(cos θ)` against `(sin θ)^(2λ)` for `0 < lam`. -/
theorem integral_sin_rpow_mul_gegenbauerPoly_cos_sq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * lam) *
      ((gegenbauerPoly ℝ lam n).eval (Real.cos θ)) ^ 2 =
      Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((n : ℝ) + 2 * lam) /
        ((n ! : ℝ) * ((n : ℝ) + lam) * (Real.Gamma lam) ^ 2) := by
  rw [integral_sin_rpow_eq_integral_gegenbauerWeight (lam := lam)
    (fun t ↦ ((gegenbauerPoly ℝ lam n).eval t) ^ 2), integral_gegenbauerPoly_sq hlam n]

end JacobiAndOrthogonality

section TrigonometricExpansion

private lemma choose_step_cos (lam : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose ((k + 1 : ℕ) + lam - 1) (k + 1) =
      ((k : ℝ) + lam) * Ring.choose ((k : ℝ) + lam - 1) k := by
  have h := succ_mul_choose ((k : ℝ) + lam) k
  rwa [show ((k + 1 : ℕ) : ℝ) + lam - 1 = (k : ℝ) + lam by push_cast; ring]

/-- Trigonometric cosine expansion of the Gegenbauer polynomial `C_n^λ(cos θ)` for all `lam : ℝ`,
`n : ℕ`, and `θ : ℝ`. -/
theorem gegenbauerPoly_eval_cos_eq_sum (lam : ℝ) (n : ℕ) (θ : ℝ) :
    (gegenbauerPoly ℝ lam n).eval (Real.cos θ) =
      ∑ k ∈ range (n + 1),
        Ring.choose ((k : ℝ) + lam - 1) k *
        Ring.choose (((n - k : ℕ) : ℝ) + lam - 1) (n - k) *
        Real.cos (((n : ℤ) - 2 * (k : ℤ)) * θ) := by
  let a : ℕ → ℝ := fun k ↦ Ring.choose ((k : ℝ) + lam - 1) k
  let c : ℕ → ℕ → ℝ := fun p q ↦ Real.cos (((p : ℤ) - 2 * (q : ℤ)) * θ)
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ range (m + 1), a k * a (m - k) * c m k
  change (gegenbauerPoly ℝ lam n).eval (Real.cos θ) = S n
  have ha_step : ∀ p : ℕ, ((p : ℝ) + 1) * a (p + 1) = ((p : ℝ) + lam) * a p := choose_step_cos lam
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [S, a, c]
    | 1 =>
      simp only [gegenbauerPoly_one, eval_mul, eval_C, eval_X, S, c, sum_range_succ, range_one,
        sum_singleton, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one, one_mul, mul_one,
        a, Ring.choose_zero_right, add_sub_cancel_left, Ring.choose_one_right]
      push_cast; norm_num; ring
    | m + 2 =>
      have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hrec := eval_gegenbauerPoly_recurrence ℝ lam m (Real.cos θ)
      rw [ih (m + 1) (by omega), ih m (by omega)] at hrec
      apply mul_left_cancel₀ hm2
      have hcos_prod : ∀ j : ℕ,
          2 * Real.cos θ * c (m + 1) j = c (m + 2) j + c (m + 2) (j + 1) := fun j ↦ by
        dsimp only [c]
        have h := Real.two_mul_cos_mul_cos ((((m + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) * θ) θ
        rw [show 2 * Real.cos θ * Real.cos ((((m + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) * θ) =
          2 * Real.cos ((((m + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) * θ) * Real.cos θ by ring, h, add_comm]
        congr 2 <;> push_cast <;> ring
      have hc_shift : ∀ j : ℕ, c m j = c (m + 2) (j + 1) := fun j ↦ by
        dsimp only [c]; congr 1; push_cast; ring
      have hc_end : c (m + 2) (m + 2) = c (m + 2) 0 := by
        dsimp only [c]
        rw [show ((((m + 2 : ℕ) : ℤ) - 2 * ((m + 2 : ℕ) : ℤ)) : ℝ) * θ =
          -((((m + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) * θ) by push_cast; ring, Real.cos_neg]
      have hS1 : 2 * Real.cos θ * S (m + 1) =
          2 * a 0 * a (m + 1) * c (m + 2) 0 +
          (∑ j ∈ range (m + 1), a (j + 1) * a (m - j) * c (m + 2) (j + 1)) +
          (∑ j ∈ range (m + 1), a j * a (m + 1 - j) * c (m + 2) (j + 1)) := by
        have hsp : 2 * Real.cos θ * S (m + 1) =
            (∑ k ∈ range (m + 2), a k * a (m + 1 - k) * c (m + 2) k) +
            (∑ j ∈ range (m + 2), a j * a (m + 1 - j) * c (m + 2) (j + 1)) := by
          dsimp only [S]; rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ ↦ by linear_combination (a j * a (m + 1 - j)) * hcos_prod j
        rw [hsp, sum_range_succ' (fun k ↦ a k * a (m + 1 - k) * c (m + 2) k),
          sum_range_succ (fun j ↦ a j * a (m + 1 - j) * c (m + 2) (j + 1)),
          Nat.sub_zero, Nat.sub_self, hc_end]
        have h1 : ∑ j ∈ range (m + 1), a (j + 1) * a (m + 1 - (j + 1)) * c (m + 2) (j + 1) =
            ∑ j ∈ range (m + 1), a (j + 1) * a (m - j) * c (m + 2) (j + 1) :=
          sum_congr rfl fun j _ ↦ by rw [show m + 1 - (j + 1) = m - j by omega]
        rw [h1]; ring
      have hSm : S m = ∑ j ∈ range (m + 1), a j * a (m - j) * c (m + 2) (j + 1) :=
        sum_congr rfl fun j _ ↦ by rw [hc_shift j]
      have hSm2 : S (m + 2) = 2 * a 0 * a (m + 2) * c (m + 2) 0 +
          ∑ j ∈ range (m + 1), a (j + 1) * a (m + 1 - j) * c (m + 2) (j + 1) := by
        dsimp only [S]
        rw [sum_range_succ, sum_range_succ', Nat.sub_zero, Nat.sub_self, hc_end]
        have h1 : ∑ j ∈ range (m + 1), a (j + 1) * a (m + 2 - (j + 1)) * c (m + 2) (j + 1) =
            ∑ j ∈ range (m + 1), a (j + 1) * a (m + 1 - j) * c (m + 2) (j + 1) :=
          sum_congr rfl fun j _ ↦ by rw [show m + 2 - (j + 1) = m + 1 - j by omega]
        rw [h1]; ring
      have hmid : ((m : ℝ) + 2) * (∑ j ∈ range (m + 1), a (j + 1) * a (m + 1 - j) *
            c (m + 2) (j + 1)) =
          ((m : ℝ) + 1 + lam) * (∑ j ∈ range (m + 1), a (j + 1) * a (m - j) * c (m + 2) (j + 1)) +
          ((m : ℝ) + 1 + lam) * (∑ j ∈ range (m + 1), a j * a (m + 1 - j) * c (m + 2) (j + 1)) -
          ((m : ℝ) + 2 * lam) * (∑ j ∈ range (m + 1), a j * a (m - j) * c (m + 2) (j + 1)) := by
        rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hq := ha_step (m - j)
        rw [show m - j + 1 = m + 1 - j by omega, Nat.cast_sub hjm] at hq
        linear_combination c (m + 2) (j + 1) *
          ((a (m + 1 - j) - a (m - j)) * ha_step j + (a (j + 1) - a j) * hq)
      have hend := ha_step (m + 1)
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring] at hend
      have hgoal : ((m : ℝ) + 2) * S (m + 2) =
          2 * ((m : ℝ) + 1 + lam) * Real.cos θ * S (m + 1) - ((m : ℝ) + 2 * lam) * S m := by
        rw [show 2 * ((m : ℝ) + 1 + lam) * Real.cos θ * S (m + 1) =
          ((m : ℝ) + 1 + lam) * (2 * Real.cos θ * S (m + 1)) by ring, hS1, hSm, hSm2]
        linear_combination hmid + 2 * a 0 * c (m + 2) 0 * hend
      linear_combination -hrec - hgoal

/-- Uniform bound on `|C_n^λ(cos θ)| ≤ C_n^λ(1)` for `0 < lam`. -/
theorem abs_gegenbauerPoly_eval_cos_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (θ : ℝ) :
    |(gegenbauerPoly ℝ lam n).eval (Real.cos θ)| ≤ (gegenbauerPoly ℝ lam n).eval 1 := by
  have h0 := gegenbauerPoly_eval_cos_eq_sum lam n 0
  simp only [Real.cos_zero, mul_zero, mul_one] at h0
  rw [gegenbauerPoly_eval_cos_eq_sum, h0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have h1 : 0 ≤ Ring.choose ((k : ℝ) + lam - 1) k := (choose_add_sub_one_pos hlam k).le
  have h2 : 0 ≤ Ring.choose (((n - k : ℕ) : ℝ) + lam - 1) (n - k) :=
    (choose_add_sub_one_pos hlam (n - k)).le
  rw [abs_mul, abs_of_nonneg (mul_nonneg h1 h2)]
  exact mul_le_of_le_one_right (mul_nonneg h1 h2) (Real.abs_cos_le_one _)

/-- Uniform bound `|C_n^λ(t)| ≤ C_n^λ(1)` for all `t ∈ [-1, 1]` and `0 < lam`. -/
theorem abs_gegenbauerPoly_eval_le_eval_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1) 1) :
    |(gegenbauerPoly ℝ lam n).eval t| ≤ (gegenbauerPoly ℝ lam n).eval 1 := by
  simpa [Real.cos_arccos ht.1 ht.2] using
    abs_gegenbauerPoly_eval_cos_le hlam n (Real.arccos t)

end TrigonometricExpansion

section MonomialExpansion

private lemma mul_eval_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (t : ℝ) :
    t * (gegenbauerPoly ℝ lam m).eval t =
      ((m : ℝ) + 1) / (2 * ((m : ℝ) + lam)) * (gegenbauerPoly ℝ lam (m + 1)).eval t +
      if m = 0 then 0
      else ((m : ℝ) - 1 + 2 * lam) / (2 * ((m : ℝ) + lam)) *
        (gegenbauerPoly ℝ lam (m - 1)).eval t := by
  rcases m with _ | m'
  · simp only [Nat.cast_zero, zero_add, ↓reduceIte, add_zero, gegenbauerPoly_zero,
      gegenbauerPoly_one, eval_one, eval_mul, eval_C, eval_X, mul_one]
    field_simp [(by linarith : 2 * lam ≠ 0)]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrec := eval_gegenbauerPoly_recurrence ℝ lam m' t
    have hden : 2 * (((m' + 1 : ℕ) : ℝ) + lam) ≠ 0 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m']
    push_cast at hden ⊢; field_simp [hden]; linear_combination hrec

/-- Expansion of the monomial `t^n` in the Gegenbauer basis `{C_{n - 2j}^λ(t)}` for `0 < lam`. -/
theorem pow_eq_sum_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (t : ℝ) :
    t ^ n = (n ! : ℝ) / (2 : ℝ) ^ n *
      ∑ j ∈ range (n / 2 + 1),
        ((((n - 2 * j : ℕ) : ℝ) + lam) * Real.Gamma lam /
          ((j ! : ℝ) * Real.Gamma (lam + (n : ℝ) - (j : ℝ) + 1))) *
        (gegenbauerPoly ℝ lam (n - 2 * j)).eval t := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.zero_div, zero_add,
      range_one, sum_singleton, Nat.zero_sub, Nat.cast_zero, add_zero, sub_zero,
      gegenbauerPoly_zero, eval_one, mul_one, one_mul]
    rw [Real.Gamma_add_one hlam.ne']
    field_simp [hlam.ne', (Real.Gamma_pos_of_pos hlam).ne']
  | succ n ih =>
    let coeff : ℕ → ℕ → ℝ := fun m j ↦
      (((m - 2 * j : ℕ) : ℝ) + lam) * Real.Gamma lam /
        ((j ! : ℝ) * Real.Gamma (lam + (m : ℝ) - (j : ℝ) + 1))
    let F1 : ℕ → ℝ := fun k ↦
      ((n : ℝ) - 2 * (k : ℝ) + 1) * Real.Gamma lam /
        (2 * (k ! : ℝ) * Real.Gamma (lam + (n : ℝ) - (k : ℝ) + 1)) *
        (gegenbauerPoly ℝ lam (n + 1 - 2 * k)).eval t
    let F2 : ℕ → ℝ := fun k ↦
      (k : ℝ) * ((n : ℝ) - 2 * (k : ℝ) + 1 + 2 * lam) * Real.Gamma lam /
        (2 * (k ! : ℝ) * Real.Gamma (lam + ((n + 1 : ℕ) : ℝ) - (k : ℝ) + 1)) *
        (gegenbauerPoly ℝ lam (n + 1 - 2 * k)).eval t
    change t ^ (n + 1) = ((n + 1)! : ℝ) / (2 : ℝ) ^ (n + 1) *
      ∑ k ∈ range ((n + 1) / 2 + 1), coeff (n + 1) k *
        (gegenbauerPoly ℝ lam (n + 1 - 2 * k)).eval t
    rw [pow_succ', ih, ← mul_assoc, mul_comm t, mul_assoc, mul_sum]
    have hsplit :
        ∑ j ∈ range (n / 2 + 1),
          t * (coeff n j * (gegenbauerPoly ℝ lam (n - 2 * j)).eval t) =
        (∑ j ∈ range (n / 2 + 1), F1 j) +
        (∑ j ∈ range (n / 2 + 1), if n - 2 * j = 0 then 0 else F2 (j + 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have h2j : 2 * j ≤ n := by have := mem_range.mp hj; omega
      have hpos : (n : ℝ) - 2 * (j : ℝ) + lam ≠ 0 := by
        have : (2 * j : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2j
        linarith
      rw [mul_left_comm, mul_eval_gegenbauerPoly hlam (n - 2 * j) t,
        show n - 2 * j + 1 = n + 1 - 2 * j by omega, mul_add]
      congr 1
      · dsimp only [coeff, F1]; rw [Nat.cast_sub h2j]; push_cast; field_simp [hpos]
      · split_ifs
        · ring
        · dsimp only [coeff, F2]
          have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
          have hΓ : Real.Gamma (lam + (n : ℝ) - (j : ℝ) + 1) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by
              have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j ≤ n)
              linarith)).ne'
          rw [show n - 2 * j - 1 = n + 1 - 2 * (j + 1) by omega,
            show lam + ((n + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) + 1 =
              lam + (n : ℝ) - (j : ℝ) + 1 by push_cast; ring,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_sub h2j]
          push_cast at hj1 ⊢; field_simp [hpos, hj1, hfac, hΓ]; ring
    have hsum1 : ∑ j ∈ range (n / 2 + 1), F1 j = ∑ k ∈ range ((n + 1) / 2 + 1), F1 k := by
      rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [show (q + q) / 2 = q by omega, show (q + q + 1) / 2 = q by omega]
      · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
        conv_rhs => rw [sum_range_succ]
        rw [show F1 (q + 1) = 0 by
          dsimp only [F1]
          rw [show ((2 * q + 1 : ℕ) : ℝ) - 2 * ((q + 1 : ℕ) : ℝ) + 1 = 0 by push_cast; ring,
            zero_mul, zero_div, zero_mul], add_zero]
    have hsum2 :
        (∑ j ∈ range (n / 2 + 1), if n - 2 * j = 0 then 0 else F2 (j + 1)) =
        ∑ k ∈ range ((n + 1) / 2 + 1), F2 k := by
      conv_rhs => rw [sum_range_succ']
      rw [show F2 0 = 0 by simp [F2], add_zero]
      rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [show (q + q) / 2 = q by omega, show (q + q + 1) / 2 = q by omega,
          sum_range_succ, show q + q - 2 * q = 0 by omega]
        simp only [↓reduceIte, add_zero]
        exact sum_congr rfl fun j hj ↦ by
          simp [show q + q - 2 * j ≠ 0 by have := mem_range.mp hj; omega]
      · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
        exact sum_congr rfl fun j hj ↦ by
          simp [show 2 * q + 1 - 2 * j ≠ 0 by have := mem_range.mp hj; omega]
    rw [hsplit, hsum1, hsum2, ← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have h2k : 2 * k ≤ n + 1 := by have := mem_range.mp hk; omega
    have hkn : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ n + 1)
    have hΓpos : 0 < lam + (n : ℝ) - (k : ℝ) + 1 := by linarith
    have hΓstep : Real.Gamma (lam + ((n + 1 : ℕ) : ℝ) - (k : ℝ) + 1) =
        (lam + (n : ℝ) - (k : ℝ) + 1) * Real.Gamma (lam + (n : ℝ) - (k : ℝ) + 1) := by
      rw [show lam + ((n + 1 : ℕ) : ℝ) - (k : ℝ) + 1 = (lam + (n : ℝ) - (k : ℝ) + 1) + 1 by
        push_cast; ring, Real.Gamma_add_one hΓpos.ne']
    have hΓ1 : Real.Gamma (lam + (n : ℝ) - (k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hΓpos).ne'
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    dsimp only [coeff, F1, F2]
    rw [hΓstep, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_sub h2k]
    push_cast; field_simp [hΓ1, hΓpos.ne', hkf, h2n]; ring

/-- Equivalent even-parity filtered form of the monomial expansion `t^n` in the Gegenbauer basis
for `0 < lam`. -/
theorem pow_eq_sum_gegenbauerPoly_filter {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (t : ℝ) :
    t ^ n = (n ! : ℝ) / (2 : ℝ) ^ n *
      ∑ m ∈ (range (n + 1)).filter (fun m ↦ 2 ∣ n - m),
        (((m : ℝ) + lam) * Real.Gamma lam /
          ((((n - m) / 2)! : ℝ) * Real.Gamma (lam + ((n + m : ℕ) : ℝ) / 2 + 1))) *
        (gegenbauerPoly ℝ lam m).eval t := by
  rw [pow_eq_sum_gegenbauerPoly hlam n t]
  congr 1
  refine Finset.sum_nbij' (fun j ↦ n - 2 * j) (fun m ↦ (n - m) / 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj; have := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨j, by omega⟩⟩
  · intro m hm; have hm' := mem_filter.mp hm; have := mem_range.mp hm'.1
    exact mem_range.mpr (by omega)
  · intro j hj; have := mem_range.mp hj; omega
  · intro m hm; have hm' := mem_filter.mp hm; have := mem_range.mp hm'.1
    rcases hm'.2 with ⟨k, hk⟩; omega
  · intro j hj
    have h2j : 2 * j ≤ n := by have := mem_range.mp hj; omega
    have hsum : ((n + (n - 2 * j) : ℕ) : ℝ) / 2 = (n : ℝ) - (j : ℝ) := by
      rw [show n + (n - 2 * j) = 2 * (n - j) by omega, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega)]; ring
    rw [show (n - (n - 2 * j)) / 2 = j by omega, hsum,
      show lam + ((n : ℝ) - (j : ℝ)) + 1 = lam + (n : ℝ) - (j : ℝ) + 1 by ring]

end MonomialExpansion

section ConcreteWitnesses

variable (K : Type*) [Field K] [CharZero K]

/-- Concrete Legendre specialization `C_2^{1/2}(X) = (3/2) X^2 - 1/2`. -/
theorem gegenbauerPoly_half_two :
    gegenbauerPoly K (1 / 2) 2 = C (3 / 2) * X ^ 2 - C (1 / 2) := by
  rw [gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero]
  simp only [Nat.cast_zero, zero_add, mul_one]
  rw [mul_assoc, mul_left_comm X, ← mul_assoc, ← map_mul, ← sq,
    show 2 * ((1 : K) + 1 / 2) / 2 * (2 * (1 / 2)) = 3 / 2 by ring,
    show 2 * (1 / 2 : K) / 2 = 1 / 2 by ring]

/-- Specialization at `lam = 1` recovers Chebyshev polynomials of the second kind:
`C_n^1(X) = U_n(X)` in `K[X]`. -/
theorem gegenbauerPoly_one_eq_chebyshevU (n : ℕ) :
    gegenbauerPoly K 1 n = Polynomial.Chebyshev.U K (n : ℤ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp [Polynomial.Chebyshev.U_one, map_ofNat]
    | k + 2 =>
      rw [gegenbauerPoly_add_two, ih (k + 1) (by omega), ih k (by omega)]
      have hk2 : ((k : K) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      rw [show 2 * ((k : K) + 1 + 1) / ((k : K) + 2) = 2 by field_simp [hk2]; ring,
        show ((k : K) + 2 * 1) / ((k : K) + 2) = 1 by field_simp [hk2],
        map_ofNat, map_one, one_mul]
      have hU := Polynomial.Chebyshev.U_add_two K (k : ℤ)
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at hU
      exact hU.symm

/-- Sharpness witness for `0 < lam`: at `lam = 0`, every positive-degree Gegenbauer polynomial
vanishes identically (`C_{n + 1}^0(X) = 0`). -/
theorem gegenbauerPoly_zero_param_succ (n : ℕ) :
    gegenbauerPoly K 0 (n + 1) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => rw [gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero]; simp
    | k + 2 => rw [gegenbauerPoly_add_two, ih (k + 1) (by omega), ih k (by omega)]; simp

end ConcreteWitnesses

end Polynomial

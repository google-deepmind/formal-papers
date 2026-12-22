module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shifted-Weight $L^2$ Norms for Jacobi and Gegenbauer Polynomials

Develops the linear-interpolant decomposition of `Polynomial.jacobiPoly` modulo `1 - X ^ 2`,
one-sided shifted-weight moments against `(1 - t) ^ (α - 1) * (1 + t) ^ β` and
`(1 - t) ^ α * (1 + t) ^ (β - 1)`, the exact `L²` norm of `Polynomial.jacobiPoly ℝ α β n`
against `(1 - t) ^ (α - 1) * (1 + t) ^ (β - 1)` on `[-1, 1]` for `0 < α` and `0 < β`, and the
Gamma-normalized Gegenbauer-to-Jacobi bridge and shifted-weight `L²` norm against
`(1 - t ^ 2) ^ (lam - 3 / 2)` for `1 / 2 < lam`.

## Main declarations

* `Polynomial.jacobiPoly_sub_linear_interpolant_eq_mul`: algebraic remainder factorization modulo
  `1 - X ^ 2` with degree strictly less than `n` (and `0` for `n ≤ 1`).
* `Polynomial.integral_one_sub_rpow_pred_mul_one_add_rpow_jacobiPoly`,
  `Polynomial.integral_one_sub_rpow_mul_one_add_rpow_pred_jacobiPoly`: exact one-sided shifted
  moments of `jacobiPoly ℝ α β n` on `[-1, 1]`.
* `Polynomial.integral_jacobiPoly_shifted_weight_sq`: exact `L²` squared norm of
  `jacobiPoly ℝ α β n` against `(1 - t) ^ (α - 1) * (1 + t) ^ (β - 1)` for `0 < α`, `0 < β`.
* `Polynomial.gegenbauerPoly_eq_jacobiPoly_gamma`,
  `Polynomial.integral_gegenbauerPoly_shifted_weight_sq`: Gamma-ratio Gegenbauer-to-Jacobi
  bridge and exact `L²` squared norm of `gegenbauerPoly ℝ lam n` against
  `(1 - t ^ 2) ^ (lam - 3 / 2)` for `1 / 2 < lam`.
* `Polynomial.not_intervalIntegrable_one_sub_sq_inv`: sharpness at `α = 0` / `lam = 1 / 2`.

## References

* C. Quesne, *Comment on `Exact solution of the position-dependent effective mass and angular
  frequency Schr\"odinger equation: harmonic oscillator model with quantized confinement
  parameter'*, arXiv:2105.02707 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

section Algebraic

/-- Over any characteristic-zero field `K`, subtracting the linear interpolant at `±1` from
`jacobiPoly K α β n` produces a multiple of `1 - X ^ 2` whose quotient `Q` satisfies
`Q.degree < n` (and `Q = 0` when `n ≤ 1`). -/
theorem jacobiPoly_sub_linear_interpolant_eq_mul {K : Type*} [Field K] [CharZero K]
    (α β : K) (n : ℕ) :
    ∃ Q : K[X], Q.degree < (n : WithBot ℕ) ∧ (n ≤ 1 → Q = 0) ∧
      jacobiPoly K α β n =
        C (((jacobiPoly K α β n).eval 1 + (jacobiPoly K α β n).eval (-1)) / 2) +
          C (((jacobiPoly K α β n).eval 1 - (jacobiPoly K α β n).eval (-1)) / 2) * X +
          (1 - X ^ 2) * Q := by
  let p1 : K := (jacobiPoly K α β n).eval 1
  let pm1 : K := (jacobiPoly K α β n).eval (-1)
  let L : K[X] := C ((p1 + pm1) / 2) + C ((p1 - pm1) / 2) * X
  let R : K[X] := jacobiPoly K α β n - L
  have hL1 : L.eval 1 = p1 := by
    simp only [L, eval_add, eval_mul, eval_C, eval_X]; ring
  have hLm1 : L.eval (-1) = pm1 := by
    simp only [L, eval_add, eval_mul, eval_C, eval_X]; ring
  have hR1 : R.IsRoot 1 := by simp [R, p1, hL1]
  obtain ⟨S, hS⟩ := dvd_iff_isRoot.mpr hR1
  have hRm1 : R.eval (-1) = 0 := by simp [R, pm1, hLm1]
  rw [hS, eval_mul, eval_sub, eval_X, eval_C] at hRm1
  have hSm1 : S.IsRoot (-1) := by
    have hneg2 : (-1 : K) - 1 ≠ 0 := by
      intro h
      have : (2 : K) = 0 := by linear_combination -h
      exact two_ne_zero this
    exact (mul_eq_zero.mp hRm1).resolve_left hneg2
  obtain ⟨T, hT⟩ := dvd_iff_isRoot.mpr hSm1
  have hR_eq : R = (1 - X ^ 2) * (-T) := by
    calc R = (X - C 1) * S := hS
      _ = (X - C 1) * ((X - C (-1)) * T) := by rw [hT]
      _ = (1 - X ^ 2) * (-T) := by simp only [map_neg, map_one]; ring
  have hR_deg : R.degree ≤ (n : WithBot ℕ) := by
    refine (degree_sub_le _ _).trans (max_le (degree_jacobiPoly_le K α β n) ?_)
    cases n with
    | zero =>
      have hp : p1 = 1 ∧ pm1 = 1 := by simp [p1, pm1]
      have hL0 : L = 1 := by
        simp only [L, hp.1, hp.2, sub_self, zero_div, map_zero, zero_mul, add_zero]
        norm_num
      rw [hL0]
      simp
    | succ m =>
      have hL_deg : L.degree ≤ ((1 : ℕ) : WithBot ℕ) :=
        (degree_add_le _ _).trans (max_le (degree_C_le.trans (by simp))
          ((degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by simp))))
      exact hL_deg.trans (by exact_mod_cast (show 1 ≤ m + 1 by omega))
  have h2_le : -T ≠ 0 → 2 + (-T).natDegree ≤ n := by
    intro hT0
    have h1x2 : (1 - X ^ 2 : K[X]) = -X ^ 2 + 1 := by ring
    have hdeg1x2 : (1 - X ^ 2 : K[X]).degree = ((2 : ℕ) : WithBot ℕ) := by
      rw [h1x2]
      compute_degree!
    have hmul_deg : R.degree = ((2 + (-T).natDegree : ℕ) : WithBot ℕ) := by
      rw [hR_eq, degree_mul, hdeg1x2, degree_eq_natDegree hT0, Nat.cast_add]
    have hle : ((2 + (-T).natDegree : ℕ) : WithBot ℕ) ≤ (n : WithBot ℕ) := hmul_deg ▸ hR_deg
    exact_mod_cast hle
  refine ⟨-T, ?_, ?_, ?_⟩
  · by_cases hT0 : -T = 0
    · simp [hT0]
    · rw [degree_eq_natDegree hT0]
      simpa using WithBot.coe_lt_coe.mpr (show (-T).natDegree < n by have := h2_le hT0; omega)
  · intro hn1
    by_contra hT0
    have := h2_le hT0
    omega
  · calc jacobiPoly K α β n = L + R := by simp [R]
      _ = L + (1 - X ^ 2) * (-T) := by rw [hR_eq]

end Algebraic

section Integrals

private lemma choose_add_sub_one_eq_gamma_local {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Ring.choose ((n : ℝ) + r - 1) n =
      Real.Gamma ((n : ℝ) + r) / ((n ! : ℝ) * Real.Gamma r) := by
  have h2 : Real.Gamma ((n : ℝ) + r) = (ascPochhammer ℝ n).eval r * Real.Gamma r := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hev : (ascPochhammer ℝ (k + 1)).eval r = (ascPochhammer ℝ k).eval r * (r + k) := by
        simp [ascPochhammer_succ_right]
      rw [hev, Nat.cast_succ, show (k : ℝ) + 1 + r = ((k : ℝ) + r) + 1 by ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k]), ih]
      ring
  have h1 : (n ! : ℝ) * Ring.choose ((n : ℝ) + r - 1) n = (ascPochhammer ℝ n).eval r := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
    simpa [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] using h
  rw [← h1] at h2
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓ : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  rw [eq_div_iff (mul_ne_zero hn hΓ), h2]
  ring

/-- Exact one-sided shifted Jacobi moment on `[-1, 1]` for `0 < α` and `-1 < β`:
`∫ t in (-1)..1, (1 - t) ^ (α - 1) * (1 + t) ^ β * P_n^{(α, β)}(t) =
2 ^ (α + β) * Γ(α) * Γ(n + β + 1) / Γ(n + α + β + 1)`. -/
theorem integral_one_sub_rpow_pred_mul_one_add_rpow_jacobiPoly {α β : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t) ^ (α - 1) * (1 + t) ^ β * (jacobiPoly ℝ α β n).eval t =
      2 ^ (α + β) * Real.Gamma α * Real.Gamma ((n : ℝ) + β + 1) /
        Real.Gamma ((n : ℝ) + α + β + 1) := by
  induction n with
  | zero =>
    have h0 := integral_jacobiPoly_zero_sq (show -1 < α - 1 by linarith) hβ
    simp only [jacobiPoly_zero, eval_one, one_pow, mul_one, Nat.cast_zero, zero_add] at h0 ⊢
    rw [show α - 1 + β + 1 = α + β by ring, show α - 1 + 1 = α by ring] at h0
    have hbeta : ProbabilityTheory.beta α (β + 1) =
        Real.Gamma α * Real.Gamma (β + 1) / Real.Gamma (α + (β + 1)) := rfl
    rw [h0, hbeta, show α + (β + 1) = α + β + 1 by ring]
    ring
  | succ m ih =>
    have hint_rhs :
        ∫ t in (-1 : ℝ)..1, (1 - t) ^ (α - 1) * (1 + t) ^ β *
          (jacobiPoly ℝ (α - 1) β (m + 1)).eval t = 0 := by
      have hdeg : (1 : ℝ[X]).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_one]
        exact WithBot.coe_lt_coe.mpr (Nat.succ_pos m)
      simpa [mul_assoc] using
        integral_jacobiWeight_mul_poly_eq_zero (show -1 < α - 1 by linarith) hβ (m + 1) hdeg
    have hint_lhs :
        (2 * ((m : ℝ) + 1) + α + β) *
          (∫ t in (-1 : ℝ)..1, (1 - t) ^ (α - 1) * (1 + t) ^ β *
            (jacobiPoly ℝ (α - 1) β (m + 1)).eval t) =
        ((m : ℝ) + 1 + α + β) *
          (∫ t in (-1 : ℝ)..1, (1 - t) ^ (α - 1) * (1 + t) ^ β *
            (jacobiPoly ℝ α β (m + 1)).eval t) -
        ((m : ℝ) + 1 + β) *
          (∫ t in (-1 : ℝ)..1, (1 - t) ^ (α - 1) * (1 + t) ^ β *
            (jacobiPoly ℝ α β m).eval t) := by
      have hi1 : IntervalIntegrable
          (fun t ↦ (1 - t) ^ (α - 1) * (1 + t) ^ β * (jacobiPoly ℝ α β (m + 1)).eval t)
          volume (-1) 1 :=
        intervalIntegrable_jacobiWeight_mul (by linarith) hβ
          (jacobiPoly ℝ α β (m + 1)).continuous.continuousOn
      have hi2 : IntervalIntegrable
          (fun t ↦ (1 - t) ^ (α - 1) * (1 + t) ^ β * (jacobiPoly ℝ α β m).eval t)
          volume (-1) 1 :=
        intervalIntegrable_jacobiWeight_mul (by linarith) hβ
          (jacobiPoly ℝ α β m).continuous.continuousOn
      have heq1 :
          (fun t ↦ (2 * ((m : ℝ) + 1) + α + β) *
            ((1 - t) ^ (α - 1) * (1 + t) ^ β * (jacobiPoly ℝ (α - 1) β (m + 1)).eval t)) =
          (fun t ↦ ((m : ℝ) + 1 + α + β) *
              ((1 - t) ^ (α - 1) * (1 + t) ^ β * (jacobiPoly ℝ α β (m + 1)).eval t) -
            ((m : ℝ) + 1 + β) *
              ((1 - t) ^ (α - 1) * (1 + t) ^ β * (jacobiPoly ℝ α β m).eval t)) := by
        ext t
        have hpol := congrArg (eval t) (jacobiPoly_param_shift_alpha_cleared ℝ α β m)
        simp only [eval_mul, eval_sub, eval_C] at hpol
        linear_combination (1 - t) ^ (α - 1) * (1 + t) ^ β * hpol
      rw [← intervalIntegral.integral_const_mul, heq1,
        intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hint_rhs, mul_zero] at hint_lhs
    have hrec :
        ((m : ℝ) + 1 + α + β) *
          (∫ t in (-1 : ℝ)..1, (1 - t) ^ (α - 1) * (1 + t) ^ β *
            (jacobiPoly ℝ α β (m + 1)).eval t) =
        ((m : ℝ) + 1 + β) *
          (∫ t in (-1 : ℝ)..1, (1 - t) ^ (α - 1) * (1 + t) ^ β *
            (jacobiPoly ℝ α β m).eval t) := by linarith
    have hm1 : (m : ℝ) + 1 + α + β ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hint_val :
        ∫ t in (-1 : ℝ)..1, (1 - t) ^ (α - 1) * (1 + t) ^ β *
          (jacobiPoly ℝ α β (m + 1)).eval t =
        ((m : ℝ) + 1 + β) / ((m : ℝ) + 1 + α + β) *
          (2 ^ (α + β) * Real.Gamma α * Real.Gamma ((m : ℝ) + β + 1) /
            Real.Gamma ((m : ℝ) + α + β + 1)) := by
      rw [ih] at hrec
      field_simp [hm1]
      linear_combination hrec
    have hΓmβ : Real.Gamma (((m + 1 : ℕ) : ℝ) + β + 1) =
        ((m : ℝ) + β + 1) * Real.Gamma ((m : ℝ) + β + 1) := by
      rw [show (((m + 1 : ℕ) : ℝ) + β + 1) = ((m : ℝ) + β + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m])]
    have hΓmαβ : Real.Gamma (((m + 1 : ℕ) : ℝ) + α + β + 1) =
        ((m : ℝ) + α + β + 1) * Real.Gamma ((m : ℝ) + α + β + 1) := by
      rw [show (((m + 1 : ℕ) : ℝ) + α + β + 1) = ((m : ℝ) + α + β + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m])]
    have hΓ_ne : Real.Gamma ((m : ℝ) + α + β + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hmαβ : (m : ℝ) + α + β + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hint_val, hΓmβ, hΓmαβ, show (m : ℝ) + 1 + α + β = (m : ℝ) + α + β + 1 by ring,
      show (m : ℝ) + 1 + β = (m : ℝ) + β + 1 by ring]
    field_simp [hmαβ, hΓ_ne]

/-- Symmetric one-sided shifted Jacobi moment on `[-1, 1]` for `-1 < α` and `0 < β`:
`∫ t in (-1)..1, (1 - t) ^ α * (1 + t) ^ (β - 1) * P_n^{(α, β)}(t) =
(-1) ^ n * 2 ^ (α + β) * Γ(β) * Γ(n + α + 1) / Γ(n + α + β + 1)`. -/
theorem integral_one_sub_rpow_mul_one_add_rpow_pred_jacobiPoly {α β : ℝ}
    (hα : -1 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ (β - 1) * (jacobiPoly ℝ α β n).eval t =
      (-1 : ℝ) ^ n * 2 ^ (α + β) * Real.Gamma β * Real.Gamma ((n : ℝ) + α + 1) /
        Real.Gamma ((n : ℝ) + α + β + 1) := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun t : ℝ ↦ (1 + t) ^ α * (1 - t) ^ (β - 1) * (jacobiPoly ℝ α β n).eval (-t))
  simp only [neg_neg] at hcomp
  have hcongr :
      ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ (β - 1) * (jacobiPoly ℝ α β n).eval t =
        (-1 : ℝ) ^ n *
          ∫ t in (-1 : ℝ)..1, (1 - t) ^ (β - 1) * (1 + t) ^ α *
            (jacobiPoly ℝ β α n).eval t := by
    rw [← intervalIntegral.integral_const_mul]
    calc ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ (β - 1) * (jacobiPoly ℝ α β n).eval t
        = ∫ t in (-1 : ℝ)..1, (1 + t) ^ α * (1 - t) ^ (β - 1) *
            (jacobiPoly ℝ α β n).eval (-t) := by
          rw [← hcomp]
          exact intervalIntegral.integral_congr fun t _ ↦ by
            rw [show 1 - t = 1 + -t by ring, show 1 + t = 1 - -t by ring]
      _ = ∫ t in (-1 : ℝ)..1, (-1 : ℝ) ^ n *
            ((1 - t) ^ (β - 1) * (1 + t) ^ α * (jacobiPoly ℝ β α n).eval t) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [jacobiPoly_eval_neg]; ring
  rw [hcongr, integral_one_sub_rpow_pred_mul_one_add_rpow_jacobiPoly hβ hα n]
  rw [add_comm β α]
  ring_nf

/-- Exact shifted-weight `L²` squared norm of `jacobiPoly ℝ α β n` on `[-1, 1]` for `0 < α`
and `0 < β`:
`∫ t in (-1)..1, (1 - t) ^ (α - 1) * (1 + t) ^ (β - 1) * (P_n^{(α, β)}(t)) ^ 2 =
2 ^ (α + β - 1) * ((α + β) * Γ(n + α + 1) * Γ(n + β + 1)) /
(n ! * α * β * Γ(n + α + β + 1))`. -/
theorem integral_jacobiPoly_shifted_weight_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1,
        (1 - t) ^ (α - 1) * (1 + t) ^ (β - 1) * ((jacobiPoly ℝ α β n).eval t) ^ 2 =
      2 ^ (α + β - 1) * ((α + β) * Real.Gamma ((n : ℝ) + α + 1) *
          Real.Gamma ((n : ℝ) + β + 1)) /
        ((n ! : ℝ) * α * β * Real.Gamma ((n : ℝ) + α + β + 1)) := by
  obtain ⟨Q, hQdeg, _, hdecomp⟩ := jacobiPoly_sub_linear_interpolant_eq_mul (K := ℝ) α β n
  set P := jacobiPoly ℝ α β n
  set p1 : ℝ := P.eval 1
  set pm1 : ℝ := P.eval (-1)
  have hpoint : ∀ t : ℝ, P.eval t =
      (p1 / 2) * (1 + t) + (pm1 / 2) * (1 - t) + (1 - t ^ 2) * Q.eval t := by
    intro t
    have hev := congrArg (eval t) hdecomp
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one] at hev
    rw [hev]; ring
  have hcongr :
      ∫ t in (-1 : ℝ)..1, (1 - t) ^ (α - 1) * (1 + t) ^ (β - 1) * (P.eval t) ^ 2 =
        ∫ t in (-1 : ℝ)..1,
          ((p1 / 2) * ((1 - t) ^ (α - 1) * (1 + t) ^ β * P.eval t) +
            (pm1 / 2) * ((1 - t) ^ α * (1 + t) ^ (β - 1) * P.eval t) +
            ((1 - t) ^ α * (1 + t) ^ β * Q.eval t * P.eval t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht1 ht
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have h1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have hα_sub : (1 - t) ^ α = (1 - t) ^ (α - 1) * (1 - t) := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add h1mt, Real.rpow_one]
    have hβ_sub : (1 + t) ^ β = (1 + t) ^ (β - 1) * (1 + t) := by
      conv_lhs => rw [show β = (β - 1) + 1 by ring, Real.rpow_add h1pt, Real.rpow_one]
    rw [sq, hpoint t, hα_sub, hβ_sub]
    ring
  have hi1 : IntervalIntegrable
      (fun t ↦ (p1 / 2) * ((1 - t) ^ (α - 1) * (1 + t) ^ β * P.eval t)) volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith)
      P.continuous.continuousOn).const_mul _
  have hi2 : IntervalIntegrable
      (fun t ↦ (pm1 / 2) * ((1 - t) ^ α * (1 + t) ^ (β - 1) * P.eval t)) volume (-1) 1 :=
    (intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith)
      P.continuous.continuousOn).const_mul _
  have hi3 : IntervalIntegrable
      (fun t ↦ (1 - t) ^ α * (1 + t) ^ β * Q.eval t * P.eval t) volume (-1) 1 := by
    simpa [mul_assoc] using intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith)
      (Q.continuous.mul P.continuous).continuousOn
  have hQ0 : ∫ t in (-1 : ℝ)..1, (1 - t) ^ α * (1 + t) ^ β * Q.eval t * P.eval t = 0 :=
    integral_jacobiWeight_mul_poly_eq_zero (by linarith) (by linarith) n hQdeg
  rw [hcongr, intervalIntegral.integral_add (hi1.add hi2) hi3, hQ0, add_zero,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_one_sub_rpow_pred_mul_one_add_rpow_jacobiPoly hα (by linarith) n,
    integral_one_sub_rpow_mul_one_add_rpow_pred_jacobiPoly (by linarith) hβ n]
  have hp1 : p1 = Real.Gamma ((n : ℝ) + α + 1) / ((n ! : ℝ) * α * Real.Gamma α) := by
    dsimp only [p1, P]
    rw [eval_one_jacobiPoly, show α + (n : ℝ) = (n : ℝ) + (α + 1) - 1 by ring,
      choose_add_sub_one_eq_gamma_local (by linarith : 0 < α + 1) n,
      Real.Gamma_add_one hα.ne', show (n : ℝ) + (α + 1) = (n : ℝ) + α + 1 by ring]
    ring
  have hpm1 : pm1 = (-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) + β + 1) /
      ((n ! : ℝ) * β * Real.Gamma β) := by
    dsimp only [pm1, P]
    rw [eval_neg_one_jacobiPoly, show β + (n : ℝ) = (n : ℝ) + (β + 1) - 1 by ring,
      choose_add_sub_one_eq_gamma_local (by linarith : 0 < β + 1) n,
      Real.Gamma_add_one hβ.ne', show (n : ℝ) + (β + 1) = (n : ℝ) + β + 1 by ring]
    ring
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpow2 : (2 : ℝ) ^ (α + β) = 2 * 2 ^ (α + β - 1) := by
    conv_lhs => rw [show α + β = (α + β - 1) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
    ring
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hΓsum : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hterm2 :
      pm1 / 2 * ((-1 : ℝ) ^ n * 2 ^ (α + β) * Real.Gamma β *
        Real.Gamma ((n : ℝ) + α + 1) / Real.Gamma ((n : ℝ) + α + β + 1)) =
      2 ^ (α + β - 1) * Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
        ((n ! : ℝ) * β * Real.Gamma ((n : ℝ) + α + β + 1)) := by
    rw [hpm1, hpow2]
    have hmul :
        ((-1 : ℝ) ^ n * Real.Gamma ((n : ℝ) + β + 1) / ((n ! : ℝ) * β * Real.Gamma β) / 2) *
          ((-1 : ℝ) ^ n * (2 * 2 ^ (α + β - 1)) * Real.Gamma β *
            Real.Gamma ((n : ℝ) + α + 1) / Real.Gamma ((n : ℝ) + α + β + 1)) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (2 ^ (α + β - 1) * Real.Gamma ((n : ℝ) + α + 1) *
          Real.Gamma ((n : ℝ) + β + 1) * 2 * Real.Gamma β) /
          (2 * ((n ! : ℝ) * β * Real.Gamma β * Real.Gamma ((n : ℝ) + α + β + 1))) := by ring
    rw [hmul, hsign, one_mul]
    field_simp [hnf, hβ.ne', hΓβ, hΓsum]
  rw [hterm2, hp1, hpow2]
  field_simp [hnf, hα.ne', hβ.ne', hΓα, hΓβ, hΓsum]
  ring

/-- Gamma-ratio bridge expressing `gegenbauerPoly ℝ lam n` as a scalar multiple of
`jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n` for `0 < lam`. -/
theorem gegenbauerPoly_eq_jacobiPoly_gamma {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    gegenbauerPoly ℝ lam n =
      C (Real.Gamma ((n : ℝ) + 2 * lam) * Real.Gamma (lam + 1 / 2) /
          (Real.Gamma (2 * lam) * Real.Gamma ((n : ℝ) + lam + 1 / 2))) *
        jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n := by
  rw [gegenbauerPoly_eq_C_mul_jacobiPoly hlam n]
  congr 2
  rw [choose_add_sub_one_eq_gamma_local (by linarith : 0 < 2 * lam) n,
    show (n : ℝ) + lam - 1 / 2 = (n : ℝ) + (lam + 1 / 2) - 1 by ring,
    choose_add_sub_one_eq_gamma_local (by linarith : 0 < lam + 1 / 2) n,
    show (n : ℝ) + (lam + 1 / 2) = (n : ℝ) + lam + 1 / 2 by ring]
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓ1 : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ2 : Real.Gamma (lam + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ3 : Real.Gamma ((n : ℝ) + lam + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  field_simp [hnf, hΓ1, hΓ2, hΓ3]

/-- Exact shifted-weight `L²` squared norm of `gegenbauerPoly ℝ lam n` on `[-1, 1]` against
`(1 - t ^ 2) ^ (lam - 3 / 2)` for `1 / 2 < lam`. -/
theorem integral_gegenbauerPoly_shifted_weight_sq {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) ^ (lam - 3 / 2) * ((gegenbauerPoly ℝ lam n).eval t) ^ 2 =
      2 ^ (2 * lam - 1) * Real.Gamma ((n : ℝ) + 2 * lam) *
          (Real.Gamma (lam + 1 / 2)) ^ 2 /
        ((n ! : ℝ) * (lam - 1 / 2) * (Real.Gamma (2 * lam)) ^ 2) := by
  have hlam_pos : 0 < lam := by linarith
  have hα : 0 < lam - 1 / 2 := by linarith
  set c : ℝ :=
    Real.Gamma ((n : ℝ) + 2 * lam) * Real.Gamma (lam + 1 / 2) /
      (Real.Gamma (2 * lam) * Real.Gamma ((n : ℝ) + lam + 1 / 2))
  have hcongr :
      ∫ t in (-1 : ℝ)..1,
          (1 - t ^ 2) ^ (lam - 3 / 2) * ((gegenbauerPoly ℝ lam n).eval t) ^ 2 =
        c ^ 2 * ∫ t in (-1 : ℝ)..1,
          (1 - t) ^ (lam - 1 / 2 - 1) * (1 + t) ^ (lam - 1 / 2 - 1) *
            ((jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).eval t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht1 ht
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1pt : 0 ≤ 1 + t := by linarith [ht.1]
    have hbridge := congrArg (eval t) (gegenbauerPoly_eq_jacobiPoly_gamma hlam_pos n)
    simp only [eval_mul, eval_C] at hbridge
    rw [hbridge, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1mt h1pt,
      show lam - 3 / 2 = lam - 1 / 2 - 1 by ring]
    ring
  rw [hcongr, integral_jacobiPoly_shifted_weight_sq hα hα n]
  have hpow2 : (2 : ℝ) ^ (lam - 1 / 2 + (lam - 1 / 2) - 1) * (lam - 1 / 2 + (lam - 1 / 2)) =
      2 ^ (2 * lam - 1) * (lam - 1 / 2) := by
    have h2 : (2 : ℝ) ^ (2 * lam - 1) = 2 * 2 ^ (2 * lam - 2) := by
      conv_lhs => rw [show 2 * lam - 1 = (2 * lam - 2) + 1 by ring,
        Real.rpow_add two_pos, Real.rpow_one]
      ring
    rw [show lam - 1 / 2 + (lam - 1 / 2) - 1 = 2 * lam - 2 by ring,
      show lam - 1 / 2 + (lam - 1 / 2) = 2 * (lam - 1 / 2) by ring, h2]
    ring
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓ2lam : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓnhalf : Real.Gamma ((n : ℝ) + lam + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hΓn2lam : Real.Gamma ((n : ℝ) + 2 * lam) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  rw [show (n : ℝ) + (lam - 1 / 2) + 1 = (n : ℝ) + lam + 1 / 2 by ring,
    show (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = (n : ℝ) + 2 * lam by ring]
  dsimp only [c]
  rw [show 2 ^ (lam - 1 / 2 + (lam - 1 / 2) - 1) *
      ((lam - 1 / 2 + (lam - 1 / 2)) * Real.Gamma ((n : ℝ) + lam + 1 / 2) *
        Real.Gamma ((n : ℝ) + lam + 1 / 2)) =
      (2 ^ (lam - 1 / 2 + (lam - 1 / 2) - 1) * (lam - 1 / 2 + (lam - 1 / 2))) *
        (Real.Gamma ((n : ℝ) + lam + 1 / 2) * Real.Gamma ((n : ℝ) + lam + 1 / 2)) by ring,
    hpow2]
  field_simp [hnf, hα.ne', hΓ2lam, hΓnhalf, hΓn2lam]

/-- Sharpness of the `0 < α` and `1 / 2 < lam` boundary: `(1 - t ^ 2) ^ (-1 : ℝ)` is not
interval integrable on `[-1, 1]`. -/
theorem not_intervalIntegrable_one_sub_sq_inv :
    ¬ IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(1 : ℝ))) volume (-1) 1 := by
  intro h
  have h01 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(1 : ℝ))) volume 0 1 :=
    h.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
        Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hmul : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(1 : ℝ)) * (1 + t)) volume 0 1 :=
    h01.mul_continuousOn (continuous_const.add continuous_id).continuousOn
  have hinv : IntervalIntegrable (fun t : ℝ ↦ (1 - t)⁻¹) volume 0 1 := by
    refine hmul.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
    rw [Real.rpow_neg_one, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, mul_inv,
      mul_assoc, inv_mul_cancel₀ h1pt, mul_one]
  have hzero : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 := by
    have hiff := IntervalIntegrable.comp_sub_left_iff (f := fun x : ℝ ↦ x⁻¹) (a := 0) (b := 1) 1
    simp only [sub_self, sub_zero] at hiff
    exact hiff.mp hinv.symm
  have hbad := (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).mp hzero
  norm_num [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hbad

end Integrals

end Polynomial

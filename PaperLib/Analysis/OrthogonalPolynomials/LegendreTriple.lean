module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Orthonormal Legendre Polynomials, Shift Integrals, and Adams' Triple Product Formula

Develops the canonical $L^2([-1, 1])$-orthonormal Legendre polynomials
`Polynomial.orthonormalLegendre` in `ℝ[X]`, their identification with
`Polynomial.orthonormalJacobiPoly 0 0 n`, Sturm–Liouville uniform bounds on `[-1, 1]`, exact
indefinite shift integrals on `[-1, τ]` for classical and orthonormal Legendre polynomials, the
rational Adams–Neumann (1878) triple product coefficient `Polynomial.legendreTripleCoeff`, Adams'
triple integral formula and product linearization in `ℚ[X]`, and the orthonormal Legendre triple
integral `Polynomial.orthonormalLegendreTriple` with triangular selection rules and low-degree
benchmarks.

## Main declarations

* **Canonical $L^2([-1, 1])$-orthonormal Legendre polynomials**:
  `Polynomial.orthonormalLegendre`, `Polynomial.orthonormalLegendre_def`,
  `Polynomial.eval_orthonormalLegendre`, `Polynomial.orthonormalLegendre_eq_orthonormalJacobiPoly`,
  `Polynomial.orthonormalLegendre_zero`, `Polynomial.eval_orthonormalLegendre_zero`,
  `Polynomial.orthonormalLegendre_one`, `Polynomial.eval_orthonormalLegendre_one`,
  `Polynomial.orthonormalLegendre_two`, `Polynomial.eval_orthonormalLegendre_two`,
  `Polynomial.eval_one_orthonormalLegendre`, `Polynomial.eval_neg_one_orthonormalLegendre`,
  `Polynomial.orthonormalLegendre_comp_neg`, `Polynomial.eval_neg_orthonormalLegendre`,
  `Polynomial.degree_orthonormalLegendre`, `Polynomial.natDegree_orthonormalLegendre`,
  `Polynomial.orthonormalLegendre_ne_zero`, `Polynomial.leadingCoeff_orthonormalLegendre`,
  `Polynomial.leadingCoeff_orthonormalLegendre_pos`, `Polynomial.integral_orthonormalLegendre_mul`,
  `Polynomial.integral_orthonormalLegendre_sq`, `Polynomial.abs_aeval_legendre_le_one`,
  `Polynomial.abs_eval_orthonormalLegendre_le`,
  `Polynomial.exists_gt_sqrt_eval_orthonormalLegendre_off_Icc`.
* **Indefinite integral shift identities on `[-1, τ]`**:
  `Polynomial.integral_aeval_legendre_zero`, `Polynomial.integral_aeval_legendre_of_pos`,
  `Polynomial.integral_orthonormalLegendre_zero`,
  `Polynomial.integral_orthonormalLegendre_of_pos`.
* **Adams–Neumann triple integral & product linearization**:
  `Polynomial.legendreTripleCoeff`, `Polynomial.legendreTripleCoeff_def`,
  `Polynomial.legendreTripleCoeff_comm_left`, `Polynomial.legendreTripleCoeff_comm_right`,
  `Polynomial.legendreTripleCoeff_rotate`, `Polynomial.legendreTripleCoeff_nonneg`,
  `Polynomial.legendreTripleCoeff_pos_iff`, `Polynomial.legendreTripleCoeff_eq_zero_of_odd`,
  `Polynomial.legendreTripleCoeff_eq_zero_of_lt_dist`, `Polynomial.legendreTripleCoeff_zero_left`,
  `Polynomial.integral_aeval_legendre_mul_three`, `Polynomial.legendre_mul_legendre`.
* **Orthonormal Legendre triple integral**:
  `Polynomial.orthonormalLegendreTriple`, `Polynomial.orthonormalLegendreTriple_def`,
  `Polynomial.orthonormalLegendreTriple_comm_left`,
  `Polynomial.orthonormalLegendreTriple_comm_right`, `Polynomial.orthonormalLegendreTriple_rotate`,
  `Polynomial.orthonormalLegendreTriple_eq_mul_legendreTripleCoeff`,
  `Polynomial.orthonormalLegendreTriple_nonneg`, `Polynomial.orthonormalLegendreTriple_pos_iff`,
  `Polynomial.orthonormalLegendreTriple_eq`, `Polynomial.orthonormalLegendreTriple_eq_ite_abs_sub`,
  `Polynomial.orthonormalLegendreTriple_eq_zero_of_odd`,
  `Polynomial.orthonormalLegendreTriple_eq_zero_of_gt_dist`,
  `Polynomial.orthonormalLegendre_mul_orthonormalLegendre`,
  `Polynomial.orthonormalLegendreTriple_zero_zero_zero`,
  `Polynomial.orthonormalLegendreTriple_one_one_zero`,
  `Polynomial.orthonormalLegendreTriple_one_one_two`,
  `Polynomial.orthonormalLegendreTriple_one_one_one`.

## References

* Stefano Pozza, Niel Van Buggenhout, *A $\star$-product solver with spectral accuracy for
  non-autonomous ordinary differential equations*, arXiv:2209.15533 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

open Finset MeasureTheory Set
open scoped Nat

namespace Polynomial

/-! ### 1. Canonical $L^2([-1, 1])$-Orthonormal Legendre Polynomials -/

section OrthonormalLegendre

/-- The `n`-th canonical `L²([-1, 1])`-orthonormal Legendre polynomial in `ℝ[X]`,
`pₙ(X) = √((2n + 1) / 2) Pₙ(X)`. -/
@[expose] noncomputable def orthonormalLegendre (n : ℕ) : ℝ[X] :=
  C (Real.sqrt ((2 * (n : ℝ) + 1) / 2)) * (legendre n).map (algebraMap ℚ ℝ)

/-- Definitional expansion of `Polynomial.orthonormalLegendre`. -/
theorem orthonormalLegendre_def (n : ℕ) :
    orthonormalLegendre n =
      C (Real.sqrt ((2 * (n : ℝ) + 1) / 2)) * (legendre n).map (algebraMap ℚ ℝ) :=
  rfl

/-- Evaluating `orthonormalLegendre n` at `x : ℝ` scales `aeval x (legendre n)` by
`√((2n + 1) / 2)`. -/
@[grind =]
theorem eval_orthonormalLegendre (n : ℕ) (x : ℝ) :
    (orthonormalLegendre n).eval x =
      Real.sqrt ((2 * (n : ℝ) + 1) / 2) * aeval x (legendre n) := by
  rw [orthonormalLegendre_def, eval_mul, eval_C, eval_map, aeval_def]

/-- Bridge identifying `orthonormalLegendre n` with the `(0, 0)` specialization of
`orthonormalJacobiPoly`. -/
theorem orthonormalLegendre_eq_orthonormalJacobiPoly (n : ℕ) :
    orthonormalLegendre n = orthonormalJacobiPoly 0 0 n := by
  rw [orthonormalLegendre_def, orthonormalJacobiPoly_def, legendre_map_eq_jacobiPoly ℝ n,
    jacobiNormSq_zero_zero, ← Real.sqrt_inv, inv_div]

/-- Closed form of the degree-0 orthonormal Legendre polynomial: `p₀(X) = 1 / √2`. -/
theorem orthonormalLegendre_zero : orthonormalLegendre 0 = C (1 / Real.sqrt 2) := by
  rw [orthonormalLegendre_def, legendre_zero, Polynomial.map_one, mul_one, Nat.cast_zero,
    mul_zero, zero_add, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Evaluation of the degree-0 orthonormal Legendre polynomial: `p₀(x) = 1 / √2`. -/
theorem eval_orthonormalLegendre_zero (x : ℝ) :
    (orthonormalLegendre 0).eval x = 1 / Real.sqrt 2 := by
  rw [orthonormalLegendre_zero, eval_C]

/-- Closed form of the degree-1 orthonormal Legendre polynomial: `p₁(X) = √(3 / 2) X`. -/
theorem orthonormalLegendre_one : orthonormalLegendre 1 = C (Real.sqrt (3 / 2)) * X := by
  rw [orthonormalLegendre_def, legendre_one, Polynomial.map_X]
  norm_num

/-- Evaluation of the degree-1 orthonormal Legendre polynomial: `p₁(x) = √(3 / 2) * x`. -/
theorem eval_orthonormalLegendre_one (x : ℝ) :
    (orthonormalLegendre 1).eval x = Real.sqrt (3 / 2) * x := by
  rw [orthonormalLegendre_one, eval_mul, eval_C, eval_X]

/-- Closed form of the degree-2 orthonormal Legendre polynomial:
`p₂(X) = √(5 / 2) * ((3 / 2) X² - 1 / 2)`. -/
theorem orthonormalLegendre_two :
    orthonormalLegendre 2 = C (Real.sqrt (5 / 2)) * (C (3 / 2) * X ^ 2 - C (1 / 2)) := by
  rw [orthonormalLegendre_def, legendre_two]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, map_div₀, map_ofNat, map_one]
  norm_num

/-- Evaluation of the degree-2 orthonormal Legendre polynomial:
`p₂(x) = √(5 / 2) * ((3 / 2) x² - 1 / 2)`. -/
theorem eval_orthonormalLegendre_two (x : ℝ) :
    (orthonormalLegendre 2).eval x = Real.sqrt (5 / 2) * (3 / 2 * x ^ 2 - 1 / 2) := by
  rw [orthonormalLegendre_two]
  simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_X]

/-- Endpoint value of `orthonormalLegendre n` at `1`: `pₙ(1) = √((2n + 1) / 2)`. -/
@[simp, grind =]
theorem eval_one_orthonormalLegendre (n : ℕ) :
    (orthonormalLegendre n).eval 1 = Real.sqrt ((2 * (n : ℝ) + 1) / 2) := by
  rw [eval_orthonormalLegendre, aeval_one_legendre, mul_one]

/-- Endpoint value of `orthonormalLegendre n` at `-1`: `pₙ(-1) = (-1)ⁿ √((2n + 1) / 2)`. -/
@[simp, grind =]
theorem eval_neg_one_orthonormalLegendre (n : ℕ) :
    (orthonormalLegendre n).eval (-1) = (-1) ^ n * Real.sqrt ((2 * (n : ℝ) + 1) / 2) := by
  rw [eval_orthonormalLegendre, aeval_neg_one_legendre, mul_comm]

/-- Reflection parity of `orthonormalLegendre n` as a polynomial identity:
`pₙ(-X) = (-1)ⁿ pₙ(X)`. -/
theorem orthonormalLegendre_comp_neg (n : ℕ) :
    (orthonormalLegendre n).comp (-X) = C ((-1 : ℝ) ^ n) * orthonormalLegendre n := by
  rw [orthonormalLegendre_def, mul_comp, C_comp, map_legendre_comp_neg, mul_left_comm]

/-- Pointwise reflection parity of `orthonormalLegendre n`: `pₙ(-x) = (-1)ⁿ pₙ(x)`. -/
theorem eval_neg_orthonormalLegendre (n : ℕ) (x : ℝ) :
    (orthonormalLegendre n).eval (-x) = (-1) ^ n * (orthonormalLegendre n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (orthonormalLegendre_comp_neg n)

/-- Exact degree of `orthonormalLegendre n`: `degree (orthonormalLegendre n) = n`. -/
@[simp]
theorem degree_orthonormalLegendre (n : ℕ) : (orthonormalLegendre n).degree = n := by
  have hc : Real.sqrt ((2 * (n : ℝ) + 1) / 2) ≠ 0 := by positivity
  rw [orthonormalLegendre_def, degree_C_mul hc, degree_map_legendre]

/-- Exact natural degree of `orthonormalLegendre n`: `natDegree (orthonormalLegendre n) = n`. -/
@[simp]
theorem natDegree_orthonormalLegendre (n : ℕ) : (orthonormalLegendre n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_orthonormalLegendre n)

/-- Every orthonormal Legendre polynomial `orthonormalLegendre n` is nonzero. -/
@[simp]
theorem orthonormalLegendre_ne_zero (n : ℕ) : orthonormalLegendre n ≠ 0 := by
  rw [orthonormalLegendre_eq_orthonormalJacobiPoly]
  exact orthonormalJacobiPoly_ne_zero (by norm_num) (by norm_num) n

/-- Explicit leading coefficient of `orthonormalLegendre n`. -/
theorem leadingCoeff_orthonormalLegendre (n : ℕ) :
    (orthonormalLegendre n).leadingCoeff =
      Real.sqrt ((2 * (n : ℝ) + 1) / 2) * (((2 * n).choose n : ℝ) / 2 ^ n) := by
  rw [orthonormalLegendre_def, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_map_of_injective (RingHom.injective (algebraMap ℚ ℝ)), leadingCoeff_legendre]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

/-- Strict positivity of the leading coefficient of `orthonormalLegendre n`. -/
theorem leadingCoeff_orthonormalLegendre_pos (n : ℕ) :
    0 < (orthonormalLegendre n).leadingCoeff := by
  rw [orthonormalLegendre_eq_orthonormalJacobiPoly]
  exact leadingCoeff_orthonormalJacobiPoly_pos (by norm_num) (by norm_num) n

/-- `L²([-1, 1])` orthonormality of `orthonormalLegendre`:
`∫ x in (-1)..1, p_k(x) p_l(x) = δ_{k, l}`. -/
theorem integral_orthonormalLegendre_mul (k l : ℕ) :
    ∫ x in (-1 : ℝ)..1, (orthonormalLegendre k).eval x * (orthonormalLegendre l).eval x =
      if k = l then 1 else 0 := by
  have hfun : (fun x : ℝ ↦ (orthonormalLegendre k).eval x * (orthonormalLegendre l).eval x) =
      fun x : ℝ ↦
        (Real.sqrt ((2 * (k : ℝ) + 1) / 2) * Real.sqrt ((2 * (l : ℝ) + 1) / 2)) *
          (aeval x (legendre k) * aeval x (legendre l)) := by
    ext x; simp only [eval_orthonormalLegendre]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_aeval_legendre_mul]
  split_ifs with hkl
  · subst hkl
    have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt (by positivity)]
    field_simp [hpos.ne']
  · simp

/-- Unit `L²([-1, 1])` squared norm of `orthonormalLegendre k`. -/
@[simp]
theorem integral_orthonormalLegendre_sq (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (orthonormalLegendre k).eval x ^ 2 = 1 := by
  simpa only [sq, ↓reduceIte] using integral_orthonormalLegendre_mul k k

private lemma abs_aeval_legendre_le_one_of_nonneg (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |aeval x (legendre n)| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · let P : ℝ[X] := (legendre n).map (algebraMap ℚ ℝ)
    let E : ℝ[X] := (1 - X ^ 2) * P.derivative ^ 2 + C ((n : ℝ) * (n + 1)) * P ^ 2
    have hode_q := one_sub_X_sq_mul_iterate_derivative_legendre n
    rw [Function.iterate_succ_apply', Function.iterate_one] at hode_q
    have hode : (1 - X ^ 2) * P.derivative.derivative - C (2 : ℝ) * X * P.derivative +
        C ((n : ℝ) * (n + 1)) * P = 0 := by
      have hmap := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hode_q
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_one, Polynomial.map_zero, Polynomial.map_X, Polynomial.map_C,
        ← derivative_map] at hmap
      rw [map_ofNat, show algebraMap ℚ ℝ ((n : ℚ) * (n + 1)) = (n : ℝ) * (n + 1) by simp] at hmap
      exact hmap
    have hE_deriv : E.derivative = 2 * X * P.derivative ^ 2 := by
      dsimp only [E]
      rw [derivative_add, derivative_mul, derivative_C_mul, derivative_sub, derivative_one,
        derivative_X_sq, derivative_pow_succ, derivative_pow_succ]
      rw [C_ofNat] at hode ⊢
      simp only [Nat.cast_one, pow_one, C_add, C_1, show (1 + 1 : ℝ[X]) = 2 by norm_num]
      linear_combination 2 * P.derivative * hode
    have hftc : ∫ t in x..1, E.derivative.eval t = E.eval 1 - E.eval x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ E.hasDerivAt t)
        (E.derivative.continuous.intervalIntegrable x 1)
    have hint_nonneg : 0 ≤ ∫ t in x..1, E.derivative.eval t := by
      refine intervalIntegral.integral_nonneg hx1 fun t ht ↦ ?_
      rw [hE_deriv]
      simp only [eval_mul, eval_pow, eval_ofNat, eval_X]
      have ht0 : 0 ≤ t := hx0.trans ht.1
      positivity
    have hEx_le : E.eval x ≤ E.eval 1 := sub_nonneg.mp (hftc ▸ hint_nonneg)
    have hP1 : P.eval 1 = 1 := by rw [eval_map, ← aeval_def, aeval_one_legendre]
    have hE1 : E.eval 1 = (n : ℝ) * (n + 1) := by
      simp [E, hP1]
    have h1x2 : 0 ≤ (1 - x ^ 2) * (P.derivative.eval x) ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    have hEx_ge : (n : ℝ) * (n + 1) * (P.eval x) ^ 2 ≤ E.eval x := by
      simp only [E, eval_add, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C]
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) * (n + 1) :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (by positivity)
    have hsq_le : (P.eval x) ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow]
      exact le_of_mul_le_mul_left (by linarith [hEx_ge, hEx_le, hE1]) hn_pos
    have hPx : P.eval x = aeval x (legendre n) := by rw [eval_map, aeval_def]
    rw [← hPx]
    exact abs_le_of_sq_le_sq hsq_le zero_le_one

/-- Uniform bound on `[-1, 1]` for classical Legendre polynomials: `|Pₙ(x)| ≤ 1`. -/
theorem abs_aeval_legendre_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |aeval x (legendre n)| ≤ 1 := by
  rcases le_total 0 x with hx0 | hx0
  · exact abs_aeval_legendre_le_one_of_nonneg n hx0 hx.2
  · have hneg : |aeval (-x) (legendre n)| ≤ 1 :=
      abs_aeval_legendre_le_one_of_nonneg n (by linarith) (by linarith [hx.1])
    rwa [aeval_neg_legendre, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hneg

/-- Uniform bound on `[-1, 1]` for orthonormal Legendre polynomials:
`|pₙ(x)| ≤ √((2n + 1) / 2)`. -/
theorem abs_eval_orthonormalLegendre_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(orthonormalLegendre n).eval x| ≤ Real.sqrt ((2 * (n : ℝ) + 1) / 2) := by
  rw [eval_orthonormalLegendre, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_aeval_legendre_le_one n hx)

/-- Off-interval sharpness of `abs_eval_orthonormalLegendre_le`: outside `[-1, 1]`, the uniform
bound `√((2n + 1) / 2)` fails already at `n = 1`, `x = 2`. -/
theorem exists_gt_sqrt_eval_orthonormalLegendre_off_Icc :
    ∃ (n : ℕ) (x : ℝ), x ∉ Icc (-1 : ℝ) 1 ∧
      Real.sqrt ((2 * (n : ℝ) + 1) / 2) < |(orthonormalLegendre n).eval x| := by
  refine ⟨1, 2, by simp, ?_⟩
  rw [eval_orthonormalLegendre_one, abs_of_pos (by positivity)]
  have hpos : (0 : ℝ) < Real.sqrt (3 / 2) := by positivity
  norm_num

end OrthonormalLegendre

/-! ### 2. Indefinite Integral Shift Identities on `[-1, τ]` -/

section ShiftIntegrals

/-- Indefinite integral of `legendre 0` from `-1` to `τ`: `∫_{-1}^τ P₀(ρ) dρ = τ + 1`. -/
theorem integral_aeval_legendre_zero (τ : ℝ) :
    ∫ ρ in (-1 : ℝ)..τ, aeval ρ (legendre 0) = τ + 1 := by
  simp

/-- Indefinite shift integral of `legendre l` from `-1` to `τ` for `0 < l`:
`∫_{-1}^τ P_l(ρ) dρ = (P_{l + 1}(τ) - P_{l - 1}(τ)) / (2l + 1)`. -/
theorem integral_aeval_legendre_of_pos {l : ℕ} (hl : 0 < l) (τ : ℝ) :
    ∫ ρ in (-1 : ℝ)..τ, aeval ρ (legendre l) =
      (aeval τ (legendre (l + 1)) - aeval τ (legendre (l - 1))) / (2 * (l : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  let Q : ℝ[X] := (legendre (m + 2)).map (algebraMap ℚ ℝ) - (legendre m).map (algebraMap ℚ ℝ)
  have hQ_deriv : Q.derivative =
      C (2 * (m : ℝ) + 3) * (legendre (m + 1)).map (algebraMap ℚ ℝ) := by
    have hmap := congrArg (Polynomial.map (algebraMap ℚ ℝ))
      (derivative_legendre_add_two_sub_derivative_legendre m)
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      ← derivative_map] at hmap
    have hc : algebraMap ℚ ℝ (2 * (m : ℚ) + 3) = 2 * (m : ℝ) + 3 := by
      simp only [map_add, map_mul, map_natCast, map_ofNat]
    rw [hc] at hmap
    rw [derivative_sub]
    exact hmap
  have hden : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  have hderiv : ∀ ρ ∈ uIcc (-1 : ℝ) τ,
      HasDerivAt (fun x : ℝ ↦ Q.eval x / (2 * (m : ℝ) + 3))
        (aeval ρ (legendre (m + 1))) ρ := by
    intro ρ _
    have hd := (Q.hasDerivAt ρ).div_const (2 * (m : ℝ) + 3)
    have heq : Q.derivative.eval ρ / (2 * (m : ℝ) + 3) = aeval ρ (legendre (m + 1)) := by
      rw [hQ_deriv, eval_mul, eval_C, eval_map, ← aeval_def, mul_div_cancel_left₀ _ hden]
    rwa [heq] at hd
  have hint : IntervalIntegrable (fun ρ : ℝ ↦ aeval ρ (legendre (m + 1))) volume (-1) τ := by
    have hcont : Continuous (fun ρ : ℝ ↦ aeval ρ (legendre (m + 1))) := by
      simp_rw [aeval_def, ← eval_map]
      exact ((legendre (m + 1)).map (algebraMap ℚ ℝ)).continuous
    exact hcont.intervalIntegrable (-1) τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hQm1 : Q.eval (-1) = 0 := by
    simp only [Q, eval_sub, eval_map, ← aeval_def, aeval_neg_one_legendre]
    rw [pow_add, neg_one_sq, mul_one, sub_self]
  have hQτ : Q.eval τ = aeval τ (legendre (m + 2)) - aeval τ (legendre m) := by
    simp only [Q, eval_sub, eval_map, aeval_def]
  rw [hQm1, zero_div, sub_zero, hQτ, Nat.add_sub_cancel]
  congr 1
  push_cast
  ring

/-- Indefinite shift integral of `orthonormalLegendre 0` from `-1` to `τ`:
`∫_{-1}^τ p₀(ρ) dρ = (1 / √3) p₁(τ) + p₀(τ)`. -/
theorem integral_orthonormalLegendre_zero (τ : ℝ) :
    ∫ ρ in (-1 : ℝ)..τ, (orthonormalLegendre 0).eval ρ =
      1 / Real.sqrt 3 * (orthonormalLegendre 1).eval τ + (orthonormalLegendre 0).eval τ := by
  simp_rw [eval_orthonormalLegendre_zero, eval_orthonormalLegendre_one]
  rw [intervalIntegral.integral_const, smul_eq_mul, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [h2, h3]
  ring

/-- Indefinite shift integral of `orthonormalLegendre l` from `-1` to `τ` for `0 < l`:
`∫_{-1}^τ p_l(ρ) dρ` equals
`(1 / √(2l + 1)) ((1 / √(2l + 3)) p_{l + 1}(τ) - (1 / √(2l - 1)) p_{l - 1}(τ))`. -/
theorem integral_orthonormalLegendre_of_pos {l : ℕ} (hl : 0 < l) (τ : ℝ) :
    ∫ ρ in (-1 : ℝ)..τ, (orthonormalLegendre l).eval ρ =
      1 / Real.sqrt (2 * (l : ℝ) + 1) *
        (1 / Real.sqrt (2 * (l : ℝ) + 3) * (orthonormalLegendre (l + 1)).eval τ -
          1 / Real.sqrt (2 * (l : ℝ) - 1) * (orthonormalLegendre (l - 1)).eval τ) := by
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hpos1 : (0 : ℝ) < 2 * (l : ℝ) + 1 := by linarith
  have hpos3 : (0 : ℝ) < 2 * (l : ℝ) + 3 := by linarith
  have hposm1 : (0 : ℝ) < 2 * (l : ℝ) - 1 := by linarith
  simp_rw [eval_orthonormalLegendre]
  rw [intervalIntegral.integral_const_mul, integral_aeval_legendre_of_pos hl τ]
  have hcast_add : 2 * ((l + 1 : ℕ) : ℝ) + 1 = 2 * (l : ℝ) + 3 := by push_cast; ring
  have hcast_sub : 2 * ((l - 1 : ℕ) : ℝ) + 1 = 2 * (l : ℝ) - 1 := by
    rw [Nat.cast_sub hl, Nat.cast_one]; ring
  rw [hcast_add, hcast_sub, Real.sqrt_div hpos1.le, Real.sqrt_div hpos3.le,
    Real.sqrt_div hposm1.le]
  have hs1 : Real.sqrt (2 * (l : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
  have hs3 : Real.sqrt (2 * (l : ℝ) + 3) ≠ 0 := (Real.sqrt_pos.mpr hpos3).ne'
  have hsm1 : Real.sqrt (2 * (l : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hposm1).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq1 : Real.sqrt (2 * (l : ℝ) + 1) ^ 2 = 2 * (l : ℝ) + 1 := Real.sq_sqrt hpos1.le
  field_simp [hs1, hs3, hsm1, hs2, hpos1.ne']
  linear_combination (aeval τ (legendre (l + 1)) - aeval τ (legendre (l - 1))) * hsq1

end ShiftIntegrals

/-! ### 3. Adams–Neumann (1878) Triple Legendre Integral & Product Linearization -/

section AdamsTriple

/-- Exact rational Adams–Neumann triple integral coefficient
`A(a, b, c) = ∫_{-1}^1 P_a(ρ) P_b(ρ) P_c(ρ) dρ ∈ ℚ`. -/
@[expose] def legendreTripleCoeff (a b c : ℕ) : ℚ :=
  if Odd (a + b + c) ∨ (a + b + c) / 2 < max a (max b c) then 0
  else
    let s := (a + b + c) / 2
    (2 : ℚ) / ((a : ℚ) + b + c + 1) *
      ((2 * (s - a)).choose (s - a) : ℚ) *
      ((2 * (s - b)).choose (s - b) : ℚ) *
      ((2 * (s - c)).choose (s - c) : ℚ) *
      ((2 * s).choose s : ℚ)⁻¹

/-- Definitional expansion of `Polynomial.legendreTripleCoeff`. -/
theorem legendreTripleCoeff_def (a b c : ℕ) :
    legendreTripleCoeff a b c =
      if Odd (a + b + c) ∨ (a + b + c) / 2 < max a (max b c) then 0
      else
        let s := (a + b + c) / 2
        (2 : ℚ) / ((a : ℚ) + b + c + 1) *
          ((2 * (s - a)).choose (s - a) : ℚ) *
          ((2 * (s - b)).choose (s - b) : ℚ) *
          ((2 * (s - c)).choose (s - c) : ℚ) *
          ((2 * s).choose s : ℚ)⁻¹ :=
  rfl

/-- Symmetry of `legendreTripleCoeff` in the first two indices. -/
theorem legendreTripleCoeff_comm_left (a b c : ℕ) :
    legendreTripleCoeff b a c = legendreTripleCoeff a b c := by
  simp only [legendreTripleCoeff_def]
  have hsum : b + a + c = a + b + c := by omega
  have hmax : max b (max a c) = max a (max b c) := by omega
  rw [hsum, hmax]
  split_ifs
  · rfl
  · rw [show (b : ℚ) + a + c + 1 = (a : ℚ) + b + c + 1 by ring]
    ring

/-- Symmetry of `legendreTripleCoeff` in the last two indices. -/
theorem legendreTripleCoeff_comm_right (a b c : ℕ) :
    legendreTripleCoeff a c b = legendreTripleCoeff a b c := by
  simp only [legendreTripleCoeff_def]
  have hsum : a + c + b = a + b + c := by omega
  have hmax : max a (max c b) = max a (max b c) := by omega
  rw [hsum, hmax]
  split_ifs
  · rfl
  · rw [show (a : ℚ) + c + b + 1 = (a : ℚ) + b + c + 1 by ring]
    ring

/-- Cyclic permutation invariance of `legendreTripleCoeff`. -/
theorem legendreTripleCoeff_rotate (a b c : ℕ) :
    legendreTripleCoeff b c a = legendreTripleCoeff a b c := by
  rw [legendreTripleCoeff_comm_right, legendreTripleCoeff_comm_left]

/-- Nonnegativity of `legendreTripleCoeff a b c` for all `a b c : ℕ`. -/
theorem legendreTripleCoeff_nonneg (a b c : ℕ) : 0 ≤ legendreTripleCoeff a b c := by
  rw [legendreTripleCoeff_def]
  split_ifs
  · rfl
  · dsimp only; positivity

private lemma centralBinom_pos_rat (m : ℕ) : (0 : ℚ) < ((2 * m).choose m : ℚ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

/-- Characterization of strict positivity of `legendreTripleCoeff a b c`. -/
theorem legendreTripleCoeff_pos_iff (a b c : ℕ) :
    0 < legendreTripleCoeff a b c ↔
      Even (a + b + c) ∧ max a (max b c) ≤ (a + b + c) / 2 := by
  rw [legendreTripleCoeff_def]
  split_ifs with h
  · simp only [lt_irrefl, false_iff]
    rcases h with hodd | hlt
    · exact fun ⟨heven, _⟩ ↦ (Nat.not_odd_iff_even.mpr heven) hodd
    · exact fun ⟨_, hle⟩ ↦ not_lt_of_ge hle hlt
  · push Not at h
    simp only [h, and_self, iff_true]
    have h1 : (0 : ℚ) < 2 / ((a : ℚ) + b + c + 1) := by positivity
    exact mul_pos
      (mul_pos (mul_pos (mul_pos h1 (centralBinom_pos_rat _)) (centralBinom_pos_rat _))
        (centralBinom_pos_rat _))
      (inv_pos.mpr (centralBinom_pos_rat _))

/-- Parity selection rule: `legendreTripleCoeff a b c = 0` whenever `a + b + c` is odd. -/
theorem legendreTripleCoeff_eq_zero_of_odd {a b c : ℕ} (h : Odd (a + b + c)) :
    legendreTripleCoeff a b c = 0 := by
  rw [legendreTripleCoeff_def, ite_eq_left (Or.inl h)]

private lemma half_sum_lt_max_of_lt_abs_sub {a b c : ℕ} (h : (a : ℤ) < |(b : ℤ) - c|) :
    (a + b + c) / 2 < max a (max b c) := by
  rcases le_or_gt c b with hcb | hbc
  · rw [abs_of_nonneg (by omega)] at h
    omega
  · rw [abs_of_neg (by omega)] at h
    omega

/-- Triangular selection rule: `legendreTripleCoeff a b c = 0` whenever `a < |b - c|`. -/
theorem legendreTripleCoeff_eq_zero_of_lt_dist {a b c : ℕ} (h : (a : ℤ) < |(b : ℤ) - c|) :
    legendreTripleCoeff a b c = 0 := by
  rw [legendreTripleCoeff_def, ite_eq_left (Or.inr (half_sum_lt_max_of_lt_abs_sub h))]

/-- Degree-zero specialization `legendreTripleCoeff 0 b c = (2 / (2b + 1)) δ_{b, c}`. -/
theorem legendreTripleCoeff_zero_left (b c : ℕ) :
    legendreTripleCoeff 0 b c = if b = c then 2 / (2 * (b : ℚ) + 1) else 0 := by
  split_ifs with hbc
  · subst hbc
    rw [legendreTripleCoeff_def, ite_eq_right]
    · dsimp only
      have hdiv : (0 + b + b) / 2 = b := by omega
      have hchoose : ((2 * b).choose b : ℚ) ≠ 0 := (centralBinom_pos_rat b).ne'
      rw [hdiv, Nat.sub_zero, Nat.sub_self]
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, zero_add]
      rw [mul_inv_cancel_right₀ hchoose]
      ring
    · push Not
      exact ⟨⟨b, by omega⟩, by omega⟩
  · rw [legendreTripleCoeff_def, ite_eq_left (Or.inr (by omega))]

/-! #### Scaled Central Binomial Helper and Four-Term Recurrence -/

private def centralBinomScaled : ℤ → ℚ
  | Int.ofNat n => ((2 * n).choose n : ℚ) / 4 ^ n
  | Int.negSucc _ => 0

private lemma centralBinomScaled_natCast (n : ℕ) :
    centralBinomScaled n = ((2 * n).choose n : ℚ) / 4 ^ n :=
  rfl

private lemma centralBinomScaled_of_neg {z : ℤ} (hz : z < 0) :
    centralBinomScaled z = 0 := by
  cases z with
  | ofNat n => exact absurd hz (not_lt_of_ge (Int.natCast_nonneg n))
  | negSucc _ => rfl

private lemma centralBinomScaled_pos (n : ℕ) : 0 < centralBinomScaled n := by
  rw [centralBinomScaled_natCast]
  exact div_pos (centralBinom_pos_rat n) (by positivity)

private lemma mul_centralBinom_succ (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
  have h2 := Nat.add_one_mul_choose_eq (2 * m) m
  have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    congr 1
    omega
  calc (m + 1) * (2 * (m + 1)).choose (m + 1)
      = (2 * m + 1 + 1).choose (m + 1) * (m + 1) := mul_comm _ _
    _ = (2 * m + 1 + 1) * (2 * m + 1).choose m := h1.symm
    _ = 2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [hsym]; ring
    _ = 2 * ((2 * m + 1) * (2 * m).choose m) := by rw [← h2]
    _ = 2 * (2 * m + 1) * (2 * m).choose m := by ring

private lemma two_mul_centralBinomScaled (z : ℤ) :
    2 * (z : ℚ) * centralBinomScaled z =
      (2 * (z : ℚ) - 1) * centralBinomScaled (z - 1) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [centralBinomScaled_of_neg hz, centralBinomScaled_of_neg (by omega), mul_zero, mul_zero]
  · rw [centralBinomScaled_of_neg (by norm_num : ((0 : ℤ) - 1) < 0)]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = (m + 1 : ℕ) := ⟨(z - 1).toNat, by omega⟩
    have hsub : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [hsub, centralBinomScaled_natCast, centralBinomScaled_natCast]
    have hch : (((m : ℚ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℚ)) =
        2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by
      exact_mod_cast mul_centralBinom_succ m
    have h4 : (4 : ℚ) ^ m ≠ 0 := by positivity
    rw [pow_succ]
    push_cast
    field_simp [h4]
    linear_combination 2 * hch

private lemma two_mul_int_add_one_ne_zero (t : ℤ) : 2 * (t : ℚ) + 1 ≠ 0 := by
  exact_mod_cast (show (2 * t + 1 : ℤ) ≠ 0 by omega)

private lemma centralBinomScaled_eq_succ (t : ℤ) :
    centralBinomScaled t =
      (2 * ((t : ℚ) + 1) / (2 * (t : ℚ) + 1)) * centralBinomScaled (t + 1) := by
  have h := two_mul_centralBinomScaled (t + 1)
  rw [add_sub_cancel_right] at h
  push_cast at h
  have hodd : 2 * (t : ℚ) + 1 ≠ 0 := two_mul_int_add_one_ne_zero t
  rw [show 2 * ((t : ℚ) + 1) - 1 = 2 * (t : ℚ) + 1 by ring] at h
  field_simp [hodd]
  linear_combination -h

private lemma legendreTripleCoeff_of_even {x y z : ℕ} (h : Even (x + y + z)) :
    let s := (x + y + z) / 2
    legendreTripleCoeff x y z =
      (2 / (2 * (s : ℚ) + 1)) *
        (centralBinomScaled ((s : ℤ) - x) *
          centralBinomScaled ((s : ℤ) - y) *
          centralBinomScaled ((s : ℤ) - z)) /
        centralBinomScaled s := by
  intro s
  have hs : x + y + z = 2 * s := by
    obtain ⟨k, hk⟩ := h
    omega
  rw [legendreTripleCoeff_def]
  have hnot_odd : ¬ Odd (x + y + z) := Nat.not_odd_iff_even.mpr h
  by_cases hmax : s < max x (max y z)
  · rw [ite_eq_left (Or.inr hmax)]
    have hzero : centralBinomScaled ((s : ℤ) - x) *
        centralBinomScaled ((s : ℤ) - y) *
        centralBinomScaled ((s : ℤ) - z) = 0 := by
      simp only [lt_max_iff] at hmax
      rcases hmax with hxs | hys | hzs
      · simp [centralBinomScaled_of_neg (Int.sub_neg_of_lt (Int.ofNat_lt.mpr hxs))]
      · simp [centralBinomScaled_of_neg (Int.sub_neg_of_lt (Int.ofNat_lt.mpr hys))]
      · simp [centralBinomScaled_of_neg (Int.sub_neg_of_lt (Int.ofNat_lt.mpr hzs))]
    rw [hzero, mul_zero, zero_div]
  · rw [ite_eq_right (by rintro (ho | hm); exacts [hnot_odd ho, hmax hm])]
    change (2 : ℚ) / ((x : ℚ) + y + z + 1) *
        ((2 * (s - x)).choose (s - x) : ℚ) *
        ((2 * (s - y)).choose (s - y) : ℚ) *
        ((2 * (s - z)).choose (s - z) : ℚ) *
        ((2 * s).choose s : ℚ)⁻¹ = _
    have hxs : x ≤ s := by omega
    have hys : y ≤ s := by omega
    have hzs : z ≤ s := by omega
    have hx_sub : ((s : ℤ) - x) = ((s - x : ℕ) : ℤ) := Int.ofNat_sub hxs |>.symm
    have hy_sub : ((s : ℤ) - y) = ((s - y : ℕ) : ℤ) := Int.ofNat_sub hys |>.symm
    have hz_sub : ((s : ℤ) - z) = ((s - z : ℕ) : ℤ) := Int.ofNat_sub hzs |>.symm
    rw [hx_sub, hy_sub, hz_sub, centralBinomScaled_natCast, centralBinomScaled_natCast,
      centralBinomScaled_natCast, centralBinomScaled_natCast]
    have hsum_cast : (x : ℚ) + y + z + 1 = 2 * (s : ℚ) + 1 := by
      have hcast : (x : ℚ) + y + z = 2 * (s : ℚ) := by exact_mod_cast hs
      linarith
    have hpow_sum : (s - x) + (s - y) + (s - z) = s := by omega
    have hpow4 : (4 : ℚ) ^ (s - x) * (4 : ℚ) ^ (s - y) * (4 : ℚ) ^ (s - z) = (4 : ℚ) ^ s := by
      rw [← pow_add, ← pow_add, hpow_sum]
    have h4s : (4 : ℚ) ^ s ≠ 0 := by positivity
    have hchs : ((2 * s).choose s : ℚ) ≠ 0 := (centralBinom_pos_rat s).ne'
    have h2s1 : 2 * (s : ℚ) + 1 ≠ 0 := by positivity
    rw [hsum_cast]
    field_simp [h4s, hchs, h2s1]
    linear_combination
      ((2 * (s - x)).choose (s - x) : ℚ) * ((2 * (s - y)).choose (s - y) : ℚ) *
        ((2 * (s - z)).choose (s - z) : ℚ) * hpow4

private lemma legendreTripleCoeff_four_term_rec (a b c : ℕ) :
    (2 * (b : ℚ) + 1) * ((a : ℚ) + 1) * legendreTripleCoeff (a + 1) b c +
      (2 * (b : ℚ) + 1) * (a : ℚ) * legendreTripleCoeff (a - 1) b c =
    (2 * (a : ℚ) + 1) * ((b : ℚ) + 1) * legendreTripleCoeff a (b + 1) c +
      (2 * (a : ℚ) + 1) * (b : ℚ) * legendreTripleCoeff a (b - 1) c := by
  rcases Nat.even_or_odd (a + b + c) with heven | hodd
  · obtain ⟨k, hk⟩ := heven
    have h1 : legendreTripleCoeff (a + 1) b c = 0 :=
      legendreTripleCoeff_eq_zero_of_odd ⟨k, by omega⟩
    have h3 : legendreTripleCoeff a (b + 1) c = 0 :=
      legendreTripleCoeff_eq_zero_of_odd ⟨k, by omega⟩
    have h2 : (a : ℚ) * legendreTripleCoeff (a - 1) b c = 0 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · rw [legendreTripleCoeff_eq_zero_of_odd ⟨k - 1, by omega⟩, mul_zero]
    have h4 : (b : ℚ) * legendreTripleCoeff a (b - 1) c = 0 := by
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rw [legendreTripleCoeff_eq_zero_of_odd ⟨k - 1, by omega⟩, mul_zero]
    rw [h1, h3, mul_zero, mul_zero, zero_add, zero_add, mul_assoc, h2, mul_zero, mul_assoc, h4,
      mul_zero]
  · obtain ⟨k, hk⟩ := hodd
    let S : ℕ := k + 1
    have hS_pos : 1 ≤ S := by omega
    have hsum_S : a + b + c + 1 = 2 * S := by omega
    let u : ℤ := (S : ℤ) - ((a : ℤ) + 1)
    let v : ℤ := (S : ℤ) - b
    let w : ℤ := (S : ℤ) - c
    have hfS_ne : centralBinomScaled S ≠ 0 := (centralBinomScaled_pos S).ne'
    have hfSm1_eq : (2 * (S : ℚ) - 1) * centralBinomScaled ((S : ℤ) - 1) =
        2 * (S : ℚ) * centralBinomScaled S := (two_mul_centralBinomScaled S).symm
    have h2Sm1_ne : 2 * (S : ℚ) - 1 ≠ 0 := by
      have hS1 : (1 : ℚ) ≤ (S : ℚ) := by exact_mod_cast hS_pos
      linarith
    have hfSm1_ne : centralBinomScaled ((S : ℤ) - 1) ≠ 0 := by
      have hsub : ((S : ℤ) - 1) = ((S - 1 : ℕ) : ℤ) := by omega
      rw [hsub]
      exact (centralBinomScaled_pos (S - 1)).ne'
    have hscale_Sm1 : ∀ X : ℚ,
        (2 / (2 * (S : ℚ) - 1)) * X / centralBinomScaled ((S : ℤ) - 1) =
          X / ((S : ℚ) * centralBinomScaled S) := by
      intro X
      have hS_ne : (S : ℚ) ≠ 0 := by positivity
      field_simp [h2Sm1_ne, hfSm1_ne, hS_ne, hfS_ne]
      linear_combination -X * hfSm1_eq
    have ht1 : legendreTripleCoeff (a + 1) b c =
        (2 / (2 * (S : ℚ) + 1)) *
          (centralBinomScaled u * centralBinomScaled v * centralBinomScaled w) /
          centralBinomScaled S := by
      have hev : Even ((a + 1) + b + c) := ⟨S, by omega⟩
      have hdiv : ((a + 1) + b + c) / 2 = S := by omega
      have h := legendreTripleCoeff_of_even hev
      dsimp only at h
      rw [hdiv] at h
      rw [h]
      have hu : ((S : ℤ) - ((a + 1 : ℕ) : ℤ)) = u := by push_cast; rfl
      rw [hu]
    have ht3 : legendreTripleCoeff a (b + 1) c =
        (2 / (2 * (S : ℚ) + 1)) *
          (centralBinomScaled (u + 1) * centralBinomScaled (v - 1) * centralBinomScaled w) /
          centralBinomScaled S := by
      have hev : Even (a + (b + 1) + c) := ⟨S, by omega⟩
      have hdiv : (a + (b + 1) + c) / 2 = S := by omega
      have h := legendreTripleCoeff_of_even hev
      dsimp only at h
      rw [hdiv] at h
      rw [h]
      have hu : ((S : ℤ) - (a : ℤ)) = u + 1 := by dsimp [u]; omega
      have hv : ((S : ℤ) - ((b + 1 : ℕ) : ℤ)) = v - 1 := by dsimp [v]; omega
      rw [hu, hv]
    have ht2 : (a : ℚ) * legendreTripleCoeff (a - 1) b c =
        (a : ℚ) * ((centralBinomScaled (u + 1) * centralBinomScaled (v - 1) *
          centralBinomScaled (w - 1)) / ((S : ℚ) * centralBinomScaled S)) := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · congr 1
        have hev : Even ((a - 1) + b + c) := ⟨S - 1, by omega⟩
        have hdiv : ((a - 1) + b + c) / 2 = S - 1 := by omega
        have h := legendreTripleCoeff_of_even hev
        dsimp only at h
        rw [hdiv] at h
        have hScast : 2 * ((S - 1 : ℕ) : ℚ) + 1 = 2 * (S : ℚ) - 1 := by
          rw [Nat.cast_sub hS_pos, Nat.cast_one]; ring
        have hSsub : (((S - 1 : ℕ) : ℤ)) = (S : ℤ) - 1 := by omega
        have hu : (((S - 1 : ℕ) : ℤ) - ((a - 1 : ℕ) : ℤ)) = u + 1 := by dsimp [u]; omega
        have hv : (((S - 1 : ℕ) : ℤ) - (b : ℤ)) = v - 1 := by dsimp [v]; omega
        have hw : (((S - 1 : ℕ) : ℤ) - (c : ℤ)) = w - 1 := by dsimp [w]; omega
        rw [h, hScast, hu, hv, hw, hSsub, hscale_Sm1]
    have ht4 : (b : ℚ) * legendreTripleCoeff a (b - 1) c =
        (b : ℚ) * ((centralBinomScaled u * centralBinomScaled v *
          centralBinomScaled (w - 1)) / ((S : ℚ) * centralBinomScaled S)) := by
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · congr 1
        have hev : Even (a + (b - 1) + c) := ⟨S - 1, by omega⟩
        have hdiv : (a + (b - 1) + c) / 2 = S - 1 := by omega
        have h := legendreTripleCoeff_of_even hev
        dsimp only at h
        rw [hdiv] at h
        have hScast : 2 * ((S - 1 : ℕ) : ℚ) + 1 = 2 * (S : ℚ) - 1 := by
          rw [Nat.cast_sub hS_pos, Nat.cast_one]; ring
        have hSsub : (((S - 1 : ℕ) : ℤ)) = (S : ℤ) - 1 := by omega
        have hu : (((S - 1 : ℕ) : ℤ) - (a : ℤ)) = u := by dsimp [u]; omega
        have hv : (((S - 1 : ℕ) : ℤ) - ((b - 1 : ℕ) : ℤ)) = v := by dsimp [v]; omega
        have hw : (((S - 1 : ℕ) : ℤ) - (c : ℤ)) = w - 1 := by dsimp [w]; omega
        rw [h, hScast, hu, hv, hw, hSsub, hscale_Sm1]
    rw [ht1, ht3, mul_assoc (2 * (b : ℚ) + 1) (a : ℚ), ht2,
      mul_assoc (2 * (a : ℚ) + 1) (b : ℚ), ht4]
    have hfu := centralBinomScaled_eq_succ u
    have hfv : centralBinomScaled (v - 1) =
        (2 * (v : ℚ) / (2 * (v : ℚ) - 1)) * centralBinomScaled v := by
      simpa [sub_add_cancel, show 2 * ((v : ℚ) - 1) + 1 = 2 * (v : ℚ) - 1 by ring] using
        centralBinomScaled_eq_succ (v - 1)
    have hfw : centralBinomScaled (w - 1) =
        (2 * (w : ℚ) / (2 * (w : ℚ) - 1)) * centralBinomScaled w := by
      simpa [sub_add_cancel, show 2 * ((w : ℚ) - 1) + 1 = 2 * (w : ℚ) - 1 by ring] using
        centralBinomScaled_eq_succ (w - 1)
    rw [hfu, hfv, hfw]
    have hS_ne : (S : ℚ) ≠ 0 := by positivity
    have h2S1_ne : 2 * (S : ℚ) + 1 ≠ 0 := by positivity
    have hu_odd : 2 * (u : ℚ) + 1 ≠ 0 := two_mul_int_add_one_ne_zero u
    have hv_odd : 2 * (v : ℚ) - 1 ≠ 0 := by
      simpa [show 2 * ((v : ℚ) - 1) + 1 = 2 * (v : ℚ) - 1 by ring] using
        two_mul_int_add_one_ne_zero (v - 1)
    have hw_odd : 2 * (w : ℚ) - 1 ≠ 0 := by
      simpa [show 2 * ((w : ℚ) - 1) + 1 = 2 * (w : ℚ) - 1 by ring] using
        two_mul_int_add_one_ne_zero (w - 1)
    have ha_eq : (a : ℚ) = (v : ℚ) + w - 1 := by
      have h : (a : ℤ) = v + w - 1 := by dsimp [u, v, w]; omega
      exact_mod_cast h
    have hb_eq : (b : ℚ) = (u : ℚ) + w := by
      have h : (b : ℤ) = u + w := by dsimp [u, v, w]; omega
      exact_mod_cast h
    have hS_eq : (S : ℚ) = (u : ℚ) + v + w := by
      have h : (S : ℤ) = u + v + w := by dsimp [u, v, w]; omega
      exact_mod_cast h
    field_simp [hS_ne, h2S1_ne, hfS_ne, hu_odd, hv_odd, hw_odd]
    rw [ha_eq, hb_eq, hS_eq]
    ring

private lemma universal_bonnet_aeval (n : ℕ) (x : ℝ) :
    (2 * (n : ℝ) + 1) * x * aeval x (legendre n) =
      ((n : ℝ) + 1) * aeval x (legendre (n + 1)) + (n : ℝ) * aeval x (legendre (n - 1)) := by
  cases n with
  | zero => simp
  | succ m =>
    have h := aeval_legendre_mul_add_two (R := ℝ) m x
    rw [Nat.add_sub_cancel]
    push_cast at h ⊢
    linear_combination -h

private noncomputable def legendreTripleInt (a b c : ℕ) : ℝ :=
  ∫ ρ in (-1 : ℝ)..1, aeval ρ (legendre a) * aeval ρ (legendre b) * aeval ρ (legendre c)

private lemma intervalIntegrable_legendre_triple (a b c : ℕ) :
    IntervalIntegrable
      (fun ρ : ℝ ↦ aeval ρ (legendre a) * aeval ρ (legendre b) * aeval ρ (legendre c))
      volume (-1) 1 := by
  have hcont : Continuous
      (fun ρ : ℝ ↦ aeval ρ (legendre a) * aeval ρ (legendre b) * aeval ρ (legendre c)) := by
    simp_rw [aeval_def, ← eval_map]
    exact (((legendre a).map (algebraMap ℚ ℝ)).continuous.mul
      ((legendre b).map (algebraMap ℚ ℝ)).continuous).mul
      ((legendre c).map (algebraMap ℚ ℝ)).continuous
  exact hcont.intervalIntegrable (-1) 1

private lemma legendreTripleInt_four_term_rec (a b c : ℕ) :
    (2 * (b : ℝ) + 1) * ((a : ℝ) + 1) * legendreTripleInt (a + 1) b c +
      (2 * (b : ℝ) + 1) * (a : ℝ) * legendreTripleInt (a - 1) b c =
    (2 * (a : ℝ) + 1) * ((b : ℝ) + 1) * legendreTripleInt a (b + 1) c +
      (2 * (a : ℝ) + 1) * (b : ℝ) * legendreTripleInt a (b - 1) c := by
  let J : ℝ := ∫ ρ in (-1 : ℝ)..1,
    (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * ρ *
      aeval ρ (legendre a) * aeval ρ (legendre b) * aeval ρ (legendre c)
  have hJ1 : J =
      (2 * (b : ℝ) + 1) * ((a : ℝ) + 1) * legendreTripleInt (a + 1) b c +
        (2 * (b : ℝ) + 1) * (a : ℝ) * legendreTripleInt (a - 1) b c := by
    have hfun : (fun ρ : ℝ ↦
          (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * ρ *
            aeval ρ (legendre a) * aeval ρ (legendre b) * aeval ρ (legendre c)) =
        fun ρ : ℝ ↦
          ((2 * (b : ℝ) + 1) * ((a : ℝ) + 1)) *
            (aeval ρ (legendre (a + 1)) * aeval ρ (legendre b) * aeval ρ (legendre c)) +
          ((2 * (b : ℝ) + 1) * (a : ℝ)) *
            (aeval ρ (legendre (a - 1)) * aeval ρ (legendre b) * aeval ρ (legendre c)) := by
      ext ρ
      have hb := universal_bonnet_aeval a ρ
      linear_combination (2 * (b : ℝ) + 1) * aeval ρ (legendre b) * aeval ρ (legendre c) * hb
    dsimp only [J, legendreTripleInt]
    rw [hfun, intervalIntegral.integral_add
        ((intervalIntegrable_legendre_triple (a + 1) b c).const_mul _)
        ((intervalIntegrable_legendre_triple (a - 1) b c).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hJ2 : J =
      (2 * (a : ℝ) + 1) * ((b : ℝ) + 1) * legendreTripleInt a (b + 1) c +
        (2 * (a : ℝ) + 1) * (b : ℝ) * legendreTripleInt a (b - 1) c := by
    have hfun : (fun ρ : ℝ ↦
          (2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * ρ *
            aeval ρ (legendre a) * aeval ρ (legendre b) * aeval ρ (legendre c)) =
        fun ρ : ℝ ↦
          ((2 * (a : ℝ) + 1) * ((b : ℝ) + 1)) *
            (aeval ρ (legendre a) * aeval ρ (legendre (b + 1)) * aeval ρ (legendre c)) +
          ((2 * (a : ℝ) + 1) * (b : ℝ)) *
            (aeval ρ (legendre a) * aeval ρ (legendre (b - 1)) * aeval ρ (legendre c)) := by
      ext ρ
      have hb := universal_bonnet_aeval b ρ
      linear_combination (2 * (a : ℝ) + 1) * aeval ρ (legendre a) * aeval ρ (legendre c) * hb
    dsimp only [J, legendreTripleInt]
    rw [hfun, intervalIntegral.integral_add
        ((intervalIntegrable_legendre_triple a (b + 1) c).const_mul _)
        ((intervalIntegrable_legendre_triple a (b - 1) c).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact hJ1.symm.trans hJ2

/-- **Adams' triple Legendre integral formula** (Adams 1878; Neumann 1878):
`∫_{-1}^1 P_a(ρ) P_b(ρ) P_c(ρ) dρ = legendreTripleCoeff a b c`. -/
theorem integral_aeval_legendre_mul_three (a b c : ℕ) :
    ∫ ρ in (-1 : ℝ)..1, aeval ρ (legendre a) * aeval ρ (legendre b) * aeval ρ (legendre c) =
      (legendreTripleCoeff a b c : ℝ) := by
  change legendreTripleInt a b c = (legendreTripleCoeff a b c : ℝ)
  induction a using Nat.strong_induction_on generalizing b c with
  | ind a ih =>
    cases a with
    | zero =>
      simp only [legendreTripleInt, legendre_zero, map_one, one_mul, integral_aeval_legendre_mul,
        legendreTripleCoeff_zero_left]
      split_ifs with hbc
      · subst hbc; push_cast; rfl
      · simp
    | succ m =>
      have hI := legendreTripleInt_four_term_rec m b c
      have hA_rat := congrArg (algebraMap ℚ ℝ) (legendreTripleCoeff_four_term_rec m b c)
      simp only [eq_ratCast, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
        Rat.cast_one] at hA_rat
      rw [ih (m - 1) (by omega) b c, ih m (by omega) (b + 1) c, ih m (by omega) (b - 1) c] at hI
      have hpos : (0 : ℝ) < (2 * (b : ℝ) + 1) * ((m : ℝ) + 1) := by positivity
      have hmul : (2 * (b : ℝ) + 1) * ((m : ℝ) + 1) * legendreTripleInt (m + 1) b c =
          (2 * (b : ℝ) + 1) * ((m : ℝ) + 1) * (legendreTripleCoeff (m + 1) b c : ℝ) := by
        linarith
      exact mul_left_cancel₀ hpos.ne' hmul

/-- **Adams' product linearization** for classical Legendre polynomials in `ℚ[X]`:
`P_a(X) P_b(X) = ∑ c ∈ range (a + b + 1), ((2c + 1) / 2) A(a, b, c) P_c(X)`. -/
theorem legendre_mul_legendre (a b : ℕ) :
    legendre a * legendre b =
      ∑ c ∈ range (a + b + 1),
        C (((2 * (c : ℚ) + 1) / 2) * legendreTripleCoeff a b c) * legendre c := by
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _)
  simp only [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_C]
  let Pa : ℝ[X] := (legendre a).map (algebraMap ℚ ℝ)
  let Pb : ℝ[X] := (legendre b).map (algebraMap ℚ ℝ)
  have hdeg : (Pa * Pb).degree < ((a + b + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_map_legendre, degree_map_legendre]
    exact_mod_cast (by omega : a + b < a + b + 1)
  have hexp := poly_eq_sum_orthonormalJacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num)
    (a + b + 1) hdeg
  change Pa * Pb = _
  rw [hexp]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← orthonormalLegendre_eq_orthonormalJacobiPoly, integral_jacobiMeasure_eq_intervalIntegral]
  have hint : ∫ x in (-1 : ℝ)..1,
        jacobiWeight 0 0 x * ((Pa * Pb).eval x * (orthonormalLegendre c).eval x) =
      Real.sqrt ((2 * (c : ℝ) + 1) / 2) * (legendreTripleCoeff a b c : ℝ) := by
    have hfun : (fun x : ℝ ↦
          jacobiWeight 0 0 x * ((Pa * Pb).eval x * (orthonormalLegendre c).eval x)) =
        fun x : ℝ ↦ Real.sqrt ((2 * (c : ℝ) + 1) / 2) *
          (aeval x (legendre a) * aeval x (legendre b) * aeval x (legendre c)) := by
      ext x
      simp only [jacobiWeight_def, Real.rpow_zero, mul_one, one_mul, eval_mul,
        eval_orthonormalLegendre, Pa, Pb, eval_map, aeval_def]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_aeval_legendre_mul_three]
  rw [hint, orthonormalLegendre_def, ← mul_assoc, ← C_mul]
  congr 1
  congr 1
  have hsq : Real.sqrt ((2 * (c : ℝ) + 1) / 2) * Real.sqrt ((2 * (c : ℝ) + 1) / 2) =
      (2 * (c : ℝ) + 1) / 2 := Real.mul_self_sqrt (by positivity)
  simp only [eq_ratCast, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]
  linear_combination (legendreTripleCoeff a b c : ℝ) * hsq

end AdamsTriple

/-! ### 4. Orthonormal Legendre Triple Integral -/

section OrthonormalTriple

/-- Triple `L²([-1, 1])` integral of three orthonormal Legendre polynomials:
`𝒫_{a, b, c} = ∫_{-1}^1 p_a(ρ) p_b(ρ) p_c(ρ) dρ`. -/
@[expose] noncomputable def orthonormalLegendreTriple (a b c : ℕ) : ℝ :=
  ∫ ρ in (-1 : ℝ)..1,
    (orthonormalLegendre a).eval ρ *
      (orthonormalLegendre b).eval ρ *
      (orthonormalLegendre c).eval ρ

/-- Definitional expansion of `Polynomial.orthonormalLegendreTriple`. -/
theorem orthonormalLegendreTriple_def (a b c : ℕ) :
    orthonormalLegendreTriple a b c =
      ∫ ρ in (-1 : ℝ)..1,
        (orthonormalLegendre a).eval ρ *
          (orthonormalLegendre b).eval ρ *
          (orthonormalLegendre c).eval ρ :=
  rfl

/-- Symmetry of `orthonormalLegendreTriple` in the first two indices. -/
theorem orthonormalLegendreTriple_comm_left (a b c : ℕ) :
    orthonormalLegendreTriple b a c = orthonormalLegendreTriple a b c := by
  simp only [orthonormalLegendreTriple_def]
  congr 1; ext ρ; ring

/-- Symmetry of `orthonormalLegendreTriple` in the last two indices. -/
theorem orthonormalLegendreTriple_comm_right (a b c : ℕ) :
    orthonormalLegendreTriple a c b = orthonormalLegendreTriple a b c := by
  simp only [orthonormalLegendreTriple_def]
  congr 1; ext ρ; ring

/-- Cyclic permutation invariance of `orthonormalLegendreTriple`. -/
theorem orthonormalLegendreTriple_rotate (a b c : ℕ) :
    orthonormalLegendreTriple b c a = orthonormalLegendreTriple a b c := by
  rw [orthonormalLegendreTriple_comm_right, orthonormalLegendreTriple_comm_left]

/-- Exact relation expressing `orthonormalLegendreTriple a b c` as the normalization prefactor
times `legendreTripleCoeff a b c`. -/
theorem orthonormalLegendreTriple_eq_mul_legendreTripleCoeff (a b c : ℕ) :
    orthonormalLegendreTriple a b c =
      Real.sqrt ((2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * (2 * (c : ℝ) + 1)) /
        Real.sqrt 8 * (legendreTripleCoeff a b c : ℝ) := by
  rw [orthonormalLegendreTriple_def]
  have hfun : (fun ρ : ℝ ↦
        (orthonormalLegendre a).eval ρ *
          (orthonormalLegendre b).eval ρ *
          (orthonormalLegendre c).eval ρ) =
      fun ρ : ℝ ↦
        (Real.sqrt ((2 * (a : ℝ) + 1) / 2) *
          Real.sqrt ((2 * (b : ℝ) + 1) / 2) *
          Real.sqrt ((2 * (c : ℝ) + 1) / 2)) *
        (aeval ρ (legendre a) * aeval ρ (legendre b) * aeval ρ (legendre c)) := by
    ext ρ; simp only [eval_orthonormalLegendre]; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_aeval_legendre_mul_three]
  congr 1
  have ha : (0 : ℝ) ≤ 2 * (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) ≤ 2 * (b : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) ≤ 2 * (c : ℝ) + 1 := by positivity
  rw [Real.sqrt_div ha, Real.sqrt_div hb, Real.sqrt_div hc, div_mul_div_comm, div_mul_div_comm,
    ← Real.sqrt_mul ha, ← Real.sqrt_mul (mul_nonneg ha hb),
    ← Real.sqrt_mul zero_le_two, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 * 2)]
  norm_num

/-- Nonnegativity of `orthonormalLegendreTriple a b c` for all `a b c : ℕ`. -/
theorem orthonormalLegendreTriple_nonneg (a b c : ℕ) : 0 ≤ orthonormalLegendreTriple a b c := by
  rw [orthonormalLegendreTriple_eq_mul_legendreTripleCoeff]
  exact mul_nonneg (by positivity) (by exact_mod_cast legendreTripleCoeff_nonneg a b c)

/-- Characterization of strict positivity of `orthonormalLegendreTriple a b c`. -/
theorem orthonormalLegendreTriple_pos_iff (a b c : ℕ) :
    0 < orthonormalLegendreTriple a b c ↔
      Even (a + b + c) ∧ max a (max b c) ≤ (a + b + c) / 2 := by
  rw [orthonormalLegendreTriple_eq_mul_legendreTripleCoeff,
    mul_pos_iff_of_pos_left (by positivity), Rat.cast_pos, legendreTripleCoeff_pos_iff]

/-- **Closed-form evaluation** of the orthonormal Legendre triple integral
`orthonormalLegendreTriple a b c`. -/
theorem orthonormalLegendreTriple_eq (a b c : ℕ) :
    orthonormalLegendreTriple a b c =
      if Odd (a + b + c) ∨ (a + b + c) / 2 < max a (max b c) then 0
      else
        let s := (a + b + c) / 2
        2 * Real.sqrt ((2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * (2 * (c : ℝ) + 1)) /
          (Real.sqrt 8 * ((a : ℝ) + b + c + 1)) *
          ((2 * (s - a)).choose (s - a) : ℝ) *
          ((2 * (s - b)).choose (s - b) : ℝ) *
          ((2 * (s - c)).choose (s - c) : ℝ) *
          ((2 * s).choose s : ℝ)⁻¹ := by
  rw [orthonormalLegendreTriple_eq_mul_legendreTripleCoeff, legendreTripleCoeff_def]
  split_ifs
  · simp
  · dsimp only
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- Equivalent closed form of `orthonormalLegendreTriple a b c` explicitly displaying the
triangular condition `(a : ℤ) < |(b : ℤ) - c|` in the vanishing branch. -/
theorem orthonormalLegendreTriple_eq_ite_abs_sub (a b c : ℕ) :
    orthonormalLegendreTriple a b c =
      if Odd (a + b + c) ∨ (a + b + c) / 2 < max a (max b c) ∨
          (a : ℤ) < |(b : ℤ) - c| then 0
      else
        let s := (a + b + c) / 2
        2 * Real.sqrt ((2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * (2 * (c : ℝ) + 1)) /
          (Real.sqrt 8 * ((a : ℝ) + b + c + 1)) *
          ((2 * (s - a)).choose (s - a) : ℝ) *
          ((2 * (s - b)).choose (s - b) : ℝ) *
          ((2 * (s - c)).choose (s - c) : ℝ) *
          ((2 * s).choose s : ℝ)⁻¹ := by
  rw [orthonormalLegendreTriple_eq]
  have heq : (Odd (a + b + c) ∨ (a + b + c) / 2 < max a (max b c) ∨
        (a : ℤ) < |(b : ℤ) - c|) ↔
      (Odd (a + b + c) ∨ (a + b + c) / 2 < max a (max b c)) :=
    ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ h2.elim Or.inr (Or.inr ∘ half_sum_lt_max_of_lt_abs_sub)),
      fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl)⟩
  by_cases hc : Odd (a + b + c) ∨ (a + b + c) / 2 < max a (max b c)
  · rw [ite_eq_left hc, ite_eq_left (heq.mpr hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt heq.mp hc)]

/-- Parity selection rule for `orthonormalLegendreTriple`: vanishes when `a + b + c` is odd. -/
theorem orthonormalLegendreTriple_eq_zero_of_odd {a b c : ℕ} (h : Odd (a + b + c)) :
    orthonormalLegendreTriple a b c = 0 := by
  rw [orthonormalLegendreTriple_eq_mul_legendreTripleCoeff, legendreTripleCoeff_eq_zero_of_odd h,
    Rat.cast_zero, mul_zero]

/-- Triangular selection rule (bandedness): `orthonormalLegendreTriple a b c = 0` whenever
`|(b : ℤ) - c| > a`. -/
theorem orthonormalLegendreTriple_eq_zero_of_gt_dist {a b c : ℕ}
    (h : (a : ℤ) < |(b : ℤ) - c|) :
    orthonormalLegendreTriple a b c = 0 := by
  rw [orthonormalLegendreTriple_eq_mul_legendreTripleCoeff,
    legendreTripleCoeff_eq_zero_of_lt_dist h, Rat.cast_zero, mul_zero]

/-- Product linearization in `ℝ[X]` for orthonormal Legendre polynomials:
`p_a(X) p_b(X) = ∑ c ∈ range (a + b + 1), 𝒫_{a, b, c} p_c(X)`. -/
theorem orthonormalLegendre_mul_orthonormalLegendre (a b : ℕ) :
    orthonormalLegendre a * orthonormalLegendre b =
      ∑ c ∈ range (a + b + 1),
        C (orthonormalLegendreTriple a b c) * orthonormalLegendre c := by
  have hdeg : (orthonormalLegendre a * orthonormalLegendre b).degree <
      ((a + b + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_orthonormalLegendre, degree_orthonormalLegendre]
    exact_mod_cast (by omega : a + b < a + b + 1)
  have hexp := poly_eq_sum_orthonormalJacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num)
    (a + b + 1) hdeg
  rw [hexp]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← orthonormalLegendre_eq_orthonormalJacobiPoly, integral_jacobiMeasure_eq_intervalIntegral]
  congr 2
  rw [orthonormalLegendreTriple_def]
  refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
  simp only [jacobiWeight_def, Real.rpow_zero, mul_one, one_mul, eval_mul]

/-- Concrete benchmark: `𝒫_{0, 0, 0} = 1 / √2`. -/
@[simp]
theorem orthonormalLegendreTriple_zero_zero_zero :
    orthonormalLegendreTriple 0 0 0 = 1 / Real.sqrt 2 := by
  rw [orthonormalLegendreTriple_eq, ite_eq_right (by decide)]
  dsimp only
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  norm_num [h8]
  field_simp [h2]

/-- Concrete benchmark: `𝒫_{1, 1, 0} = 1 / √2`. -/
theorem orthonormalLegendreTriple_one_one_zero :
    orthonormalLegendreTriple 1 1 0 = 1 / Real.sqrt 2 := by
  rw [orthonormalLegendreTriple_eq, ite_eq_right (by decide)]
  dsimp only
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  norm_num [h8, h9]
  field_simp [h2]
  ring

/-- Concrete benchmark: `𝒫_{1, 1, 2} = √(2 / 5)`. -/
theorem orthonormalLegendreTriple_one_one_two :
    orthonormalLegendreTriple 1 1 2 = Real.sqrt (2 / 5) := by
  rw [orthonormalLegendreTriple_eq, ite_eq_right (by decide)]
  dsimp only
  have hc21 : Nat.choose (2 * ((1 + 1 + 2) / 2 - 1)) ((1 + 1 + 2) / 2 - 1) = 2 := by decide
  have hc00 : Nat.choose (2 * ((1 + 1 + 2) / 2 - 2)) ((1 + 1 + 2) / 2 - 2) = 1 := by decide
  have hc42 : Nat.choose (2 * ((1 + 1 + 2) / 2)) ((1 + 1 + 2) / 2) = 6 := by decide
  rw [hc21, hc00, hc42]
  push_cast
  have h45 : Real.sqrt ((2 * (1 : ℝ) + 1) * (2 * (1 : ℝ) + 1) * (2 * (2 : ℝ) + 1)) =
      3 * Real.sqrt 5 := by
    rw [show (2 * (1 : ℝ) + 1) * (2 * (1 : ℝ) + 1) * (2 * (2 : ℝ) + 1) = 3 ^ 2 * 5 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  rw [h45, h8, Real.sqrt_div zero_le_two]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  norm_num
  field_simp [h2, h5]
  rw [hsq2, hsq5]
  norm_num

/-- Concrete parity benchmark: `𝒫_{1, 1, 1} = 0`. -/
@[simp]
theorem orthonormalLegendreTriple_one_one_one : orthonormalLegendreTriple 1 1 1 = 0 :=
  orthonormalLegendreTriple_eq_zero_of_odd ⟨1, rfl⟩

end OrthonormalTriple

end Polynomial

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.RingTheory.PowerSeries.DFinite

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Borel–Laplace Umbral Calculus and D-Finiteness of Rational Borel–Laplace Images

This module develops the formal Borel–Laplace umbral operator on polynomials and formal power
series, its real integral representation on `ℝ[X]`, and the theorem that the Borel–Laplace umbra
of any bivariate rational power series `P(X, Z) / Q(X, Z)` with `Q(0, Z) ∈ k[Z]ˣ` is D-finite
over `k`, verified under standard Lean axioms.

## Main definitions

* `Polynomial.polyUmbra`: the polynomial Borel–Laplace umbra `R[Z] →ₗ[R] R` sending
  `∑ a_m Z^m` to `∑ m! * a_m`.
* `PowerSeries.borelLaplaceUmbra`: the formal Borel–Laplace umbra `(R[Z])⟦X⟧ →ₗ[R] R⟦X⟧`
  acting coefficientwise via `Polynomial.polyUmbra`.
* `PowerSeries.evalZero`: evaluation at `Z = 0` as a ring homomorphism `(R[Z])⟦X⟧ →+* R⟦X⟧`.
* `PowerSeries.coeffDeriv`: coefficientwise `Z`-differentiation `(R[Z])⟦X⟧ →ₗ[R] (R[Z])⟦X⟧`.

## Main results

* `Polynomial.polyUmbra_derivative_sub`: formal integration by parts `polyUmbra (p' - p) = -p(0)`.
* `Polynomial.integral_Ioi_eval_mul_exp_neg`: integral representation
  `∫_{0}^{∞} p(z) e^{-z} dz = polyUmbra p` for `p : ℝ[X]`.
* `PowerSeries.borelLaplaceUmbra_coeffDeriv_sub`: coefficientwise formal integration by parts
  `borelLaplaceUmbra (coeffDeriv F - F) = -evalZero F`.
* `PowerSeries.isDFinite_of_inhomogeneous_ode`: D-finiteness of solutions to inhomogeneous
  linear ODEs with D-finite right-hand side.
* `PowerSeries.isDFinite_borelLaplaceUmbra_of_mul_eq` and
  `PowerSeries.isDFinite_borelLaplaceUmbra_of_rational`: D-finiteness of the Borel–Laplace image
  of any bivariate rational power series `P(X, Z) / Q(X, Z)` with `Q(0, Z) ∈ k[Z]ˣ`.

## References

* W. Balser, *Formal Power Series and Linear Systems of Meromorphic Ordinary Differential
  Equations*, Springer-Verlag, New York, 2000, doi:10.1007/b97608.
* L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Co., Dordrecht, 1974,
  doi:10.1007/978-94-010-2196-8.
* R. P. Stanley, *Differentiably Finite Power Series*, European Journal of Combinatorics 1
  (1980), 175–188, doi:10.1016/s0195-6698(80)80051-5.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  doi:10.1017/cbo9780511609589.
* George Spahn, Doron Zeilberger, *Counting Permutations Where The Difference Between Entries
  Located $r$ Places Apart Can never be $s$ (For any given positive integers $r$ and $s$)*,
  arXiv:2211.02550 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Nat Polynomial PowerSeries LaurentSeries

namespace Polynomial

section PolyUmbra

variable {R : Type*} [CommSemiring R]

/-- The polynomial Borel–Laplace umbra `R[Z] →ₗ[R] R` sending `∑ a_m Z^m` to `∑ m! * a_m`. -/
@[expose] def polyUmbra : R[X] →ₗ[R] R :=
  lsum fun m ↦ LinearMap.mulLeft R (m ! : R)

/-- Unfolding lemma for `Polynomial.polyUmbra`. -/
theorem polyUmbra_def :
    (polyUmbra : R[X] →ₗ[R] R) = lsum fun m ↦ LinearMap.mulLeft R (m ! : R) := rfl

/-- Coefficientwise expansion of `Polynomial.polyUmbra`. -/
theorem polyUmbra_apply (p : R[X]) :
    polyUmbra p = ∑ m ∈ p.support, (m ! : R) * p.coeff m := by
  rw [polyUmbra_def, lsum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [LinearMap.mulLeft_apply]

@[simp, grind =]
theorem polyUmbra_monomial (m : ℕ) (a : R) : polyUmbra (monomial m a) = (m ! : R) * a := by
  rw [polyUmbra_def, lsum_apply, sum_monomial_index a _ (by simp), LinearMap.mulLeft_apply]

@[simp, grind =]
theorem polyUmbra_C (c : R) : polyUmbra (C c) = c := by
  rw [← monomial_zero_left, polyUmbra_monomial, Nat.factorial_zero, Nat.cast_one, one_mul]

@[simp, grind =]
theorem polyUmbra_one : polyUmbra (1 : R[X]) = 1 := by rw [← C_1, polyUmbra_C]

@[simp, grind =]
theorem polyUmbra_X_pow (m : ℕ) : polyUmbra (X ^ m : R[X]) = (m ! : R) := by
  rw [← monomial_one_right_eq_X_pow, polyUmbra_monomial, mul_one]

@[simp, grind =]
theorem polyUmbra_X : polyUmbra (X : R[X]) = 1 := by simpa using polyUmbra_X_pow (R := R) 1

end PolyUmbra

section PolyUmbraRing

variable {R : Type*} [CommRing R]

/-- Formal integration-by-parts identity `polyUmbra (p' - p) = -p(0)`. -/
theorem polyUmbra_derivative_sub (p : R[X]) : polyUmbra (p.derivative - p) = -p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [derivative_add, eval_add]
    rw [show p.derivative + q.derivative - (p + q) = (p.derivative - p) + (q.derivative - q) by
      ring, map_add, ihp, ihq]; ring
  | monomial n a =>
    cases n with
    | zero => simp only [monomial_zero_left, derivative_C, zero_sub, map_neg, polyUmbra_C, eval_C]
    | succ m =>
      rw [map_sub, derivative_monomial, polyUmbra_monomial, polyUmbra_monomial, eval_monomial,
        zero_pow (Nat.succ_ne_zero m), mul_zero, neg_zero]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring

end PolyUmbraRing

section RealIntegral

open MeasureTheory Set Real

/-- For each `m : ℕ`, `z ↦ z ^ m * exp (-z)` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg (m : ℕ) :
    IntegrableOn (fun z : ℝ ↦ z ^ m * Real.exp (-z)) (Set.Ioi 0) := by
  refine (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (m : ℝ) + 1)).congr_fun ?_
    measurableSet_Ioi
  intro z _; dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

/-- Gamma integral identity for monomials: `∫_{0}^{∞} z^m e^{-z} dz = m!`. -/
theorem integral_Ioi_pow_mul_exp_neg (m : ℕ) :
    (∫ z in Set.Ioi (0 : ℝ), z ^ m * Real.exp (-z)) = (m.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (m : ℝ) + 1)
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [h]; refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

/-- For every real polynomial `p : ℝ[X]`, `z ↦ p.eval z * exp (-z)` is integrable on `(0, ∞)`. -/
theorem integrableOn_eval_mul_exp_neg (p : ℝ[X]) :
    IntegrableOn (fun z : ℝ ↦ p.eval z * Real.exp (-z)) (Set.Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    exact (ihp.add ihq).congr_fun (fun z _ ↦ by simp [eval_add, add_mul]) measurableSet_Ioi
  | monomial m a =>
    have hm : IntegrableOn (fun z : ℝ ↦ a * (z ^ m * Real.exp (-z))) (Set.Ioi 0) :=
      (integrableOn_pow_mul_exp_neg m).const_mul a
    exact hm.congr_fun (fun z _ ↦ by simp [eval_monomial, mul_assoc]) measurableSet_Ioi

/-- Integral representation of `polyUmbra` over `ℝ`: `∫_{0}^{∞} p(z) e^{-z} dz = polyUmbra p`. -/
theorem integral_Ioi_eval_mul_exp_neg (p : ℝ[X]) :
    (∫ z in Set.Ioi (0 : ℝ), p.eval z * Real.exp (-z)) = polyUmbra p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [eval_add, add_mul, map_add]
    rw [integral_add (integrableOn_eval_mul_exp_neg p) (integrableOn_eval_mul_exp_neg q),
      ihp, ihq]
  | monomial m a =>
    simp only [eval_monomial, mul_assoc, integral_const_mul, integral_Ioi_pow_mul_exp_neg,
      polyUmbra_monomial, mul_comm]

end RealIntegral

end Polynomial

namespace PowerSeries

section BorelLaplaceUmbra

variable {R : Type*} [CommSemiring R]

/-- Formal Borel–Laplace umbra `(R[Z])⟦X⟧ →ₗ[R] R⟦X⟧` applying `polyUmbra` coefficientwise. -/
@[expose] def borelLaplaceUmbra : (R[X])⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun F := mk fun n ↦ Polynomial.polyUmbra (coeff n F)
  map_add' F G := ext fun n ↦ by simp only [coeff_mk, map_add]
  map_smul' r F := ext fun n ↦ by simp only [coeff_mk, RingHom.id_apply, coeff_smul, map_smul]

/-- Definitional expansion of `PowerSeries.borelLaplaceUmbra`. -/
theorem borelLaplaceUmbra_def (F : (R[X])⟦X⟧) :
    borelLaplaceUmbra F = mk fun n ↦ Polynomial.polyUmbra (coeff n F) := rfl

/-- Application formula for `PowerSeries.borelLaplaceUmbra`. -/
theorem borelLaplaceUmbra_apply (F : (R[X])⟦X⟧) :
    borelLaplaceUmbra F = mk fun n ↦ Polynomial.polyUmbra (coeff n F) :=
  borelLaplaceUmbra_def F

@[simp, grind =]
theorem coeff_borelLaplaceUmbra (n : ℕ) (F : (R[X])⟦X⟧) :
    coeff n (borelLaplaceUmbra F) = Polynomial.polyUmbra (coeff n F) := by
  rw [borelLaplaceUmbra_def, coeff_mk]

@[simp, grind =]
theorem borelLaplaceUmbra_C (p : R[X]) :
    borelLaplaceUmbra (C p) = C (Polynomial.polyUmbra p) := by ext n; cases n <;> simp

@[simp, grind =]
theorem borelLaplaceUmbra_one : borelLaplaceUmbra (1 : (R[X])⟦X⟧) = 1 := by
  rw [← map_one C, borelLaplaceUmbra_C, Polynomial.polyUmbra_one, map_one]

@[simp, grind =]
theorem borelLaplaceUmbra_X : borelLaplaceUmbra (X : (R[X])⟦X⟧) = (X : R⟦X⟧) := by
  ext n; rw [coeff_borelLaplaceUmbra, coeff_X, coeff_X]; split_ifs <;> simp

@[simp, grind =]
theorem borelLaplaceUmbra_map_C_mul (g : R⟦X⟧) (F : (R[X])⟦X⟧) :
    borelLaplaceUmbra (map Polynomial.C g * F) = g * borelLaplaceUmbra F := by
  ext n; simp only [coeff_borelLaplaceUmbra, coeff_mul, coeff_map, map_sum]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

@[simp, grind =]
theorem borelLaplaceUmbra_map_C (g : R⟦X⟧) : borelLaplaceUmbra (map Polynomial.C g) = g := by
  simpa only [mul_one, borelLaplaceUmbra_one] using borelLaplaceUmbra_map_C_mul g 1

@[simp, grind =]
theorem borelLaplaceUmbra_derivative (F : (R[X])⟦X⟧) :
    borelLaplaceUmbra (d⁄dX F) = d⁄dX (borelLaplaceUmbra F) := by
  ext n
  rw [coeff_borelLaplaceUmbra, coeff_derivative, coeff_derivative, coeff_borelLaplaceUmbra,
    ← Nat.cast_add_one, mul_comm _ ((n + 1 : ℕ) : R[X]), ← nsmul_eq_mul, map_nsmul,
    nsmul_eq_mul, mul_comm, Nat.cast_add_one]

@[simp, grind =]
theorem borelLaplaceUmbra_iterate_derivative (m : ℕ) (F : (R[X])⟦X⟧) :
    borelLaplaceUmbra ((d⁄dX)^[m] F) = (d⁄dX)^[m] (borelLaplaceUmbra F) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      borelLaplaceUmbra_derivative, ih]

end BorelLaplaceUmbra

section CoeffDerivAndEvalZero

section EvalZero

variable {R : Type*} [CommSemiring R]

/-- Evaluation at `Z = 0` on `(R[Z])⟦X⟧`, defined as
`PowerSeries.map (Polynomial.evalRingHom 0)`. -/
@[expose] def evalZero : (R[X])⟦X⟧ →+* R⟦X⟧ := map (Polynomial.evalRingHom 0)

/-- Definitional expansion of `PowerSeries.evalZero`. -/
theorem evalZero_def :
    (evalZero : (R[X])⟦X⟧ →+* R⟦X⟧) = map (Polynomial.evalRingHom 0) := rfl

@[simp, grind =]
theorem coeff_evalZero (n : ℕ) (F : (R[X])⟦X⟧) :
    coeff n (evalZero F) = (coeff n F).eval 0 := by rw [evalZero_def, coeff_map]; rfl

@[simp, grind =]
theorem evalZero_C (p : R[X]) : evalZero (C p) = C (p.eval 0) := by rw [evalZero_def, map_C]; rfl

@[simp, grind =]
theorem evalZero_X : evalZero (X : (R[X])⟦X⟧) = (X : R⟦X⟧) := by rw [evalZero_def, map_X]

@[simp, grind =]
theorem evalZero_map_C (g : R⟦X⟧) : evalZero (map Polynomial.C g) = g := by ext n; simp

/-- `evalZero` commutes with `X`-differentiation `d⁄dX`. -/
theorem evalZero_derivative (F : (R[X])⟦X⟧) : evalZero (d⁄dX F) = d⁄dX (evalZero F) := by
  ext n; simp [coeff_derivative]

end EvalZero

section EvalZeroRing

variable {R : Type*} [CommRing R]

/-- `evalZero` commutes with `PowerSeries.invOfUnit`. -/
theorem evalZero_invOfUnit (F : (R[X])⟦X⟧) (u : (R[X])ˣ) (h : constantCoeff F = u) :
    evalZero (invOfUnit F u) =
      invOfUnit (evalZero F) (Units.map (Polynomial.evalRingHom 0).toMonoidHom u) := by
  let u₀ := Units.map (Polynomial.evalRingHom 0).toMonoidHom u
  have hu₀ : constantCoeff (evalZero F) = u₀ := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_evalZero, coeff_zero_eq_constantCoeff_apply, h]
    rfl
  have hmul : evalZero F * evalZero (invOfUnit F u) = 1 := by
    rw [← map_mul, mul_invOfUnit F u h, map_one]
  calc evalZero (invOfUnit F u)
      = (invOfUnit (evalZero F) u₀ * evalZero F) * evalZero (invOfUnit F u) := by
          rw [invOfUnit_mul (evalZero F) u₀ hu₀, one_mul]
    _ = invOfUnit (evalZero F) u₀ := by rw [mul_assoc, hmul, mul_one]

end EvalZeroRing

section CoeffDeriv

variable {R : Type*} [CommRing R]

/-- Coefficientwise `Z`-differentiation `(R[Z])⟦X⟧ →ₗ[R] (R[Z])⟦X⟧`. -/
@[expose] def coeffDeriv : (R[X])⟦X⟧ →ₗ[R] (R[X])⟦X⟧ where
  toFun F := mk fun n ↦ (coeff n F).derivative
  map_add' F G := ext fun n ↦ by simp only [coeff_mk, map_add]
  map_smul' r F := ext fun n ↦ by
    simp only [coeff_mk, RingHom.id_apply, coeff_smul, Polynomial.derivative_smul]

/-- Definitional expansion of `PowerSeries.coeffDeriv`. -/
theorem coeffDeriv_def (F : (R[X])⟦X⟧) :
    coeffDeriv F = mk fun n ↦ (coeff n F).derivative := rfl

/-- Application formula for `PowerSeries.coeffDeriv`. -/
theorem coeffDeriv_apply (F : (R[X])⟦X⟧) :
    coeffDeriv F = mk fun n ↦ (coeff n F).derivative := coeffDeriv_def F

@[simp, grind =]
theorem coeff_coeffDeriv (n : ℕ) (F : (R[X])⟦X⟧) :
    coeff n (coeffDeriv F) = (coeff n F).derivative := by rw [coeffDeriv_def, coeff_mk]

@[simp, grind =]
theorem coeffDeriv_C (p : R[X]) : coeffDeriv (C p) = C p.derivative := by ext n; cases n <;> simp

@[simp, grind =]
theorem coeffDeriv_one : coeffDeriv (1 : (R[X])⟦X⟧) = 0 := by
  rw [← map_one C, coeffDeriv_C, Polynomial.derivative_one, map_zero]

@[simp, grind =]
theorem coeffDeriv_X : coeffDeriv (X : (R[X])⟦X⟧) = 0 := by
  ext n; rw [coeff_coeffDeriv, coeff_X, map_zero]; split_ifs <;> simp

@[simp, grind =]
theorem coeffDeriv_map_C (g : R⟦X⟧) : coeffDeriv (map Polynomial.C g) = 0 := by ext n; simp

/-- Leibniz rule for `PowerSeries.coeffDeriv`. -/
theorem coeffDeriv_mul (F G : (R[X])⟦X⟧) :
    coeffDeriv (F * G) = coeffDeriv F * G + F * coeffDeriv G := by
  ext n; simp only [coeff_coeffDeriv, coeff_mul, map_add, map_sum, Polynomial.derivative_mul]
  rw [Finset.sum_add_distrib]

/-- Power rule for `PowerSeries.coeffDeriv`. -/
theorem coeffDeriv_pow (F : (R[X])⟦X⟧) (m : ℕ) :
    coeffDeriv (F ^ m) = (m : (R[X])⟦X⟧) * F ^ (m - 1) * coeffDeriv F := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, coeffDeriv_mul, ih]
    cases m with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, Nat.cast_succ]; rw [pow_succ']; ring

/-- Derivative of an inverse unit power series under `PowerSeries.coeffDeriv`. -/
theorem coeffDeriv_invOfUnit (F : (R[X])⟦X⟧) (u : (R[X])ˣ) (h : constantCoeff F = u) :
    coeffDeriv (invOfUnit F u) = -(invOfUnit F u) ^ 2 * coeffDeriv F := by
  have hprod : coeffDeriv F * invOfUnit F u + F * coeffDeriv (invOfUnit F u) = 0 := by
    rw [← coeffDeriv_mul, mul_invOfUnit F u h, coeffDeriv_one]
  have hleft := congrArg (invOfUnit F u * ·) hprod
  rw [mul_add, mul_zero] at hleft
  conv_lhs at hleft => arg 2; rw [← mul_assoc, invOfUnit_mul F u h, one_mul]
  rw [eq_neg_of_add_eq_zero_right hleft]; ring

/-- Derivative of a power of an inverse unit power series under `PowerSeries.coeffDeriv`. -/
theorem coeffDeriv_invOfUnit_pow (F : (R[X])⟦X⟧) (u : (R[X])ˣ) (h : constantCoeff F = u)
    (m : ℕ) :
    coeffDeriv (invOfUnit F u ^ m) =
      -(m : (R[X])⟦X⟧) * invOfUnit F u ^ (m + 1) * coeffDeriv F := by
  rw [coeffDeriv_pow, coeffDeriv_invOfUnit F u h]
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, pow_succ, pow_succ]; ring

/-- `PowerSeries.coeffDeriv` commutes with `X`-differentiation `d⁄dX`. -/
theorem coeffDeriv_derivative (F : (R[X])⟦X⟧) : coeffDeriv (d⁄dX F) = d⁄dX (coeffDeriv F) := by
  ext n; simp only [coeff_coeffDeriv, coeff_derivative, Polynomial.derivative_mul,
    Polynomial.derivative_add, Polynomial.derivative_natCast, Polynomial.derivative_one,
    add_zero, mul_zero]

/-- Formal integration-by-parts identity `borelLaplaceUmbra (coeffDeriv F - F) = -evalZero F`. -/
theorem borelLaplaceUmbra_coeffDeriv_sub (F : (R[X])⟦X⟧) :
    borelLaplaceUmbra (coeffDeriv F - F) = -evalZero F := by
  ext n; rw [coeff_borelLaplaceUmbra, map_sub, coeff_coeffDeriv,
    Polynomial.polyUmbra_derivative_sub, map_neg, coeff_evalZero]

end CoeffDeriv

end CoeffDerivAndEvalZero

section RationalToDFinite

private theorem exists_last_ne_zero_ode {R : Type*} [Zero R]
    {P : ∀ N : ℕ, (Fin (N + 1) → R) → Prop}
    (hP : ∀ N c, c (Fin.last (N + 1)) = 0 → P (N + 1) c → P N fun i ↦ c i.castSucc)
    {N : ℕ} {c : Fin (N + 1) → R} (hc : c ≠ 0) (h : P N c) :
    ∃ (n : ℕ) (a : Fin (n + 1) → R), a (Fin.last n) ≠ 0 ∧ P n a := by
  induction N with
  | zero => exact ⟨0, c, fun h0 ↦ hc (funext fun i ↦ by rwa [Fin.fin_one_eq_zero i]), h⟩
  | succ N ih =>
    by_cases hlast : c (Fin.last (N + 1)) = 0
    · exact ih (c := fun i ↦ c i.castSucc)
        (fun h0 ↦ hc (funext (Fin.lastCases hlast fun j ↦ congrFun h0 j))) (hP N c hlast h)
    · exact ⟨N + 1, c, hlast, h⟩

/-- If `y : K⟦X⟧` satisfies a nontrivial linear ODE `∑ i, a i • (d⁄dX)^[i] y = g` with
`a i ∈ k[X]`, `a (Fin.last n) ≠ 0`, and D-finite `g`, then `y` is D-finite over `k`. -/
theorem isDFinite_of_inhomogeneous_ode {k K : Type*} [Field k] [Field K] [Algebra k K]
    {y g : K⟦X⟧} (n : ℕ) (a : Fin (n + 1) → k[X]) (han : a (Fin.last n) ≠ 0)
    (hode : ∑ i, a i • (d⁄dX)^[i] y = g) (hg : IsDFinite k g) : IsDFinite k y := by
  classical
  obtain ⟨Mg, _, hg_mem, hMg_deriv⟩ :=
    LaurentSeries.isDFinite_iff_exists_finite_submodule.mp (LaurentSeries.isDFinite_coe_iff.mpr hg)
  let Y : Submodule (RatFunc k) K⸨X⸩ := Submodule.span (RatFunc k)
    (Set.range fun j : Fin n ↦ (LaurentSeries.derivative K)^[(j : ℕ)] (y : K⸨X⸩))
  let M : Submodule (RatFunc k) K⸨X⸩ := Mg ⊔ Y
  have : Module.Finite (RatFunc k) Y := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hM_fin : Module.Finite (RatFunc k) M := by
    refine Module.Finite.of_surjective ((LinearMap.coprod Mg.subtype Y.subtype).codRestrict M
      fun ⟨u, v⟩ ↦ Submodule.add_mem _ (Submodule.mem_sup_left u.property)
          (Submodule.mem_sup_right v.property))
      fun ⟨_, hz⟩ ↦ ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz; exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  have hode_laurent : ∑ i : Fin (n + 1), algebraMap k[X] (RatFunc k) (a i) •
      (LaurentSeries.derivative K)^[(i : ℕ)] (y : K⸨X⸩) = (g : K⸨X⸩) := by
    have hcoe := congrArg (fun f : K⟦X⟧ ↦ (f : K⸨X⸩)) hode; rw [map_sum] at hcoe
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hcoe
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, LaurentSeries.coe_iterate_derivative,
      ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) K⸨X⸩]; rfl
  have han_rat : algebraMap k[X] (RatFunc k) (a (Fin.last n)) ≠ 0 :=
    ((IsFractionRing.injective k[X] (RatFunc k)).ne_iff' (map_zero _)).mpr han
  have hyn_mem : (LaurentSeries.derivative K)^[n] (y : K⸨X⸩) ∈ M := by
    rw [Fin.sum_univ_castSucc, Fin.val_last] at hode_laurent
    rw [← inv_smul_smul₀ han_rat ((LaurentSeries.derivative K)^[n] (y : K⸨X⸩)),
      eq_sub_of_add_eq' hode_laurent]
    exact M.smul_mem _ (M.sub_mem (Submodule.mem_sup_left hg_mem) (M.sum_mem fun j _ ↦
      M.smul_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))))
  have hy_mem : (y : K⸨X⸩) ∈ M := by
    cases n with
    | zero => simpa using hyn_mem
    | succ m => exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨0, Nat.succ_pos m⟩, rfl⟩)
  have hY_deriv : ∀ v ∈ Y, LaurentSeries.derivative K v ∈ M := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨j, rfl⟩ := hx; rw [← Function.iterate_succ_apply' (LaurentSeries.derivative K)]
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hlt | heq
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(j : ℕ) + 1, hlt⟩, rfl⟩)
      · rwa [heq]
    | zero => simp
    | add _ _ _ _ hx hz => rw [map_add]; exact M.add_mem hx hz
    | smul r x hx' hx =>
      obtain ⟨r', hr'⟩ := LaurentSeries.exists_derivative_ratFunc_smul (K := K) r x
      rw [hr']; exact M.add_mem (M.smul_mem r' (Submodule.mem_sup_right hx')) (M.smul_mem r hx)
  refine LaurentSeries.isDFinite_coe_iff.mp
    (LaurentSeries.isDFinite_iff_exists_finite_submodule.mpr ⟨M, hM_fin, hy_mem, fun z hz ↦ ?_⟩)
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz; rw [map_add]
  exact M.add_mem (Submodule.mem_sup_left (hMg_deriv u hu)) (hY_deriv v hv)

private theorem isDFinite_of_inhomogeneous_ode_ne_zero {k K : Type*} [Field k] [Field K]
    [Algebra k K] {y g : K⟦X⟧} {N : ℕ} (a : Fin (N + 1) → k[X]) (ha : a ≠ 0)
    (hode : ∑ i, a i • (d⁄dX)^[i] y = g) (hg : IsDFinite k g) : IsDFinite k y := by
  obtain ⟨n, a', ha', hode'⟩ := exists_last_ne_zero_ode
    (P := fun m (b : Fin (m + 1) → k[X]) ↦ ∑ i, b i • (d⁄dX)^[i] y = g)
    (fun m c hlast h ↦ by simpa [Fin.sum_univ_castSucc, hlast] using h) ha hode
  exact isDFinite_of_inhomogeneous_ode n a' ha' hode' hg

private noncomputable def rationalIterNum {R : Type*} [CommRing R] (P Q : R[X]) : ℕ → R[X]
  | 0 => P
  | j + 1 =>
    (rationalIterNum P Q j).derivative * Q -
      ((j + 1 : ℕ) : R[X]) * rationalIterNum P Q j * Q.derivative

private theorem iterate_derivative_mul_invOfUnit {R : Type*} [CommRing R] (P Q : R[X])
    (u : Rˣ) (hQu : constantCoeff Q.toPowerSeries = u) (j : ℕ) :
    (d⁄dX)^[j] (P.toPowerSeries * invOfUnit Q.toPowerSeries u) =
      (rationalIterNum P Q j).toPowerSeries * invOfUnit Q.toPowerSeries u ^ (j + 1) := by
  set Qinv : R⟦X⟧ := invOfUnit Q.toPowerSeries u
  have hQinv_mul : Qinv * Q.toPowerSeries = 1 := invOfUnit_mul Q.toPowerSeries u hQu
  have hmul_Qinv : Q.toPowerSeries * Qinv = 1 := mul_invOfUnit Q.toPowerSeries u hQu
  have hdQinv : d⁄dX Qinv = -Q.derivative.toPowerSeries * Qinv ^ 2 := by
    have h0 : d⁄dX (Q.toPowerSeries * Qinv) = 0 := by rw [hmul_Qinv, derivative_one]
    rw [Derivation.leibniz, derivative_coe] at h0
    have h1 := congrArg (Qinv * ·) h0
    rw [mul_add, mul_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc, hQinv_mul, one_mul] at h1
    rw [eq_neg_of_add_eq_zero_left h1]; ring
  induction j with
  | zero => simp [rationalIterNum]
  | succ j ih =>
    have hnat : (((j + 1 : ℕ) : R[X]) : R⟦X⟧) = ((j + 1 : ℕ) : R⟦X⟧) :=
      map_natCast (Polynomial.coeToPowerSeries.ringHom (R := R)) (j + 1)
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, derivative_coe,
      derivative_pow, hdQinv]
    simp only [smul_eq_mul, rationalIterNum, Polynomial.coe_sub, Polynomial.coe_mul, hnat]
    have hpow : Qinv ^ (j + 1) = Q.toPowerSeries * Qinv ^ (j + 2) := by
      rw [show j + 2 = 1 + (j + 1) by omega, pow_add Qinv 1 (j + 1), pow_one, ← mul_assoc,
        hmul_Qinv, one_mul]
    rw [hpow, show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega, pow_add Qinv j 2]
    ring

private theorem coeff_coeff_swap {R : Type*} [CommSemiring R] (A : (R[X])[X]) (i m : ℕ) :
    ((Polynomial.Bivariate.swap A).coeff i).coeff m = (A.coeff m).coeff i := by
  induction A using Polynomial.induction_on' with
  | add A B ihA ihB => simp [ihA, ihB]
  | monomial m' p =>
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial n' c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial, Polynomial.coeff_monomial_apply]
      split_ifs with hn <;> by_cases hm : m' = m <;> simp [hn, hm]

private theorem degree_swap_derivative_le {R : Type*} [CommSemiring R] (A : (R[X])[X]) :
    (Polynomial.Bivariate.swap A.derivative).degree ≤ (Polynomial.Bivariate.swap A).degree := by
  rw [Polynomial.degree_le_iff_coeff_zero]; intro i hi; ext m
  have hAm : (A.coeff (m + 1)).coeff i = 0 := by
    rw [← coeff_coeff_swap, Polynomial.coeff_eq_zero_of_degree_lt hi, Polynomial.coeff_zero]
  have h1 : (↑m + 1 : R[X]) = Polynomial.C ((m + 1 : ℕ) : R) := by
    rw [← Nat.cast_add_one, Polynomial.C_eq_natCast (R := R)]
  rw [coeff_coeff_swap, Polynomial.coeff_derivative, h1, Polynomial.coeff_mul_C, hAm,
    zero_mul, Polynomial.coeff_zero]

private theorem degree_swap_rationalIterNum_le {R : Type*} [CommRing R] (P Q : R[X][X])
    (j : ℕ) :
    (Polynomial.Bivariate.swap (rationalIterNum P Q j)).degree ≤
      (((Polynomial.Bivariate.swap P).natDegree + j * (Polynomial.Bivariate.swap Q).natDegree :
        ℕ) : WithBot ℕ) := by
  induction j with
  | zero => simp [rationalIterNum, Polynomial.degree_le_natDegree]
  | succ j ih =>
    simp only [rationalIterNum, map_sub, map_mul, map_natCast]
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.degree_mul_le _ _).trans
        ((add_le_add ((degree_swap_derivative_le _).trans ih)
          Polynomial.degree_le_natDegree).trans_eq ?_)
      norm_cast; ring
    · refine (Polynomial.degree_mul_le _ _).trans ((add_le_add
        ((Polynomial.degree_mul_le _ _).trans (by
          simpa using add_le_add (Polynomial.degree_natCast_le (R := R[X]) (j + 1)) ih))
        ((degree_swap_derivative_le Q).trans Polynomial.degree_le_natDegree)).trans_eq ?_)
      norm_cast; ring

private theorem toPowerSeries_swap_derivative {R : Type*} [CommRing R] (A : (R[X])[X]) :
    (Polynomial.Bivariate.swap A.derivative).toPowerSeries =
      coeffDeriv (Polynomial.Bivariate.swap A).toPowerSeries := by
  ext i j
  have h1 : (↑j + 1 : R[X]) = Polynomial.C ((j + 1 : ℕ) : R) := by
    rw [← Nat.cast_add_one, Polynomial.C_eq_natCast (R := R)]
  rw [Polynomial.coeff_coe, coeff_coeff_swap, Polynomial.coeff_derivative, h1,
    Polynomial.coeff_mul_C, coeff_coeffDeriv, Polynomial.coeff_coe, Polynomial.coeff_derivative,
    ← Nat.cast_add_one, coeff_coeff_swap]

private theorem evalZero_swap_toPowerSeries {R : Type*} [CommRing R] (A : (R[X])[X]) :
    evalZero (Polynomial.Bivariate.swap A).toPowerSeries = ((A.eval 0 : R[X]) : R⟦X⟧) := by
  ext n; rw [coeff_evalZero, Polynomial.coeff_coe, Polynomial.coeff_coe,
    ← Polynomial.coeff_zero_eq_eval_zero, coeff_coeff_swap, Polynomial.coeff_zero_eq_eval_zero]

private theorem coe_algebraMap_polynomial {k : Type*} [Field k] (p : k[X]) :
    ((p : k⟦X⟧) : k⸨X⸩) = algebraMap k[X] k⸨X⸩ p := by
  change ((p : k⟦X⟧) : k⸨X⸩) = ((algebraMap k[X] k⟦X⟧ p : k⟦X⟧) : k⸨X⸩)
  simp [algebraMap_apply']

private theorem isDFinite_of_poly_mul_eq {k : Type*} [Field k] (q p : k[X]) (hq : q ≠ 0)
    {g : k⟦X⟧} (h : (q : k⟦X⟧) * g = (p : k⟦X⟧)) : IsDFinite k g := by
  refine LaurentSeries.isDFinite_coe_iff.mp ?_
  have hcoe : ((q : k⟦X⟧) : k⸨X⸩) * (g : k⸨X⸩) = ((p : k⟦X⟧) : k⸨X⸩) := by
    rw [← coe_mul, h]
  rw [coe_algebraMap_polynomial, coe_algebraMap_polynomial] at hcoe
  have hq0 : algebraMap k[X] k⸨X⸩ q ≠ 0 :=
    ((FaithfulSMul.algebraMap_injective k[X] k⸨X⸩).ne_iff' (map_zero _)).mpr hq
  have hg_eq : (g : k⸨X⸩) = algebraMap (RatFunc k) k⸨X⸩
      (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) k⸨X⸩,
      ← IsScalarTower.algebraMap_apply k[X] (RatFunc k) k⸨X⸩, eq_div_iff_mul_eq hq0, mul_comm, hcoe]
  rw [hg_eq]; exact LaurentSeries.isDFinite_ratFunc _

private theorem exists_clear_denom {k : Type*} [Field k] {n : ℕ}
    (c : Fin (n + 1) → RatFunc k) (B : (RatFunc k)[X]) :
    ∃ (D : k[X]) (a : Fin (n + 1) → k[X]) (B' : (k[X])[X]), D ≠ 0 ∧
      (∀ j, algebraMap k[X] (RatFunc k) (a j) = algebraMap k[X] (RatFunc k) D * c j) ∧
      B'.map (algebraMap k[X] (RatFunc k)) =
        Polynomial.C (algebraMap k[X] (RatFunc k) D) * B := by
  classical
  let ι : k[X] →+* RatFunc k := algebraMap k[X] (RatFunc k)
  have hinj : Function.Injective ι := IsFractionRing.injective k[X] (RatFunc k)
  have hnum : ∀ x : RatFunc k, ι x.denom * x = ι x.num := fun x ↦ by
    have hden : ι x.denom ≠ 0 := (hinj.ne_iff' (map_zero _)).mpr (RatFunc.denom_ne_zero x)
    calc ι x.denom * x
        = ι x.denom * (ι x.num / ι x.denom) := by
          conv_lhs => rhs; rw [← RatFunc.num_div_denom x]
      _ = ι x.num := by rw [mul_comm, div_mul_cancel₀ _ hden]
  let D₁ : k[X] := ∏ j : Fin (n + 1), (c j).denom
  let D₂ : k[X] := ∏ m ∈ B.support, (B.coeff m).denom
  refine ⟨D₁ * D₂,
    fun j ↦ (∏ l ∈ Finset.univ.erase j, (c l).denom) * D₂ * (c j).num,
    ∑ m ∈ B.support, Polynomial.monomial m
      (D₁ * (∏ l ∈ B.support.erase m, (B.coeff l).denom) * (B.coeff m).num),
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ RatFunc.denom_ne_zero (c j))
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ RatFunc.denom_ne_zero (B.coeff m)),
    fun j ↦ ?_, ?_⟩
  · have hDj : D₁ * D₂ = ((∏ l ∈ Finset.univ.erase j, (c l).denom) * D₂) * (c j).denom := by
      dsimp [D₁]; rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ (c l).denom) (Finset.mem_univ j)]
      ring
    rw [map_mul, ← hnum (c j), hDj]; simp only [map_mul]; ring
  · ext m; rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hm : m ∈ B.support
    · rw [Finset.sum_eq_single m (fun l _ hlm ↦ by simp [Polynomial.coeff_monomial, hlm])
        (fun h ↦ absurd hm h), Polynomial.coeff_monomial_same]
      have hDm : D₁ * D₂ =
          D₁ * (∏ l ∈ B.support.erase m, (B.coeff l).denom) * (B.coeff m).denom := by
        dsimp [D₂]; rw [← Finset.mul_prod_erase B.support (fun l ↦ (B.coeff l).denom) hm]; ring
      rw [map_mul, ← hnum (B.coeff m), hDm]; simp only [map_mul]; ring
    · rw [Polynomial.notMem_support_iff.mp hm, mul_zero]
      rw [Finset.sum_eq_zero, map_zero]
      intro l hl
      by_cases hlm : l = m
      · exact absurd (hlm ▸ hl) hm
      · simp [Polynomial.coeff_monomial, hlm]

private noncomputable def umbraDiffOp {k : Type*} [Field k] (Q_rat : (RatFunc k)[X]) (r : ℕ) :
    (RatFunc k)[X] →ₗ[RatFunc k] (RatFunc k)[X] where
  toFun B := Q_rat * (B.derivative - B) - Polynomial.C (r : RatFunc k) * Q_rat.derivative * B
  map_add' B₁ B₂ := by simp only [Polynomial.derivative_add]; ring
  map_smul' c B := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul]; ring

private theorem umbraDiffOp_injective {k : Type*} [Field k] {Q_rat : (RatFunc k)[X]}
    (hQ : Q_rat ≠ 0) (r : ℕ) : Function.Injective (umbraDiffOp Q_rat r) := by
  rw [injective_iff_map_eq_zero]; intro B hTB; by_contra hB
  have hlead : (-(Q_rat * B)).degree = Q_rat.degree + B.degree := by
    rw [Polynomial.degree_neg, Polynomial.degree_mul]
  have h1 : (Q_rat * B.derivative).degree < Q_rat.degree + B.degree :=
    (Polynomial.degree_mul_le _ _).trans_lt (WithBot.add_lt_add_left
      (Polynomial.degree_ne_bot.mpr hQ) (Polynomial.degree_derivative_lt hB))
  have hCq : (Polynomial.C (r : RatFunc k) * Q_rat.derivative).degree ≤ Q_rat.derivative.degree :=
    (Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le le_rfl).trans_eq (zero_add _))
  have h2 : (Polynomial.C (r : RatFunc k) * Q_rat.derivative * B).degree <
      Q_rat.degree + B.degree :=
    (Polynomial.degree_mul_le _ _).trans_lt (lt_of_le_of_lt (add_le_add hCq le_rfl)
      (WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hB)
        (Polynomial.degree_derivative_lt hQ)))
  have htail : (Q_rat * B.derivative - Polynomial.C (r : RatFunc k) * Q_rat.derivative *
      B).degree < (-(Q_rat * B)).degree :=
    (Polynomial.degree_sub_le _ _).trans_lt ((max_lt h1 h2).trans_eq hlead.symm)
  have hdeg : (umbraDiffOp Q_rat r B).degree = Q_rat.degree + B.degree := by
    rw [show umbraDiffOp Q_rat r B = -(Q_rat * B) +
      (Q_rat * B.derivative - Polynomial.C (r : RatFunc k) * Q_rat.derivative * B) by
        dsimp [umbraDiffOp]; ring, Polynomial.degree_add_eq_left_of_degree_lt htail, hlead]
  rw [hTB, Polynomial.degree_zero] at hdeg
  exact absurd hdeg.symm (WithBot.add_ne_bot.mpr
    ⟨Polynomial.degree_ne_bot.mpr hQ, Polynomial.degree_ne_bot.mpr hB⟩)

private theorem umbraDiffOp_mem_degreeLT {k : Type*} [Field k] {Q_rat : (RatFunc k)[X]}
    {r M : ℕ} (hQ_ne : Q_rat ≠ 0) (hQdeg : Q_rat.degree ≤ (r : WithBot ℕ))
    {B : (RatFunc k)[X]} (hB : B ∈ Polynomial.degreeLT (RatFunc k) M) :
    umbraDiffOp Q_rat r B ∈ Polynomial.degreeLT (RatFunc k) (M + r) := by
  rw [Polynomial.mem_degreeLT] at hB ⊢
  have hdB : (B.derivative - B).degree < (M : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (Polynomial.degree_derivative_le.trans_lt hB) hB)
  have h1 : (Q_rat * (B.derivative - B)).degree < ((M + r : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans_lt
      ((WithBot.add_lt_add_of_le_of_lt (Polynomial.degree_ne_bot.mpr hQ_ne) hQdeg hdB).trans_eq
        (by norm_cast; ring))
  have hQd' : (Polynomial.C (r : RatFunc k) * Q_rat.derivative).degree ≤ (r : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le (Polynomial.degree_derivative_le.trans hQdeg)).trans_eq
        (zero_add _))
  have h2 : (Polynomial.C (r : RatFunc k) * Q_rat.derivative * B).degree <
      ((M + r : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    by_cases hQd0 : Polynomial.C (r : RatFunc k) * Q_rat.derivative = 0
    · rw [hQd0, Polynomial.degree_zero, WithBot.bot_add]; exact WithBot.bot_lt_coe _
    · exact (WithBot.add_lt_add_of_le_of_lt (Polynomial.degree_ne_bot.mpr hQd0) hQd' hB).trans_eq
        (by norm_cast; ring)
  exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt h1 h2)

private theorem isDFinite_of_degZ_zero {k : Type*} [Field k] (P Q : (k[X])[X])
    {F : (k[X])⟦X⟧} (hQ_ne : Q ≠ 0) (hFQ : Q.toPowerSeries * F = P.toPowerSeries)
    (hr0 : (Polynomial.Bivariate.swap Q).natDegree = 0) :
    IsDFinite k (borelLaplaceUmbra F) := by
  let q₀ : k[X] := (Polynomial.Bivariate.swap Q).coeff 0
  have hQ_eq : Q = q₀.map Polynomial.C := by
    have h := congrArg Polynomial.Bivariate.swap (Polynomial.eq_C_of_natDegree_eq_zero hr0)
    rwa [Polynomial.Bivariate.swap_swap_apply, Polynomial.Bivariate.swap_C] at h
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ_eq, h0, Polynomial.map_zero])
  let p_umb : k[X] := ∑ m ∈ P.support, Polynomial.monomial m (Polynomial.polyUmbra (P.coeff m))
  have hQ_ps : Q.toPowerSeries = map Polynomial.C (q₀ : k⟦X⟧) := by
    ext n; simp [hQ_eq]
  have hp_umb : borelLaplaceUmbra P.toPowerSeries = (p_umb : k⟦X⟧) := by
    ext n; rw [coeff_borelLaplaceUmbra, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Polynomial.notMem_support_iff.mp h, map_zero]
  have hmul : (q₀ : k⟦X⟧) * borelLaplaceUmbra F = (p_umb : k⟦X⟧) := by
    have h := congrArg borelLaplaceUmbra hFQ
    rwa [hQ_ps, borelLaplaceUmbra_map_C_mul, hp_umb] at h
  exact isDFinite_of_poly_mul_eq q₀ p_umb hq₀_ne hmul

/-- If `P, Q ∈ (k[Z])[X]` with `constantCoeff Q.toPowerSeries` a unit in `k[Z]` and
`Q.toPowerSeries * F = P.toPowerSeries`, then `borelLaplaceUmbra F` is D-finite over `k`. -/
theorem isDFinite_borelLaplaceUmbra_of_mul_eq {k : Type*} [Field k] (P Q : (k[X])[X])
    {F : (k[X])⟦X⟧} (hQ0 : IsUnit (constantCoeff Q.toPowerSeries))
    (hFQ : Q.toPowerSeries * F = P.toPowerSeries) :
    IsDFinite k (borelLaplaceUmbra F) := by
  classical
  obtain ⟨u, hu⟩ := hQ0
  have hQu : constantCoeff Q.toPowerSeries = u := hu.symm
  have hQ_ne : Q ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hQu, h0, Polynomial.coe_zero, map_zero])
  let Qinv : (k[X])⟦X⟧ := invOfUnit Q.toPowerSeries u
  have hF_eq : F = P.toPowerSeries * Qinv := by
    rw [← one_mul F, ← invOfUnit_mul Q.toPowerSeries u hQu, mul_assoc, hFQ, mul_comm]
  let Q_swap := Polynomial.Bivariate.swap Q
  let P_swap := Polynomial.Bivariate.swap P
  let r : ℕ := Q_swap.natDegree
  let dP : ℕ := P_swap.natDegree
  by_cases hr0 : r = 0
  · exact isDFinite_of_degZ_zero P Q hQ_ne hFQ hr0
  · -- Step 1: Set up `Q_rat` over `RatFunc k` and degree bounds on `P_j * Q^(r - j)`.
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let ι : k[X] →+* RatFunc k := algebraMap k[X] (RatFunc k)
    have hinj : Function.Injective ι := IsFractionRing.injective k[X] (RatFunc k)
    have hQ_swap_ne : Q_swap ≠ 0 := fun h0 ↦
      hQ_ne (Polynomial.Bivariate.swap.injective (by simpa [Q_swap] using h0))
    let Q_rat : (RatFunc k)[X] := Q_swap.map ι
    have hQ_rat_ne : Q_rat ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hQ_swap_ne
    have hQdeg : Q_rat.degree ≤ (r : WithBot ℕ) :=
      Polynomial.degree_map_le.trans Polynomial.degree_le_natDegree
    let M : ℕ := dP + (r - 1) * r + 1
    have hMr : M + r = dP + r * r + 1 := by
      have hmul : (r - 1) * r + r = r * r := by
        calc (r - 1) * r + r = (r - 1 + 1) * r := by ring
          _ = r * r := by rw [Nat.sub_add_cancel hr_pos]
      calc M + r = dP + ((r - 1) * r + r) + 1 := by dsimp [M]; ring
        _ = dP + r * r + 1 := by rw [hmul]
    let T := umbraDiffOp Q_rat r
    let T_sub : Polynomial.degreeLT (RatFunc k) M →ₗ[RatFunc k]
        Polynomial.degreeLT (RatFunc k) (M + r) :=
      (T.comp (Polynomial.degreeLT (RatFunc k) M).subtype).codRestrict _
        fun B ↦ umbraDiffOp_mem_degreeLT hQ_rat_ne hQdeg B.property
    let S_poly : Fin (r + 1) → (k[X])[X] := fun j ↦
      Polynomial.Bivariate.swap (rationalIterNum P Q j * Q ^ (r - (j : ℕ)))
    have hS_mem : ∀ j : Fin (r + 1),
        (S_poly j).map ι ∈ Polynomial.degreeLT (RatFunc k) (M + r) := by
      intro j; rw [Polynomial.mem_degreeLT, hMr]
      refine (Polynomial.degree_map_le).trans_lt ?_
      have hj_le : (j : ℕ) ≤ r := Nat.lt_succ_iff.mp j.isLt
      have h2 : (Polynomial.Bivariate.swap (Q ^ (r - (j : ℕ)))).degree ≤
          (((r - (j : ℕ)) * r : ℕ) : WithBot ℕ) := by
        rw [map_pow]; refine (Polynomial.degree_pow_le _ _).trans ?_
        simpa [r, Q_swap, nsmul_eq_mul, Nat.cast_mul] using
          nsmul_le_nsmul_right (Polynomial.degree_le_natDegree (p := Q_swap)) (r - (j : ℕ))
      have hprod : (S_poly j).degree ≤ ((dP + r * r : ℕ) : WithBot ℕ) := by
        dsimp [S_poly]; rw [map_mul]
        refine (Polynomial.degree_mul_le _ _).trans
          ((add_le_add (degree_swap_rationalIterNum_le P Q j) h2).trans_eq ?_)
        norm_cast
        rw [show dP + (j : ℕ) * r + (r - (j : ℕ)) * r =
          dP + ((j : ℕ) + (r - (j : ℕ))) * r by ring, Nat.add_sub_of_le hj_le]
      exact hprod.trans_lt (by exact_mod_cast Nat.lt_succ_self (dP + r * r))
    -- Step 2: Obtain a nontrivial `RatFunc k`-linear relation via dimension counting.
    let S_rat : Fin (r + 1) → Polynomial.degreeLT (RatFunc k) (M + r) :=
      fun j ↦ ⟨(S_poly j).map ι, hS_mem j⟩
    let Φ : (Fin (r + 1) → RatFunc k) × Polynomial.degreeLT (RatFunc k) M →ₗ[RatFunc k]
        Polynomial.degreeLT (RatFunc k) (M + r) :=
      { toFun := fun ⟨c, B⟩ ↦ (∑ j : Fin (r + 1), c j • S_rat j) - T_sub B
        map_add' := fun ⟨c₁, B₁⟩ ⟨c₂, B₂⟩ ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]; abel
        map_smul' := fun s ⟨c, B⟩ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.smul_sum, smul_sub, smul_smul, map_smul] }
    have : FiniteDimensional (RatFunc k) (Polynomial.degreeLT (RatFunc k) M) :=
      (Polynomial.degreeLTEquiv (RatFunc k) M).symm.finiteDimensional
    have : FiniteDimensional (RatFunc k) (Polynomial.degreeLT (RatFunc k) (M + r)) :=
      (Polynomial.degreeLTEquiv (RatFunc k) (M + r)).symm.finiteDimensional
    have hrank : Module.finrank (RatFunc k) (Polynomial.degreeLT (RatFunc k) (M + r)) <
        Module.finrank (RatFunc k)
          ((Fin (r + 1) → RatFunc k) × Polynomial.degreeLT (RatFunc k) M) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun,
        (Polynomial.degreeLTEquiv (RatFunc k) M).finrank_eq,
        (Polynomial.degreeLTEquiv (RatFunc k) (M + r)).finrank_eq,
        Module.finrank_fin_fun, Module.finrank_fin_fun]; omega
    obtain ⟨⟨c, B_deg⟩, hker, hne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hrank)
    rw [LinearMap.mem_ker] at hker
    have hrel_rat : ∑ j : Fin (r + 1), c j • ((S_poly j).map ι) = T B_deg.val := by
      dsimp only [Φ] at hker
      simpa [S_rat, T_sub] using congrArg Subtype.val (sub_eq_zero.mp hker)
    have hc_ne : c ≠ 0 := fun hc0 ↦ hne (Prod.ext hc0 (Subtype.ext
      (umbraDiffOp_injective hQ_rat_ne r ((by simpa [hc0] using hrel_rat.symm : T B_deg.val =
          0).trans
        (map_zero _).symm))))
    -- Step 3: Clear denominators in `k[X]` and swap variables back to `(k[Z])[X]`.
    obtain ⟨D, a, B', hD_ne, ha_map, hB'_map⟩ := exists_clear_denom c B_deg.val
    have ha_ne : a ≠ 0 := fun ha0 ↦ hc_ne <| funext fun j ↦ by
      have h0 := congrArg ι (congrFun ha0 j); rw [ha_map j, Pi.zero_apply, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left ((hinj.ne_iff' (map_zero _)).mpr hD_ne)
    have hclear_rat : (∑ j : Fin (r + 1), Polynomial.C (a j) * S_poly j).map ι =
        (Q_swap * (B'.derivative - B') - ((r : ℕ) : (k[X])[X]) * Q_swap.derivative * B').map
          ι := by
      have hmul_D := congrArg (Polynomial.C (ι D) * ·) hrel_rat
      simp only [Finset.mul_sum, Polynomial.smul_eq_C_mul] at hmul_D
      have hLHS : (∑ j : Fin (r + 1), Polynomial.C (a j) * S_poly j).map ι =
          ∑ j : Fin (r + 1), Polynomial.C (ι D) * (Polynomial.C (c j) * (S_poly j).map ι) := by
        rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Polynomial.map_mul, Polynomial.map_C, ha_map j, Polynomial.C_mul, mul_assoc]
      have hRHS : (Q_swap * (B'.derivative - B') -
          ((r : ℕ) : (k[X])[X]) * Q_swap.derivative * B').map ι =
          Polynomial.C (ι D) * T B_deg.val := by
        dsimp [T, umbraDiffOp, Q_rat]
        rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_sub, Polynomial.map_natCast, Polynomial.C_eq_natCast,
          Polynomial.derivative_map (p := Q_swap), ← Polynomial.derivative_map (p := B'),
          hB'_map, Polynomial.derivative_C_mul]; ring
      rw [hLHS, hRHS, hmul_D]
    have hclear := Polynomial.map_injective ι hinj hclear_rat
    let B_Z : (k[X])[X] := Polynomial.Bivariate.swap B'
    have hswap_clear := congrArg Polynomial.Bivariate.swap hclear
    dsimp only [S_poly, Q_swap] at hswap_clear
    simp only [map_sum, map_sub, map_mul, map_natCast, Polynomial.Bivariate.swap_C,
      Polynomial.Bivariate.swap_swap_apply] at hswap_clear
    change _ = Q * (Polynomial.Bivariate.swap B'.derivative - B_Z) -
      ((r : ℕ) : (k[X])[X]) * Polynomial.Bivariate.swap (Polynomial.Bivariate.swap Q).derivative *
        B_Z at hswap_clear
    -- Step 4: Multiply by `Qinv^(r + 1)` and apply `borelLaplaceUmbra` to get an ODE.
    have hps_eq := congrArg Polynomial.coeToPowerSeries.ringHom hswap_clear
    simp only [map_sum, map_sub, map_mul, map_pow, map_natCast,
      Polynomial.coeToPowerSeries.ringHom_apply, toPowerSeries_swap_derivative,
      Polynomial.Bivariate.swap_swap_apply] at hps_eq
    have hmul_Qinv := congrArg (· * Qinv ^ (r + 1)) hps_eq
    rw [Finset.sum_mul] at hmul_Qinv
    have hLHS_ps : (∑ j : Fin (r + 1), ((a j).map Polynomial.C).toPowerSeries *
        ((rationalIterNum P Q j).toPowerSeries * Q.toPowerSeries ^ (r - (j : ℕ))) *
        Qinv ^ (r + 1)) =
        ∑ j : Fin (r + 1), map Polynomial.C (a j : k⟦X⟧) * (d⁄dX)^[(j : ℕ)] F := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_le : (j : ℕ) ≤ r := Nat.lt_succ_iff.mp j.isLt
      have hexp : r + 1 = (r - (j : ℕ)) + ((j : ℕ) + 1) := by omega
      have hpow : Qinv ^ (r + 1) = Qinv ^ (r - (j : ℕ)) * Qinv ^ ((j : ℕ) + 1) := by
        rw [← pow_add, ← hexp]
      have hpow_cancel : Q.toPowerSeries ^ (r - (j : ℕ)) * Qinv ^ (r + 1) =
          Qinv ^ ((j : ℕ) + 1) := by
        rw [hpow, ← mul_assoc, ← mul_pow, mul_invOfUnit Q.toPowerSeries u hQu, one_pow, one_mul]
      have ha_ps : ((a j).map Polynomial.C).toPowerSeries = map Polynomial.C (a j : k⟦X⟧) := by
        ext m; simp
      rw [ha_ps, hF_eq, iterate_derivative_mul_invOfUnit P Q u hQu,
        mul_assoc (map Polynomial.C (a j : k⟦X⟧)), mul_assoc _ (Q.toPowerSeries ^ _), hpow_cancel]
    have hRHS_ps : (Q.toPowerSeries * (coeffDeriv B_Z.toPowerSeries - B_Z.toPowerSeries) -
        (r : (k[X])⟦X⟧) * coeffDeriv Q.toPowerSeries * B_Z.toPowerSeries) * Qinv ^ (r + 1) =
        coeffDeriv (B_Z.toPowerSeries * Qinv ^ r) - B_Z.toPowerSeries * Qinv ^ r := by
      rw [coeffDeriv_mul, coeffDeriv_invOfUnit_pow Q.toPowerSeries u hQu r]
      have hQinv_r : Q.toPowerSeries * Qinv ^ (r + 1) = Qinv ^ r := by
        rw [pow_succ', ← mul_assoc, mul_invOfUnit Q.toPowerSeries u hQu, one_mul]
      calc (Q.toPowerSeries * (coeffDeriv B_Z.toPowerSeries - B_Z.toPowerSeries) -
            (r : (k[X])⟦X⟧) * coeffDeriv Q.toPowerSeries * B_Z.toPowerSeries) * Qinv ^ (r + 1)
          = (Q.toPowerSeries * Qinv ^ (r + 1)) * (coeffDeriv B_Z.toPowerSeries -
              B_Z.toPowerSeries) - (r : (k[X])⟦X⟧) * Qinv ^ (r + 1) * coeffDeriv Q.toPowerSeries *
              B_Z.toPowerSeries := by ring
        _ = coeffDeriv B_Z.toPowerSeries * Qinv ^ r + B_Z.toPowerSeries *
              (-(r : (k[X])⟦X⟧) * Qinv ^ (r + 1) * coeffDeriv Q.toPowerSeries) -
              B_Z.toPowerSeries * Qinv ^ r := by rw [hQinv_r]; ring
    rw [hLHS_ps, hRHS_ps] at hmul_Qinv
    have humbra := congrArg borelLaplaceUmbra hmul_Qinv
    rw [map_sum, borelLaplaceUmbra_coeffDeriv_sub] at humbra
    have hode : ∑ j : Fin (r + 1), a j • (d⁄dX)^[(j : ℕ)] (borelLaplaceUmbra F) =
        -evalZero (B_Z.toPowerSeries * Qinv ^ r) :=
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [Algebra.smul_def, algebraMap_apply', ← borelLaplaceUmbra_iterate_derivative,
          ← borelLaplaceUmbra_map_C_mul]; rfl).trans humbra
    -- Step 5: Show `-evalZero (B_Z * Qinv^r)` is rational (hence D-finite) and conclude.
    let q₀ : k[X] := Q_swap.eval 0
    let b₀ : k[X] := B'.eval 0
    have hq_eval : evalZero Q.toPowerSeries = (q₀ : k⟦X⟧) := by
      simpa [Q_swap, Polynomial.Bivariate.swap_swap_apply] using evalZero_swap_toPowerSeries Q_swap
    have hmul0 : evalZero Q.toPowerSeries * evalZero Qinv = 1 := by
      rw [← map_mul, mul_invOfUnit Q.toPowerSeries u hQu, map_one]
    have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ by
      rw [hq_eval, h0, Polynomial.coe_zero, zero_mul] at hmul0
      exact zero_ne_one hmul0
    have hg_mul : ((q₀ ^ r : k[X]) : k⟦X⟧) * (-evalZero (B_Z.toPowerSeries * Qinv ^ r)) =
        ((-b₀ : k[X]) : k⟦X⟧) := by
      rw [hq_eval] at hmul0
      rw [Polynomial.coe_pow, Polynomial.coe_neg, map_mul, map_pow, evalZero_swap_toPowerSeries B']
      calc (q₀ : k⟦X⟧) ^ r * -((b₀ : k⟦X⟧) * evalZero Qinv ^ r)
          = -(b₀ : k⟦X⟧) * ((q₀ : k⟦X⟧) * evalZero Qinv) ^ r := by ring
        _ = -(b₀ : k⟦X⟧) := by rw [hmul0, one_pow, mul_one]
    exact isDFinite_of_inhomogeneous_ode_ne_zero a ha_ne hode
      (isDFinite_of_poly_mul_eq (q₀ ^ r) (-b₀) (pow_ne_zero r hq₀_ne) hg_mul)

/-- **Rationality-to-D-Finiteness Theorem for Borel–Laplace Umbra**:
for any bivariate polynomials `P, Q ∈ (k[Z])[X]` with `constantCoeff Q.toPowerSeries = 1`, the
Borel–Laplace umbral image `borelLaplaceUmbra (P.toPowerSeries * invOfUnit Q.toPowerSeries 1)` is
D-finite over `k`. -/
theorem isDFinite_borelLaplaceUmbra_of_rational {k : Type*} [Field k] (P Q : (k[X])[X])
    (hQ0 : constantCoeff Q.toPowerSeries = 1) :
    IsDFinite k (borelLaplaceUmbra (P.toPowerSeries * invOfUnit Q.toPowerSeries 1)) :=
  isDFinite_borelLaplaceUmbra_of_mul_eq P Q (by rw [hQ0]; exact isUnit_one) <| by
    rw [← mul_assoc, mul_comm Q.toPowerSeries, mul_assoc,
      mul_invOfUnit Q.toPowerSeries 1 hQ0, mul_one]

end RationalToDFinite

end PowerSeries

end

end

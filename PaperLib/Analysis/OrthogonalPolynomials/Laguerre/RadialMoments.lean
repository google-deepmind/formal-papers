/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Moments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Generalized Laguerre First Moments and Confluent Radial Eigenfunctions

This module develops the tridiagonal `z^{α + 1} e^{-z}` first-moment integrals of generalized
Laguerre polynomials `Polynomial.genLaguerre ℝ α n` on `(0, ∞)` and the associated confluent radial
wavefunctions and spherical `L²((0, ∞), r² dr)` orthonormal eigenfunctions, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weighted tridiagonal first moments**: closed-form diagonal squared moment
   `∫ z in Ioi 0, e^{-z} z^{α + 1} [L_n^{(α)}(z)]^2 dz = (2 n + 1 + α) Γ(n + 1 + α) / n!`,
   adjacent off-diagonal moment `-Γ(n + 2 + α) / n!`, and vanishing of all moments with
   `|m - n| ≥ 2` for `-1 < α`.
2. **Confluent radial Laguerre profiles and normalized eigenfunctions**: twice differentiability
   and the second-order spherical radial differential equation on `(0, ∞)` for
   `r^{(α - 1)/2} e^{-κ r} L_n^{(α)}(2 κ r)`, together with unit `r² dr` radial normalization for
   `Polynomial.genLaguerreRadialEigenfunction`.

## Main definitions

* `Polynomial.genLaguerreRadialProfile`, `Polynomial.genLaguerreRadialProfile_def`:
  unnormalized confluent radial Laguerre profile `r^{(α - 1)/2} e^{-κ r} L_n^{(α)}(2 κ r)`.
* `Polynomial.genLaguerreRadialEigenfunction`, `Polynomial.genLaguerreRadialEigenfunction_def`:
  normalized Coulomb-type radial Laguerre eigenfunction on `(0, ∞)`.

## Main results

* `Polynomial.integral_exp_neg_mul_rpow_add_one_mul_genLaguerre_sq`,
  `Polynomial.integral_exp_neg_mul_rpow_add_one_mul_genLaguerre_succ`,
  `Polynomial.integral_exp_neg_mul_rpow_add_one_mul_genLaguerre_of_add_two_le`:
  diagonal, subdiagonal, and vanishing higher-band `z^{α + 1} e^{-z}` radial moment integrals.
* `Polynomial.differentiableAt_genLaguerreRadialProfile`,
  `Polynomial.differentiableAt_deriv_genLaguerreRadialProfile`,
  `Polynomial.genLaguerreRadialProfile_ode`: smoothness of the first two radial derivatives and
  confluent radial differential equation for `genLaguerreRadialProfile`.
* `Polynomial.genLaguerreRadialEigenfunction_ode`,
  `Polynomial.integral_genLaguerreRadialEigenfunction_sq_mul_sq`,
  `Polynomial.genLaguerreRadialEigenfunction_zero_witness`: radial Coulomb eigenvalue ODE, exact
  spherical `L²((0, ∞), r² dr)` unit normalization, and degree-`0` evaluation witness.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., Amer. Math. Soc. Colloq. Publ. **23**,
  Providence, RI, 1975, §5.1.
* L. D. Landau and E. M. Lifshitz, *Quantum Mechanics: Non-Relativistic Theory*, 3rd ed.,
  Pergamon Press, Oxford, 1977, §36.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover Publications, New York, 1972,
  §4.17–4.18.
* Sêcloka Lazare Guedezounme, Antonin Danvidé Kanfon, Dine Ousmane Samary, *Spherically
  symmetric potential in noncommutative spacetime with a compactified extra dimensions*,
  arXiv:1602.04610 (2016) (source licensed under CC0 1.0).

## Tags

Laguerre polynomials, orthogonal polynomials, radial moments, confluent hypergeometric,
radial ODE, Coulomb eigenfunctions
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

/-! ### Section 1: Weighted Tridiagonal First Moments on `(0, ∞)` -/

section FirstMoments

private lemma rpow_add_one_of_pos {z : ℝ} (hz : 0 < z) (α : ℝ) :
    z ^ (α + 1) = z ^ α * z := by
  rw [Real.rpow_add hz, Real.rpow_one]

private lemma integrableOn_genLaguerre_mul_weight {α : ℝ} (hα : -1 < α) (m n : ℕ) :
    IntegrableOn
      (fun z : ℝ ↦
        (genLaguerre ℝ α m).eval z * (genLaguerre ℝ α n).eval z * (z ^ α * Real.exp (-z)))
      (Set.Ioi 0) :=
  (integrableOn_poly_mul_laguerreWeight hα
    (genLaguerre ℝ α m * genLaguerre ℝ α n)).congr_fun
    (fun z _ ↦ by simp [eval_mul]) measurableSet_Ioi

/-- Diagonal weighted radial moment integral of squared generalized Laguerre polynomials on
`(0, ∞)` for `-1 < α`:
`∫ z in Ioi 0, exp (-z) * z ^ (α + 1) * (L_n^{(α)}(z)) ^ 2 = (2 n + 1 + α) Γ(n + 1 + α) / n!`.
-/
theorem integral_exp_neg_mul_rpow_add_one_mul_genLaguerre_sq {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * z ^ (α + 1) * ((genLaguerre ℝ α n).eval z) ^ 2 =
      ((2 * (n : ℝ) + 1 + α) * Real.Gamma ((n : ℝ) + 1 + α)) / (n ! : ℝ) := by
  have hsq := integral_genLaguerre_sq_mul_rpow_add_one hα n
  have hcongr : ∫ z in Set.Ioi (0 : ℝ),
      Real.exp (-z) * z ^ (α + 1) * ((genLaguerre ℝ α n).eval z) ^ 2 =
      ∫ z in Set.Ioi (0 : ℝ),
        ((genLaguerre ℝ α n).eval z) ^ 2 * (z ^ (α + 1) * Real.exp (-z)) :=
    setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
  rw [hcongr, hsq, show α + (n : ℝ) + 1 = (n : ℝ) + 1 + α by ring]
  ring

/-- Adjacent off-diagonal weighted radial moment integral of generalized Laguerre polynomials on
`(0, ∞)` for `-1 < α`:
`∫ z in Ioi 0, exp (-z) * z ^ (α + 1) * L_n^{(α)}(z) * L_{n + 1}^{(α)}(z) = -Γ(n + 2 + α) / n!`.
-/
theorem integral_exp_neg_mul_rpow_add_one_mul_genLaguerre_succ {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z) * z ^ (α + 1) *
          ((genLaguerre ℝ α n).eval z * (genLaguerre ℝ α (n + 1)).eval z) =
      -(Real.Gamma ((n : ℝ) + 2 + α) / (n ! : ℝ)) := by
  let w : ℝ → ℝ := fun z ↦ z ^ α * Real.exp (-z)
  have hint : ∀ m : ℕ, IntegrableOn
      (fun z : ℝ ↦ (genLaguerre ℝ α m).eval z * (genLaguerre ℝ α (n + 1)).eval z * w z)
      (Set.Ioi 0) := fun m ↦ integrableOn_genLaguerre_mul_weight hα m (n + 1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcongr : ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z) * z ^ (α + 1) *
          ((genLaguerre ℝ α 0).eval z * (genLaguerre ℝ α 1).eval z) =
        ∫ z in Set.Ioi (0 : ℝ),
          ((α + 1) * ((genLaguerre ℝ α 0).eval z * (genLaguerre ℝ α 1).eval z * w z) -
            (genLaguerre ℝ α 1).eval z * (genLaguerre ℝ α 1).eval z * w z) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      have hrec : z * (genLaguerre ℝ α 0).eval z =
          (α + 1) * (genLaguerre ℝ α 0).eval z - (genLaguerre ℝ α 1).eval z := by
        simp [genLaguerre_zero, genLaguerre_one]
      dsimp only [w]
      rw [rpow_add_one_of_pos hz]
      calc Real.exp (-z) * (z ^ α * z) *
            ((genLaguerre ℝ α 0).eval z * (genLaguerre ℝ α 1).eval z)
          = (z * (genLaguerre ℝ α 0).eval z) *
              ((genLaguerre ℝ α 1).eval z * (z ^ α * Real.exp (-z))) := by ring
        _ = ((α + 1) * (genLaguerre ℝ α 0).eval z - (genLaguerre ℝ α 1).eval z) *
              ((genLaguerre ℝ α 1).eval z * (z ^ α * Real.exp (-z))) := by rw [hrec]
        _ = _ := by ring
    rw [hcongr, integral_sub ((hint 0).const_mul (α + 1)) (hint 1), integral_const_mul,
      integral_genLaguerre_mul_eq_zero hα (by omega : 0 ≠ 1), integral_genLaguerre_mul hα 1 1]
    simp only [↓reduceIte, mul_zero, zero_sub, Nat.cast_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one]
    rw [show α + 1 + 1 = 2 + α by ring]
  · have hcongr : ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z) * z ^ (α + 1) *
          ((genLaguerre ℝ α n).eval z * (genLaguerre ℝ α (n + 1)).eval z) =
        ∫ z in Set.Ioi (0 : ℝ),
          (((2 * (n : ℝ) + α + 1) *
              ((genLaguerre ℝ α n).eval z * (genLaguerre ℝ α (n + 1)).eval z * w z) -
            ((n : ℝ) + 1) *
              ((genLaguerre ℝ α (n + 1)).eval z * (genLaguerre ℝ α (n + 1)).eval z * w z)) -
            ((n : ℝ) + α) *
              ((genLaguerre ℝ α (n - 1)).eval z * (genLaguerre ℝ α (n + 1)).eval z * w z)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      have hrec0 := congrArg (Polynomial.eval z) (X_mul_genLaguerre_eq_of_one_le ℝ α hn)
      simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_C, eval_X] at hrec0
      dsimp only [w]
      rw [rpow_add_one_of_pos hz]
      calc Real.exp (-z) * (z ^ α * z) *
            ((genLaguerre ℝ α n).eval z * (genLaguerre ℝ α (n + 1)).eval z)
          = (z * (genLaguerre ℝ α n).eval z) *
              ((genLaguerre ℝ α (n + 1)).eval z * (z ^ α * Real.exp (-z))) := by ring
        _ = (-(((n : ℝ) + 1) * (genLaguerre ℝ α (n + 1)).eval z) +
              (2 * (n : ℝ) + α + 1) * (genLaguerre ℝ α n).eval z -
              ((n : ℝ) + α) * (genLaguerre ℝ α (n - 1)).eval z) *
              ((genLaguerre ℝ α (n + 1)).eval z * (z ^ α * Real.exp (-z))) := by rw [hrec0]
        _ = _ := by ring
    have hint12 : IntegrableOn
        (fun z : ℝ ↦
          (2 * (n : ℝ) + α + 1) *
            ((genLaguerre ℝ α n).eval z * (genLaguerre ℝ α (n + 1)).eval z * w z) -
          ((n : ℝ) + 1) *
            ((genLaguerre ℝ α (n + 1)).eval z * (genLaguerre ℝ α (n + 1)).eval z * w z))
        (Set.Ioi 0) :=
      ((hint n).const_mul (2 * (n : ℝ) + α + 1)).sub ((hint (n + 1)).const_mul ((n : ℝ) + 1))
    rw [hcongr,
      integral_sub hint12 ((hint (n - 1)).const_mul ((n : ℝ) + α)),
      integral_sub
        ((hint n).const_mul (2 * (n : ℝ) + α + 1))
        ((hint (n + 1)).const_mul ((n : ℝ) + 1)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_genLaguerre_mul_eq_zero hα (by omega : n ≠ n + 1),
      integral_genLaguerre_mul hα (n + 1) (n + 1),
      integral_genLaguerre_mul_eq_zero hα (by omega : n - 1 ≠ n + 1)]
    simp only [↓reduceIte, mul_zero, zero_sub, sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [show α + ((n : ℝ) + 1) + 1 = (n : ℝ) + 2 + α by ring]
    field_simp [hn1, hnf]

/-- Vanishing of separated weighted radial moments
`∫ z in Ioi 0, exp (-z) * z ^ (α + 1) * (L_m^{(α)}(z) * L_n^{(α)}(z)) = 0` when `-1 < α` and
`m + 2 ≤ n`. -/
theorem integral_exp_neg_mul_rpow_add_one_mul_genLaguerre_of_add_two_le {α : ℝ} (hα : -1 < α)
    {m n : ℕ} (hmn : m + 2 ≤ n) :
    ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z) * z ^ (α + 1) *
          ((genLaguerre ℝ α m).eval z * (genLaguerre ℝ α n).eval z) = 0 := by
  let Q : ℝ[X] := X * genLaguerre ℝ α m
  have hdeg : Q.natDegree < n := by
    dsimp only [Q]
    rw [natDegree_mul X_ne_zero (genLaguerre_ne_zero ℝ α m), natDegree_X, natDegree_genLaguerre]
    omega
  have hcongr : ∫ z in Set.Ioi (0 : ℝ),
      Real.exp (-z) * z ^ (α + 1) *
        ((genLaguerre ℝ α m).eval z * (genLaguerre ℝ α n).eval z) =
      ∫ z in Set.Ioi (0 : ℝ),
        Q.eval z * (genLaguerre ℝ α n).eval z * (z ^ α * Real.exp (-z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    dsimp only [Q]
    rw [rpow_add_one_of_pos hz, eval_mul, eval_X]
    ring
  rw [hcongr, integral_poly_mul_genLaguerre_eq_zero hα hdeg]

end FirstMoments

/-! ### Section 2: Confluent Radial Laguerre Profiles and Spherical Orthonormal Eigenfunctions -/

section RadialEigenfunctions

/-- Unnormalized confluent radial Laguerre profile
`u_{n, α, κ}(r) = r^{(α - 1)/2} exp (-κ r) L_n^{(α)}(2 κ r)`. -/
@[expose] def genLaguerreRadialProfile (α κ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  r ^ ((α - 1) / 2) * Real.exp (-κ * r) * (genLaguerre ℝ α n).eval (2 * κ * r)

/-- Definitional unfolding of `Polynomial.genLaguerreRadialProfile`. -/
theorem genLaguerreRadialProfile_def (α κ : ℝ) (n : ℕ) (r : ℝ) :
    genLaguerreRadialProfile α κ n r =
      r ^ ((α - 1) / 2) * Real.exp (-κ * r) * (genLaguerre ℝ α n).eval (2 * κ * r) :=
  rfl

private def scaledLaguerreRadial (c β κ : ℝ) (P : ℝ[X]) (r : ℝ) : ℝ :=
  c * r ^ β * Real.exp (-κ * r) * P.eval (2 * κ * r)

private def scaledLaguerreRadialDeriv1 (c β κ : ℝ) (P : ℝ[X]) (r : ℝ) : ℝ :=
  c * r ^ (β - 1) * Real.exp (-κ * r) *
    ((β - κ * r) * P.eval (2 * κ * r) + 2 * κ * r * P.derivative.eval (2 * κ * r))

private def scaledLaguerreRadialDeriv2 (c β κ : ℝ) (P : ℝ[X]) (r : ℝ) : ℝ :=
  c * r ^ (β - 2) * Real.exp (-κ * r) *
    (((β - 1) * (β - κ * r) - κ * (β + 1 - κ * r) * r) * P.eval (2 * κ * r) +
      2 * κ * r * (2 * β - 2 * κ * r) * P.derivative.eval (2 * κ * r) +
      4 * κ ^ 2 * r ^ 2 * P.derivative.derivative.eval (2 * κ * r))

private lemma rpow_eq_rpow_sub_one_mul {r : ℝ} (hr : 0 < r) (β : ℝ) :
    r ^ β = r ^ (β - 1) * r := by
  conv_lhs => rw [show β = (β - 1) + 1 by ring]
  exact rpow_add_one_of_pos hr (β - 1)

private lemma hasDerivAt_scaledLaguerreRadial (c β κ : ℝ) (P : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (scaledLaguerreRadial c β κ P) (scaledLaguerreRadialDeriv1 c β κ P r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * t ^ β) (c * (β * r ^ (β - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul c
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * t)) (Real.exp (-κ * r) * (-κ * 1)) r :=
    ((hasDerivAt_id r).const_mul (-κ)).exp
  have h3 : HasDerivAt (fun t : ℝ ↦ P.eval (2 * κ * t))
      (P.derivative.eval (2 * κ * r) * (2 * κ * 1)) r :=
    HasDerivAt.comp r (P.hasDerivAt (2 * κ * r)) ((hasDerivAt_id r).const_mul (2 * κ))
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  simp only [Pi.mul_apply, scaledLaguerreRadialDeriv1]
  rw [rpow_eq_rpow_sub_one_mul hr β]
  ring

private lemma hasDerivAt_scaledLaguerreRadialDeriv1 (c β κ : ℝ) (P : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (scaledLaguerreRadialDeriv1 c β κ P) (scaledLaguerreRadialDeriv2 c β κ P r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * t ^ (β - 1))
      (c * ((β - 1) * r ^ (β - 2))) r := by
    have h1' := (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := β - 1)).const_mul c
    rwa [show β - 1 - 1 = β - 2 by ring] at h1'
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * t)) (Real.exp (-κ * r) * (-κ * 1)) r :=
    ((hasDerivAt_id r).const_mul (-κ)).exp
  have hlin : HasDerivAt (fun t : ℝ ↦ β - κ * t) (0 - κ * 1) r :=
    (hasDerivAt_const r β).sub ((hasDerivAt_id r).const_mul κ)
  have hP : HasDerivAt (fun t : ℝ ↦ P.eval (2 * κ * t))
      (P.derivative.eval (2 * κ * r) * (2 * κ * 1)) r :=
    HasDerivAt.comp r (P.hasDerivAt (2 * κ * r)) ((hasDerivAt_id r).const_mul (2 * κ))
  have hP' : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (2 * κ * t))
      (P.derivative.derivative.eval (2 * κ * r) * (2 * κ * 1)) r :=
    HasDerivAt.comp r (P.derivative.hasDerivAt (2 * κ * r)) ((hasDerivAt_id r).const_mul (2 * κ))
  have h2κr : HasDerivAt (fun t : ℝ ↦ 2 * κ * t) (2 * κ * 1) r :=
    (hasDerivAt_id r).const_mul (2 * κ)
  have hg : HasDerivAt
      (fun t : ℝ ↦ (β - κ * t) * P.eval (2 * κ * t) + 2 * κ * t * P.derivative.eval (2 * κ * t))
      ((0 - κ * 1) * P.eval (2 * κ * r) +
        (β - κ * r) * (P.derivative.eval (2 * κ * r) * (2 * κ * 1)) +
        ((2 * κ * 1) * P.derivative.eval (2 * κ * r) +
          2 * κ * r * (P.derivative.derivative.eval (2 * κ * r) * (2 * κ * 1)))) r :=
    (hlin.mul hP).add (h2κr.mul hP')
  refine ((h1.mul h2).mul hg).congr_deriv ?_
  simp only [Pi.mul_apply, scaledLaguerreRadialDeriv2]
  rw [rpow_eq_rpow_sub_one_mul hr (β - 1), show β - 1 - 1 = β - 2 by ring]
  ring

private lemma scaledLaguerreRadial_twice_diff_and_ode (c α κ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (scaledLaguerreRadial c ((α - 1) / 2) κ (genLaguerre ℝ α n)) r ∧
    DifferentiableAt ℝ (deriv (scaledLaguerreRadial c ((α - 1) / 2) κ (genLaguerre ℝ α n))) r ∧
    deriv (deriv (scaledLaguerreRadial c ((α - 1) / 2) κ (genLaguerre ℝ α n))) r +
      (2 / r) * deriv (scaledLaguerreRadial c ((α - 1) / 2) κ (genLaguerre ℝ α n)) r +
      (-κ ^ 2 + κ * (2 * (n : ℝ) + α + 1) / r - (α ^ 2 - 1) / (4 * r ^ 2)) *
        scaledLaguerreRadial c ((α - 1) / 2) κ (genLaguerre ℝ α n) r = 0 := by
  let β := (α - 1) / 2
  let P := genLaguerre ℝ α n
  have hd1 := hasDerivAt_scaledLaguerreRadial c β κ P hr
  have heq : deriv (scaledLaguerreRadial c β κ P) =ᶠ[nhds r] scaledLaguerreRadialDeriv1 c β κ P :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun t ht ↦
      (hasDerivAt_scaledLaguerreRadial c β κ P ht).deriv
  have hd2 : HasDerivAt (deriv (scaledLaguerreRadial c β κ P))
      (scaledLaguerreRadialDeriv2 c β κ P r) r :=
    (Filter.EventuallyEq.hasDerivAt_iff heq).mpr (hasDerivAt_scaledLaguerreRadialDeriv1 c β κ P hr)
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv, hd1.deriv]
  have hode := congrArg (Polynomial.eval (2 * κ * r)) (genLaguerre_ode ℝ α n)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at hode
  have hr1 : r ^ (β - 1) = r ^ (β - 2) * r := by
    rw [rpow_eq_rpow_sub_one_mul hr (β - 1), show β - 1 - 1 = β - 2 by ring]
  have hr0 : r ^ β = r ^ (β - 2) * r ^ 2 := by
    conv_lhs => rw [show β = (β - 2) + 2 by ring]
    rw [Real.rpow_add hr, Real.rpow_two]
  dsimp only [scaledLaguerreRadial, scaledLaguerreRadialDeriv1, scaledLaguerreRadialDeriv2]
  rw [hr1, hr0]
  set E := Real.exp (-κ * r)
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hrne]
  dsimp only [β, P]
  linear_combination 4 * c * r ^ ((α - 1) / 2 - 2) * E * (2 * κ * r) * hode

private lemma genLaguerreRadialProfile_eq_scaled (α κ : ℝ) (n : ℕ) :
    genLaguerreRadialProfile α κ n =
      scaledLaguerreRadial 1 ((α - 1) / 2) κ (genLaguerre ℝ α n) := by
  ext r
  simp [genLaguerreRadialProfile_def, scaledLaguerreRadial]

/-- `genLaguerreRadialProfile α κ n` is differentiable at every `r > 0`. -/
theorem differentiableAt_genLaguerreRadialProfile (α κ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (genLaguerreRadialProfile α κ n) r := by
  rw [genLaguerreRadialProfile_eq_scaled]
  exact (scaledLaguerreRadial_twice_diff_and_ode 1 α κ n hr).1

/-- The first radial derivative `deriv (genLaguerreRadialProfile α κ n)` is differentiable at
every `r > 0`. -/
theorem differentiableAt_deriv_genLaguerreRadialProfile (α κ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (genLaguerreRadialProfile α κ n)) r := by
  rw [genLaguerreRadialProfile_eq_scaled]
  exact (scaledLaguerreRadial_twice_diff_and_ode 1 α κ n hr).2.1

/-- Confluent spherical radial differential equation on `(0, ∞)` satisfied by
`genLaguerreRadialProfile α κ n`:
`u''(r) + (2 / r) u'(r) + (-κ^2 + κ (2 n + α + 1) / r - (α^2 - 1) / (4 r^2)) u(r) = 0`. -/
theorem genLaguerreRadialProfile_ode (α κ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (genLaguerreRadialProfile α κ n)) r +
      (2 / r) * deriv (genLaguerreRadialProfile α κ n) r +
      (-κ ^ 2 + κ * (2 * (n : ℝ) + α + 1) / r - (α ^ 2 - 1) / (4 * r ^ 2)) *
        genLaguerreRadialProfile α κ n r = 0 := by
  rw [genLaguerreRadialProfile_eq_scaled]
  exact (scaledLaguerreRadial_twice_diff_and_ode 1 α κ n hr).2.2

/-- Normalized Coulomb-type radial Laguerre eigenfunction on `(0, ∞)` with parameter `α` and
coupling scale `ζ`:
`((2 ζ)^{α + 2} n! / ((2 n + 1 + α)^{α + 3} Γ(n + 1 + α)))^{1/2}
r^{(α - 1)/2} exp(-ζ r / (2 n + α + 1)) L_n^{(α)}(2 ζ r / (2 n + α + 1))`. -/
@[expose] def genLaguerreRadialEigenfunction (α ζ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  let κ := ζ / (2 * (n : ℝ) + α + 1)
  let normConst := Real.sqrt
    ((2 * ζ) ^ (α + 2) * (n ! : ℝ) /
      ((2 * (n : ℝ) + 1 + α) ^ (α + 3) * Real.Gamma ((n : ℝ) + 1 + α)))
  normConst * genLaguerreRadialProfile α κ n r

/-- Definitional unfolding of `Polynomial.genLaguerreRadialEigenfunction`. -/
theorem genLaguerreRadialEigenfunction_def (α ζ : ℝ) (n : ℕ) (r : ℝ) :
    genLaguerreRadialEigenfunction α ζ n r =
      Real.sqrt
        ((2 * ζ) ^ (α + 2) * (n ! : ℝ) /
          ((2 * (n : ℝ) + 1 + α) ^ (α + 3) * Real.Gamma ((n : ℝ) + 1 + α))) *
      genLaguerreRadialProfile α (ζ / (2 * (n : ℝ) + α + 1)) n r :=
  rfl

/-- For `-1 < α` and `r > 0`, `genLaguerreRadialEigenfunction α ζ n` is twice differentiable at
`r` and satisfies the Coulomb radial eigenvalue equation with eigenvalue
`-(ζ / (2 n + α + 1))^2`. -/
theorem genLaguerreRadialEigenfunction_ode {α : ℝ} (hα : -1 < α) (ζ : ℝ) (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    let u := genLaguerreRadialEigenfunction α ζ n
    let κ := ζ / (2 * (n : ℝ) + α + 1)
    DifferentiableAt ℝ u r ∧
    DifferentiableAt ℝ (deriv u) r ∧
    deriv (deriv u) r + (2 / r) * deriv u r +
      (-κ ^ 2 + ζ / r - (α ^ 2 - 1) / (4 * r ^ 2)) * u r = 0 := by
  intro u κ
  let normConst := Real.sqrt
    ((2 * ζ) ^ (α + 2) * (n ! : ℝ) /
      ((2 * (n : ℝ) + 1 + α) ^ (α + 3) * Real.Gamma ((n : ℝ) + 1 + α)))
  have hu : u = scaledLaguerreRadial normConst ((α - 1) / 2) κ (genLaguerre ℝ α n) := by
    ext t
    simp only [u, genLaguerreRadialEigenfunction_def, genLaguerreRadialProfile_def,
      scaledLaguerreRadial, normConst, κ]
    ring
  rw [hu]
  obtain ⟨hd1, hd2, hode⟩ := scaledLaguerreRadial_twice_diff_and_ode normConst α κ n hr
  have hK : 2 * (n : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hκ_mul : κ * (2 * (n : ℝ) + α + 1) = ζ := div_mul_cancel₀ ζ hK
  rw [hκ_mul] at hode
  exact ⟨hd1, hd2, hode⟩

/-- Exact spherical `L²((0, ∞), r² dr)` unit normalization
`∫ r in Ioi 0, (genLaguerreRadialEigenfunction α ζ n r)^2 * r^2 = 1` for `-1 < α` and `0 < ζ`.
-/
theorem integral_genLaguerreRadialEigenfunction_sq_mul_sq {α ζ : ℝ} (hα : -1 < α) (hζ : 0 < ζ)
    (n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), (genLaguerreRadialEigenfunction α ζ n r) ^ 2 * r ^ 2 = 1 := by
  let κ := ζ / (2 * (n : ℝ) + α + 1)
  let K := 2 * (n : ℝ) + 1 + α
  let C := (2 * ζ) ^ (α + 2) * (n ! : ℝ) / (K ^ (α + 3) * Real.Gamma ((n : ℝ) + 1 + α))
  have hK_pos : 0 < K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2ζ_pos : 0 < 2 * ζ := by linarith
  have hΓ_pos : 0 < Real.Gamma ((n : ℝ) + 1 + α) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hC_pos : 0 < C := by
    dsimp only [C]
    exact div_pos
      (mul_pos (Real.rpow_pos_of_pos h2ζ_pos _) (Nat.cast_pos.mpr n.factorial_pos))
      (mul_pos (Real.rpow_pos_of_pos hK_pos _) hΓ_pos)
  have hnorm_sq : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC_pos.le
  have hκ_pos : 0 < κ := div_pos hζ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2κ_pos : 0 < 2 * κ := by linarith
  -- Step 1: Change variables `z = 2 * κ * r` inside the radial integral.
  let g : ℝ → ℝ := fun z ↦ Real.exp (-z) * z ^ (α + 1) * ((genLaguerre ℝ α n).eval z) ^ 2
  have hcongr : ∫ r in Set.Ioi (0 : ℝ),
      (genLaguerreRadialEigenfunction α ζ n r) ^ 2 * r ^ 2 =
      ∫ r in Set.Ioi (0 : ℝ), (C * (2 * κ) ^ (-(α + 1))) * g (2 * κ * r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hrpow1 : (r ^ ((α - 1) / 2)) ^ 2 = r ^ (α - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    have hrpow2 : r ^ (α - 1) * r ^ 2 = r ^ (α + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 1
      ring
    have hexp2 : (Real.exp (-κ * r)) ^ 2 = Real.exp (-(2 * κ * r)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hzpow : (2 * κ * r) ^ (α + 1) = (2 * κ) ^ (α + 1) * r ^ (α + 1) :=
      Real.mul_rpow h2κ_pos.le hr.le
    have h2κ_ne : (2 * κ) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos h2κ_pos _).ne'
    have hsub : r ^ (α + 1) = (2 * κ) ^ (-(α + 1)) * (2 * κ * r) ^ (α + 1) := by
      rw [Real.rpow_neg h2κ_pos.le, hzpow, inv_mul_cancel_left₀ h2κ_ne]
    calc (genLaguerreRadialEigenfunction α ζ n r) ^ 2 * r ^ 2
        = (Real.sqrt C) ^ 2 * ((r ^ ((α - 1) / 2)) ^ 2 * r ^ 2) *
            (Real.exp (-κ * r)) ^ 2 * ((genLaguerre ℝ α n).eval (2 * κ * r)) ^ 2 := by
          rw [genLaguerreRadialEigenfunction_def, genLaguerreRadialProfile_def]
          dsimp only [κ, C, K]
          ring
      _ = C * r ^ (α + 1) * Real.exp (-(2 * κ * r)) *
            ((genLaguerre ℝ α n).eval (2 * κ * r)) ^ 2 := by
          rw [hnorm_sq, hrpow1, hrpow2, hexp2]
      _ = (C * (2 * κ) ^ (-(α + 1))) * g (2 * κ * r) := by
          dsimp only [g]
          rw [hsub]
          ring
  -- Step 2: Evaluate the scaled first-moment integral and cancel normalization factors.
  rw [hcongr, integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi g 0 h2κ_pos,
    mul_zero, smul_eq_mul, integral_exp_neg_mul_rpow_add_one_mul_genLaguerre_sq hα n]
  have h2κ_pow : (2 * κ) ^ (-(α + 1)) * (2 * κ)⁻¹ = (2 * κ) ^ (-(α + 2)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h2κ_pos]
    congr 1
    ring
  have h2κ_eq : 2 * κ = (2 * ζ) / K := by
    dsimp only [κ, K]
    ring
  have h2κ_sub : (2 * κ) ^ (-(α + 2)) = K ^ (α + 2) / (2 * ζ) ^ (α + 2) := by
    rw [h2κ_eq, Real.rpow_neg (div_nonneg h2ζ_pos.le hK_pos.le),
      Real.div_rpow h2ζ_pos.le hK_pos.le, inv_div]
  have hK_pow : K ^ (α + 3) = K ^ (α + 2) * K := by
    conv_lhs => rw [show α + 3 = (α + 2) + 1 by ring]
    rw [Real.rpow_add hK_pos, Real.rpow_one]
  calc C * (2 * κ) ^ (-(α + 1)) * ((2 * κ)⁻¹ * (K * Real.Gamma ((n : ℝ) + 1 + α) / (n ! : ℝ)))
      = C * ((2 * κ) ^ (-(α + 1)) * (2 * κ)⁻¹) *
          (K * Real.Gamma ((n : ℝ) + 1 + α) / (n ! : ℝ)) := by ring
    _ = ((2 * ζ) ^ (α + 2) * (n ! : ℝ) / (K ^ (α + 2) * K * Real.Gamma ((n : ℝ) + 1 + α))) *
          (K ^ (α + 2) / (2 * ζ) ^ (α + 2)) *
          (K * Real.Gamma ((n : ℝ) + 1 + α) / (n ! : ℝ)) := by
        rw [h2κ_pow, h2κ_sub]
        dsimp only [C]
        rw [hK_pow]
    _ = 1 := by
        have h1 : (2 * ζ) ^ (α + 2) ≠ 0 := (Real.rpow_pos_of_pos h2ζ_pos _).ne'
        have h2 : K ^ (α + 2) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
        have h3 : K ≠ 0 := hK_pos.ne'
        have h4 : Real.Gamma ((n : ℝ) + 1 + α) ≠ 0 := hΓ_pos.ne'
        have h5 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        field_simp [h1, h2, h3, h4, h5]

/-- Concrete evaluation and spherical unit-norm witness at `α = 1`, `ζ = 1`, `n = 0`:
`genLaguerreRadialEigenfunction 1 1 0 1 = √(1 / 2) * exp (-1 / 2) > 0` and its spherical `L²`
norm is `1`. -/
theorem genLaguerreRadialEigenfunction_zero_witness :
    genLaguerreRadialEigenfunction 1 1 0 1 =
      Real.sqrt (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ∧
    0 < genLaguerreRadialEigenfunction 1 1 0 1 ∧
    ∫ r in Set.Ioi (0 : ℝ), (genLaguerreRadialEigenfunction 1 1 0 r) ^ 2 * r ^ 2 = 1 := by
  have heval : genLaguerreRadialEigenfunction 1 1 0 1 =
      Real.sqrt (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [genLaguerreRadialEigenfunction_def, genLaguerreRadialProfile_def, genLaguerre_zero]
    have hΓ2 : Real.Gamma ((0 : ℕ) + 1 + (1 : ℝ)) = 1 := by
      rw [show ((0 : ℕ) + 1 + (1 : ℝ)) = (1 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
    have hp1 : (2 * (1 : ℝ)) ^ ((1 : ℝ) + 2) = 8 := by
      rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hp2 : (2 * ((0 : ℕ) : ℝ) + 1 + 1) ^ ((1 : ℝ) + 3) = 16 := by
      rw [show (1 : ℝ) + 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hΓ2, hp1, hp2]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Real.one_rpow, eval_one]
    congr 2 <;> norm_num
  refine ⟨heval, ?_, integral_genLaguerreRadialEigenfunction_sq_mul_sq (by norm_num) zero_lt_one 0⟩
  rw [heval]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos _)

end RadialEigenfunctions

end Polynomial

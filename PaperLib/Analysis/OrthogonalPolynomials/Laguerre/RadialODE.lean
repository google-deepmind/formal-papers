module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial Gaussian--Laguerre Eigenfunctions and Second-Order Radial ODE

Defines the complex-parameter radial Gaussian--Laguerre eigenfunctions
`Polynomial.radialLaguerreEigenfun β c n r = r ^ (β + 1 / 2) * exp (c * r ^ 2) *
L_n^{(β)}(-2 * c * r ^ 2)` on `(0, ∞)` and the everywhere-smooth half-integer polynomial-factor
specialization `Polynomial.radialLaguerrePolyEigenfun c n r = r ^ 2 * exp (c * r ^ 2) *
L_n^{(3 / 2)}(-2 * c * r ^ 2)` on `ℝ`, computes their first and second real derivatives via the
complex chain rule, and derives the exact second-order radial differential equation directly from
`Polynomial.genLaguerre_ode`.

## Main declarations

* `Polynomial.radialLaguerreEigenfun`, `Polynomial.radialLaguerreEigenfun_def`,
  `Polynomial.radialLaguerreEigenfun_zero_order`,
  `Polynomial.radialLaguerreEigenfun_one_order`: general-order radial Gaussian--Laguerre
  eigenfunction and its `n = 0, 1` evaluations.
* `Polynomial.radialLaguerrePolyEigenfun`, `Polynomial.radialLaguerrePolyEigenfun_def`,
  `Polynomial.radialLaguerrePolyEigenfun_zero`,
  `Polynomial.radialLaguerrePolyEigenfun_zero_order`,
  `Polynomial.radialLaguerrePolyEigenfun_one_order`,
  `Polynomial.radialLaguerreEigenfun_eq_poly_of_three_halves`: everywhere-smooth `β = 3 / 2`
  polynomial-factor eigenfunction and its match with `radialLaguerreEigenfun (3 / 2)`.
* `Polynomial.hasDerivAt_radialLaguerreEigenfun`,
  `Polynomial.hasDerivAt_deriv_radialLaguerreEigenfun`,
  `Polynomial.radialLaguerreEigenfun_ode`: first and second derivatives and radial ODE on `(0, ∞)`
  for arbitrary `β, c : ℂ` and `n : ℕ`.
* `Polynomial.hasDerivAt_radialLaguerrePolyEigenfun`,
  `Polynomial.hasDerivAt_deriv_radialLaguerrePolyEigenfun`,
  `Polynomial.differentiable_radialLaguerrePolyEigenfun`,
  `Polynomial.differentiable_deriv_radialLaguerrePolyEigenfun`,
  `Polynomial.deriv_radialLaguerrePolyEigenfun_zero`,
  `Polynomial.deriv_deriv_radialLaguerrePolyEigenfun_zero`,
  `Polynomial.sq_mul_deriv_deriv_radialLaguerrePolyEigenfun`,
  `Polynomial.radialLaguerrePolyEigenfun_ode`: global differentiability, derivatives at `0`,
  cleared radial ODE on all `ℝ`, and radial ODE on `ℝ \ {0}` at `β = 3 / 2`.
* `Polynomial.radialLaguerrePolyEigenfun_witness`: non-vacuity evaluations and ODE checks at
  `n = 0`, `n = 1`, and `β = 1 / 2`.

## References

* R. Darlla, Ö. Yeşiltaş, J. Furtado, *Massless fermions in black string spacetime*,
  arXiv:2403.17604 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace Polynomial

/-! ### Section 1: Definitions and Specializations -/

/-- The general-order radial Gaussian--Laguerre eigenfunction
`ψ_{β, c, n}(r) = r ^ (β + 1 / 2) * exp (c * r ^ 2) * L_n^{(β)}(-2 * c * r ^ 2)`. -/
def radialLaguerreEigenfun (β c : ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ (β + 1 / 2 : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
    (genLaguerre ℂ β n).eval (-2 * c * (r : ℂ) ^ 2)

/-- Definitional expansion of `Polynomial.radialLaguerreEigenfun`. -/
theorem radialLaguerreEigenfun_def (β c : ℂ) (n : ℕ) (r : ℝ) :
    radialLaguerreEigenfun β c n r =
      (r : ℂ) ^ (β + 1 / 2 : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
        (genLaguerre ℂ β n).eval (-2 * c * (r : ℂ) ^ 2) :=
  (rfl)

/-- At order `n = 0`, `radialLaguerreEigenfun β c 0 r` reduces to
`r ^ (β + 1 / 2) * exp (c * r ^ 2)`. -/
@[simp]
theorem radialLaguerreEigenfun_zero_order (β c : ℂ) (r : ℝ) :
    radialLaguerreEigenfun β c 0 r =
      (r : ℂ) ^ (β + 1 / 2 : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) := by
  rw [radialLaguerreEigenfun_def, genLaguerre_zero, eval_one, mul_one]

/-- At order `n = 1`, `radialLaguerreEigenfun β c 1 r` evaluates to
`r ^ (β + 1 / 2) * exp (c * r ^ 2) * (β + 1 + 2 * c * r ^ 2)`. -/
theorem radialLaguerreEigenfun_one_order (β c : ℂ) (r : ℝ) :
    radialLaguerreEigenfun β c 1 r =
      (r : ℂ) ^ (β + 1 / 2 : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
        (β + 1 + 2 * c * (r : ℂ) ^ 2) := by
  rw [radialLaguerreEigenfun_def, genLaguerre_one, eval_sub, eval_C, eval_X]
  ring

/-- The everywhere-smooth `β = 3 / 2` polynomial-factor radial Gaussian--Laguerre eigenfunction
`φ_{c, n}(r) = r ^ 2 * exp (c * r ^ 2) * L_n^{(3 / 2)}(-2 * c * r ^ 2)`. -/
def radialLaguerrePolyEigenfun (c : ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ 2 * Complex.exp (c * (r : ℂ) ^ 2) *
    (genLaguerre ℂ (3 / 2 : ℂ) n).eval (-2 * c * (r : ℂ) ^ 2)

/-- Definitional expansion of `Polynomial.radialLaguerrePolyEigenfun`. -/
theorem radialLaguerrePolyEigenfun_def (c : ℂ) (n : ℕ) (r : ℝ) :
    radialLaguerrePolyEigenfun c n r =
      (r : ℂ) ^ 2 * Complex.exp (c * (r : ℂ) ^ 2) *
        (genLaguerre ℂ (3 / 2 : ℂ) n).eval (-2 * c * (r : ℂ) ^ 2) :=
  (rfl)

/-- At `r = 0`, `radialLaguerrePolyEigenfun c n 0 = 0`. -/
@[simp]
theorem radialLaguerrePolyEigenfun_zero (c : ℂ) (n : ℕ) :
    radialLaguerrePolyEigenfun c n 0 = 0 := by
  rw [radialLaguerrePolyEigenfun_def]
  simp

/-- At order `n = 0`, `radialLaguerrePolyEigenfun c 0 r` reduces to
`r ^ 2 * exp (c * r ^ 2)`. -/
@[simp]
theorem radialLaguerrePolyEigenfun_zero_order (c : ℂ) (r : ℝ) :
    radialLaguerrePolyEigenfun c 0 r = (r : ℂ) ^ 2 * Complex.exp (c * (r : ℂ) ^ 2) := by
  rw [radialLaguerrePolyEigenfun_def, genLaguerre_zero, eval_one, mul_one]

/-- At order `n = 1`, `radialLaguerrePolyEigenfun c 1 r` evaluates to
`r ^ 2 * exp (c * r ^ 2) * (5 / 2 + 2 * c * r ^ 2)`. -/
theorem radialLaguerrePolyEigenfun_one_order (c : ℂ) (r : ℝ) :
    radialLaguerrePolyEigenfun c 1 r =
      (r : ℂ) ^ 2 * Complex.exp (c * (r : ℂ) ^ 2) * (5 / 2 + 2 * c * (r : ℂ) ^ 2) := by
  rw [radialLaguerrePolyEigenfun_def, genLaguerre_one, eval_sub, eval_C, eval_X]
  ring

/-- At `β = 3 / 2`, `radialLaguerreEigenfun` agrees with `radialLaguerrePolyEigenfun`
on all `ℝ` (and in particular on `(0, ∞)`). -/
theorem radialLaguerreEigenfun_eq_poly_of_three_halves (c : ℂ) (n : ℕ) (r : ℝ) :
    radialLaguerreEigenfun (3 / 2 : ℂ) c n r = radialLaguerrePolyEigenfun c n r := by
  rw [radialLaguerreEigenfun_def, radialLaguerrePolyEigenfun_def,
    show (3 / 2 : ℂ) + 1 / 2 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

/-! ### Section 2: Derivatives and Radial Differential Equations -/

section Derivatives

private lemma cpow_add_one_eq_mul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (r : ℂ) ^ (w + 1) = (r : ℂ) * (r : ℂ) ^ w := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_add _ _ hrC, Complex.cpow_one, mul_comm]

private lemma hasDerivAt_complex_exp_mul_sq (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w ^ 2))
      (2 * c * z * Complex.exp (c * z ^ 2)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ c * w ^ 2) (c * (2 * z ^ (2 - 1))) z :=
    (hasDerivAt_pow 2 z).const_mul c
  simpa [mul_assoc, mul_comm, mul_left_comm] using h1.cexp

private lemma hasDerivAt_complex_eval_neg_two_mul_sq (P : ℂ[X]) (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ P.eval (-2 * c * w ^ 2))
      (-4 * c * z * P.derivative.eval (-2 * c * z ^ 2)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ -2 * c * w ^ 2) ((-2 * c) * (2 * z ^ (2 - 1))) z :=
    (hasDerivAt_pow 2 z).const_mul (-2 * c)
  have hcomp := (P.hasDerivAt (-2 * c * z ^ 2)).comp z h1
  refine hcomp.congr_deriv ?_
  ring

private lemma hasDerivAt_complex_cpow_mul_exp {r : ℝ} (hr : 0 < r) (w c : ℂ) :
    HasDerivAt (fun z : ℂ ↦ z ^ w * Complex.exp (c * z ^ 2))
      ((r : ℂ) ^ (w - 1) * Complex.exp (c * (r : ℂ) ^ 2) * (w + 2 * c * (r : ℂ) ^ 2))
      (r : ℂ) := by
  have hslit : (r : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * (r : ℂ) ^ (w - 1)) (r : ℂ) := by
    simpa using (hasDerivAt_id (r : ℂ)).cpow_const hslit
  have hexp := hasDerivAt_complex_exp_mul_sq c (r : ℂ)
  refine (hpow.mul hexp).congr_deriv ?_
  have hsplit : (r : ℂ) ^ w = (r : ℂ) * (r : ℂ) ^ (w - 1) := by
    have h := cpow_add_one_eq_mul hr (w - 1)
    rwa [sub_add_cancel] at h
  conv_lhs => rw [hsplit]
  ring

private lemma eval_genLaguerre_ode_at (β : ℂ) (n : ℕ) (z : ℂ) :
    z * (genLaguerre ℂ β n).derivative.derivative.eval z +
        (β + 1 - z) * (genLaguerre ℂ β n).derivative.eval z +
        (n : ℂ) * (genLaguerre ℂ β n).eval z = 0 := by
  have h := congrArg (fun p : ℂ[X] ↦ p.eval z) (genLaguerre_ode ℂ β n)
  simpa [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] using h

private lemma radialLaguerre_bracket_id (β c r : ℂ) (n : ℕ) :
    (β - 1 / 2 + 2 * c * r ^ 2) *
        ((β + 1 / 2 + 2 * c * r ^ 2) * (genLaguerre ℂ β n).eval (-2 * c * r ^ 2) -
          4 * c * r ^ 2 * (genLaguerre ℂ β n).derivative.eval (-2 * c * r ^ 2)) +
      r * (4 * c * r * (genLaguerre ℂ β n).eval (-2 * c * r ^ 2) +
        (β + 1 / 2 + 2 * c * r ^ 2) *
          (-4 * c * r * (genLaguerre ℂ β n).derivative.eval (-2 * c * r ^ 2)) -
        (8 * c * r * (genLaguerre ℂ β n).derivative.eval (-2 * c * r ^ 2) +
          4 * c * r ^ 2 *
            (-4 * c * r * (genLaguerre ℂ β n).derivative.derivative.eval (-2 * c * r ^ 2)))) =
      (4 * c ^ 2 * r ^ 4 + 4 * c * (2 * (n : ℂ) + β + 1) * r ^ 2 + (β ^ 2 - 1 / 4)) *
        (genLaguerre ℂ β n).eval (-2 * c * r ^ 2) := by
  have hode := eval_genLaguerre_ode_at β n (-2 * c * r ^ 2)
  linear_combination -8 * c * r ^ 2 * hode

/-- First derivative of `radialLaguerreEigenfun β c n` on `(0, ∞)`. -/
theorem hasDerivAt_radialLaguerreEigenfun {β c : ℂ} (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialLaguerreEigenfun β c n)
      ((r : ℂ) ^ (β - 1 / 2 : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
        ((β + 1 / 2 + 2 * c * (r : ℂ) ^ 2) *
          (genLaguerre ℂ β n).eval (-2 * c * (r : ℂ) ^ 2) -
          4 * c * (r : ℂ) ^ 2 *
            (genLaguerre ℂ β n).derivative.eval (-2 * c * (r : ℂ) ^ 2))) r := by
  let P := genLaguerre ℂ β n
  have hpre := hasDerivAt_complex_cpow_mul_exp hr (β + 1 / 2) c
  have hev := hasDerivAt_complex_eval_neg_two_mul_sq P c (r : ℂ)
  have hC : HasDerivAt
      (fun z : ℂ ↦ z ^ (β + 1 / 2 : ℂ) * Complex.exp (c * z ^ 2) * P.eval (-2 * c * z ^ 2))
      ((r : ℂ) ^ (β - 1 / 2 : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
        ((β + 1 / 2 + 2 * c * (r : ℂ) ^ 2) * P.eval (-2 * c * (r : ℂ) ^ 2) -
          4 * c * (r : ℂ) ^ 2 * P.derivative.eval (-2 * c * (r : ℂ) ^ 2))) (r : ℂ) := by
    refine (hpre.mul hev).congr_deriv ?_
    have hsub : (β + 1 / 2 : ℂ) - 1 = β - 1 / 2 := by ring
    have hsplit : (r : ℂ) ^ (β + 1 / 2 : ℂ) = (r : ℂ) * (r : ℂ) ^ (β - 1 / 2 : ℂ) := by
      have h := cpow_add_one_eq_mul hr (β - 1 / 2)
      rwa [show β - 1 / 2 + 1 = β + 1 / 2 by ring] at h
    rw [hsub, hsplit]
    ring
  have hfun : radialLaguerreEigenfun β c n = fun t : ℝ ↦
      (t : ℂ) ^ (β + 1 / 2 : ℂ) * Complex.exp (c * (t : ℂ) ^ 2) *
        P.eval (-2 * c * (t : ℂ) ^ 2) :=
    _root_.funext fun t ↦ radialLaguerreEigenfun_def β c n t
  rw [hfun]
  exact hC.comp_ofReal

/-- Second derivative of `radialLaguerreEigenfun β c n` on `(0, ∞)` in `HasDerivAt` form. -/
theorem hasDerivAt_deriv_radialLaguerreEigenfun {β c : ℂ} (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (radialLaguerreEigenfun β c n))
      ((4 * c ^ 2 * (r : ℂ) ^ 2 + 4 * c * (2 * (n : ℂ) + β + 1) +
        (β ^ 2 - 1 / 4) / (r : ℂ) ^ 2) * radialLaguerreEigenfun β c n r) r := by
  let P := genLaguerre ℂ β n
  let F : ℂ → ℂ := fun z ↦
    (β + 1 / 2 + 2 * c * z ^ 2) * P.eval (-2 * c * z ^ 2) -
      4 * c * z ^ 2 * P.derivative.eval (-2 * c * z ^ 2)
  let G : ℂ → ℂ := fun z ↦ z ^ (β - 1 / 2 : ℂ) * Complex.exp (c * z ^ 2) * F z
  have heq : deriv (radialLaguerreEigenfun β c n) =ᶠ[𝓝 r] fun t : ℝ ↦ G (t : ℂ) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (hasDerivAt_radialLaguerreEigenfun n ht).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hpre := hasDerivAt_complex_cpow_mul_exp hr (β - 1 / 2) c
  have hc1 : HasDerivAt (fun z : ℂ ↦ β + 1 / 2 + 2 * c * z ^ 2) (4 * c * (r : ℂ)) (r : ℂ) := by
    have h := ((hasDerivAt_pow 2 (r : ℂ)).const_mul (2 * c)).const_add (β + 1 / 2)
    refine h.congr_deriv ?_
    ring
  have hc2 : HasDerivAt (fun z : ℂ ↦ 4 * c * z ^ 2) (8 * c * (r : ℂ)) (r : ℂ) := by
    have h := (hasDerivAt_pow 2 (r : ℂ)).const_mul (4 * c)
    refine h.congr_deriv ?_
    ring
  have hF : HasDerivAt F
      (4 * c * (r : ℂ) * P.eval (-2 * c * (r : ℂ) ^ 2) +
        (β + 1 / 2 + 2 * c * (r : ℂ) ^ 2) *
          (-4 * c * (r : ℂ) * P.derivative.eval (-2 * c * (r : ℂ) ^ 2)) -
        (8 * c * (r : ℂ) * P.derivative.eval (-2 * c * (r : ℂ) ^ 2) +
          4 * c * (r : ℂ) ^ 2 *
            (-4 * c * (r : ℂ) * P.derivative.derivative.eval (-2 * c * (r : ℂ) ^ 2))))
      (r : ℂ) :=
    (hc1.mul (hasDerivAt_complex_eval_neg_two_mul_sq P c (r : ℂ))).sub
      (hc2.mul (hasDerivAt_complex_eval_neg_two_mul_sq P.derivative c (r : ℂ)))
  have hC : HasDerivAt G
      ((4 * c ^ 2 * (r : ℂ) ^ 2 + 4 * c * (2 * (n : ℂ) + β + 1) +
        (β ^ 2 - 1 / 4) / (r : ℂ) ^ 2) * radialLaguerreEigenfun β c n r) (r : ℂ) := by
    refine (hpre.mul hF).congr_deriv ?_
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hsplit1 : (r : ℂ) ^ (β - 1 / 2 : ℂ) = (r : ℂ) * (r : ℂ) ^ (β - 1 / 2 - 1 : ℂ) := by
      have h := cpow_add_one_eq_mul hr (β - 1 / 2 - 1)
      rwa [sub_add_cancel] at h
    have hsplit2 : (r : ℂ) ^ (β + 1 / 2 : ℂ) =
        (r : ℂ) ^ 2 * (r : ℂ) ^ (β - 1 / 2 - 1 : ℂ) := by
      have ha : (r : ℂ) ^ (β + 1 / 2 : ℂ) = (r : ℂ) * (r : ℂ) ^ (β - 1 / 2 : ℂ) := by
        have h := cpow_add_one_eq_mul hr (β - 1 / 2)
        rwa [show β - 1 / 2 + 1 = β + 1 / 2 by ring] at h
      rw [ha, hsplit1]
      ring
    have hbr := radialLaguerre_bracket_id β c (r : ℂ) n
    have hlhs :
        (r : ℂ) ^ (β - 1 / 2 - 1 : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
            (β - 1 / 2 + 2 * c * (r : ℂ) ^ 2) * F (r : ℂ) +
          (r : ℂ) ^ (β - 1 / 2 : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
            (4 * c * (r : ℂ) * P.eval (-2 * c * (r : ℂ) ^ 2) +
              (β + 1 / 2 + 2 * c * (r : ℂ) ^ 2) *
                (-4 * c * (r : ℂ) * P.derivative.eval (-2 * c * (r : ℂ) ^ 2)) -
              (8 * c * (r : ℂ) * P.derivative.eval (-2 * c * (r : ℂ) ^ 2) +
                4 * c * (r : ℂ) ^ 2 *
                  (-4 * c * (r : ℂ) * P.derivative.derivative.eval (-2 * c * (r : ℂ) ^ 2)))) =
          (r : ℂ) ^ (β - 1 / 2 - 1 : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
            ((4 * c ^ 2 * (r : ℂ) ^ 4 + 4 * c * (2 * (n : ℂ) + β + 1) * (r : ℂ) ^ 2 +
              (β ^ 2 - 1 / 4)) * P.eval (-2 * c * (r : ℂ) ^ 2)) := by
      rw [← hbr]
      dsimp only [F, P]
      rw [hsplit1]
      ring
    rw [hlhs, radialLaguerreEigenfun_def, hsplit2]
    have hpow : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hrC
    have hcoef :
        (4 * c ^ 2 * (r : ℂ) ^ 4 + 4 * c * (2 * (n : ℂ) + β + 1) * (r : ℂ) ^ 2 +
          (β ^ 2 - 1 / 4)) =
          (4 * c ^ 2 * (r : ℂ) ^ 2 + 4 * c * (2 * (n : ℂ) + β + 1) +
            (β ^ 2 - 1 / 4) / (r : ℂ) ^ 2) * (r : ℂ) ^ 2 := by
      field_simp [hpow]
    rw [hcoef]
    ring
  exact hC.comp_ofReal

/-- **Second-order radial differential equation** for `radialLaguerreEigenfun β c n` on `(0, ∞)`:
`ψ''(r) = (4 c² r² + 4 c (2n + β + 1) + (β² - 1/4) / r²) ψ(r)`. -/
theorem radialLaguerreEigenfun_ode (β c : ℂ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (radialLaguerreEigenfun β c n)) r =
      (4 * c ^ 2 * (r : ℂ) ^ 2 + 4 * c * (2 * (n : ℂ) + β + 1) +
        (β ^ 2 - 1 / 4) / (r : ℂ) ^ 2) * radialLaguerreEigenfun β c n r :=
  (hasDerivAt_deriv_radialLaguerreEigenfun n hr).deriv

/-- First derivative of `radialLaguerrePolyEigenfun c n` on all of `ℝ`. -/
theorem hasDerivAt_radialLaguerrePolyEigenfun {c : ℂ} (n : ℕ) (r : ℝ) :
    HasDerivAt (radialLaguerrePolyEigenfun c n)
      ((r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
        ((2 + 2 * c * (r : ℂ) ^ 2) *
          (genLaguerre ℂ (3 / 2 : ℂ) n).eval (-2 * c * (r : ℂ) ^ 2) -
          4 * c * (r : ℂ) ^ 2 *
            (genLaguerre ℂ (3 / 2 : ℂ) n).derivative.eval (-2 * c * (r : ℂ) ^ 2))) r := by
  let P := genLaguerre ℂ (3 / 2 : ℂ) n
  have hpre : HasDerivAt (fun z : ℂ ↦ z ^ 2 * Complex.exp (c * z ^ 2))
      ((r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) * (2 + 2 * c * (r : ℂ) ^ 2)) (r : ℂ) := by
    refine ((hasDerivAt_pow 2 (r : ℂ)).mul
      (hasDerivAt_complex_exp_mul_sq c (r : ℂ))).congr_deriv ?_
    ring
  have hC : HasDerivAt
      (fun z : ℂ ↦ z ^ 2 * Complex.exp (c * z ^ 2) * P.eval (-2 * c * z ^ 2))
      ((r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2) *
        ((2 + 2 * c * (r : ℂ) ^ 2) * P.eval (-2 * c * (r : ℂ) ^ 2) -
          4 * c * (r : ℂ) ^ 2 * P.derivative.eval (-2 * c * (r : ℂ) ^ 2))) (r : ℂ) := by
    refine (hpre.mul (hasDerivAt_complex_eval_neg_two_mul_sq P c (r : ℂ))).congr_deriv ?_
    ring
  have hfun : radialLaguerrePolyEigenfun c n = fun t : ℝ ↦
      (t : ℂ) ^ 2 * Complex.exp (c * (t : ℂ) ^ 2) * P.eval (-2 * c * (t : ℂ) ^ 2) :=
    _root_.funext fun t ↦ radialLaguerrePolyEigenfun_def c n t
  rw [hfun]
  exact hC.comp_ofReal

/-- Second derivative of `radialLaguerrePolyEigenfun c n` on all of `ℝ` in `HasDerivAt` form. -/
theorem hasDerivAt_deriv_radialLaguerrePolyEigenfun {c : ℂ} (n : ℕ) (r : ℝ) :
    HasDerivAt (deriv (radialLaguerrePolyEigenfun c n))
      ((4 * c ^ 2 * (r : ℂ) ^ 4 + (10 + 8 * (n : ℂ)) * c * (r : ℂ) ^ 2 + 2) *
        Complex.exp (c * (r : ℂ) ^ 2) *
        (genLaguerre ℂ (3 / 2 : ℂ) n).eval (-2 * c * (r : ℂ) ^ 2)) r := by
  let P := genLaguerre ℂ (3 / 2 : ℂ) n
  let F : ℂ → ℂ := fun z ↦
    (2 + 2 * c * z ^ 2) * P.eval (-2 * c * z ^ 2) -
      4 * c * z ^ 2 * P.derivative.eval (-2 * c * z ^ 2)
  let G : ℂ → ℂ := fun z ↦ z * Complex.exp (c * z ^ 2) * F z
  have hderiv : deriv (radialLaguerrePolyEigenfun c n) = fun t : ℝ ↦ G (t : ℂ) :=
    _root_.funext fun t ↦ (hasDerivAt_radialLaguerrePolyEigenfun n t).deriv
  rw [hderiv]
  have hpre : HasDerivAt (fun z : ℂ ↦ z * Complex.exp (c * z ^ 2))
      (Complex.exp (c * (r : ℂ) ^ 2) * (1 + 2 * c * (r : ℂ) ^ 2)) (r : ℂ) := by
    refine ((hasDerivAt_id (r : ℂ)).mul (hasDerivAt_complex_exp_mul_sq c (r : ℂ))).congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hc1 : HasDerivAt (fun z : ℂ ↦ 2 + 2 * c * z ^ 2) (4 * c * (r : ℂ)) (r : ℂ) := by
    have h := ((hasDerivAt_pow 2 (r : ℂ)).const_mul (2 * c)).const_add 2
    refine h.congr_deriv ?_
    ring
  have hc2 : HasDerivAt (fun z : ℂ ↦ 4 * c * z ^ 2) (8 * c * (r : ℂ)) (r : ℂ) := by
    have h := (hasDerivAt_pow 2 (r : ℂ)).const_mul (4 * c)
    refine h.congr_deriv ?_
    ring
  have hF : HasDerivAt F
      (4 * c * (r : ℂ) * P.eval (-2 * c * (r : ℂ) ^ 2) +
        (2 + 2 * c * (r : ℂ) ^ 2) *
          (-4 * c * (r : ℂ) * P.derivative.eval (-2 * c * (r : ℂ) ^ 2)) -
        (8 * c * (r : ℂ) * P.derivative.eval (-2 * c * (r : ℂ) ^ 2) +
          4 * c * (r : ℂ) ^ 2 *
            (-4 * c * (r : ℂ) * P.derivative.derivative.eval (-2 * c * (r : ℂ) ^ 2))))
      (r : ℂ) :=
    (hc1.mul (hasDerivAt_complex_eval_neg_two_mul_sq P c (r : ℂ))).sub
      (hc2.mul (hasDerivAt_complex_eval_neg_two_mul_sq P.derivative c (r : ℂ)))
  have hC : HasDerivAt G
      ((4 * c ^ 2 * (r : ℂ) ^ 4 + (10 + 8 * (n : ℂ)) * c * (r : ℂ) ^ 2 + 2) *
        Complex.exp (c * (r : ℂ) ^ 2) * P.eval (-2 * c * (r : ℂ) ^ 2)) (r : ℂ) := by
    refine (hpre.mul hF).congr_deriv ?_
    have hbr := radialLaguerre_bracket_id (3 / 2 : ℂ) c (r : ℂ) n
    have hnum1 : (3 / 2 : ℂ) - 1 / 2 = 1 := by norm_num
    have hnum2 : (3 / 2 : ℂ) + 1 / 2 = 2 := by norm_num
    have hnum3 : 4 * c * (2 * (n : ℂ) + 3 / 2 + 1) * (r : ℂ) ^ 2 =
        (10 + 8 * (n : ℂ)) * c * (r : ℂ) ^ 2 := by ring
    have hnum4 : (3 / 2 : ℂ) ^ 2 - 1 / 4 = 2 := by norm_num
    rw [hnum1, hnum2, hnum3, hnum4] at hbr
    have hstep := congrArg (Complex.exp (c * (r : ℂ) ^ 2) * ·) hbr
    dsimp only [F, P]
    linear_combination hstep
  exact hC.comp_ofReal

/-- Global real differentiability of `radialLaguerrePolyEigenfun c n`. -/
theorem differentiable_radialLaguerrePolyEigenfun (c : ℂ) (n : ℕ) :
    Differentiable ℝ (radialLaguerrePolyEigenfun c n) :=
  fun r ↦ (hasDerivAt_radialLaguerrePolyEigenfun n r).differentiableAt

/-- Global real differentiability of `deriv (radialLaguerrePolyEigenfun c n)`. -/
theorem differentiable_deriv_radialLaguerrePolyEigenfun (c : ℂ) (n : ℕ) :
    Differentiable ℝ (deriv (radialLaguerrePolyEigenfun c n)) :=
  fun r ↦ (hasDerivAt_deriv_radialLaguerrePolyEigenfun n r).differentiableAt

/-- First derivative of `radialLaguerrePolyEigenfun c n` vanishes at `r = 0`. -/
@[simp]
theorem deriv_radialLaguerrePolyEigenfun_zero (c : ℂ) (n : ℕ) :
    deriv (radialLaguerrePolyEigenfun c n) 0 = 0 := by
  rw [(hasDerivAt_radialLaguerrePolyEigenfun n 0).deriv]
  simp

/-- Second derivative of `radialLaguerrePolyEigenfun c n` at `r = 0` equals
`2 * Ring.choose (3 / 2 + n) n`. -/
theorem deriv_deriv_radialLaguerrePolyEigenfun_zero (c : ℂ) (n : ℕ) :
    deriv (deriv (radialLaguerrePolyEigenfun c n)) 0 =
      2 * Ring.choose ((3 / 2 : ℂ) + n) n := by
  rw [(hasDerivAt_deriv_radialLaguerrePolyEigenfun n 0).deriv]
  simp [eval_zero_genLaguerre]

/-- **Cleared-denominator second-order radial ODE** for `radialLaguerrePolyEigenfun c n` on all
of `ℝ` (including `r = 0`):
`r² φ''(r) = (4 c² r⁴ + (10 + 8n) c r² + 2) φ(r)`. -/
theorem sq_mul_deriv_deriv_radialLaguerrePolyEigenfun (c : ℂ) (n : ℕ) (r : ℝ) :
    (r : ℂ) ^ 2 * deriv (deriv (radialLaguerrePolyEigenfun c n)) r =
      (4 * c ^ 2 * (r : ℂ) ^ 4 + (10 + 8 * (n : ℂ)) * c * (r : ℂ) ^ 2 + 2) *
        radialLaguerrePolyEigenfun c n r := by
  rw [(hasDerivAt_deriv_radialLaguerrePolyEigenfun n r).deriv, radialLaguerrePolyEigenfun_def]
  ring

/-- **Second-order radial differential equation** for `radialLaguerrePolyEigenfun c n` on
`ℝ \ {0}`: `φ''(r) = (4 c² r² + (10 + 8n) c + 2 / r²) φ(r)`. -/
theorem radialLaguerrePolyEigenfun_ode (c : ℂ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (radialLaguerrePolyEigenfun c n)) r =
      (4 * c ^ 2 * (r : ℂ) ^ 2 + (10 + 8 * (n : ℂ)) * c + 2 / (r : ℂ) ^ 2) *
        radialLaguerrePolyEigenfun c n r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsq : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hrC
  rw [(hasDerivAt_deriv_radialLaguerrePolyEigenfun n r).deriv, radialLaguerrePolyEigenfun_def]
  have hcoef :
      4 * c ^ 2 * (r : ℂ) ^ 4 + (10 + 8 * (n : ℂ)) * c * (r : ℂ) ^ 2 + 2 =
        (4 * c ^ 2 * (r : ℂ) ^ 2 + (10 + 8 * (n : ℂ)) * c + 2 / (r : ℂ) ^ 2) * (r : ℂ) ^ 2 := by
    field_simp [hsq]
  rw [hcoef]
  ring

end Derivatives

/-! ### Section 3: Non-Vacuity Witnesses -/

/-- Non-vacuity witness: explicit evaluations and radial ODE identities at `c = 1, r = 1` for
`n = 0`, `n = 1`, and the boundary exponent `β = 1 / 2`. -/
theorem radialLaguerrePolyEigenfun_witness :
    radialLaguerrePolyEigenfun 1 0 1 = Complex.exp 1 ∧
      deriv (deriv (radialLaguerrePolyEigenfun 1 0)) 1 =
        16 * radialLaguerrePolyEigenfun 1 0 1 ∧
      radialLaguerrePolyEigenfun 1 1 1 = (9 / 2 : ℂ) * Complex.exp 1 ∧
      deriv (deriv (radialLaguerrePolyEigenfun 1 1)) 1 =
        24 * radialLaguerrePolyEigenfun 1 1 1 ∧
      radialLaguerreEigenfun (1 / 2 : ℂ) 1 0 1 = Complex.exp 1 ∧
      deriv (deriv (radialLaguerreEigenfun (1 / 2 : ℂ) 1 0)) 1 =
        10 * radialLaguerreEigenfun (1 / 2 : ℂ) 1 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [radialLaguerrePolyEigenfun_ode 1 0 one_ne_zero]
    norm_num
  · rw [radialLaguerrePolyEigenfun_one_order]
    push_cast
    ring_nf
  · rw [radialLaguerrePolyEigenfun_ode 1 1 one_ne_zero]
    norm_num
  · simp
  · rw [radialLaguerreEigenfun_ode (1 / 2 : ℂ) 1 0 zero_lt_one]
    norm_num

end Polynomial

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Contiguous Derivative Shifts, Second Frobenius Solution, and Wronskian for `₂F₁`

This module develops local differential and Wronskian theory around `z = 0` for Gauss's ordinary
hypergeometric function `ordinaryHypergeometric` (`₂F₁`):

1. **Contiguous derivative shifts for `₂F₁`** (over any `[RCLike 𝕂]` on `‖z‖ < 1`):
   - `ordinaryHypergeometric_add_one_second_eq` and `ordinaryHypergeometric_add_one_first_eq`:
     `z * deriv (₂F₁ a b c) z + b * ₂F₁ a b c z = b * ₂F₁ a (b + 1) c z` and its upper-parameter
     symmetric counterpart, together with the isolated quotient forms
     `ordinaryHypergeometric_add_one_second_div` (`b ≠ 0`) and
     `ordinaryHypergeometric_add_one_first_div` (`a ≠ 0`).
2. **Second Frobenius solution at `z = 0`** (`Complex.hypergeometricSecondSol`):
   - `z ^ (1 - c) * ₂F₁(a - c + 1, b - c + 1; 2 - c; z)` with unconditional analyticity on
     `Complex.slitPlane ∩ Metric.ball 0 1` (`Complex.analyticOnNhd_hypergeometricSecondSol`),
     explicit first derivative (`Complex.hasDerivAt_hypergeometricSecondSol`,
     `Complex.deriv_hypergeometricSecondSol`), and verification of Gauss's hypergeometric ODE
     (`Complex.hypergeometricSecondSol_ode`) when `(2 - c) + n ≠ 0` for all `n : ℕ`.
3. **Connectivity and Abel–Liouville Wronskian on `Complex.slitPlane ∩ Metric.ball 0 1`**:
   - star-convexity and preconnectedness of the slit unit disk
     (`Complex.starConvex_slitPlane_inter_ball`, `Complex.isPreconnected_slitPlane_inter_ball`);
   - vanishing derivative of `z ^ c * (1 - z) ^ (a + b + 1 - c) * W(y₁, y₂)(z)` for pairs of
     solutions to Gauss's ODE (`Complex.hasDerivAt_hypergeometricWronskianFactor_zero`,
     `Complex.wronskian_eq_const_of_gauss_ode`);
   - exact Wronskian evaluation `1 - c` for the weighted Frobenius pair
     (`Complex.wronskian_ordinaryHypergeometric_hypergeometricSecondSol`), explicit Wronskian
     formula (`Complex.wronskian_ordinaryHypergeometric_hypergeometricSecondSol_eq`), nonvanishing
     for `c ≠ 1` (`Complex.wronskian_ordinaryHypergeometric_hypergeometricSecondSol_ne_zero`), and
     `ℂ`-linear independence
     (`Complex.linearIndependent_ordinaryHypergeometric_hypergeometricSecondSol`).

## Main declarations

* `ordinaryHypergeometric_add_one_second_eq`, `ordinaryHypergeometric_add_one_first_eq`,
  `ordinaryHypergeometric_add_one_second_div`, `ordinaryHypergeometric_add_one_first_div`.
* `Complex.hypergeometricSecondSol`, `Complex.hypergeometricSecondSol_def`,
  `Complex.hypergeometricSecondSol_apply`, `Complex.hypergeometricSecondSol_one`,
  `Complex.analyticOnNhd_hypergeometricSecondSol`, `Complex.hasDerivAt_hypergeometricSecondSol`,
  `Complex.deriv_hypergeometricSecondSol`, `Complex.hypergeometricSecondSol_ode`.
* `Complex.starConvex_slitPlane_inter_ball`, `Complex.isPreconnected_slitPlane_inter_ball`,
  `Complex.hasDerivAt_hypergeometricWronskianFactor_zero`,
  `Complex.wronskian_eq_const_of_gauss_ode`,
  `Complex.wronskian_ordinaryHypergeometric_hypergeometricSecondSol`,
  `Complex.wronskian_ordinaryHypergeometric_hypergeometricSecondSol_eq`,
  `Complex.wronskian_ordinaryHypergeometric_hypergeometricSecondSol_ne_zero`,
  `Complex.linearIndependent_ordinaryHypergeometric_hypergeometricSecondSol`.

## References

* B. I. Suleimanov, A. M. Shavlukov, *Integrable Abel equation and asymptotics of symmetry
  solutions of Korteweg-de Vries equation*, arXiv:2109.06512 (2021) (source licensed under CC BY
  4.0).
-/

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Contiguous Derivative Shifts for `₂F₁` -/

section ContiguousShift

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma mul_succ_ordinaryHypergeometricCoefficient {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c : 𝕂} (hc : c ≠ 0) (n : ℕ) :
    ((n : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  simp only [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_inv, mul_inv]; field_simp [hc, hn1]

private lemma add_mul_ordinaryHypergeometricCoefficient {𝕂 : Type*} [RCLike 𝕂]
    (a b c : 𝕂) (n : ℕ) :
    ((n : 𝕂) + b) * ordinaryHypergeometricCoefficient a b c n =
      b * ordinaryHypergeometricCoefficient a (b + 1) c n := by
  have hpoch : (b + (n : 𝕂)) * (ascPochhammer 𝕂 n).eval b =
      b * (ascPochhammer 𝕂 n).eval (b + 1) := by
    rw [mul_comm (b + (n : 𝕂)), ← ascPochhammer_succ_eval, eval_ascPochhammer_succ_left]
  simp only [ordinaryHypergeometricCoefficient]
  linear_combination ((n ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 n).eval a *
    ((ascPochhammer 𝕂 n).eval c)⁻¹) * hpoch

/-- **Contiguous upper-parameter derivative shift** in the second parameter of `₂F₁`: on
`‖z‖ < 1` when `c + n ≠ 0` (`∀ n : ℕ`),
`z * deriv (ordinaryHypergeometric a b c) z + b * ordinaryHypergeometric a b c z =`
`b * ordinaryHypergeometric a (b + 1) c z`. -/
public theorem ordinaryHypergeometric_add_one_second_eq {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂)
    {c z : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    z * deriv (ordinaryHypergeometric a b c) z + b * ordinaryHypergeometric a b c z =
      b * ordinaryHypergeometric a (b + 1) c z := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hderiv :
      HasSum (fun n : ℕ ↦ (n : 𝕂) * ordinaryHypergeometricCoefficient a b c n * z ^ n)
        (z * deriv (ordinaryHypergeometric a b c) z) := by
    rw [deriv_ordinaryHypergeometric a b hc hz, ← hasSum_nat_add_iff' 1, sum_range_one,
      Nat.cast_zero, zero_mul, zero_mul, sub_zero]
    refine (((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b / c)).mul_left z).congr_fun fun m ↦ ?_
    rw [Nat.cast_succ, pow_succ, ← mul_assoc _ (ordinaryHypergeometricCoefficient _ _ _ _),
      ← mul_succ_ordinaryHypergeometricCoefficient a b hc0 m]
    ring
  have hbase :
      HasSum (fun n : ℕ ↦ b * ordinaryHypergeometricCoefficient a b c n * z ^ n)
        (b * ordinaryHypergeometric a b c z) :=
    ((hasSum_ordinaryHypergeometric a b c hz).mul_left b).congr_fun fun n ↦ by ring
  have hrhs :
      HasSum (fun n : ℕ ↦ b * ordinaryHypergeometricCoefficient a (b + 1) c n * z ^ n)
        (b * ordinaryHypergeometric a (b + 1) c z) :=
    ((hasSum_ordinaryHypergeometric a (b + 1) c hz).mul_left b).congr_fun fun n ↦ by ring
  refine (hderiv.add hbase).unique (hrhs.congr_fun fun n ↦ ?_)
  calc (n : 𝕂) * ordinaryHypergeometricCoefficient a b c n * z ^ n +
        b * ordinaryHypergeometricCoefficient a b c n * z ^ n
      = (((n : 𝕂) + b) * ordinaryHypergeometricCoefficient a b c n) * z ^ n := by ring
    _ = b * ordinaryHypergeometricCoefficient a (b + 1) c n * z ^ n := by
        rw [add_mul_ordinaryHypergeometricCoefficient]

/-- **Contiguous upper-parameter derivative shift** in the first parameter of `₂F₁`: on
`‖z‖ < 1` when `c + n ≠ 0` (`∀ n : ℕ`),
`z * deriv (ordinaryHypergeometric a b c) z + a * ordinaryHypergeometric a b c z =`
`a * ordinaryHypergeometric (a + 1) b c z`. -/
theorem ordinaryHypergeometric_add_one_first_eq {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    z * deriv (ordinaryHypergeometric a b c) z + a * ordinaryHypergeometric a b c z =
      a * ordinaryHypergeometric (a + 1) b c z := by
  have hsymm : (ordinaryHypergeometric a b c : 𝕂 → 𝕂) = ordinaryHypergeometric b a c :=
    funext fun w ↦ ordinaryHypergeometric_symm a b c w
  rw [hsymm, ordinaryHypergeometric_symm (a + 1) b c z]
  exact ordinaryHypergeometric_add_one_second_eq b a hc hz

/-- Isolated quotient form of `ordinaryHypergeometric_add_one_second_eq` when `b ≠ 0`:
`ordinaryHypergeometric a (b + 1) c z =`
`ordinaryHypergeometric a b c z + z / b * deriv (ordinaryHypergeometric a b c) z`. -/
theorem ordinaryHypergeometric_add_one_second_div {𝕂 : Type*} [RCLike 𝕂] (a : 𝕂) {b c z : 𝕂}
    (hb : b ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a (b + 1) c z =
      ordinaryHypergeometric a b c z + z / b * deriv (ordinaryHypergeometric a b c) z := by
  have h := ordinaryHypergeometric_add_one_second_eq a b hc hz
  field_simp [hb]
  linear_combination -h

/-- Isolated quotient form of `ordinaryHypergeometric_add_one_first_eq` when `a ≠ 0`:
`ordinaryHypergeometric (a + 1) b c z =`
`ordinaryHypergeometric a b c z + z / a * deriv (ordinaryHypergeometric a b c) z`. -/
theorem ordinaryHypergeometric_add_one_first_div {𝕂 : Type*} [RCLike 𝕂] {a : 𝕂} (b : 𝕂)
    {c z : 𝕂} (ha : a ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric (a + 1) b c z =
      ordinaryHypergeometric a b c z + z / a * deriv (ordinaryHypergeometric a b c) z := by
  have h := ordinaryHypergeometric_add_one_first_eq a b hc hz
  field_simp [ha]
  linear_combination -h

end ContiguousShift

namespace Complex

/-! ### 2. Second Frobenius Solution at `z = 0` -/

section SecondSolution

/-- The second Frobenius solution branch of Gauss's hypergeometric ODE around `z = 0`, defined on
`Complex.slitPlane ∩ Metric.ball 0 1` by
`z ^ (1 - c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) z`. -/
def hypergeometricSecondSol (a b c z : ℂ) : ℂ :=
  z ^ (1 - c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) z

/-- Function-level definitional expansion of `Complex.hypergeometricSecondSol`. -/
theorem hypergeometricSecondSol_def (a b c : ℂ) :
    hypergeometricSecondSol a b c =
      fun z ↦ z ^ (1 - c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) z := rfl

/-- Pointwise evaluation of `Complex.hypergeometricSecondSol`. -/
@[simp, grind =]
theorem hypergeometricSecondSol_apply (a b c z : ℂ) :
    hypergeometricSecondSol a b c z =
      z ^ (1 - c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) z := rfl

/-- At `c = 1`, `Complex.hypergeometricSecondSol` collapses identically to
`ordinaryHypergeometric a b 1`. -/
theorem hypergeometricSecondSol_one (a b z : ℂ) :
    hypergeometricSecondSol a b 1 z = ordinaryHypergeometric a b 1 z := by
  rw [hypergeometricSecondSol_apply, sub_self, cpow_zero, one_mul, sub_add_cancel,
    sub_add_cancel, show (2 : ℂ) - 1 = 1 by norm_num]

/-- `Complex.hypergeometricSecondSol a b c` is analytic on `Complex.slitPlane ∩ Metric.ball 0 1`
for all complex parameters `a, b, c`. -/
theorem analyticOnNhd_hypergeometricSecondSol (a b c : ℂ) :
    AnalyticOnNhd ℂ (hypergeometricSecondSol a b c) (slitPlane ∩ Metric.ball 0 1) := by
  intro z ⟨hz_slit, hz_ball⟩
  rw [hypergeometricSecondSol_def]
  exact (analyticAt_id.cpow analyticAt_const hz_slit).mul
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (a - c + 1) (b - c + 1) (2 - c) z hz_ball)

/-- Derivative of `Complex.hypergeometricSecondSol a b c` on `Complex.slitPlane ∩ Metric.ball 0 1`
when `(2 - c) + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_hypergeometricSecondSol (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, (2 - c) + n ≠ 0)
    {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    HasDerivAt (hypergeometricSecondSol a b c)
      ((1 - c) * z ^ (-c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) z +
        z ^ (1 - c) * ((a - c + 1) * (b - c + 1) / (2 - c) *
          ordinaryHypergeometric (a - c + 2) (b - c + 2) (3 - c) z)) z := by
  have hp := (hasStrictDerivAt_cpow_const (x := z) (c := 1 - c) hz_slit).hasDerivAt
  have hg := hasDerivAt_ordinaryHypergeometric (a - c + 1) (b - c + 1) hc hz
  rw [hypergeometricSecondSol_def]
  refine (hp.mul hg).congr_deriv ?_
  rw [show (1 - c) - 1 = -c by ring, show (a - c + 1) + 1 = a - c + 2 by ring,
    show (b - c + 1) + 1 = b - c + 2 by ring, show (2 - c) + 1 = 3 - c by ring]

/-- Pointwise `deriv` formula for `Complex.hypergeometricSecondSol a b c` on
`Complex.slitPlane ∩ Metric.ball 0 1` when `(2 - c) + n ≠ 0` (`∀ n : ℕ`). -/
theorem deriv_hypergeometricSecondSol (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, (2 - c) + n ≠ 0)
    {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    deriv (hypergeometricSecondSol a b c) z =
      (1 - c) * z ^ (-c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) z +
        z ^ (1 - c) * ((a - c + 1) * (b - c + 1) / (2 - c) *
          ordinaryHypergeometric (a - c + 2) (b - c + 2) (3 - c) z) :=
  (hasDerivAt_hypergeometricSecondSol a b hc hz_slit hz).deriv

/-- **Gauss's hypergeometric differential equation for the second Frobenius solution**: on
`Complex.slitPlane ∩ Metric.ball 0 1`, assuming `(2 - c) + n ≠ 0` (`∀ n : ℕ`),
`Complex.hypergeometricSecondSol a b c` satisfies
`z * (1 - z) * y''(z) + (c - (a + b + 1) * z) * y'(z) - a * b * y(z) = 0`. -/
theorem hypergeometricSecondSol_ode (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, (2 - c) + n ≠ 0)
    {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv (hypergeometricSecondSol a b c)) z +
      (c - (a + b + 1) * z) * deriv (hypergeometricSecondSol a b c) z -
      a * b * hypergeometricSecondSol a b c z = 0 := by
  let a' : ℂ := a - c + 1
  let b' : ℂ := b - c + 1
  let c' : ℂ := 2 - c
  let g : ℂ → ℂ := ordinaryHypergeometric a' b' c'
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz_slit
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hg_ana : AnalyticAt ℂ g z :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a' b' c' z hz_ball
  have hopen : IsOpen (slitPlane ∩ Metric.ball (0 : ℂ) 1) :=
    isOpen_slitPlane.inter Metric.isOpen_ball
  have hderiv_eq : deriv (hypergeometricSecondSol a b c) =ᶠ[𝓝 z]
      fun w ↦ (1 - c) * w ^ (-c) * g w + w ^ (1 - c) * deriv g w := by
    filter_upwards [hopen.mem_nhds ⟨hz_slit, hz_ball⟩] with w ⟨hw_slit, hw_ball⟩
    have hw_pow := (hasStrictDerivAt_cpow_const (x := w) (c := 1 - c) hw_slit).hasDerivAt
    have hw_g := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a' b' c' w
      hw_ball).differentiableAt.hasDerivAt
    have hw_prod : HasDerivAt (hypergeometricSecondSol a b c)
        ((1 - c) * w ^ (-c) * g w + w ^ (1 - c) * deriv g w) w := by
      rw [hypergeometricSecondSol_def]
      refine (hw_pow.mul hw_g).congr_deriv ?_
      rw [show (1 - c) - 1 = -c by ring]
    exact hw_prod.deriv
  have hd1 : deriv (hypergeometricSecondSol a b c) z =
      (1 - c) * z ^ (-c) * g z + z ^ (1 - c) * deriv g z := hderiv_eq.eq_of_nhds
  have hp1 : HasDerivAt (fun w : ℂ ↦ (1 - c) * w ^ (-c)) ((1 - c) * (-c * z ^ (-c - 1))) z :=
    (hasStrictDerivAt_cpow_const (x := z) (c := -c) hz_slit).hasDerivAt.const_mul (1 - c)
  have hp2 : HasDerivAt (fun w : ℂ ↦ w ^ (1 - c)) ((1 - c) * z ^ (-c)) z := by
    simpa only [show (1 - c) - 1 = -c by ring] using
      (hasStrictDerivAt_cpow_const (x := z) (c := 1 - c) hz_slit).hasDerivAt
  have hterm1 : HasDerivAt (fun w : ℂ ↦ (1 - c) * w ^ (-c) * g w)
      ((1 - c) * (-c * z ^ (-c - 1)) * g z + (1 - c) * z ^ (-c) * deriv g z) z :=
    hp1.mul hg_ana.differentiableAt.hasDerivAt
  have hterm2 : HasDerivAt (fun w : ℂ ↦ w ^ (1 - c) * deriv g w)
      ((1 - c) * z ^ (-c) * deriv g z + z ^ (1 - c) * deriv (deriv g) z) z :=
    hp2.mul hg_ana.deriv.differentiableAt.hasDerivAt
  have hsum : HasDerivAt (fun w : ℂ ↦ (1 - c) * w ^ (-c) * g w + w ^ (1 - c) * deriv g w)
      ((1 - c) * (-c * z ^ (-c - 1)) * g z + 2 * (1 - c) * z ^ (-c) * deriv g z +
        z ^ (1 - c) * deriv (deriv g) z) z :=
    (hterm1.add hterm2).congr_deriv (by ring)
  have hd2 : deriv (deriv (hypergeometricSecondSol a b c)) z =
      (1 - c) * (-c * z ^ (-c - 1)) * g z + 2 * (1 - c) * z ^ (-c) * deriv g z +
        z ^ (1 - c) * deriv (deriv g) z := by
    rw [hderiv_eq.deriv_eq, hsum.deriv]
  have hpow1 : z * z ^ (-c - 1) = z ^ (-c) := by
    calc z * z ^ (-c - 1) = z ^ (1 : ℂ) * z ^ (-c - 1) := by rw [cpow_one]
      _ = z ^ (1 + (-c - 1)) := (cpow_add 1 (-c - 1) hz0).symm
      _ = z ^ (-c) := by ring_nf
  have hpow2 : z * z ^ (-c) = z ^ (1 - c) := by
    calc z * z ^ (-c) = z ^ (1 : ℂ) * z ^ (-c) := by rw [cpow_one]
      _ = z ^ (1 + -c) := (cpow_add 1 (-c) hz0).symm
      _ = z ^ (1 - c) := by ring_nf
  have hode_g := ordinaryHypergeometric_ode a' b' hc hz
  have hcoeff_g : (1 - z) * ((1 - c) * (-c)) * z ^ (-c) +
      (c - (a + b + 1) * z) * (1 - c) * z ^ (-c) - a * b * z ^ (1 - c) =
      -(a' * b' * z ^ (1 - c)) := by
    have h1 : (1 - z) * ((1 - c) * (-c)) + (c - (a + b + 1) * z) * (1 - c) =
        -(1 - c) * (a + b + 1 - c) * z := by ring
    have h2 : (1 - c) * (a + b + 1 - c) + a * b = a' * b' := by dsimp only [a', b']; ring
    calc (1 - z) * ((1 - c) * (-c)) * z ^ (-c) +
          (c - (a + b + 1) * z) * (1 - c) * z ^ (-c) - a * b * z ^ (1 - c)
        = ((1 - z) * ((1 - c) * (-c)) + (c - (a + b + 1) * z) * (1 - c)) * z ^ (-c) -
            a * b * z ^ (1 - c) := by ring
      _ = -(1 - c) * (a + b + 1 - c) * (z * z ^ (-c)) - a * b * z ^ (1 - c) := by
          rw [h1]; ring
      _ = -((1 - c) * (a + b + 1 - c) + a * b) * z ^ (1 - c) := by rw [hpow2]; ring
      _ = -(a' * b' * z ^ (1 - c)) := by rw [h2]; ring
  have hcoeff_dg : z * (1 - z) * (2 * (1 - c) * z ^ (-c)) +
      (c - (a + b + 1) * z) * z ^ (1 - c) =
      (c' - (a' + b' + 1) * z) * z ^ (1 - c) := by
    have h1 : (1 - z) * (2 * (1 - c)) + (c - (a + b + 1) * z) = c' - (a' + b' + 1) * z := by
      dsimp only [a', b', c']; ring
    calc z * (1 - z) * (2 * (1 - c) * z ^ (-c)) + (c - (a + b + 1) * z) * z ^ (1 - c)
        = (1 - z) * (2 * (1 - c)) * (z * z ^ (-c)) + (c - (a + b + 1) * z) * z ^ (1 - c) := by
          ring
      _ = ((1 - z) * (2 * (1 - c)) + (c - (a + b + 1) * z)) * z ^ (1 - c) := by
          rw [hpow2]; ring
      _ = (c' - (a' + b' + 1) * z) * z ^ (1 - c) := by rw [h1]
  rw [hd2, hd1, hypergeometricSecondSol_apply]
  linear_combination z ^ (1 - c) * hode_g + g z * hcoeff_g + deriv g z * hcoeff_dg +
    ((1 - z) * (1 - c) * (-c) * g z) * hpow1

end SecondSolution

/-! ### 3. Connectivity and Abel–Liouville Wronskian of Gauss's Hypergeometric ODE -/

section Wronskian

/-- The slit unit disk `Complex.slitPlane ∩ Metric.ball 0 1` is star-convex with center `1 / 2`. -/
theorem starConvex_slitPlane_inter_ball :
    StarConvex ℝ (1 / 2 : ℂ) (slitPlane ∩ Metric.ball (0 : ℂ) 1) := by
  have hhalf_slit : StarConvex ℝ (1 / 2 : ℂ) slitPlane := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using
      starConvex_ofReal_slitPlane (by norm_num : (0 : ℝ) < 1 / 2)
  have hhalf_ball : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_one, norm_ofNat]
    norm_num
  exact hhalf_slit.inter ((convex_ball (0 : ℂ) 1).starConvex hhalf_ball)

/-- The slit unit disk `Complex.slitPlane ∩ Metric.ball 0 1` is preconnected. -/
theorem isPreconnected_slitPlane_inter_ball :
    IsPreconnected (slitPlane ∩ Metric.ball (0 : ℂ) 1) := by
  have hmem : (1 / 2 : ℂ) ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1 := by
    refine ⟨Or.inl (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_one, norm_ofNat]
    norm_num
  exact (starConvex_slitPlane_inter_ball.isPathConnected hmem).isConnected.isPreconnected

/-- **Abel–Liouville derivative identity for Gauss's hypergeometric ODE**: if `y₁, y₂` are twice
differentiable at `z ∈ Complex.slitPlane ∩ Metric.ball 0 1` and both solve Gauss's ODE at `z`,
then the weighted Wronskian `w ↦ w ^ c * (1 - w) ^ (a + b + 1 - c) * (y₁ w * y₂' w - y₁' w * y₂ w)`
has derivative `0` at `z`. -/
theorem hasDerivAt_hypergeometricWronskianFactor_zero (a b c : ℂ) {y₁ y₂ : ℂ → ℂ} {z : ℂ}
    (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1)
    (hy₁ : DifferentiableAt ℂ y₁ z) (hdy₁ : DifferentiableAt ℂ (deriv y₁) z)
    (hy₂ : DifferentiableAt ℂ y₂ z) (hdy₂ : DifferentiableAt ℂ (deriv y₂) z)
    (hode₁ : z * (1 - z) * deriv (deriv y₁) z +
      (c - (a + b + 1) * z) * deriv y₁ z - a * b * y₁ z = 0)
    (hode₂ : z * (1 - z) * deriv (deriv y₂) z +
      (c - (a + b + 1) * z) * deriv y₂ z - a * b * y₂ z = 0) :
    HasDerivAt
      (fun w ↦ w ^ c * (1 - w) ^ (a + b + 1 - c) * (y₁ w * deriv y₂ w - deriv y₁ w * y₂ w))
      0 z := by
  let p : ℂ := a + b + 1 - c
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz_slit
  have h1z_slit : 1 - z ∈ slitPlane := slitPlane_one_sub_of_norm_lt_one hz
  have h1z0 : 1 - z ≠ 0 := slitPlane_ne_zero h1z_slit
  have hp1 : HasDerivAt (fun w : ℂ ↦ w ^ c) (c * z ^ (c - 1)) z :=
    (hasStrictDerivAt_cpow_const (x := z) (c := c) hz_slit).hasDerivAt
  have hp2 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ p) (-p * (1 - z) ^ (p - 1)) z := by
    have h := (hasStrictDerivAt_cpow_const (x := 1 - z) (c := p) h1z_slit).hasDerivAt.comp z
      ((hasDerivAt_id z).const_sub (1 : ℂ))
    exact h.congr_deriv (by ring)
  have hwr : HasDerivAt (fun w ↦ y₁ w * deriv y₂ w - deriv y₁ w * y₂ w)
      (y₁ z * deriv (deriv y₂) z - deriv (deriv y₁) z * y₂ z) z :=
    ((hy₁.hasDerivAt.mul hdy₂.hasDerivAt).sub (hdy₁.hasDerivAt.mul hy₂.hasDerivAt)).congr_deriv
      (by ring)
  have hz_pow : z * z ^ (c - 1) = z ^ c := by
    calc z * z ^ (c - 1) = z ^ (1 : ℂ) * z ^ (c - 1) := by rw [cpow_one]
      _ = z ^ (1 + (c - 1)) := (cpow_add 1 (c - 1) hz0).symm
      _ = z ^ c := by ring_nf
  have h1z_pow : (1 - z) * (1 - z) ^ (p - 1) = (1 - z) ^ p := by
    calc (1 - z) * (1 - z) ^ (p - 1) = (1 - z) ^ (1 : ℂ) * (1 - z) ^ (p - 1) := by rw [cpow_one]
      _ = (1 - z) ^ (1 + (p - 1)) := (cpow_add 1 (p - 1) h1z0).symm
      _ = (1 - z) ^ p := by ring_nf
  refine ((hp1.mul hp2).mul hwr).congr_deriv ?_
  simp only [Pi.mul_apply]
  have hlin : c * (1 - z) - p * z = c - (a + b + 1) * z := by dsimp only [p]; ring
  calc (c * z ^ (c - 1) * (1 - z) ^ p + z ^ c * (-p * (1 - z) ^ (p - 1))) *
        (y₁ z * deriv y₂ z - deriv y₁ z * y₂ z) +
        z ^ c * (1 - z) ^ p * (y₁ z * deriv (deriv y₂) z - deriv (deriv y₁) z * y₂ z)
      = (c * z ^ (c - 1) * ((1 - z) * (1 - z) ^ (p - 1)) +
          (z * z ^ (c - 1)) * (-p * (1 - z) ^ (p - 1))) *
          (y₁ z * deriv y₂ z - deriv y₁ z * y₂ z) +
          (z * z ^ (c - 1)) * ((1 - z) * (1 - z) ^ (p - 1)) *
            (y₁ z * deriv (deriv y₂) z - deriv (deriv y₁) z * y₂ z) := by
          rw [← hz_pow, ← h1z_pow]
    _ = z ^ (c - 1) * (1 - z) ^ (p - 1) *
          ((c * (1 - z) - p * z) * (y₁ z * deriv y₂ z - deriv y₁ z * y₂ z) +
            z * (1 - z) * (y₁ z * deriv (deriv y₂) z - deriv (deriv y₁) z * y₂ z)) := by ring
    _ = z ^ (c - 1) * (1 - z) ^ (p - 1) *
          (y₁ z * (z * (1 - z) * deriv (deriv y₂) z + (c - (a + b + 1) * z) * deriv y₂ z -
              a * b * y₂ z) -
            y₂ z * (z * (1 - z) * deriv (deriv y₁) z + (c - (a + b + 1) * z) * deriv y₁ z -
              a * b * y₁ z)) := by
          rw [hlin]; ring
    _ = 0 := by rw [hode₁, hode₂]; ring

/-- **Abel–Liouville Wronskian constancy theorem**: any two twice-differentiable solutions `y₁, y₂`
of Gauss's hypergeometric ODE on `Complex.slitPlane ∩ Metric.ball 0 1` have a constant weighted
Wronskian `z ^ c * (1 - z) ^ (a + b + 1 - c) * (y₁ z * deriv y₂ z - deriv y₁ z * y₂ z)` on
`Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem wronskian_eq_const_of_gauss_ode (a b c : ℂ) {y₁ y₂ : ℂ → ℂ}
    (hy₁ : ∀ z ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ y₁ z)
    (hdy₁ : ∀ z ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ (deriv y₁) z)
    (hy₂ : ∀ z ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ y₂ z)
    (hdy₂ : ∀ z ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ (deriv y₂) z)
    (hode₁ : ∀ z ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1,
      z * (1 - z) * deriv (deriv y₁) z + (c - (a + b + 1) * z) * deriv y₁ z - a * b * y₁ z = 0)
    (hode₂ : ∀ z ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1,
      z * (1 - z) * deriv (deriv y₂) z + (c - (a + b + 1) * z) * deriv y₂ z - a * b * y₂ z = 0) :
    ∃ C : ℂ, ∀ z ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1,
      z ^ c * (1 - z) ^ (a + b + 1 - c) * (y₁ z * deriv y₂ z - deriv y₁ z * y₂ z) = C := by
  have hderiv : ∀ z ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1,
      HasDerivAt
        (fun w ↦ w ^ c * (1 - w) ^ (a + b + 1 - c) * (y₁ w * deriv y₂ w - deriv y₁ w * y₂ w))
        0 z := fun z hz ↦
    hasDerivAt_hypergeometricWronskianFactor_zero a b c hz.1
      (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)
      (hy₁ z hz) (hdy₁ z hz) (hy₂ z hz) (hdy₂ z hz) (hode₁ z hz) (hode₂ z hz)
  exact (isOpen_slitPlane.inter Metric.isOpen_ball).exists_is_const_of_deriv_eq_zero
    isPreconnected_slitPlane_inter_ball
    (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hderiv z hz).deriv)

/-- **Weighted Wronskian of the canonical Frobenius pair**
`(₂F₁(a, b; c; ·), hypergeometricSecondSol a b c)` on `Complex.slitPlane ∩ Metric.ball 0 1`:
assuming `c + n ≠ 0` and `(2 - c) + n ≠ 0` (`∀ n : ℕ`),
`z ^ c * (1 - z) ^ (a + b + 1 - c) *`
`(₂F₁ a b c z * deriv y₂ z - deriv (₂F₁ a b c) z * y₂ z) = 1 - c`. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricSecondSol (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc2 : ∀ n : ℕ, (2 - c) + n ≠ 0)
    {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    z ^ c * (1 - z) ^ (a + b + 1 - c) *
      (ordinaryHypergeometric a b c z * deriv (hypergeometricSecondSol a b c) z -
        deriv (ordinaryHypergeometric a b c) z * hypergeometricSecondSol a b c z) = 1 - c := by
  let y₁ : ℂ → ℂ := ordinaryHypergeometric a b c
  let y₂ : ℂ → ℂ := hypergeometricSecondSol a b c
  let g₂ : ℂ → ℂ := ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c)
  have hy₁_ana : AnalyticOnNhd ℂ y₁ (slitPlane ∩ Metric.ball 0 1) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c).mono Set.inter_subset_right
  have hy₂_ana : AnalyticOnNhd ℂ y₂ (slitPlane ∩ Metric.ball 0 1) :=
    analyticOnNhd_hypergeometricSecondSol a b c
  obtain ⟨C, hC⟩ := wronskian_eq_const_of_gauss_ode a b c (y₁ := y₁) (y₂ := y₂)
    (fun w hw ↦ (hy₁_ana w hw).differentiableAt)
    (fun w hw ↦ (hy₁_ana w hw).deriv.differentiableAt)
    (fun w hw ↦ (hy₂_ana w hw).differentiableAt)
    (fun w hw ↦ (hy₂_ana w hw).deriv.differentiableAt)
    (fun w hw ↦ ordinaryHypergeometric_ode a b hc
      (by simpa [Metric.mem_ball, dist_zero_right] using hw.2))
    (fun w hw ↦ hypergeometricSecondSol_ode a b hc2 hw.1
      (by simpa [Metric.mem_ball, dist_zero_right] using hw.2))
  have hrewrite : ∀ {w : ℂ}, w ∈ slitPlane → ‖w‖ < 1 →
      w ^ c * (1 - w) ^ (a + b + 1 - c) * (y₁ w * deriv y₂ w - deriv y₁ w * y₂ w) =
        (1 - w) ^ (a + b + 1 - c) * ((1 - c) * y₁ w * g₂ w +
          w * (y₁ w * ((a - c + 1) * (b - c + 1) / (2 - c) *
              ordinaryHypergeometric (a - c + 2) (b - c + 2) (3 - c) w) -
            (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w) * g₂ w)) := by
    intro w hw_slit hw_norm
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw_slit
    have hpow_neg : w ^ c * w ^ (-c) = 1 := by
      rw [← cpow_add c (-c) hw0, add_neg_cancel, cpow_zero]
    have hpow_one : w ^ c * w ^ (1 - c) = w := by
      rw [← cpow_add c (1 - c) hw0, add_sub_cancel, cpow_one]
    rw [deriv_hypergeometricSecondSol a b hc2 hw_slit hw_norm,
      deriv_ordinaryHypergeometric a b hc hw_norm]
    dsimp only [y₁, y₂, g₂]
    rw [hypergeometricSecondSol_apply]
    linear_combination
      ((1 - w) ^ (a + b + 1 - c) * ((1 - c) * y₁ w * g₂ w)) * hpow_neg +
      ((1 - w) ^ (a + b + 1 - c) *
        (y₁ w * ((a - c + 1) * (b - c + 1) / (2 - c) *
            ordinaryHypergeometric (a - c + 2) (b - c + 2) (3 - c) w) -
          (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w) * g₂ w)) * hpow_one
  have ht_mem : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      (t : ℂ) ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1 := fun t ⟨ht0, ht1⟩ ↦
    ⟨ofReal_mem_slitPlane.mpr ht0, by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact ht1⟩
  have hg_cont : ∀ p q r : ℂ,
      Tendsto (fun t : ℝ ↦ ordinaryHypergeometric p q r (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro p q r
    have hct : ContinuousAt (ordinaryHypergeometric p q r : ℂ → ℂ) 0 :=
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ p q r 0
        (Metric.mem_ball_self zero_lt_one)).continuousAt
    have h0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, ordinaryHypergeometric_zero] using hct.tendsto.comp h0
  have h1t_lim : Tendsto (fun t : ℝ ↦ (1 - (t : ℂ)) ^ (a + b + 1 - c)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hct : ContinuousAt (fun w : ℂ ↦ (1 - w) ^ (a + b + 1 - c)) 0 :=
      (continuousAt_const.sub continuousAt_id).cpow continuousAt_const
        (by simp [mem_slitPlane_iff])
    have h0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, sub_zero, one_cpow] using hct.tendsto.comp h0
  have h0_lim : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ ↦
      (1 - (t : ℂ)) ^ (a + b + 1 - c) * ((1 - c) * y₁ (t : ℂ) * g₂ (t : ℂ) +
        (t : ℂ) * (y₁ (t : ℂ) * ((a - c + 1) * (b - c + 1) / (2 - c) *
            ordinaryHypergeometric (a - c + 2) (b - c + 2) (3 - c) (t : ℂ)) -
          (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (t : ℂ)) * g₂ (t : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - c)) := by
    have hinner := (((hg_cont a b c).const_mul (1 - c)).mul
      (hg_cont (a - c + 1) (b - c + 1) (2 - c))).add
        (h0_lim.mul (((hg_cont a b c).mul
          ((hg_cont (a - c + 2) (b - c + 2) (3 - c)).const_mul
            ((a - c + 1) * (b - c + 1) / (2 - c)))).sub
            (((hg_cont (a + 1) (b + 1) (c + 1)).const_mul (a * b / c)).mul
              (hg_cont (a - c + 1) (b - c + 1) (2 - c)))))
    simpa only [mul_one, one_mul, zero_mul, add_zero] using h1t_lim.mul hinner
  have hC_eq : C = 1 - c := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem := ht_mem t ht
    have ht_norm : ‖(t : ℂ)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hmem.2
    rw [← hrewrite hmem.1 ht_norm, hC (t : ℂ) hmem]
  rw [← hC_eq]
  exact hC z ⟨hz_slit, by simpa [Metric.mem_ball, dist_zero_right] using hz⟩

/-- **Explicit Wronskian of `(₂F₁(a, b; c; ·), hypergeometricSecondSol a b c)`** on
`Complex.slitPlane ∩ Metric.ball 0 1`: when `c + n ≠ 0` and `(2 - c) + n ≠ 0` (`∀ n : ℕ`),
`₂F₁ a b c z * deriv y₂ z - deriv (₂F₁ a b c) z * y₂ z =`
`(1 - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1)`. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricSecondSol_eq (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc2 : ∀ n : ℕ, (2 - c) + n ≠ 0)
    {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z * deriv (hypergeometricSecondSol a b c) z -
      deriv (ordinaryHypergeometric a b c) z * hypergeometricSecondSol a b c z =
      (1 - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz_slit
  have h1z0 : 1 - z ≠ 0 := slitPlane_ne_zero (slitPlane_one_sub_of_norm_lt_one hz)
  have hpow_z : z ^ (-c) * z ^ c = 1 := by
    rw [← cpow_add (-c) c hz0, neg_add_cancel, cpow_zero]
  have hpow_1z : (1 - z) ^ (c - a - b - 1) * (1 - z) ^ (a + b + 1 - c) = 1 := by
    rw [← cpow_add (c - a - b - 1) (a + b + 1 - c) h1z0,
      show (c - a - b - 1) + (a + b + 1 - c) = 0 by ring, cpow_zero]
  have hW := wronskian_ordinaryHypergeometric_hypergeometricSecondSol a b hc hc2 hz_slit hz
  calc ordinaryHypergeometric a b c z * deriv (hypergeometricSecondSol a b c) z -
        deriv (ordinaryHypergeometric a b c) z * hypergeometricSecondSol a b c z
      = (z ^ (-c) * z ^ c) * ((1 - z) ^ (c - a - b - 1) * (1 - z) ^ (a + b + 1 - c)) *
          (ordinaryHypergeometric a b c z * deriv (hypergeometricSecondSol a b c) z -
            deriv (ordinaryHypergeometric a b c) z * hypergeometricSecondSol a b c z) := by
          rw [hpow_z, hpow_1z, one_mul, one_mul]
    _ = z ^ (-c) * (1 - z) ^ (c - a - b - 1) *
          (z ^ c * (1 - z) ^ (a + b + 1 - c) *
            (ordinaryHypergeometric a b c z * deriv (hypergeometricSecondSol a b c) z -
              deriv (ordinaryHypergeometric a b c) z * hypergeometricSecondSol a b c z)) := by ring
    _ = (1 - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by rw [hW]; ring

/-- **Nonvanishing of the Frobenius Wronskian** on `Complex.slitPlane ∩ Metric.ball 0 1`: when
`c + n ≠ 0`, `(2 - c) + n ≠ 0` (`∀ n : ℕ`), and `c ≠ 1`,
`₂F₁ a b c z * deriv y₂ z - deriv (₂F₁ a b c) z * y₂ z ≠ 0`. -/
theorem wronskian_ordinaryHypergeometric_hypergeometricSecondSol_ne_zero (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc2 : ∀ n : ℕ, (2 - c) + n ≠ 0) (hc1 : c ≠ 1)
    {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z * deriv (hypergeometricSecondSol a b c) z -
      deriv (ordinaryHypergeometric a b c) z * hypergeometricSecondSol a b c z ≠ 0 := by
  rw [wronskian_ordinaryHypergeometric_hypergeometricSecondSol_eq a b hc hc2 hz_slit hz]
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz_slit
  have h1z0 : 1 - z ≠ 0 := slitPlane_ne_zero (slitPlane_one_sub_of_norm_lt_one hz)
  exact mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hc1.symm) (cpow_ne_zero_iff.mpr (Or.inl hz0)))
    (cpow_ne_zero_iff.mpr (Or.inl h1z0))

/-- **`ℂ`-linear independence of the two Frobenius solutions** `₂F₁(a, b; c; ·)` and
`Complex.hypergeometricSecondSol a b c` on `{z : ℂ // z ∈ Complex.slitPlane ∧ ‖z‖ < 1}` whenever
`c + n ≠ 0`, `(2 - c) + n ≠ 0` (`∀ n : ℕ`), and `c ≠ 1`. -/
theorem linearIndependent_ordinaryHypergeometric_hypergeometricSecondSol (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc2 : ∀ n : ℕ, (2 - c) + n ≠ 0) (hc1 : c ≠ 1) :
    LinearIndependent ℂ (fun i : Fin 2 ↦
      fun w : {z : ℂ // z ∈ slitPlane ∧ ‖z‖ < 1} ↦
        ![ordinaryHypergeometric a b c w.val, hypergeometricSecondSol a b c w.val] i) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα i
  have hzero : ∀ w ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1,
      α 0 * ordinaryHypergeometric a b c w + α 1 * hypergeometricSecondSol a b c w = 0 := by
    intro w ⟨hw_slit, hw_ball⟩
    have hw_norm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    have h0 := congrFun hα ⟨w, hw_slit, hw_norm⟩
    simpa only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] using h0
  have hopen : IsOpen (slitPlane ∩ Metric.ball (0 : ℂ) 1) :=
    isOpen_slitPlane.inter Metric.isOpen_ball
  have hhalf_mem : (1 / 2 : ℂ) ∈ slitPlane ∩ Metric.ball (0 : ℂ) 1 := by
    refine ⟨Or.inl (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_one, norm_ofNat]
    norm_num
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hhalf_mem.2
  have hcomb : (fun w ↦ α 0 * ordinaryHypergeometric a b c w +
      α 1 * hypergeometricSecondSol a b c w) =ᶠ[𝓝 (1 / 2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds hhalf_mem] with w hw using hzero w hw
  have hd_eq : α 0 * deriv (ordinaryHypergeometric a b c) (1 / 2 : ℂ) +
      α 1 * deriv (hypergeometricSecondSol a b c) (1 / 2 : ℂ) = 0 := by
    have hd1 : DifferentiableAt ℂ (ordinaryHypergeometric a b c) (1 / 2 : ℂ) :=
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c (1 / 2 : ℂ)
        hhalf_mem.2).differentiableAt
    have hd2 : DifferentiableAt ℂ (hypergeometricSecondSol a b c) (1 / 2 : ℂ) :=
      (analyticOnNhd_hypergeometricSecondSol a b c (1 / 2 : ℂ) hhalf_mem).differentiableAt
    have hsum : HasDerivAt (fun w ↦ α 0 * ordinaryHypergeometric a b c w +
        α 1 * hypergeometricSecondSol a b c w)
        (α 0 * deriv (ordinaryHypergeometric a b c) (1 / 2 : ℂ) +
          α 1 * deriv (hypergeometricSecondSol a b c) (1 / 2 : ℂ)) (1 / 2 : ℂ) :=
      (hd1.hasDerivAt.const_mul (α 0)).add (hd2.hasDerivAt.const_mul (α 1))
    rw [← hsum.deriv, hcomb.deriv_eq, Pi.zero_def, deriv_const]
  have hval_eq := hzero (1 / 2 : ℂ) hhalf_mem
  have hW_ne := wronskian_ordinaryHypergeometric_hypergeometricSecondSol_ne_zero a b hc hc2 hc1
    hhalf_mem.1 hhalf_norm
  have hα0 : α 0 = 0 := by
    have hmul : α 0 * (ordinaryHypergeometric a b c (1 / 2 : ℂ) *
          deriv (hypergeometricSecondSol a b c) (1 / 2 : ℂ) -
        deriv (ordinaryHypergeometric a b c) (1 / 2 : ℂ) *
          hypergeometricSecondSol a b c (1 / 2 : ℂ)) = 0 := by
      linear_combination deriv (hypergeometricSecondSol a b c) (1 / 2 : ℂ) * hval_eq -
        hypergeometricSecondSol a b c (1 / 2 : ℂ) * hd_eq
    exact (mul_eq_zero.mp hmul).resolve_right hW_ne
  have hα1 : α 1 = 0 := by
    have hmul : α 1 * (ordinaryHypergeometric a b c (1 / 2 : ℂ) *
          deriv (hypergeometricSecondSol a b c) (1 / 2 : ℂ) -
        deriv (ordinaryHypergeometric a b c) (1 / 2 : ℂ) *
          hypergeometricSecondSol a b c (1 / 2 : ℂ)) = 0 := by
      linear_combination ordinaryHypergeometric a b c (1 / 2 : ℂ) * hd_eq -
        deriv (ordinaryHypergeometric a b c) (1 / 2 : ℂ) * hval_eq
    exact (mul_eq_zero.mp hmul).resolve_right hW_ne
  fin_cases i <;> assumption

end Wronskian

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma re_pos_add_nat_ne_zero {w : ℂ} (hw : 0 < w.re) (n : ℕ) : w + n ≠ 0 := by
  intro h
  have hre := congrArg re h
  simp only [add_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Positive concrete evaluation witness at `(a, b, c) = (0, 0, 1 / 2)`: the Wronskian equals
`(1 / 2) * z ^ (-1 / 2) * (1 - z) ^ (-1 / 2)` and is nonzero on
`Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem wronskian_witness_zero_zero_half {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    (ordinaryHypergeometric (0 : ℂ) 0 (1 / 2) z *
        deriv (hypergeometricSecondSol 0 0 (1 / 2)) z -
      deriv (ordinaryHypergeometric (0 : ℂ) 0 (1 / 2)) z *
        hypergeometricSecondSol 0 0 (1 / 2) z =
      (1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ)) * (1 - z) ^ (-(1 / 2 : ℂ))) ∧
    ordinaryHypergeometric (0 : ℂ) 0 (1 / 2) z *
        deriv (hypergeometricSecondSol 0 0 (1 / 2)) z -
      deriv (ordinaryHypergeometric (0 : ℂ) 0 (1 / 2)) z *
        hypergeometricSecondSol 0 0 (1 / 2) z ≠ 0 := by
  have hc : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 :=
    re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)
  have hc2 : ∀ n : ℕ, (2 - (1 / 2 : ℂ)) + n ≠ 0 :=
    re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (2 - (1 / 2 : ℂ)).re)
  have hc1 : (1 / 2 : ℂ) ≠ 1 := by norm_num
  have heq := wronskian_ordinaryHypergeometric_hypergeometricSecondSol_eq 0 0 hc hc2 hz_slit hz
  have hne := wronskian_ordinaryHypergeometric_hypergeometricSecondSol_ne_zero
    0 0 hc hc2 hc1 hz_slit hz
  refine ⟨?_, hne⟩
  simpa only [sub_zero, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num] using heq

/-- Positive concrete evaluation witness at `(a, b, c) = (0, -1 / 2, 1 / 2)`: here
`c - a - b - 1 = 0`, so the Wronskian simplifies directly to `(1 / 2) * z ^ (-1 / 2)` and is
nonzero on `Complex.slitPlane ∩ Metric.ball 0 1`. -/
theorem wronskian_witness_zero_neg_half_half {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < 1) :
    (ordinaryHypergeometric (0 : ℂ) (-(1 / 2)) (1 / 2) z *
        deriv (hypergeometricSecondSol 0 (-(1 / 2)) (1 / 2)) z -
      deriv (ordinaryHypergeometric (0 : ℂ) (-(1 / 2)) (1 / 2)) z *
        hypergeometricSecondSol 0 (-(1 / 2)) (1 / 2) z =
      (1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ))) ∧
    ordinaryHypergeometric (0 : ℂ) (-(1 / 2)) (1 / 2) z *
        deriv (hypergeometricSecondSol 0 (-(1 / 2)) (1 / 2)) z -
      deriv (ordinaryHypergeometric (0 : ℂ) (-(1 / 2)) (1 / 2)) z *
        hypergeometricSecondSol 0 (-(1 / 2)) (1 / 2) z ≠ 0 := by
  have hc : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 :=
    re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)
  have hc2 : ∀ n : ℕ, (2 - (1 / 2 : ℂ)) + n ≠ 0 :=
    re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (2 - (1 / 2 : ℂ)).re)
  have hc1 : (1 / 2 : ℂ) ≠ 1 := by norm_num
  have heq := wronskian_ordinaryHypergeometric_hypergeometricSecondSol_eq
    0 (-(1 / 2)) hc hc2 hz_slit hz
  have hne := wronskian_ordinaryHypergeometric_hypergeometricSecondSol_ne_zero
    0 (-(1 / 2)) hc hc2 hc1 hz_slit hz
  refine ⟨?_, hne⟩
  simpa only [sub_zero, sub_neg_eq_add, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℂ) + 1 / 2 - 1 = 0 by norm_num, cpow_zero, mul_one] using heq

/-- **Sharpness witness at `c = 1`**: both non-resonance conditions `∀ n : ℕ, 1 + n ≠ 0` and
`∀ n : ℕ, (2 - 1) + n ≠ 0` hold, yet
`hypergeometricSecondSol a b 1 z = ordinaryHypergeometric a b 1 z`
and the Wronskian vanishes identically for all `a, b, z : ℂ`. -/
theorem wronskian_witness_c_eq_one (a b z : ℂ) :
    (∀ n : ℕ, (1 : ℂ) + n ≠ 0) ∧
    (∀ n : ℕ, (2 - (1 : ℂ)) + n ≠ 0) ∧
    hypergeometricSecondSol a b 1 z = ordinaryHypergeometric a b 1 z ∧
    ordinaryHypergeometric a b 1 z * deriv (hypergeometricSecondSol a b 1) z -
      deriv (ordinaryHypergeometric a b 1) z * hypergeometricSecondSol a b 1 z = 0 := by
  have hc : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 :=
    re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  have hc2 : ∀ n : ℕ, (2 - (1 : ℂ)) + n ≠ 0 :=
    re_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < (2 - (1 : ℂ)).re)
  have hfun : hypergeometricSecondSol a b 1 = ordinaryHypergeometric a b 1 :=
    funext fun w ↦ hypergeometricSecondSol_one a b w
  refine ⟨hc, hc2, hypergeometricSecondSol_one a b z, ?_⟩
  rw [hfun]; ring

end Witnesses

end Complex

section RootWitness

/-- Concrete non-vacuity witness for `ordinaryHypergeometric_add_one_second_eq` and
`ordinaryHypergeometric_add_one_second_div` at `(a, b, c, z) = (1, -1, 1 / 2, 1 / 2 : ℝ)`. -/
theorem ordinaryHypergeometric_add_one_second_witness :
    (1 / 2 : ℝ) * deriv (ordinaryHypergeometric (1 : ℝ) (-1) (1 / 2)) (1 / 2 : ℝ) +
        (-1 : ℝ) * ordinaryHypergeometric (1 : ℝ) (-1) (1 / 2) (1 / 2 : ℝ) =
      (-1 : ℝ) * ordinaryHypergeometric (1 : ℝ) ((-1 : ℝ) + 1) (1 / 2) (1 / 2 : ℝ) ∧
    ordinaryHypergeometric (1 : ℝ) ((-1 : ℝ) + 1) (1 / 2) (1 / 2 : ℝ) =
      ordinaryHypergeometric (1 : ℝ) (-1) (1 / 2) (1 / 2 : ℝ) +
        (1 / 2 : ℝ) / (-1 : ℝ) *
          deriv (ordinaryHypergeometric (1 : ℝ) (-1) (1 / 2)) (1 / 2 : ℝ) ∧
    ordinaryHypergeometric (1 : ℝ) ((-1 : ℝ) + 1) (1 / 2) (1 / 2 : ℝ) = (1 : ℝ) := by
  have hb : (-1 : ℝ) ≠ 0 := by norm_num
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hz : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  refine ⟨ordinaryHypergeometric_add_one_second_eq (1 : ℝ) (-1) hc hz,
    ordinaryHypergeometric_add_one_second_div (1 : ℝ) hb hc hz, ?_⟩
  rw [show (-1 : ℝ) + 1 = (0 : ℝ) by ring, ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [ascPochhammer_ne_zero_eval_zero ℝ hn]

end RootWitness

end

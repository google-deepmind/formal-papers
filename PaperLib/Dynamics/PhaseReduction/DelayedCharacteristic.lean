/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delayed Coupled-Pair Characteristic Quasipolynomials and Root Localization

This module develops the characteristic quasipolynomial and foundational root-localization theory
for two delay-coupled phase oscillators:
$$\Delta_{a,b}(z; \eta) = z^2 + \eta(a + b)z + \eta^2 a b \bigl(1 - \mathrm{e}^{-2z}\bigr).$$

## Main declarations

- `Dynamics.delayedPairCharQuasipoly`: the characteristic quasipolynomial $\Delta_{a,b}(z; \eta)$,
  together with its `_def`, `_apply`, symmetry, factorization, conjugation, real/imaginary
  decomposition, interval-integral representation, and first and second complex derivatives.
- `Dynamics.IsScaledDelayedPairSol`, `Dynamics.IsDelayedPairSol`,
  `Dynamics.isScaledDelayedPairSol_iff_isDelayedPairSol`, `Dynamics.delayedPairCharMatrix`,
  `Dynamics.det_delayedPairCharMatrix`, `Dynamics.isScaledDelayedPairSol_exp_iff`,
  `Dynamics.exists_ne_zero_isScaledDelayedPairSol_exp_iff`: delay-rescaled and unscaled linear
  delay-differential systems and equivalence of nontrivial exponential modes with
  $\Delta_{a,b}(z; \eta) = 0$.
- `Dynamics.delayedPairCharQuasipoly_eq_zero_of_mul_eq_zero`,
  `Dynamics.delayedPairCharQuasipoly_mul_eq_zero_add_neg`,
  `Dynamics.delayedPairCharQuasipoly_mul_eq_zero_add_eq_zero`,
  `Dynamics.delayedPairCharQuasipoly_mul_eq_zero_add_pos`: degenerate coupling ($a b = 0$) root
  classification.
- `Dynamics.exists_pos_real_root_of_mul_pos_add_neg`,
  `Dynamics.exists_pos_real_root_of_mul_neg_add_nonpos`,
  `Dynamics.exists_pos_real_root_of_mul_neg_add_pos_crit_neg`: intermediate-value existence of
  strictly positive real roots for $\eta > 0$.
- `Dynamics.re_le_zero_of_mul_pos_add_pos`,
  `Dynamics.re_le_zero_of_mul_neg_add_pos_crit_nonneg`: left-half-plane spectral bounds for
  $\eta \ge 0$.

## References

* Isam Al-Darabsah, Sue Ann Campbell, *A Phase Model with Large Time Delayed Coupling*,
  arXiv:1910.03435 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Dynamics

/-! ### Characteristic quasipolynomial and basic identities -/

/-- The characteristic quasipolynomial
$\Delta_{a,b}(z; \eta) = z^2 + \eta(a + b)z + \eta^2 a b (1 - \mathrm{e}^{-2z})$
of a delay-coupled pair of phase oscillators with real parameters `a`, `b`, and `η`. -/
noncomputable def delayedPairCharQuasipoly (a b η : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + (η : ℂ) * ((a : ℂ) + (b : ℂ)) * z +
    (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * z))

theorem delayedPairCharQuasipoly_def (a b η : ℝ) :
    delayedPairCharQuasipoly a b η = fun z : ℂ ↦
      z ^ 2 + (η : ℂ) * ((a : ℂ) + (b : ℂ)) * z +
        (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * z)) :=
  rfl

@[simp, grind =]
theorem delayedPairCharQuasipoly_apply (a b η : ℝ) (z : ℂ) :
    delayedPairCharQuasipoly a b η z =
      z ^ 2 + (η : ℂ) * ((a : ℂ) + (b : ℂ)) * z +
        (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * z)) :=
  rfl

/-- Symmetry of the characteristic quasipolynomial under exchanging the two oscillators `a` and
`b`. -/
theorem delayedPairCharQuasipoly_comm (a b η : ℝ) (z : ℂ) :
    delayedPairCharQuasipoly a b η z = delayedPairCharQuasipoly b a η z := by
  simp only [delayedPairCharQuasipoly_apply]
  ring

/-- Difference factorization
$\Delta_{a,b}(z; \eta) = (z + \eta a)(z + \eta b) - \eta^2 a b \mathrm{e}^{-2z}$. -/
theorem delayedPairCharQuasipoly_eq_sub (a b η : ℝ) (z : ℂ) :
    delayedPairCharQuasipoly a b η z =
      (z + (η : ℂ) * (a : ℂ)) * (z + (η : ℂ) * (b : ℂ)) -
        (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * z) := by
  simp only [delayedPairCharQuasipoly_apply]
  ring

/-- At zero delay parameter `η = 0`, the rescaled characteristic quasipolynomial reduces to
`z ^ 2`. -/
theorem delayedPairCharQuasipoly_zero_delay (a b : ℝ) (z : ℂ) :
    delayedPairCharQuasipoly a b 0 z = z ^ 2 := by
  simp

/-- `z = 0` is always a root of `delayedPairCharQuasipoly a b η` (uniform phase-shift
invariance). -/
theorem delayedPairCharQuasipoly_zero (a b η : ℝ) :
    delayedPairCharQuasipoly a b η 0 = 0 := by
  simp

/-- Complex conjugation symmetry of `delayedPairCharQuasipoly a b η` for real parameters
`a, b, η`. -/
theorem delayedPairCharQuasipoly_conj (a b η : ℝ) (z : ℂ) :
    delayedPairCharQuasipoly a b η (starRingEnd ℂ z) =
      starRingEnd ℂ (delayedPairCharQuasipoly a b η z) := by
  simp only [delayedPairCharQuasipoly_apply, map_add, map_mul, map_sub, map_one, map_pow,
    Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_ofNat]

/-- Roots of `delayedPairCharQuasipoly a b η` occur in complex-conjugate pairs. -/
theorem delayedPairCharQuasipoly_conj_eq_zero_iff (a b η : ℝ) (z : ℂ) :
    delayedPairCharQuasipoly a b η (starRingEnd ℂ z) = 0 ↔
      delayedPairCharQuasipoly a b η z = 0 := by
  rw [delayedPairCharQuasipoly_conj, map_eq_zero]

/-- Real part of `delayedPairCharQuasipoly a b η z`. -/
theorem delayedPairCharQuasipoly_re (a b η : ℝ) (z : ℂ) :
    (delayedPairCharQuasipoly a b η z).re =
      z.re ^ 2 - z.im ^ 2 + η * (a + b) * z.re +
        η ^ 2 * a * b * (1 - Real.exp (-2 * z.re) * Real.cos (2 * z.im)) := by
  have hexp_re : (Complex.exp (-2 * z)).re = Real.exp (-2 * z.re) * Real.cos (2 * z.im) := by
    rw [Complex.exp_re]
    have hre : (-2 * z).re = -2 * z.re := by simp
    have him : (-2 * z).im = -(2 * z.im) := by simp
    rw [hre, him, Real.cos_neg]
  have h1 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re, ← sq, ← sq]
  have h2 : ((η : ℂ) * ((a : ℂ) + (b : ℂ)) * z).re = η * (a + b) * z.re := by
    have hcast : ((η : ℂ) * ((a : ℂ) + (b : ℂ))) = ((η * (a + b) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.re_ofReal_mul]
  have h3 : ((η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * z))).re =
      η ^ 2 * a * b * (1 - Real.exp (-2 * z.re) * Real.cos (2 * z.im)) := by
    have hcast : ((η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ)) = ((η ^ 2 * a * b : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, hexp_re]
  rw [delayedPairCharQuasipoly_apply, Complex.add_re, Complex.add_re, h1, h2, h3]

/-- Imaginary part of `delayedPairCharQuasipoly a b η z`. -/
theorem delayedPairCharQuasipoly_im (a b η : ℝ) (z : ℂ) :
    (delayedPairCharQuasipoly a b η z).im =
      2 * z.re * z.im + η * (a + b) * z.im +
        η ^ 2 * a * b * Real.exp (-2 * z.re) * Real.sin (2 * z.im) := by
  have hexp_im : (Complex.exp (-2 * z)).im = -Real.exp (-2 * z.re) * Real.sin (2 * z.im) := by
    rw [Complex.exp_im]
    have hre : (-2 * z).re = -2 * z.re := by simp
    have him : (-2 * z).im = -(2 * z.im) := by simp
    rw [hre, him, Real.sin_neg]
    ring
  have h1 : (z ^ 2).im = 2 * z.re * z.im := by
    rw [sq, Complex.mul_im]
    ring
  have h2 : ((η : ℂ) * ((a : ℂ) + (b : ℂ)) * z).im = η * (a + b) * z.im := by
    have hcast : ((η : ℂ) * ((a : ℂ) + (b : ℂ))) = ((η * (a + b) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.im_ofReal_mul]
  have h3 : ((η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * z))).im =
      η ^ 2 * a * b * Real.exp (-2 * z.re) * Real.sin (2 * z.im) := by
    have hcast : ((η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ)) = ((η ^ 2 * a * b : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.im_ofReal_mul, Complex.sub_im, Complex.one_im, hexp_im]
    ring
  rw [delayedPairCharQuasipoly_apply, Complex.add_im, Complex.add_im, h1, h2, h3]

private theorem delayedPairCharQuasipoly_ofReal (a b η x : ℝ) :
    delayedPairCharQuasipoly a b η (x : ℂ) =
      ((x ^ 2 + η * (a + b) * x + η ^ 2 * a * b * (1 - Real.exp (-2 * x)) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [delayedPairCharQuasipoly_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.cos_zero, mul_one]
    ring
  · rw [delayedPairCharQuasipoly_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.sin_zero, add_zero]

/-- Integral factorization of `delayedPairCharQuasipoly a b η z` via
$1 - \mathrm{e}^{-2z} = 2z \int_0^1 \mathrm{e}^{-2tz}\,\mathrm{d}t$. -/
theorem delayedPairCharQuasipoly_eq_integral (a b η : ℝ) (z : ℂ) :
    delayedPairCharQuasipoly a b η z =
      z * (z + (η : ℂ) * ((a : ℂ) + (b : ℂ)) +
        2 * (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) *
          ∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * z)) := by
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-2 * (t : ℂ) * z)
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (-2 * z * F t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * (s : ℂ) * z) (-2 * z) t :=
      (((hasDerivAt_id t).ofReal_comp.const_mul (-2 : ℂ)).mul_const z).congr_deriv (by simp)
    exact ((Complex.hasDerivAt_exp _).scomp t hlin).congr_deriv (by dsimp [F])
  have hint : IntervalIntegrable (fun t : ℝ ↦ -2 * z * F t) volume 0 1 := by
    have hcont : Continuous (fun t : ℝ ↦ -2 * z * F t) := by
      dsimp [F]; fun_prop
    exact hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hexp_eq : 1 - Complex.exp (-2 * z) =
      2 * z * ∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * z) := by
    have hF0 : F 0 = 1 := by simp [F]
    have hF1 : F 1 = Complex.exp (-2 * z) := by simp [F]
    rw [hF1, hF0] at hftc
    dsimp [F] at hftc
    calc
      1 - Complex.exp (-2 * z)
        = -(Complex.exp (-2 * z) - 1) := by ring
      _ = -(-2 * z * ∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * z)) := by rw [← hftc]
      _ = 2 * z * ∫ t in (0 : ℝ)..1, Complex.exp (-2 * (t : ℂ) * z) := by ring
  rw [delayedPairCharQuasipoly_apply, hexp_eq]
  ring

/-- Complex differentiability of `delayedPairCharQuasipoly a b η`. -/
theorem hasDerivAt_delayedPairCharQuasipoly (a b η : ℝ) (z : ℂ) :
    HasDerivAt (delayedPairCharQuasipoly a b η)
      (2 * z + (η : ℂ) * ((a : ℂ) + (b : ℂ)) +
        2 * (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * z)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun w : ℂ ↦ (η : ℂ) * ((a : ℂ) + (b : ℂ)) * w)
      ((η : ℂ) * ((a : ℂ) + (b : ℂ))) z := by
    simpa using (hasDerivAt_id z).const_mul ((η : ℂ) * ((a : ℂ) + (b : ℂ)))
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * w))
      (Complex.exp (-2 * z) * (-2)) z :=
    (Complex.hasDerivAt_exp (-2 * z)).comp z
      (((hasDerivAt_id z).const_mul (-2 : ℂ)).congr_deriv (mul_one (-2 : ℂ)))
  have h3 : HasDerivAt
      (fun w : ℂ ↦ (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * w)))
      ((η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (0 - Complex.exp (-2 * z) * (-2))) z :=
    ((hasDerivAt_const z 1).sub hexp).const_mul ((η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))
  exact ((h1.add h2).add h3).congr_deriv (by ring)

/-- Explicit formula for the first derivative of `delayedPairCharQuasipoly a b η`. -/
theorem deriv_delayedPairCharQuasipoly (a b η : ℝ) (z : ℂ) :
    deriv (delayedPairCharQuasipoly a b η) z =
      2 * z + (η : ℂ) * ((a : ℂ) + (b : ℂ)) +
        2 * (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * z) :=
  (hasDerivAt_delayedPairCharQuasipoly a b η z).deriv

/-- Explicit formula for the second derivative of `delayedPairCharQuasipoly a b η`. -/
theorem iteratedDeriv_two_delayedPairCharQuasipoly (a b η : ℝ) (z : ℂ) :
    iteratedDeriv 2 (delayedPairCharQuasipoly a b η) z =
      2 - 4 * (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * z) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (delayedPairCharQuasipoly a b η) = fun w : ℂ ↦
      2 * w + (η : ℂ) * ((a : ℂ) + (b : ℂ)) +
        2 * (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * w) :=
    funext (deriv_delayedPairCharQuasipoly a b η)
  rw [hfun]
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * w + (η : ℂ) * ((a : ℂ) + (b : ℂ))) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).add_const ((η : ℂ) * ((a : ℂ) + (b : ℂ)))
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * w))
      (Complex.exp (-2 * z) * (-2)) z :=
    (Complex.hasDerivAt_exp (-2 * z)).comp z
      (((hasDerivAt_id z).const_mul (-2 : ℂ)).congr_deriv (mul_one (-2 : ℂ)))
  have h2 : HasDerivAt
      (fun w : ℂ ↦ 2 * (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * w))
      (2 * (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (Complex.exp (-2 * z) * (-2))) z :=
    hexp.const_mul (2 * (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))
  exact (h1.add h2).deriv.trans (by ring)

/-! ### Linear delay-differential systems and characteristic matrix -/

/-- A pair `(U₁, U₂)` solves the delay-rescaled linear coupled-pair system if
$U_1'(s) = -\eta a U_1(s) + \eta a U_2(s - 1)$ and $U_2'(s) = -\eta b U_2(s) + \eta b U_1(s - 1)$
for all $s \in \mathbb{R}$. -/
def IsScaledDelayedPairSol (a b η : ℝ) (U₁ U₂ : ℝ → ℂ) : Prop :=
  ∀ s : ℝ,
    HasDerivAt U₁ (-(η : ℂ) * (a : ℂ) * U₁ s + (η : ℂ) * (a : ℂ) * U₂ (s - 1)) s ∧
    HasDerivAt U₂ (-(η : ℂ) * (b : ℂ) * U₂ s + (η : ℂ) * (b : ℂ) * U₁ (s - 1)) s

theorem isScaledDelayedPairSol_def (a b η : ℝ) (U₁ U₂ : ℝ → ℂ) :
    IsScaledDelayedPairSol a b η U₁ U₂ =
      (∀ s : ℝ,
        HasDerivAt U₁ (-(η : ℂ) * (a : ℂ) * U₁ s + (η : ℂ) * (a : ℂ) * U₂ (s - 1)) s ∧
        HasDerivAt U₂ (-(η : ℂ) * (b : ℂ) * U₂ s + (η : ℂ) * (b : ℂ) * U₁ (s - 1)) s) :=
  rfl

@[simp, grind =]
theorem isScaledDelayedPairSol_iff (a b η : ℝ) (U₁ U₂ : ℝ → ℂ) :
    IsScaledDelayedPairSol a b η U₁ U₂ ↔
      ∀ s : ℝ,
        HasDerivAt U₁ (-(η : ℂ) * (a : ℂ) * U₁ s + (η : ℂ) * (a : ℂ) * U₂ (s - 1)) s ∧
        HasDerivAt U₂ (-(η : ℂ) * (b : ℂ) * U₂ s + (η : ℂ) * (b : ℂ) * U₁ (s - 1)) s :=
  Iff.rfl

/-- A pair `(u₁, u₂)` solves the unscaled linear coupled-pair delay system with delay `η` if
$u_1'(t) = -a u_1(t) + a u_2(t - \eta)$ and $u_2'(t) = -b u_2(t) + b u_1(t - \eta)$
for all $t \in \mathbb{R}$. -/
def IsDelayedPairSol (a b η : ℝ) (u₁ u₂ : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt u₁ (-(a : ℂ) * u₁ t + (a : ℂ) * u₂ (t - η)) t ∧
    HasDerivAt u₂ (-(b : ℂ) * u₂ t + (b : ℂ) * u₁ (t - η)) t

theorem isDelayedPairSol_def (a b η : ℝ) (u₁ u₂ : ℝ → ℂ) :
    IsDelayedPairSol a b η u₁ u₂ =
      (∀ t : ℝ,
        HasDerivAt u₁ (-(a : ℂ) * u₁ t + (a : ℂ) * u₂ (t - η)) t ∧
        HasDerivAt u₂ (-(b : ℂ) * u₂ t + (b : ℂ) * u₁ (t - η)) t) :=
  rfl

@[simp, grind =]
theorem isDelayedPairSol_iff (a b η : ℝ) (u₁ u₂ : ℝ → ℂ) :
    IsDelayedPairSol a b η u₁ u₂ ↔
      ∀ t : ℝ,
        HasDerivAt u₁ (-(a : ℂ) * u₁ t + (a : ℂ) * u₂ (t - η)) t ∧
        HasDerivAt u₂ (-(b : ℂ) * u₂ t + (b : ℂ) * u₁ (t - η)) t :=
  Iff.rfl

/-- For any nonzero delay parameter `η ≠ 0`, time-rescaling $U_j(s) = u_j(\eta s)$ gives an
exact equivalence between unscaled and delay-rescaled solutions. -/
theorem isScaledDelayedPairSol_iff_isDelayedPairSol {a b η : ℝ} (hη : η ≠ 0)
    (u₁ u₂ : ℝ → ℂ) :
    IsScaledDelayedPairSol a b η (fun s ↦ u₁ (η * s)) (fun s ↦ u₂ (η * s)) ↔
      IsDelayedPairSol a b η u₁ u₂ := by
  constructor
  · intro h t
    have ht : η * (η⁻¹ * t) = t := by
      rw [← mul_assoc, mul_inv_cancel₀ hη, one_mul]
    have hinv : HasDerivAt (fun x : ℝ ↦ η⁻¹ * x) η⁻¹ t :=
      ((hasDerivAt_id t).const_mul η⁻¹).congr_deriv (mul_one η⁻¹)
    obtain ⟨hU₁, hU₂⟩ := h (η⁻¹ * t)
    have hu₁_eq : (fun s ↦ u₁ (η * s)) ∘ HMul.hMul η⁻¹ = u₁ := by
      ext x
      change u₁ (η * (η⁻¹ * x)) = u₁ x
      rw [← mul_assoc, mul_inv_cancel₀ hη, one_mul]
    have hu₂_eq : (fun s ↦ u₂ (η * s)) ∘ HMul.hMul η⁻¹ = u₂ := by
      ext x
      change u₂ (η * (η⁻¹ * x)) = u₂ x
      rw [← mul_assoc, mul_inv_cancel₀ hη, one_mul]
    have hη_sub : η * (η⁻¹ * t - 1) = t - η := by
      rw [mul_sub, ht, mul_one]
    refine ⟨?_, ?_⟩
    · have hd := hU₁.scomp t hinv
      rw [hu₁_eq] at hd
      dsimp at hd
      rw [ht, hη_sub] at hd
      refine hd.congr_deriv ?_
      calc
        ((η⁻¹ : ℝ) : ℂ) * (-(η : ℂ) * (a : ℂ) * u₁ t + (η : ℂ) * (a : ℂ) * u₂ (t - η))
          = ((η⁻¹ * η : ℝ) : ℂ) * (-(a : ℂ) * u₁ t + (a : ℂ) * u₂ (t - η)) := by
              push_cast; ring
        _ = -(a : ℂ) * u₁ t + (a : ℂ) * u₂ (t - η) := by
              rw [inv_mul_cancel₀ hη, Complex.ofReal_one, one_mul]
    · have hd := hU₂.scomp t hinv
      rw [hu₂_eq] at hd
      dsimp at hd
      rw [ht, hη_sub] at hd
      refine hd.congr_deriv ?_
      calc
        ((η⁻¹ : ℝ) : ℂ) * (-(η : ℂ) * (b : ℂ) * u₂ t + (η : ℂ) * (b : ℂ) * u₁ (t - η))
          = ((η⁻¹ * η : ℝ) : ℂ) * (-(b : ℂ) * u₂ t + (b : ℂ) * u₁ (t - η)) := by
              push_cast; ring
        _ = -(b : ℂ) * u₂ t + (b : ℂ) * u₁ (t - η) := by
              rw [inv_mul_cancel₀ hη, Complex.ofReal_one, one_mul]
  · intro h s
    have hmul : HasDerivAt (fun x : ℝ ↦ η * x) η s :=
      ((hasDerivAt_id s).const_mul η).congr_deriv (mul_one η)
    obtain ⟨hu₁, hu₂⟩ := h (η * s)
    have hsub : η * s - η = η * (s - 1) := by ring
    refine ⟨?_, ?_⟩
    · have hd := hu₁.scomp s hmul
      rw [hsub] at hd
      refine hd.congr_deriv ?_
      rw [Complex.real_smul]
      ring
    · have hd := hu₂.scomp s hmul
      rw [hsub] at hd
      refine hd.congr_deriv ?_
      rw [Complex.real_smul]
      ring

/-- The $2 \times 2$ characteristic matrix
$M_{a,b}(z; \eta) = \begin{pmatrix} z + \eta a & -\eta a \mathrm{e}^{-z} \\
-\eta b \mathrm{e}^{-z} & z + \eta b \end{pmatrix}$
of the delay-rescaled linear coupled-pair system. -/
noncomputable def delayedPairCharMatrix (a b η : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![z + (η : ℂ) * (a : ℂ), -(η : ℂ) * (a : ℂ) * Complex.exp (-z)],
    ![-(η : ℂ) * (b : ℂ) * Complex.exp (-z), z + (η : ℂ) * (b : ℂ)]]

theorem delayedPairCharMatrix_def (a b η : ℝ) (z : ℂ) :
    delayedPairCharMatrix a b η z =
      Matrix.of ![![z + (η : ℂ) * (a : ℂ), -(η : ℂ) * (a : ℂ) * Complex.exp (-z)],
        ![-(η : ℂ) * (b : ℂ) * Complex.exp (-z), z + (η : ℂ) * (b : ℂ)]] :=
  rfl

@[simp, grind =]
theorem delayedPairCharMatrix_apply (a b η : ℝ) (z : ℂ) (i j : Fin 2) :
    delayedPairCharMatrix a b η z i j =
      (Matrix.of ![![z + (η : ℂ) * (a : ℂ), -(η : ℂ) * (a : ℂ) * Complex.exp (-z)],
        ![-(η : ℂ) * (b : ℂ) * Complex.exp (-z), z + (η : ℂ) * (b : ℂ)]]) i j :=
  rfl

/-- Determinant identity $\det M_{a,b}(z; \eta) = \Delta_{a,b}(z; \eta)$. -/
theorem det_delayedPairCharMatrix (a b η : ℝ) (z : ℂ) :
    (delayedPairCharMatrix a b η z).det = delayedPairCharQuasipoly a b η z := by
  rw [delayedPairCharMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    delayedPairCharQuasipoly_apply]
  have hexp : Complex.exp (-z) * Complex.exp (-z) = Complex.exp (-2 * z) := by
    rw [← Complex.exp_add]
    ring_nf
  calc
    (z + (η : ℂ) * (a : ℂ)) * (z + (η : ℂ) * (b : ℂ)) -
        (-(η : ℂ) * (a : ℂ) * Complex.exp (-z)) * (-(η : ℂ) * (b : ℂ) * Complex.exp (-z))
      = (z + (η : ℂ) * (a : ℂ)) * (z + (η : ℂ) * (b : ℂ)) -
          (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (Complex.exp (-z) * Complex.exp (-z)) := by ring
    _ = (z + (η : ℂ) * (a : ℂ)) * (z + (η : ℂ) * (b : ℂ)) -
          (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * z) := by rw [hexp]
    _ = z ^ 2 + (η : ℂ) * ((a : ℂ) + (b : ℂ)) * z +
          (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * z)) := by ring

/-- An exponential mode $s \mapsto (v_0 \mathrm{e}^{z s}, v_1 \mathrm{e}^{z s})$ solves the
delay-rescaled system if and only if $v \in \ker M_{a,b}(z; \eta)$. -/
theorem isScaledDelayedPairSol_exp_iff (a b η : ℝ) (z : ℂ) (v : Fin 2 → ℂ) :
    IsScaledDelayedPairSol a b η
        (fun s ↦ v 0 * Complex.exp (z * (s : ℂ)))
        (fun s ↦ v 1 * Complex.exp (z * (s : ℂ))) ↔
      (delayedPairCharMatrix a b η z).mulVec v = 0 := by
  have hderiv : ∀ (c : ℂ) (s : ℝ),
      HasDerivAt (fun t : ℝ ↦ c * Complex.exp (z * (t : ℂ)))
        (c * z * Complex.exp (z * (s : ℂ))) s := by
    intro c s
    have hlin : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ)) z s :=
      ((hasDerivAt_id s).ofReal_comp.const_mul z).congr_deriv (mul_one z)
    exact ((Complex.hasDerivAt_exp (z * (s : ℂ))).scomp s hlin).const_mul c
      |>.congr_deriv (by rw [smul_eq_mul]; ring)
  have hmulVec0 : ((delayedPairCharMatrix a b η z).mulVec v) 0 =
      (z + (η : ℂ) * (a : ℂ)) * v 0 - (η : ℂ) * (a : ℂ) * Complex.exp (-z) * v 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, delayedPairCharMatrix_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hmulVec1 : ((delayedPairCharMatrix a b η z).mulVec v) 1 =
      -(η : ℂ) * (b : ℂ) * Complex.exp (-z) * v 0 + (z + (η : ℂ) * (b : ℂ)) * v 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, delayedPairCharMatrix_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [isScaledDelayedPairSol_iff]
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := h 0
    have heq0 := (hderiv (v 0) 0).unique h0
    have heq1 := (hderiv (v 1) 0).unique h1
    have hm1 : ((0 - 1 : ℝ) : ℂ) = -1 := by norm_num
    rw [hm1] at heq0 heq1
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_neg_one] at heq0 heq1
    ext i
    fin_cases i
    · change ((delayedPairCharMatrix a b η z).mulVec v) 0 = 0
      rw [hmulVec0]
      linear_combination heq0
    · change ((delayedPairCharMatrix a b η z).mulVec v) 1 = 0
      rw [hmulVec1]
      linear_combination heq1
  · intro h s
    have hv0 : ((delayedPairCharMatrix a b η z).mulVec v) 0 = 0 := congrFun h 0
    have hv1 : ((delayedPairCharMatrix a b η z).mulVec v) 1 = 0 := congrFun h 1
    rw [hmulVec0] at hv0
    rw [hmulVec1] at hv1
    have hshift : Complex.exp (z * ((s - 1 : ℝ) : ℂ)) =
        Complex.exp (-z) * Complex.exp (z * (s : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    refine ⟨(hderiv (v 0) s).congr_deriv ?_, (hderiv (v 1) s).congr_deriv ?_⟩
    · rw [hshift]
      linear_combination (Complex.exp (z * (s : ℂ))) * hv0
    · rw [hshift]
      linear_combination (Complex.exp (z * (s : ℂ))) * hv1

/-- Existence of a nontrivial exponential solution with exponent `z` is equivalent to
$\Delta_{a,b}(z; \eta) = 0$. -/
theorem exists_ne_zero_isScaledDelayedPairSol_exp_iff (a b η : ℝ) (z : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      IsScaledDelayedPairSol a b η
        (fun s ↦ v 0 * Complex.exp (z * (s : ℂ)))
        (fun s ↦ v 1 * Complex.exp (z * (s : ℂ)))) ↔
      delayedPairCharQuasipoly a b η z = 0 := by
  simp only [isScaledDelayedPairSol_exp_iff, Matrix.exists_mulVec_eq_zero_iff,
    det_delayedPairCharMatrix]

/-! ### Degenerate coupling classification (`a * b = 0`) -/

/-- When `a * b = 0`, the characteristic quasipolynomial factors as
$z(z + \eta(a + b))$, with exact roots $z = 0$ and $z = -\eta(a + b)$. -/
theorem delayedPairCharQuasipoly_eq_zero_of_mul_eq_zero {a b η : ℝ} (hab : a * b = 0) (z : ℂ) :
    delayedPairCharQuasipoly a b η z = 0 ↔ z = 0 ∨ z = -((η * (a + b) : ℝ) : ℂ) := by
  have habC : (a : ℂ) * (b : ℂ) = 0 := by exact_mod_cast hab
  have hpoly : delayedPairCharQuasipoly a b η z = z * (z + ((η * (a + b) : ℝ) : ℂ)) := by
    rw [delayedPairCharQuasipoly_apply]
    have hzero : (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * z)) = 0 := by
      rw [mul_assoc ((η : ℂ) ^ 2), habC, mul_zero, zero_mul]
    rw [hzero, add_zero]
    push_cast
    ring
  rw [hpoly, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- Degenerate coupling (`a * b = 0`) with `a + b < 0` and `0 < η` admits the positive real root
`x = -η * (a + b) > 0`. -/
theorem delayedPairCharQuasipoly_mul_eq_zero_add_neg {a b η : ℝ} (hab : a * b = 0)
    (hadd : a + b < 0) (hη : 0 < η) :
    ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 := by
  refine ⟨-η * (a + b), by nlinarith, ?_⟩
  rw [delayedPairCharQuasipoly_eq_zero_of_mul_eq_zero hab]
  right
  push_cast
  ring

/-- Degenerate coupling (`a * b = 0`) with `a + b = 0` (i.e. `a = b = 0`) has `z = 0` as its
unique root. -/
theorem delayedPairCharQuasipoly_mul_eq_zero_add_eq_zero {a b η : ℝ} (hab : a * b = 0)
    (hadd : a + b = 0) (z : ℂ) :
    delayedPairCharQuasipoly a b η z = 0 ↔ z = 0 := by
  rw [delayedPairCharQuasipoly_eq_zero_of_mul_eq_zero hab, hadd, mul_zero, Complex.ofReal_zero,
    neg_zero, or_self]

/-- Degenerate coupling (`a * b = 0`) with `0 < a + b` and `0 < η` has strictly negative real part
for every nonzero root. -/
theorem delayedPairCharQuasipoly_mul_eq_zero_add_pos {a b η : ℝ} (hab : a * b = 0)
    (hadd : 0 < a + b) (hη : 0 < η) {z : ℂ} (hz : delayedPairCharQuasipoly a b η z = 0)
    (hz0 : z ≠ 0) : z.re < 0 := by
  rcases (delayedPairCharQuasipoly_eq_zero_of_mul_eq_zero hab z).mp hz with rfl | rfl
  · exact absurd rfl hz0
  · simp only [Complex.neg_re, Complex.ofReal_re]
    nlinarith

/-! ### Existence of positive real roots (`0 < η`) -/

private theorem exists_small_pos_neg_of_deriv_zero_neg {a b η : ℝ} (hη : 0 < η)
    (hderiv : a + b + 2 * η * a * b < 0) :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      x₀ ^ 2 + η * (a + b) * x₀ + η ^ 2 * a * b * (1 - Real.exp (-2 * x₀)) < 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + η * (a + b) * x + η ^ 2 * a * b * (1 - Real.exp (-2 * x))
  have hf_deriv0 : HasDerivAt f (η * (a + b + 2 * η * a * b)) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + η * (a + b) * x) (η * (a + b)) 0 := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
        hasDerivAt_pow 2 (0 : ℝ)
      have hl : HasDerivAt (fun x : ℝ ↦ η * (a + b) * x) (η * (a + b) * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (η * (a + b))
      exact (hp.add hl).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (-2) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2 * 1) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      exact ((Real.hasDerivAt_exp (-2 * 0)).comp 0 hlin).congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ ↦ η ^ 2 * a * b * (1 - Real.exp (-2 * x)))
        (2 * η ^ 2 * a * b) 0 := by
      exact ((hasDerivAt_const (0 : ℝ) 1).sub hexp).const_mul (η ^ 2 * a * b)
        |>.congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hf0 : f 0 = 0 := by simp [f]
  have hslop : Tendsto (fun x : ℝ ↦ (f x - f 0) / x) (𝓝[≠] 0)
      (𝓝 (η * (a + b + 2 * η * a * b))) := by
    simpa [div_eq_inv_mul] using hf_deriv0.tendsto_slope_zero
  have hneg_slope : ∀ᶠ x in 𝓝[≠] 0, (f x - f 0) / x < 0 :=
    hslop.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg hη hderiv))
  have hpos_nhds : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ f x < 0 := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := eventually_nhdsWithin_of_forall fun _ hx ↦ hx
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (f x - f 0) / x < 0 :=
      nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx) hneg_slope
    filter_upwards [h1, h2] with x hx hslope
    refine ⟨hx, ?_⟩
    rw [hf0, sub_zero, div_neg_iff] at hslope
    rcases hslope with ⟨_, hx_neg⟩ | ⟨hfx, _⟩
    · exact absurd hx hx_neg.not_gt
    · exact hfx
  exact hpos_nhds.exists

private theorem exists_pos_real_root_of_ivt {a b η x₀ R : ℝ}
    (hx₀_pos : 0 < x₀) (hx₀_lt_R : x₀ < R)
    (hneg : x₀ ^ 2 + η * (a + b) * x₀ + η ^ 2 * a * b * (1 - Real.exp (-2 * x₀)) < 0)
    (hpos : 0 < R ^ 2 + η * (a + b) * R + η ^ 2 * a * b * (1 - Real.exp (-2 * R))) :
    ∃ x : ℝ, x₀ < x ∧ 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + η * (a + b) * x + η ^ 2 * a * b * (1 - Real.exp (-2 * x))
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hivt : (0 : ℝ) ∈ f '' Icc x₀ R :=
    intermediate_value_Icc hx₀_lt_R.le hf_cont.continuousOn ⟨hneg.le, hpos.le⟩
  obtain ⟨x, hx_mem, hfx⟩ := hivt
  have hx_ne : x ≠ x₀ := by
    rintro rfl
    dsimp [f] at hfx
    linarith
  have hx_gt : x₀ < x := lt_of_le_of_ne hx_mem.1 (Ne.symm hx_ne)
  refine ⟨x, hx_gt, lt_trans hx₀_pos hx_gt, ?_⟩
  have hfx' : x ^ 2 + η * (a + b) * x + η ^ 2 * a * b * (1 - Real.exp (-2 * x)) = 0 := hfx
  rw [delayedPairCharQuasipoly_ofReal, hfx', Complex.ofReal_zero]

private theorem exists_pos_real_root_of_deriv_zero_neg {a b η : ℝ} (hη : 0 < η)
    (hderiv : a + b + 2 * η * a * b < 0) :
    ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 := by
  obtain ⟨x₀, hx₀_pos, hfx₀_neg⟩ := exists_small_pos_neg_of_deriv_zero_neg hη hderiv
  let R : ℝ := max (x₀ + 1) (|η * (a + b)| + |η ^ 2 * a * b| + 1)
  have hx₀_lt_R : x₀ < R := lt_of_lt_of_le (lt_add_one x₀) (le_max_left _ _)
  have hR_pos : 0 < R := lt_trans hx₀_pos hx₀_lt_R
  have hfR_pos : 0 < R ^ 2 + η * (a + b) * R + η ^ 2 * a * b * (1 - Real.exp (-2 * R)) := by
    have hR1 : |η * (a + b)| + |η ^ 2 * a * b| + 1 ≤ R := le_max_right _ _
    have h1 : -(|η * (a + b)| * R) ≤ η * (a + b) * R := by
      have := neg_abs_le (η * (a + b) * R)
      rwa [abs_mul, abs_of_pos hR_pos] at this
    have hexp_pos : 0 < Real.exp (-2 * R) := Real.exp_pos (-2 * R)
    have hexp_le : Real.exp (-2 * R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have habs_exp : |1 - Real.exp (-2 * R)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : -(|η ^ 2 * a * b|) ≤ η ^ 2 * a * b * (1 - Real.exp (-2 * R)) := by
      have hmul : |η ^ 2 * a * b * (1 - Real.exp (-2 * R))| ≤ |η ^ 2 * a * b| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) habs_exp
      exact le_trans (neg_le_neg hmul) (neg_abs_le _)
    have hR_ge1 : 1 ≤ R := by
      have : 0 ≤ |η * (a + b)| + |η ^ 2 * a * b| := by positivity
      linarith
    have hR_le_sq : R ≤ R ^ 2 := by nlinarith
    have hR_prod : |η * (a + b)| * R + |η ^ 2 * a * b| < R ^ 2 := by
      have hmul1 : |η * (a + b)| * R + |η ^ 2 * a * b| * 1 ≤
          (|η * (a + b)| + |η ^ 2 * a * b|) * R := by
        nlinarith [abs_nonneg (η * (a + b)), abs_nonneg (η ^ 2 * a * b)]
      have hmul2 : (|η * (a + b)| + |η ^ 2 * a * b|) * R < R * R :=
        mul_lt_mul_of_pos_right (by linarith) hR_pos
      linarith [sq R]
    linarith
  obtain ⟨x, _, hx_pos, hx_zero⟩ := exists_pos_real_root_of_ivt hx₀_pos hx₀_lt_R hfx₀_neg hfR_pos
  exact ⟨x, hx_pos, hx_zero⟩

/-- When `0 < η`, `0 < a * b`, and `a + b < 0`, both `a < 0` and `b < 0` hold and there exists a
strictly positive real root `x > -η * a > 0` of `delayedPairCharQuasipoly a b η`. -/
theorem exists_pos_real_root_of_mul_pos_add_neg_localized {a b η : ℝ} (hη : 0 < η)
    (hab : 0 < a * b) (hadd : a + b < 0) :
    ∃ x : ℝ, -η * a < x ∧ 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 := by
  have ha_neg : a < 0 := by
    by_contra! ha
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp at hab
    · have hb_pos : 0 < b := pos_of_mul_pos_right hab ha_pos.le
      linarith
  let x₀ : ℝ := -η * a
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; nlinarith
  have hηab_pos : 0 < η ^ 2 * a * b := by
    have : η ^ 2 * a * b = η ^ 2 * (a * b) := by ring
    rw [this]
    exact mul_pos (sq_pos_of_pos hη) hab
  have hfx₀_neg :
      x₀ ^ 2 + η * (a + b) * x₀ + η ^ 2 * a * b * (1 - Real.exp (-2 * x₀)) < 0 := by
    have hpoly : x₀ ^ 2 + η * (a + b) * x₀ + η ^ 2 * a * b = 0 := by
      dsimp [x₀]; ring
    have hexp_pos : 0 < Real.exp (-2 * x₀) := Real.exp_pos (-2 * x₀)
    nlinarith
  let R : ℝ := max (x₀ + 1) (-η * (a + b) + 1)
  have hx₀_lt_R : x₀ < R := lt_of_lt_of_le (lt_add_one x₀) (le_max_left _ _)
  have hR_pos : 0 < R := lt_trans hx₀_pos hx₀_lt_R
  have hfR_pos :
      0 < R ^ 2 + η * (a + b) * R + η ^ 2 * a * b * (1 - Real.exp (-2 * R)) := by
    have h1 : 0 < R + η * (a + b) := by
      have := le_max_right (x₀ + 1) (-η * (a + b) + 1)
      linarith
    have hpoly_pos : 0 < R ^ 2 + η * (a + b) * R := by
      have : R ^ 2 + η * (a + b) * R = R * (R + η * (a + b)) := by ring
      rw [this]
      exact mul_pos hR_pos h1
    have hexp_lt : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  exact exists_pos_real_root_of_ivt hx₀_pos hx₀_lt_R hfx₀_neg hfR_pos

/-- When `0 < η`, `0 < a * b`, and `a + b < 0`, there exists a strictly positive real root
`x > 0` of `delayedPairCharQuasipoly a b η`. -/
theorem exists_pos_real_root_of_mul_pos_add_neg {a b η : ℝ} (hη : 0 < η) (hab : 0 < a * b)
    (hadd : a + b < 0) :
    ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 := by
  obtain ⟨x, _, hx_pos, hx_zero⟩ := exists_pos_real_root_of_mul_pos_add_neg_localized hη hab hadd
  exact ⟨x, hx_pos, hx_zero⟩

/-- When `0 < η`, `a * b < 0`, and `a + b ≤ 0`, there exists a strictly positive real root
`x > 0` of `delayedPairCharQuasipoly a b η`. -/
theorem exists_pos_real_root_of_mul_neg_add_nonpos {a b η : ℝ} (hη : 0 < η) (hab : a * b < 0)
    (hadd : a + b ≤ 0) :
    ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 := by
  have hderiv : a + b + 2 * η * a * b < 0 := by
    have h2 : 2 * η * a * b < 0 := by
      have : 2 * η * a * b = 2 * η * (a * b) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (by linarith) hab
    linarith
  exact exists_pos_real_root_of_deriv_zero_neg hη hderiv

/-- When `0 < η`, `a * b < 0`, `0 < a + b`, and `a + b + 2 * η * a * b < 0`, there exists a
strictly positive real root `x > 0` of `delayedPairCharQuasipoly a b η`. -/
theorem exists_pos_real_root_of_mul_neg_add_pos_crit_neg {a b η : ℝ} (hη : 0 < η)
    (hab : a * b < 0) (hadd : 0 < a + b) (hcrit : a + b + 2 * η * a * b < 0) :
    ∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly a b η (x : ℂ) = 0 := by
  obtain ⟨x₀, hx₀_pos, hfx₀_neg⟩ := exists_small_pos_neg_of_deriv_zero_neg hη hcrit
  let R : ℝ := max (x₀ + 1) (-(η ^ 2 * a * b) + 1)
  have hx₀_lt_R : x₀ < R := lt_of_lt_of_le (lt_add_one x₀) (le_max_left _ _)
  have hR_pos : 0 < R := lt_trans hx₀_pos hx₀_lt_R
  have hfR_pos :
      0 < R ^ 2 + η * (a + b) * R + η ^ 2 * a * b * (1 - Real.exp (-2 * R)) := by
    have hηab_neg : η ^ 2 * a * b < 0 := by
      have : η ^ 2 * a * b = η ^ 2 * (a * b) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hη) hab
    have hR1 : -(η ^ 2 * a * b) + 1 ≤ R := le_max_right _ _
    have hR_gt1 : 1 < R := by linarith
    have hR_sq : -(η ^ 2 * a * b) < R ^ 2 := by nlinarith
    have hlin_pos : 0 < η * (a + b) * R := mul_pos (mul_pos hη hadd) hR_pos
    have hexp_lt : 1 - Real.exp (-2 * R) < 1 := by linarith [Real.exp_pos (-2 * R)]
    have hexp_bound : η ^ 2 * a * b < η ^ 2 * a * b * (1 - Real.exp (-2 * R)) := by
      nlinarith
    linarith
  obtain ⟨x, _, hx_pos, hx_zero⟩ := exists_pos_real_root_of_ivt hx₀_pos hx₀_lt_R hfx₀_neg hfR_pos
  exact ⟨x, hx_pos, hx_zero⟩

/-! ### Left-half-plane spectral bounds (`0 ≤ η`) -/

/-- When `0 ≤ η`, `0 < a * b`, and `0 < a + b`, every root `z` of
`delayedPairCharQuasipoly a b η` satisfies `z.re ≤ 0`. -/
theorem re_le_zero_of_mul_pos_add_pos {a b η : ℝ} (hη : 0 ≤ η) (hab : 0 < a * b)
    (hadd : 0 < a + b) {z : ℂ} (hz : delayedPairCharQuasipoly a b η z = 0) :
    z.re ≤ 0 := by
  have ha_pos : 0 < a := by
    by_contra! ha
    rcases eq_or_lt_of_le ha with rfl | ha_neg
    · simp at hab
    · have hb_neg : b < 0 := neg_of_mul_pos_right hab ha_neg.le
      linarith
  have hb_pos : 0 < b := pos_of_mul_pos_right hab ha_pos.le
  by_contra! hx_pos
  have hsub : (z + (η : ℂ) * (a : ℂ)) * (z + (η : ℂ) * (b : ℂ)) =
      ((η ^ 2 * a * b : ℝ) : ℂ) * Complex.exp (-2 * z) := by
    rw [delayedPairCharQuasipoly_eq_sub] at hz
    have h0 := sub_eq_zero.mp hz
    push_cast
    simpa [mul_assoc] using h0
  have hnormSq := congrArg Complex.normSq hsub
  simp only [map_mul, Complex.normSq_ofReal] at hnormSq
  have hreA : (z + (η : ℂ) * (a : ℂ)).re = z.re + η * a := by simp
  have himA : (z + (η : ℂ) * (a : ℂ)).im = z.im := by simp
  have hreB : (z + (η : ℂ) * (b : ℂ)).re = z.re + η * b := by simp
  have himB : (z + (η : ℂ) * (b : ℂ)).im = z.im := by simp
  have hnsA : η ^ 2 * a ^ 2 < Complex.normSq (z + (η : ℂ) * (a : ℂ)) := by
    rw [Complex.normSq_apply, hreA, himA, ← sq, ← sq]
    nlinarith [mul_nonneg hη ha_pos.le, sq_nonneg z.im]
  have hnsB : η ^ 2 * b ^ 2 < Complex.normSq (z + (η : ℂ) * (b : ℂ)) := by
    rw [Complex.normSq_apply, hreB, himB, ← sq, ← sq]
    nlinarith [mul_nonneg hη hb_pos.le, sq_nonneg z.im]
  have hlhs : η ^ 4 * a ^ 2 * b ^ 2 <
      Complex.normSq (z + (η : ℂ) * (a : ℂ)) * Complex.normSq (z + (η : ℂ) * (b : ℂ)) := by
    have hmul := mul_lt_mul'' hnsA hnsB (by positivity) (by positivity)
    linarith
  have hexp_ns : Complex.normSq (Complex.exp (-2 * z)) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    have hre_exp : (-2 * z).re = -2 * z.re := by simp
    rw [hre_exp]
    have hexp_le1 : Real.exp (-2 * z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-2 * z.re)]
  have hrhs : (η ^ 2 * a * b) * (η ^ 2 * a * b) * Complex.normSq (Complex.exp (-2 * z)) ≤
      η ^ 4 * a ^ 2 * b ^ 2 := by
    have hnonneg : 0 ≤ (η ^ 2 * a * b) * (η ^ 2 * a * b) := by positivity
    calc
      (η ^ 2 * a * b) * (η ^ 2 * a * b) * Complex.normSq (Complex.exp (-2 * z))
        ≤ (η ^ 2 * a * b) * (η ^ 2 * a * b) * 1 := mul_le_mul_of_nonneg_left hexp_ns hnonneg
      _ = η ^ 4 * a ^ 2 * b ^ 2 := by ring
  linarith

/-- When `0 ≤ η`, `a * b < 0`, and `0 ≤ a + b + 2 * η * a * b`, every root `z` of
`delayedPairCharQuasipoly a b η` satisfies `z.re ≤ 0`. -/
theorem re_le_zero_of_mul_neg_add_pos_crit_nonneg {a b η : ℝ} (hη : 0 ≤ η) (hab : a * b < 0)
    (hcrit : 0 ≤ a + b + 2 * η * a * b)
    {z : ℂ} (hz : delayedPairCharQuasipoly a b η z = 0) :
    z.re ≤ 0 := by
  by_contra! hx_pos
  have hη2ab_nonpos : η ^ 2 * a * b ≤ 0 := by
    have : η ^ 2 * a * b = η ^ 2 * (a * b) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg η) hab.le
  by_cases hy : z.im = 0
  · have hre := congrArg Complex.re hz
    rw [delayedPairCharQuasipoly_re, Complex.zero_re, hy] at hre
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
      Real.cos_zero, mul_one] at hre
    have hexp_le : 1 - Real.exp (-2 * z.re) ≤ 2 * z.re := by
      linarith [Real.add_one_le_exp (-2 * z.re)]
    have hmul_le : 2 * η ^ 2 * a * b * z.re ≤ η ^ 2 * a * b * (1 - Real.exp (-2 * z.re)) := by
      nlinarith
    have hcrit_term : 0 ≤ η * (a + b + 2 * η * a * b) * z.re :=
      mul_nonneg (mul_nonneg hη hcrit) hx_pos.le
    have hpos : 0 < z.re ^ 2 + η * (a + b + 2 * η * a * b) * z.re := by
      nlinarith [sq_pos_of_pos hx_pos]
    linarith
  · have him := congrArg Complex.im hz
    rw [delayedPairCharQuasipoly_im, Complex.zero_im] at him
    have hymul := congrArg (fun t : ℝ ↦ z.im * t) him
    simp only [mul_zero] at hymul
    have hsin_le : z.im * Real.sin (2 * z.im) ≤ 2 * z.im ^ 2 := by
      have habs : |Real.sin (2 * z.im)| ≤ |2 * z.im| := by
        simpa using Real.abs_sin_sub_sin_le (2 * z.im) 0
      calc
        z.im * Real.sin (2 * z.im)
          ≤ |z.im * Real.sin (2 * z.im)| := le_abs_self _
        _ = |z.im| * |Real.sin (2 * z.im)| := abs_mul _ _
        _ ≤ |z.im| * |2 * z.im| := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |2 * z.im ^ 2| := by rw [← abs_mul]; congr 1; ring
        _ = 2 * z.im ^ 2 := abs_of_nonneg (by positivity)
    have hexp_pos : 0 < Real.exp (-2 * z.re) := Real.exp_pos (-2 * z.re)
    have hexp_le : Real.exp (-2 * z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hstep1 : 2 * η ^ 2 * a * b * Real.exp (-2 * z.re) * z.im ^ 2 ≤
        η ^ 2 * a * b * Real.exp (-2 * z.re) * (z.im * Real.sin (2 * z.im)) := by
      have hcoef : η ^ 2 * a * b * Real.exp (-2 * z.re) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hη2ab_nonpos hexp_pos.le
      nlinarith
    have hstep2 : 2 * η ^ 2 * a * b * z.im ^ 2 ≤
        2 * η ^ 2 * a * b * Real.exp (-2 * z.re) * z.im ^ 2 := by
      have hcoef : 2 * η ^ 2 * a * b * z.im ^ 2 ≤ 0 := by nlinarith [sq_nonneg z.im]
      nlinarith
    have hy_sq_pos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hy
    have hcrit_term : 0 ≤ η * (a + b + 2 * η * a * b) * z.im ^ 2 :=
      mul_nonneg (mul_nonneg hη hcrit) hy_sq_pos.le
    have hpos : 0 < 2 * z.re * z.im ^ 2 + η * (a + b + 2 * η * a * b) * z.im ^ 2 := by
      nlinarith [mul_pos hx_pos hy_sq_pos]
    linarith


end Dynamics

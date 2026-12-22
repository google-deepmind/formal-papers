/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ComplexQuadratic
public import PaperLib.Analysis.ODE.ComplexRouthHurwitz

import Mathlib.Tactic

/-!
# Quartic Complex Routh–Hurwitz Stability Criterion

This module establishes the generalized Hastir–Muolo Routh–Hurwitz stability criterion for monic
degree-`4` complex-coefficient polynomials
`P(z) = z^4 + (a₁ + i b₁) z^3 + (a₂ + i b₂) z^2 + (a₃ + i b₃) z + (a₄ + i b₄)`
(`a_j, b_j : ℝ`), characterizing when every complex root `z` satisfies `z.re < 0` in Lean with
standard axioms via the Bilharz–Frank theory in `PaperLib.Analysis.ODE.ComplexRouthHurwitz`:

1. **Monic complex quartic polynomial (`Polynomial.complexQuartic`)**: evaluation, nonvanishing,
   monicity, degree `4`, identification with `Polynomial.complexPoly 4`, and the `z = i μ` rotation
   identity `Polynomial.complexQuartic_eval_I_mul`.
2. **Generalized Hastir–Muolo Routh–Hurwitz table**: recursive polynomial invariants
   `rhA11`, `rhB11`, `rhA21`, `rhB31`, `rhA41`, `rhA22`, `rhB32`, `rhA42`, `rhB22`, `rhA32`,
   `rhB42`, `rhA33`, `rhB43`, `rhB33`, `rhA43`, `rhA44` over any commutative ring `R`, together
   with `*_def` lemmas, explicit `b₁ = 0` identities, and `b₁ = b₂ = b₃ = b₄ = 0` specializations.
3. **Quartic complex Routh–Hurwitz equivalence**: iterated Frank reduction connecting the four
   even-order Bilharz minors `(-1)^k * Δ_{2k}` (`1 ≤ k ≤ 4`) to `rhA11`, `rhA22`, `rhA33`, and
   `rhA44`, yielding `Polynomial.forall_re_neg_of_complexQuartic_iff`,
   `Polynomial.isComplexHurwitz_complexQuartic_iff`,
   `Polynomial.forall_re_neg_of_complexQuartic_eval_iff`,
   `Polynomial.forall_re_neg_of_complexQuartic_b1_zero_iff`, and recovery of the classical real
   quartic Routh–Hurwitz criterion `Polynomial.forall_re_neg_of_complexQuartic_real_iff`.
4. **Non-vacuity and sharpness witnesses**: real and genuinely complex positive Hurwitz witnesses,
   plus four negative witnesses isolating each inequality `rhA11 > 0`, `rhA22 > 0`, `rhA33 > 0`,
   and `rhA44 > 0`.

## Main declarations

* Quartic API: `Polynomial.complexQuartic`, `Polynomial.complexQuartic_def`,
  `Polynomial.eval_complexQuartic`, `Polynomial.complexQuartic_eq_complexPoly`,
  `Polynomial.complexQuartic_ne_zero`, `Polynomial.natDegree_complexQuartic`,
  `Polynomial.complexQuartic_monic`, `Polynomial.isRoot_complexQuartic_iff`,
  `Polynomial.complexQuartic_eval_I_mul`.
* Hastir–Muolo table: `Polynomial.rhA11`, `Polynomial.rhB11`, `Polynomial.rhA21`,
  `Polynomial.rhB31`, `Polynomial.rhA41`, `Polynomial.rhA22`, `Polynomial.rhB32`,
  `Polynomial.rhA42`, `Polynomial.rhB22`, `Polynomial.rhA32`, `Polynomial.rhB42`,
  `Polynomial.rhA33`, `Polynomial.rhB43`, `Polynomial.rhB33`, `Polynomial.rhA43`,
  `Polynomial.rhA44`, together with `*_def`, `*_b1_zero`, and `*_real` lemmas.
* Main criteria: `Polynomial.forall_re_neg_of_complexQuartic_iff`,
  `Polynomial.isComplexHurwitz_complexQuartic_iff`,
  `Polynomial.forall_re_neg_of_complexQuartic_eval_iff`,
  `Polynomial.forall_re_neg_of_complexQuartic_b1_zero_iff`,
  `Polynomial.forall_re_neg_of_complexQuartic_real_iff`.
* Witnesses: `Polynomial.exists_complexQuartic_positive_witnesses`,
  `Polynomial.exists_complexQuartic_sharpness_witnesses`.

## References

* Riccardo Muolo, Anthony Hastir, Hiroya Nakao, *Stabilization of hyperbolic reaction-diffusion
  systems on directed networks through the generalized Routh-Hurwitz criterion for complex
  polynomials*, arXiv:2404.16252 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### 1. Monic Complex Quartic Polynomial -/

section ComplexQuartic

/-- Monic complex-coefficient quartic polynomial
`X^4 + (a₁ + i b₁) X^3 + (a₂ + i b₂) X^2 + (a₃ + i b₃) X + (a₄ + i b₄)`. -/
noncomputable def complexQuartic (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℂ[X] :=
  X ^ 4 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X ^ 3 +
    C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * X ^ 2 +
    C ((a₃ : ℂ) + Complex.I * (b₃ : ℂ)) * X +
    C ((a₄ : ℂ) + Complex.I * (b₄ : ℂ))

/-- Definitional unfolding of `Polynomial.complexQuartic`. -/
theorem complexQuartic_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      X ^ 4 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X ^ 3 +
        C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * X ^ 2 +
        C ((a₃ : ℂ) + Complex.I * (b₃ : ℂ)) * X +
        C ((a₄ : ℂ) + Complex.I * (b₄ : ℂ)) := rfl

/-- Evaluation of `Polynomial.complexQuartic` at `z : ℂ`. -/
@[simp, grind =]
theorem eval_complexQuartic (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) (z : ℂ) :
    (complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄).eval z =
      z ^ 4 + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * z ^ 3 +
        ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * z ^ 2 +
        ((a₃ : ℂ) + Complex.I * (b₃ : ℂ)) * z +
        ((a₄ : ℂ) + Complex.I * (b₄ : ℂ)) := by
  simp only [complexQuartic_def, eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Identification of `Polynomial.complexQuartic` with `Polynomial.complexPoly 4`. -/
theorem complexQuartic_eq_complexPoly (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      complexPoly 4 (fun | 0 => 1 | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => a₄)
        (fun | 0 => 0 | 1 => b₁ | 2 => b₂ | 3 => b₃ | _ => b₄) := by
  rw [complexQuartic_def, complexPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_assoc]

/-- Every `Polynomial.complexQuartic` polynomial is nonzero. -/
theorem complexQuartic_ne_zero (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0 := by
  rw [complexQuartic_eq_complexPoly]
  exact complexPoly_ne_zero_of_ne_zero (by simp)

/-- Every `Polynomial.complexQuartic` polynomial has `natDegree = 4`. -/
@[simp, grind =]
theorem natDegree_complexQuartic (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    (complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄).natDegree = 4 := by
  rw [complexQuartic_eq_complexPoly]
  exact natDegree_complexPoly_eq_of_ne_zero (by simp)

/-- Every `Polynomial.complexQuartic` polynomial is monic. -/
theorem complexQuartic_monic (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    (complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄).Monic := by
  rw [complexQuartic_eq_complexPoly]
  exact complexPoly_monic rfl rfl

/-- Root characterization for `Polynomial.complexQuartic`. -/
theorem isRoot_complexQuartic_iff (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) (z : ℂ) :
    (complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄).IsRoot z ↔
      z ^ 4 + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * z ^ 3 +
        ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * z ^ 2 +
        ((a₃ : ℂ) + Complex.I * (b₃ : ℂ)) * z +
        ((a₄ : ℂ) + Complex.I * (b₄ : ℂ)) = 0 := by
  simp only [IsRoot.def, eval_complexQuartic]

/-- Rotation identity under `z = i μ` mapping `complexQuartic` to `complexPoly 4`. -/
theorem complexQuartic_eval_I_mul (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) (μ : ℂ) :
    (complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄).eval (Complex.I * μ) =
      (complexPoly 4 (fun | 0 => 1 | 1 => b₁ | 2 => -a₂ | 3 => -b₃ | _ => a₄)
        (fun | 0 => 0 | 1 => -a₁ | 2 => -b₂ | 3 => a₃ | _ => b₄)).eval μ := by
  rw [eval_complexQuartic, eval_complexPoly, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; ring
  simp only [Nat.reduceSub, pow_zero, pow_one, mul_one, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.ofReal_neg]
  rw [mul_pow, mul_pow, mul_pow, hI4, hI3, hI2]
  ring_nf
  simp only [Complex.I_sq]
  ring

end ComplexQuartic

/-! ### 2. Generalized Hastir–Muolo Routh–Hurwitz Table -/

section RouthHurwitzTable

/-- Row 1 real pivot `a₁₁ = a₁` in the generalized Hastir–Muolo Routh–Hurwitz table. -/
def rhA11 {R : Type*} (a₁ _b₁ _a₂ _b₂ _a₃ _b₃ _a₄ _b₄ : R) : R := a₁

/-- Definitional unfolding of `Polynomial.rhA11`. -/
theorem rhA11_def {R : Type*} (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ = a₁ := rfl

variable {R : Type*} [CommRing R]

/-- Row 2 imaginary entry `b₁₁ = a₁ b₁ - b₂` in the generalized Routh–Hurwitz table. -/
def rhB11 (a₁ b₁ _a₂ b₂ _a₃ _b₃ _a₄ _b₄ : R) : R := a₁ * b₁ - b₂

/-- Row 2 real entry `a₂₁ = a₁ a₂ - a₃` in the generalized Routh–Hurwitz table. -/
def rhA21 (a₁ _b₁ a₂ _b₂ a₃ _b₃ _a₄ _b₄ : R) : R := a₁ * a₂ - a₃

/-- Row 2 imaginary entry `b₃₁ = a₁ b₃ - b₄` in the generalized Routh–Hurwitz table. -/
def rhB31 (a₁ _b₁ _a₂ _b₂ _a₃ b₃ _a₄ b₄ : R) : R := a₁ * b₃ - b₄

/-- Row 2 real entry `a₄₁ = a₁ a₄` in the generalized Routh–Hurwitz table. -/
def rhA41 (a₁ _b₁ _a₂ _b₂ _a₃ _b₃ a₄ _b₄ : R) : R := a₁ * a₄

/-- Row 3 real pivot `a₂₂ = a₁ a₂₁ + b₁₁ b₂` in the generalized Routh–Hurwitz table. -/
def rhA22 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  a₁ * rhA21 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ + rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * b₂

/-- Row 3 imaginary entry `b₃₂ = a₁ b₃₁ - b₁₁ a₃` in the generalized Routh–Hurwitz table. -/
def rhB32 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  a₁ * rhB31 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ - rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * a₃

/-- Row 3 real entry `a₄₂ = a₁ a₄₁ + b₁₁ b₄` in the generalized Routh–Hurwitz table. -/
def rhA42 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  a₁ * rhA41 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ + rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * b₄

/-- Row 4 imaginary entry `b₂₂ = a₂₂ b₂ - a₁ b₃₂` in the generalized Routh–Hurwitz table. -/
def rhB22 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * b₂ - a₁ * rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄

/-- Row 4 real entry `a₃₂ = a₂₂ a₃ - a₁ a₄₂` in the generalized Routh–Hurwitz table. -/
def rhA32 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * a₃ - a₁ * rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄

/-- Row 4 imaginary entry `b₄₂ = a₂₂ b₄` in the generalized Routh–Hurwitz table. -/
def rhB42 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * b₄

/-- Row 5 real pivot `a₃₃ = a₂₂ a₃₂ + b₂₂ b₃₂` in the generalized Routh–Hurwitz table. -/
def rhA33 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ +
    rhB22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄

/-- Row 5 imaginary entry `b₄₃ = a₂₂ b₄₂ - b₂₂ a₄₂` in the generalized Routh–Hurwitz table. -/
def rhB43 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ -
    rhB22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄

/-- Row 6 imaginary entry `b₃₃ = a₃₃ b₃₂ - a₂₂ b₄₃` in the generalized Routh–Hurwitz table. -/
def rhB33 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ -
    rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄

/-- Row 6 real entry `a₄₃ = a₃₃ a₄₂` in the generalized Routh–Hurwitz table. -/
def rhA43 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄

/-- Row 7 real pivot `a₄₄ = a₃₃ a₄₃ + b₃₃ b₄₃` in the generalized Routh–Hurwitz table. -/
def rhA44 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) : R :=
  rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ +
    rhB33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄

theorem rhB11_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ = a₁ * b₁ - b₂ := rfl

theorem rhA21_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA21 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ = a₁ * a₂ - a₃ := rfl

theorem rhB31_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhB31 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ = a₁ * b₃ - b₄ := rfl

theorem rhA41_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA41 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ = a₁ * a₄ := rfl

theorem rhA22_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      a₁ * rhA21 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ + rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * b₂ := rfl

theorem rhB32_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      a₁ * rhB31 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ - rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * a₃ := rfl

theorem rhA42_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      a₁ * rhA41 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ + rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * b₄ := rfl

theorem rhB22_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhB22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * b₂ - a₁ * rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := rfl

theorem rhA32_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * a₃ - a₁ * rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := rfl

theorem rhB42_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhB42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ = rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * b₄ := rfl

theorem rhA33_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ +
        rhB22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := rfl

theorem rhB43_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhB43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ -
        rhB22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := rfl

theorem rhB33_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhB33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ -
        rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := rfl

theorem rhA43_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := rfl

theorem rhA44_def (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ +
        rhB33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := rfl

/-- Explicit `b₁ = 0` formula for `rhA22`. -/
theorem rhA22_b1_zero (a₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA22 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄ = a₁ * (a₁ * a₂ - a₃) - b₂ ^ 2 := by
  rw [rhA22_def, rhA21_def, rhB11_def]; ring

/-- Explicit `b₁ = 0` formula for `rhB32`. -/
theorem rhB32_b1_zero (a₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhB32 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄ = a₁ * (a₁ * b₃ - b₄) + a₃ * b₂ := by
  rw [rhB32_def, rhB31_def, rhB11_def]; ring

private theorem rhA42_b1_zero (a₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    rhA42 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄ = a₁ ^ 2 * a₄ - b₂ * b₄ := by
  rw [rhA42_def, rhA41_def, rhB11_def]; ring

/-- Explicit `b₁ = 0` formula for `rhA33`. -/
theorem rhA33_b1_zero (a₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    let α := rhA22 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄
    let β := rhB32 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄
    rhA33 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄ =
      α * (a₃ * α - a₁ ^ 3 * a₄ + a₁ * b₂ * b₄) + (α * b₂ - a₁ * β) * β := by
  dsimp only
  rw [rhA33_def, rhA32_def, rhB22_def, rhA42_b1_zero]
  ring

/-- Explicit `b₁ = 0` formula for `rhB43`. -/
theorem rhB43_b1_zero (a₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    let α := rhA22 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄
    let β := rhB32 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄
    rhB43 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄ =
      α ^ 2 * b₄ - (a₁ ^ 2 * a₄ - b₂ * b₄) * (α * b₂ - a₁ * β) := by
  dsimp only
  rw [rhB43_def, rhB42_def, rhB22_def, rhA42_b1_zero]
  ring

/-- Explicit `b₁ = 0` formula for `rhA44`. -/
theorem rhA44_b1_zero (a₁ a₂ b₂ a₃ b₃ a₄ b₄ : R) :
    let α := rhA22 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄
    let β := rhB32 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄
    let γ := rhA33 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄
    let η := rhB43 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄
    rhA44 a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄ =
      (γ * β - α * η) * η + (a₁ ^ 2 * a₄ - b₂ * b₄) * γ ^ 2 := by
  dsimp only
  rw [rhA44_def, rhA43_def, rhB33_def, rhA42_b1_zero]
  ring

/-- Real specialization (`b_j = 0`) of `rhA11`. -/
@[simp] theorem rhA11_real (a₁ a₂ a₃ a₄ : R) :
    rhA11 a₁ 0 a₂ 0 a₃ 0 a₄ 0 = a₁ := rfl

/-- Real specialization (`b_j = 0`) of `rhA21`. -/
@[simp] theorem rhA21_real (a₁ a₂ a₃ a₄ : R) :
    rhA21 a₁ 0 a₂ 0 a₃ 0 a₄ 0 = a₁ * a₂ - a₃ := rfl

/-- Real specialization (`b_j = 0`) of `rhA41`. -/
@[simp] theorem rhA41_real (a₁ a₂ a₃ a₄ : R) :
    rhA41 a₁ 0 a₂ 0 a₃ 0 a₄ 0 = a₁ * a₄ := rfl

/-- Real specialization (`b_j = 0`) of `rhA22`. -/
@[simp] theorem rhA22_real (a₁ a₂ a₃ a₄ : R) :
    rhA22 a₁ 0 a₂ 0 a₃ 0 a₄ 0 = a₁ * (a₁ * a₂ - a₃) := by
  rw [rhA22_b1_zero]; ring

/-- Real specialization (`b_j = 0`) of `rhA42`. -/
@[simp] theorem rhA42_real (a₁ a₂ a₃ a₄ : R) :
    rhA42 a₁ 0 a₂ 0 a₃ 0 a₄ 0 = a₁ ^ 2 * a₄ := by
  rw [rhA42_b1_zero]; ring

/-- Real specialization (`b_j = 0`) of `rhA32`. -/
@[simp] theorem rhA32_real (a₁ a₂ a₃ a₄ : R) :
    rhA32 a₁ 0 a₂ 0 a₃ 0 a₄ 0 = a₁ * ((a₁ * a₂ - a₃) * a₃ - a₁ ^ 2 * a₄) := by
  rw [rhA32_def, rhA22_real, rhA42_real]; ring

/-- Real specialization (`b_j = 0`) of `rhA33`. -/
@[simp] theorem rhA33_real (a₁ a₂ a₃ a₄ : R) :
    rhA33 a₁ 0 a₂ 0 a₃ 0 a₄ 0 =
      a₁ ^ 2 * (a₁ * a₂ - a₃) * (a₃ * (a₁ * a₂ - a₃) - a₁ ^ 2 * a₄) := by
  rw [rhA33_b1_zero, rhA22_real, rhB32_b1_zero]; ring

/-- Real specialization (`b_j = 0`) of `rhA43`. -/
@[simp] theorem rhA43_real (a₁ a₂ a₃ a₄ : R) :
    rhA43 a₁ 0 a₂ 0 a₃ 0 a₄ 0 = rhA33 a₁ 0 a₂ 0 a₃ 0 a₄ 0 * (a₁ ^ 2 * a₄) := by
  rw [rhA43_def, rhA42_real]

/-- Real specialization (`b_j = 0`) of `rhA44`. -/
@[simp] theorem rhA44_real (a₁ a₂ a₃ a₄ : R) :
    rhA44 a₁ 0 a₂ 0 a₃ 0 a₄ 0 = (rhA33 a₁ 0 a₂ 0 a₃ 0 a₄ 0) ^ 2 * (a₁ ^ 2 * a₄) := by
  rw [rhA44_b1_zero, rhB43_b1_zero, rhB32_b1_zero]; ring

end RouthHurwitzTable

/-! ### 3. Iterated Frank Reduction and Quartic Complex Routh–Hurwitz Theorem -/

section QuarticFrankReduction

section AlgebraicIdentities

variable {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : R)

private lemma rh_id_a44_factor :
    rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ *
        (rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ *
          (rhA32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ +
            rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)) -
      rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 =
      rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := by
  rw [rhA44_def, rhA43_def, rhB33_def, rhA33_def, rhB43_def]; ring

end AlgebraicIdentities

private noncomputable def quarticRotC (b₁ a₂ b₃ a₄ : ℝ) : ℕ → ℝ
  | 0 => 1 | 1 => b₁ | 2 => -a₂ | 3 => -b₃ | _ => a₄

private noncomputable def quarticRotD (a₁ b₂ a₃ b₄ : ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => -a₁ | 2 => -b₂ | 3 => a₃ | _ => b₄

private noncomputable def frankOneC (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℕ → ℝ :=
  fun j ↦ quarticRotC b₁ a₂ b₃ a₄ (j + 1) -
    (quarticRotD a₁ b₂ a₃ b₄ 1)⁻¹ * (if j + 2 ≤ 4 then quarticRotD a₁ b₂ a₃ b₄ (j + 2) else 0)

private noncomputable def frankOneD (a₁ b₂ a₃ b₄ : ℝ) : ℕ → ℝ :=
  fun j ↦ quarticRotD a₁ b₂ a₃ b₄ (j + 1)

private noncomputable def frankNormOne (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℝ :=
  (rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) ^ 2 + a₁ ^ 2

private noncomputable def frankOneMonicC (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℕ → ℝ :=
  let N₁ := frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
  let r₁ := (rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) / N₁
  let s₁ := a₁ / N₁
  fun j ↦ r₁ * frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ j - s₁ * frankOneD a₁ b₂ a₃ b₄ j

private noncomputable def frankOneMonicD (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℕ → ℝ :=
  let N₁ := frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
  let r₁ := (rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) / N₁
  let s₁ := a₁ / N₁
  fun j ↦ s₁ * frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ j + r₁ * frankOneD a₁ b₂ a₃ b₄ j

private noncomputable def frankTwoC (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℕ → ℝ :=
  fun j ↦ frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ (j + 1) -
    (frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1)⁻¹ *
      (if j + 2 ≤ 3 then frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ (j + 2) else 0)

private noncomputable def frankTwoD (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℕ → ℝ :=
  fun j ↦ frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ (j + 1)

private noncomputable def frankNormTwo (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℝ :=
  frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2 + frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2

private noncomputable def frankTwoMonicC (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℕ → ℝ :=
  let N₂ := frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
  let r₂ := frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / N₂
  let s₂ := -frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / N₂
  fun j ↦ r₂ * frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ j -
    s₂ * frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ j

private noncomputable def frankTwoMonicD (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℕ → ℝ :=
  let N₂ := frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
  let r₂ := frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / N₂
  let s₂ := -frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / N₂
  fun j ↦ s₂ * frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ j +
    r₂ * frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ j

private lemma frankNormOne_pos {a₁ : ℝ} (ha1 : a₁ ≠ 0) (b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    0 < frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := by
  dsimp only [frankNormOne]; positivity

private lemma frankOneC_vals {a₁ : ℝ} (ha1 : a₁ ≠ 0) (b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 = rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁ ∧
    frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 = -rhA21 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁ ∧
    frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 = -rhB31 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁ ∧
    frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 3 = rhA41 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁ := by
  simp only [frankOneC, quarticRotC, quarticRotD, rhB11_def, rhA21_def, rhB31_def, rhA41_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num; field_simp [ha1]
  · norm_num; field_simp [ha1]; ring
  · norm_num; field_simp [ha1]; ring
  · norm_num; field_simp [ha1]

private lemma frankOneD_vals (a₁ b₂ a₃ b₄ : ℝ) :
    frankOneD a₁ b₂ a₃ b₄ 0 = -a₁ ∧
    frankOneD a₁ b₂ a₃ b₄ 1 = -b₂ ∧
    frankOneD a₁ b₂ a₃ b₄ 2 = a₃ ∧
    frankOneD a₁ b₂ a₃ b₄ 3 = b₄ :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma frankOneMonic_zero {a₁ : ℝ} (ha1 : a₁ ≠ 0) (b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 = 1 ∧
    frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 = 0 := by
  have hN1 := (frankNormOne_pos ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄).ne'
  obtain ⟨hc0, _⟩ := frankOneC_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  obtain ⟨hd0, _⟩ := frankOneD_vals a₁ b₂ a₃ b₄
  dsimp only [frankOneMonicC, frankOneMonicD]
  rw [hc0, hd0]
  have hN1eq : frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      (rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) ^ 2 + a₁ ^ 2 := rfl
  constructor
  · rw [hN1eq]; field_simp [ha1, hN1]; ring
  · field_simp [hN1]; ring

private lemma frankOneMonic_vals {a₁ : ℝ} (ha1 : a₁ ≠ 0) (b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    let N₁ := frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
    frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 = -rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ * N₁) ∧
    frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 = -rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ * N₁) ∧
    frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 3 = rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ * N₁) ∧
    frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 =
      (-rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA21 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ +
        a₁ ^ 3 * b₂) / (a₁ ^ 2 * N₁) ∧
    frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 =
      (-rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB31 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ -
        a₁ ^ 3 * a₃) / (a₁ ^ 2 * N₁) ∧
    frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 3 =
      (rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA41 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ -
        a₁ ^ 3 * b₄) / (a₁ ^ 2 * N₁) := by
  have hN1 := (frankNormOne_pos ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄).ne'
  obtain ⟨_, hc1, hc2, hc3⟩ := frankOneC_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  obtain ⟨_, hd1, hd2, hd3⟩ := frankOneD_vals a₁ b₂ a₃ b₄
  dsimp only [frankOneMonicC, frankOneMonicD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc1, hd1, rhA22_def]; field_simp [ha1, hN1]; ring
  · rw [hc2, hd2, rhB32_def]; field_simp [ha1, hN1]; ring
  · rw [hc3, hd3, rhA42_def]; field_simp [ha1, hN1]
  · rw [hc1, hd1]; field_simp [ha1, hN1]; ring
  · rw [hc2, hd2]; field_simp [ha1, hN1]
  · rw [hc3, hd3]; field_simp [ha1, hN1]

private lemma frankPhaseOne_sq_sum {a₁ : ℝ} (ha1 : a₁ ≠ 0) (b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    let N₁ := frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
    ((rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) / N₁) ^ 2 + (a₁ / N₁) ^ 2 = N₁⁻¹ := by
  dsimp only
  have hN1 := (frankNormOne_pos ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄).ne'
  have hN1eq : frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      (rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) ^ 2 + a₁ ^ 2 := rfl
  calc ((rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) / frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) ^ 2 +
        (a₁ / frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) ^ 2
      = ((rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) ^ 2 + a₁ ^ 2) /
          frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 := by ring
    _ = frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 := by
        rw [← hN1eq]
    _ = (frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)⁻¹ := by field_simp [hN1]

private lemma bilharzMinor_quartic_one (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    (-1 : ℝ) ^ 1 * bilharzMinor 4 (quarticRotC b₁ a₂ b₃ a₄) (quarticRotD a₁ b₂ a₃ b₄) 1 =
      rhA11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := by
  rw [pow_one, bilharzMinor_one_monic (by decide) rfl rfl]
  simp [quarticRotD, rhA11_def]

private lemma bilharzMinor_quartic_two {a₁ : ℝ} (ha1 : a₁ ≠ 0) (b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    (-1 : ℝ) ^ 2 * bilharzMinor 4 (quarticRotC b₁ a₂ b₃ a₄) (quarticRotD a₁ b₂ a₃ b₄) 2 =
      rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := by
  have hd1 : quarticRotD a₁ b₂ a₃ b₄ 1 ≠ 0 := by simp [quarticRotD, ha1]
  have hstep := neg_one_pow_mul_bilharzMinor_succ_monic 3 1
    (a := quarticRotC b₁ a₂ b₃ a₄) (b := quarticRotD a₁ b₂ a₃ b₄) rfl rfl hd1
  change (-1 : ℝ) ^ 2 * bilharzMinor 4 _ _ 2 =
    (-quarticRotD a₁ b₂ a₃ b₄ 1) *
      ((-1 : ℝ) ^ 1 * bilharzMinor 3 (frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
        (frankOneD a₁ b₂ a₃ b₄) 1) at hstep
  have hphase := bilharzMinor_phase_mul 3
    ((rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) / frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (a₁ / frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) (frankOneD a₁ b₂ a₃ b₄) 1
  change (-1 : ℝ) ^ 1 * bilharzMinor 3 (frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 1 = _ at hphase
  rw [frankPhaseOne_sq_sum ha1, pow_one, pow_one] at hphase
  obtain ⟨h0c, h0d⟩ := frankOneMonic_zero ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  obtain ⟨hd1m, _⟩ := frankOneMonic_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  have hN1 := (frankNormOne_pos ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄).ne'
  rw [bilharzMinor_one_monic (by decide) h0c h0d, hd1m] at hphase
  have h1 : (-1 : ℝ) ^ 1 * bilharzMinor 3 (frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneD a₁ b₂ a₃ b₄) 1 = rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁ := by
    field_simp [ha1, hN1] at hphase ⊢; linarith
  rw [hstep, h1]; simp only [quarticRotD]; field_simp [ha1]

private lemma frankTwoD_vals {a₁ : ℝ} (ha1 : a₁ ≠ 0) (b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    let N₁ := frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
    frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 = -rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ * N₁) ∧
    frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 = -rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ * N₁) ∧
    frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 = rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ * N₁) := by
  obtain ⟨hd1, hd2, hd3, _⟩ := frankOneMonic_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  exact ⟨hd1, hd2, hd3⟩

private lemma frankTwoC_vals {a₁ : ℝ} (ha1 : a₁ ≠ 0) {b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0) :
    frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 =
      frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 -
        rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
    frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 =
      frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 +
        rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
    frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 =
      frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 3 := by
  obtain ⟨hd1, hd2, hd3, _⟩ := frankOneMonic_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  have hN1 := (frankNormOne_pos ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄).ne'
  dsimp only [frankTwoC]
  refine ⟨?_, ?_, ?_⟩
  · norm_num; rw [hd1, hd2]; field_simp [ha1, hN1, ha22]
  · norm_num; rw [hd1, hd3]; field_simp [ha1, hN1, ha22]; ring
  · norm_num

private lemma frankTwo_brackets {a₁ : ℝ} (ha1 : a₁ ≠ 0) {b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0) :
    let N₁ := frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
    let c₂ := frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
    let d₂ := frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
    (c₂ 0 * d₂ 1 - c₂ 1 * d₂ 0 =
      -rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ ^ 2 * N₁ * rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)) ∧
    (c₂ 0 * d₂ 2 - c₂ 2 * d₂ 0 =
      -rhB43 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ ^ 2 * N₁ * rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)) ∧
    (c₂ 1 * d₂ 2 - c₂ 2 * d₂ 1 =
      -(rhA32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ +
          rhB32 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhB42 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) /
        (a₁ ^ 2 * N₁ * rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)) := by
  have hN1_div : frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      (rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 + a₁ ^ 4) / a₁ ^ 2 := by
    dsimp only [frankNormOne]; field_simp [ha1]
  have hS_ne : rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 + a₁ ^ 4 ≠ 0 := by positivity
  obtain ⟨_, _, _, hc1m, hc2m, hc3m⟩ := frankOneMonic_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  obtain ⟨hd0, hd1, hd2⟩ := frankTwoD_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  obtain ⟨hc0, hc1, hc2⟩ := frankTwoC_vals ha1 ha22
  refine ⟨?_, ?_, ?_⟩
  · rw [hc0, hc1, hd0, hd1, hc1m, hc2m, hN1_div]
    field_simp [ha1, ha22, hS_ne]
    rw [rhA33_def, rhA32_def, rhB22_def, rhA22_def, rhB32_def, rhA42_def]; ring
  · rw [hc0, hc2, hd0, hd2, hc1m, hc3m, hN1_div]
    field_simp [ha1, ha22, hS_ne]
    rw [rhB43_def, rhB42_def, rhB22_def, rhA22_def, rhA42_def]; ring
  · rw [hc1, hc2, hd1, hd2, hc2m, hc3m, hN1_div]
    field_simp [ha1, ha22, hS_ne]
    rw [rhA32_def, rhB42_def, rhB32_def, rhA42_def]; ring

private lemma frankNormTwo_pos {a₁ : ℝ} (ha1 : a₁ ≠ 0) {b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0) :
    0 < frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := by
  obtain ⟨hd0, _, _⟩ := frankTwoD_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  have hN1 := (frankNormOne_pos ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄).ne'
  have hd0_ne : frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ≠ 0 := by
    rw [hd0]; exact div_ne_zero (neg_ne_zero.mpr ha22) (mul_ne_zero ha1 hN1)
  dsimp only [frankNormTwo]
  positivity

private lemma frankTwoMonic_zero {a₁ : ℝ} (ha1 : a₁ ≠ 0) {b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0) :
    frankTwoMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 = 1 ∧
    frankTwoMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 = 0 := by
  have hN2 := (frankNormTwo_pos ha1 ha22).ne'
  have hN2_eq : frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2 + frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2 := rfl
  have hN2_sum : frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2 +
      frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2 ≠ 0 := by
    rw [← hN2_eq]; exact hN2
  dsimp only [frankTwoMonicC, frankTwoMonicD]
  constructor
  · rw [hN2_eq]; field_simp [hN2_sum]; ring
  · field_simp [hN2]; ring

private lemma frankPhaseTwo_sq_sum {a₁ : ℝ} (ha1 : a₁ ≠ 0) {b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0) :
    let N₂ := frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
    (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / N₂) ^ 2 +
      (-frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / N₂) ^ 2 = N₂⁻¹ := by
  dsimp only
  have hN2 := (frankNormTwo_pos ha1 ha22).ne'
  have hN2_eq : frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ =
      frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2 + frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2 := rfl
  calc (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) ^ 2 +
        (-frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) ^ 2
      = (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2 +
          frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 ^ 2) /
          frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 := by ring
    _ = frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ /
          frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 := by rw [← hN2_eq]
    _ = (frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)⁻¹ := by field_simp [hN2]

private lemma frankTwoMonicD_one {a₁ : ℝ} (ha1 : a₁ ≠ 0) {b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0) :
    let N₁ := frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄;
    let N₂ := frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄;
    -frankTwoMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 =
      rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ /
        (a₁ ^ 2 * N₁ * rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * N₂) := by
  have hN1 := (frankNormOne_pos ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄).ne'
  have hN2 := (frankNormTwo_pos ha1 ha22).ne'
  obtain ⟨hb1, _, _⟩ := frankTwo_brackets ha1 ha22
  dsimp only [frankTwoMonicD]
  have heq : -((-frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) *
        frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 +
      (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) *
        frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1) =
      -(frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 * frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 -
        frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 * frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0) /
          frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := by ring
  rw [heq, hb1]; field_simp [ha1, hN1, ha22, hN2]

private lemma bilharzMinor_quartic_three {a₁ : ℝ} (ha1 : a₁ ≠ 0) {b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0) :
    (-1 : ℝ) ^ 3 * bilharzMinor 4 (quarticRotC b₁ a₂ b₃ a₄) (quarticRotD a₁ b₂ a₃ b₄) 3 =
      rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁ ^ 2 := by
  have hN1 := (frankNormOne_pos ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄).ne'
  have hN2 := (frankNormTwo_pos ha1 ha22).ne'
  have hd1 : quarticRotD a₁ b₂ a₃ b₄ 1 ≠ 0 := by simp [quarticRotD, ha1]
  have hstep1 := neg_one_pow_mul_bilharzMinor_succ_monic 3 2
    (a := quarticRotC b₁ a₂ b₃ a₄) (b := quarticRotD a₁ b₂ a₃ b₄) rfl rfl hd1
  change (-1 : ℝ) ^ 3 * bilharzMinor 4 _ _ 3 =
    (-quarticRotD a₁ b₂ a₃ b₄ 1) *
      ((-1 : ℝ) ^ 2 * bilharzMinor 3 (frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
        (frankOneD a₁ b₂ a₃ b₄) 2) at hstep1
  have hphase1 := bilharzMinor_phase_mul 3
    ((rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) / frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (a₁ / frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) (frankOneD a₁ b₂ a₃ b₄) 2
  change (-1 : ℝ) ^ 2 * bilharzMinor 3 (frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 2 = _ at hphase1
  rw [frankPhaseOne_sq_sum ha1] at hphase1
  obtain ⟨h0c1, h0d1⟩ := frankOneMonic_zero ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  obtain ⟨hd1m, _⟩ := frankOneMonic_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  have hd1m_ne : frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 ≠ 0 := by
    rw [hd1m]; exact div_ne_zero (neg_ne_zero.mpr ha22) (mul_ne_zero ha1 hN1)
  have hstep2 := neg_one_pow_mul_bilharzMinor_succ_monic 2 1 h0c1 h0d1 hd1m_ne
  change (-1 : ℝ) ^ 2 * bilharzMinor 3 (frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 2 =
    (-frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1) *
      ((-1 : ℝ) ^ 1 * bilharzMinor 2 (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
        (frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 1) at hstep2
  have hphase2 := bilharzMinor_phase_mul 2
    (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (-frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) (frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 1
  change (-1 : ℝ) ^ 1 * bilharzMinor 2 (frankTwoMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankTwoMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 1 = _ at hphase2
  rw [frankPhaseTwo_sq_sum ha1 ha22, pow_one, pow_one] at hphase2
  obtain ⟨h0c2, h0d2⟩ := frankTwoMonic_zero ha1 ha22
  rw [bilharzMinor_one_monic (by decide) h0c2 h0d2, neg_one_mul,
    frankTwoMonicD_one ha1 ha22] at hphase2
  have hdeg2 : (-1 : ℝ) ^ 1 * bilharzMinor 2 (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 1 =
      rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ /
        (a₁ ^ 2 * frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) := by
    field_simp [ha1, hN1, ha22, hN2] at hphase2 ⊢; linarith
  have hdeg3m : (-1 : ℝ) ^ 2 * bilharzMinor 3 (frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 2 =
      rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ /
        (a₁ ^ 3 * frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2) := by
    rw [hstep2, hd1m, hdeg2]; field_simp [ha1, hN1, ha22]
  have hdeg3 : (-1 : ℝ) ^ 2 * bilharzMinor 3 (frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneD a₁ b₂ a₃ b₄) 2 = rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁ ^ 3 := by
    rw [hdeg3m] at hphase1
    field_simp [ha1, hN1] at hphase1 ⊢; linarith
  rw [hstep1, hdeg3]; simp only [quarticRotD]; field_simp [ha1]

private lemma bilharzMinor_quartic_four {a₁ : ℝ} (ha1 : a₁ ≠ 0) {b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0) :
    (-1 : ℝ) ^ 4 * bilharzMinor 4 (quarticRotC b₁ a₂ b₃ a₄) (quarticRotD a₁ b₂ a₃ b₄) 4 =
      rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ ^ 4 * rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2) := by
  have hN1 := (frankNormOne_pos ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄).ne'
  have hN2 := (frankNormTwo_pos ha1 ha22).ne'
  have hd1 : quarticRotD a₁ b₂ a₃ b₄ 1 ≠ 0 := by simp [quarticRotD, ha1]
  have hstep1 := neg_one_pow_mul_bilharzMinor_succ_monic 3 3
    (a := quarticRotC b₁ a₂ b₃ a₄) (b := quarticRotD a₁ b₂ a₃ b₄) rfl rfl hd1
  change (-1 : ℝ) ^ 4 * bilharzMinor 4 _ _ 4 =
    (-quarticRotD a₁ b₂ a₃ b₄ 1) *
      ((-1 : ℝ) ^ 3 * bilharzMinor 3 (frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
        (frankOneD a₁ b₂ a₃ b₄) 3) at hstep1
  have hphase1 := bilharzMinor_phase_mul 3
    ((rhB11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / a₁) / frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (a₁ / frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) (frankOneD a₁ b₂ a₃ b₄) 3
  change (-1 : ℝ) ^ 3 * bilharzMinor 3 (frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 3 = _ at hphase1
  rw [frankPhaseOne_sq_sum ha1] at hphase1
  obtain ⟨h0c1, h0d1⟩ := frankOneMonic_zero ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  obtain ⟨hd1m, _⟩ := frankOneMonic_vals ha1 b₁ a₂ b₂ a₃ b₃ a₄ b₄
  have hd1m_ne : frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 ≠ 0 := by
    rw [hd1m]; exact div_ne_zero (neg_ne_zero.mpr ha22) (mul_ne_zero ha1 hN1)
  have hstep2 := neg_one_pow_mul_bilharzMinor_succ_monic 2 2 h0c1 h0d1 hd1m_ne
  change (-1 : ℝ) ^ 3 * bilharzMinor 3 (frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 3 =
    (-frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1) *
      ((-1 : ℝ) ^ 2 * bilharzMinor 2 (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
        (frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 2) at hstep2
  have hphase2 := bilharzMinor_phase_mul 2
    (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (-frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 / frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
    (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) (frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 2
  change (-1 : ℝ) ^ 2 * bilharzMinor 2 (frankTwoMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankTwoMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 2 = _ at hphase2
  rw [frankPhaseTwo_sq_sum ha1 ha22] at hphase2
  obtain ⟨h0c2, h0d2⟩ := frankTwoMonic_zero ha1 ha22
  have hdeg2_raw : bilharzMinor 2 (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 2 =
      rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ /
        (a₁ ^ 4 * frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 *
          rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 3) := by
    obtain ⟨hb1, hb2, hb3⟩ := frankTwo_brackets ha1 ha22
    rw [bilharzMinor_two, hb1, hb2, hb3]
    have hid7 := rh_id_a44_factor a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
    field_simp [ha1, hN1, ha22]
    linear_combination hid7
  have hdeg2m :
      frankTwoMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 *
          frankTwoMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 *
          frankTwoMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 -
        frankTwoMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 *
          frankTwoMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 ^ 2 -
        frankTwoMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 ^ 2 =
      rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ /
        (a₁ ^ 4 * frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 *
          rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 3 * frankNormTwo a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2) := by
    have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [← bilharzMinor_two_monic h0c2 h0d2]
    rw [hsq, one_mul, one_mul, hdeg2_raw] at hphase2
    rw [hphase2]; ring
  have hdeg2 : (-1 : ℝ) ^ 2 * bilharzMinor 2 (frankTwoC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankTwoD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 2 =
      rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ /
        (a₁ ^ 4 * frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2 *
          rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 3) := by
    have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [hsq, one_mul, one_mul, bilharzMinor_two_monic h0c2 h0d2, hdeg2m] at hphase2
    field_simp [ha1, hN1, ha22, hN2] at hphase2 ⊢; linarith
  have hdeg3m : (-1 : ℝ) ^ 3 * bilharzMinor 3 (frankOneMonicC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneMonicD a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) 3 =
      rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ /
        (a₁ ^ 5 * frankNormOne a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 3 *
          rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2) := by
    rw [hstep2, hd1m, hdeg2]; field_simp [ha1, hN1, ha22]
  have hdeg3 : (-1 : ℝ) ^ 3 * bilharzMinor 3 (frankOneC a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄)
      (frankOneD a₁ b₂ a₃ b₄) 3 =
      rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ / (a₁ ^ 5 * rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ^ 2) := by
    rw [hdeg3m] at hphase1
    field_simp [ha1, hN1, ha22] at hphase1 ⊢; linarith
  rw [hstep1, hdeg3]; simp only [quarticRotD]; field_simp [ha1, ha22]

/-- **Main Quartic Complex Routh–Hurwitz Theorem (`Polynomial.complexQuartic`)**: every root
`z : ℂ` of `complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄` has strictly negative real part if and only
if the four Hastir–Muolo Routh–Hurwitz table pivots `rhA11`, `rhA22`, `rhA33`, and `rhA44` are
all strictly positive. -/
theorem forall_re_neg_of_complexQuartic_iff (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    (∀ z : ℂ, (complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄).eval z = 0 → z.re < 0) ↔
      0 < rhA11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
      0 < rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
      0 < rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
      0 < rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := by
  let c := quarticRotC b₁ a₂ b₃ a₄
  let d := quarticRotD a₁ b₂ a₃ b₄
  have hrot : (∀ z : ℂ, (complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄).eval z = 0 → z.re < 0) ↔
      (∀ μ : ℂ, (complexPoly 4 c d).eval μ = 0 → (Complex.I * μ).re < 0) := by
    have hc_eq : c = fun | 0 => 1 | 1 => b₁ | 2 => -a₂ | 3 => -b₃ | _ => a₄ := by
      ext k; rcases k with _ | _ | _ | _ | k <;> rfl
    have hd_eq : d = fun | 0 => 0 | 1 => -a₁ | 2 => -b₂ | 3 => a₃ | _ => b₄ := by
      ext k; rcases k with _ | _ | _ | _ | k <;> rfl
    refine ⟨fun hz μ hμ ↦ ?_, fun hμ z hz ↦ ?_⟩
    · apply hz (Complex.I * μ)
      rw [complexQuartic_eval_I_mul, ← hc_eq, ← hd_eq]; exact hμ
    · have hz_eq : Complex.I * (-Complex.I * z) = z := by
        calc Complex.I * (-Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
          _ = z := by simp
      have hev : (complexPoly 4 c d).eval (-Complex.I * z) = 0 := by
        rw [hc_eq, hd_eq, ← complexQuartic_eval_I_mul, hz_eq]; exact hz
      simpa only [hz_eq] using hμ (-Complex.I * z) hev
  have hlead : (c 0 : ℂ) + Complex.I * (d 0 : ℂ) ≠ 0 := by simp [c, d, quarticRotC, quarticRotD]
  rw [hrot, forall_re_I_mul_neg_of_complexPoly_iff (by decide : 0 < 4) hlead]
  constructor
  · intro hB
    have hb1 := hB 1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
    rw [bilharzMinor_quartic_one] at hb1
    have ha1 : a₁ ≠ 0 := by rw [rhA11_def] at hb1; exact hb1.ne'
    have hb2 := hB 2 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
    rw [bilharzMinor_quartic_two ha1] at hb2
    have ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0 := hb2.ne'
    have hb3 := hB 3 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
    rw [bilharzMinor_quartic_three ha1 ha22] at hb3
    have ha33 : 0 < rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ :=
      (div_pos_iff_of_pos_right (sq_pos_of_ne_zero ha1)).mp hb3
    have hb4 := hB 4 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
    rw [bilharzMinor_quartic_four ha1 ha22] at hb4
    have ha44 : 0 < rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ :=
      (div_pos_iff_of_pos_right (mul_pos (pow_pos (sq_pos_of_ne_zero ha1) 2 |> fun h ↦ by
        simpa [← pow_mul] using h) (sq_pos_of_ne_zero ha22))).mp hb4
    exact ⟨hb1, hb2, ha33, ha44⟩
  · rintro ⟨ha11_pos, ha22_pos, ha33_pos, ha44_pos⟩ k hk
    have ha1 : a₁ ≠ 0 := by rw [rhA11_def] at ha11_pos; exact ha11_pos.ne'
    have ha22 : rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ≠ 0 := ha22_pos.ne'
    rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
    interval_cases k
    · rwa [bilharzMinor_quartic_one]
    · rwa [bilharzMinor_quartic_two ha1]
    · rw [bilharzMinor_quartic_three ha1 ha22]
      exact div_pos ha33_pos (sq_pos_of_ne_zero ha1)
    · rw [bilharzMinor_quartic_four ha1 ha22]
      exact div_pos ha44_pos (mul_pos (pow_pos ha11_pos 4) (sq_pos_of_ne_zero ha22))

/-- `Polynomial.IsComplexHurwitz` characterization of `Polynomial.complexQuartic`. -/
theorem isComplexHurwitz_complexQuartic_iff (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    (complexQuartic a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄).IsComplexHurwitz ↔
      0 < rhA11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
      0 < rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
      0 < rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
      0 < rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := by
  rw [isComplexHurwitz_iff, and_iff_right (complexQuartic_ne_zero _ _ _ _ _ _ _ _)]
  exact forall_re_neg_of_complexQuartic_iff a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄

/-- Raw evaluation form of the quartic complex Routh–Hurwitz criterion. -/
theorem forall_re_neg_of_complexQuartic_eval_iff (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    (∀ z : ℂ, z ^ 4 + ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * z ^ 3 +
        ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * z ^ 2 +
        ((a₃ : ℂ) + Complex.I * (b₃ : ℂ)) * z +
        ((a₄ : ℂ) + Complex.I * (b₄ : ℂ)) = 0 → z.re < 0) ↔
      0 < rhA11 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
      0 < rhA22 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
      0 < rhA33 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ ∧
      0 < rhA44 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ := by
  simpa only [eval_complexQuartic] using
    forall_re_neg_of_complexQuartic_iff a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄

/-- Explicit `b₁ = 0` quartic complex Routh–Hurwitz criterion in `(α, β, γ, η)` form. -/
theorem forall_re_neg_of_complexQuartic_b1_zero_iff (a₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    (∀ z : ℂ, (complexQuartic a₁ 0 a₂ b₂ a₃ b₃ a₄ b₄).eval z = 0 → z.re < 0) ↔
      let α : ℝ := a₁ * (a₁ * a₂ - a₃) - b₂ ^ 2
      let β : ℝ := a₁ * (a₁ * b₃ - b₄) + a₃ * b₂
      let γ : ℝ := α * (a₃ * α - a₁ ^ 3 * a₄ + a₁ * b₂ * b₄) + (α * b₂ - a₁ * β) * β
      let η : ℝ := α ^ 2 * b₄ - (a₁ ^ 2 * a₄ - b₂ * b₄) * (α * b₂ - a₁ * β)
      0 < a₁ ∧ 0 < α ∧ 0 < γ ∧ 0 < (γ * β - α * η) * η + (a₁ ^ 2 * a₄ - b₂ * b₄) * γ ^ 2 := by
  rw [forall_re_neg_of_complexQuartic_iff, rhA11_def, rhA22_b1_zero,
    rhA44_b1_zero, rhB43_b1_zero, rhA33_b1_zero, rhA22_b1_zero, rhB32_b1_zero]

/-- Recovery of the classical real quartic Routh–Hurwitz criterion when `b₁ = b₂ = b₃ = b₄ = 0`. -/
theorem forall_re_neg_of_complexQuartic_real_iff (a₁ a₂ a₃ a₄ : ℝ) :
    (∀ z : ℂ, (complexQuartic a₁ 0 a₂ 0 a₃ 0 a₄ 0).eval z = 0 → z.re < 0) ↔
      0 < a₁ ∧ 0 < a₁ * a₂ - a₃ ∧ 0 < a₃ * (a₁ * a₂ - a₃) - a₁ ^ 2 * a₄ ∧ 0 < a₄ := by
  rw [forall_re_neg_of_complexQuartic_iff, rhA11_real, rhA22_real, rhA44_real, rhA33_real]
  constructor
  · rintro ⟨ha1, ha22, ha33, ha44⟩
    have hd : 0 < a₁ * a₂ - a₃ := (mul_pos_iff_of_pos_left ha1).mp ha22
    have h3 : 0 < a₃ * (a₁ * a₂ - a₃) - a₁ ^ 2 * a₄ :=
      (mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos ha1) hd)).mp ha33
    have h3pos : 0 < a₁ ^ 2 * (a₁ * a₂ - a₃) * (a₃ * (a₁ * a₂ - a₃) - a₁ ^ 2 * a₄) :=
      mul_pos (mul_pos (sq_pos_of_pos ha1) hd) h3
    have h4 : 0 < a₁ ^ 2 * a₄ := (mul_pos_iff_of_pos_left (sq_pos_of_pos h3pos)).mp ha44
    exact ⟨ha1, hd, h3, (mul_pos_iff_of_pos_left (sq_pos_of_pos ha1)).mp h4⟩
  · rintro ⟨ha1, hd, h3, ha4⟩
    have h22 : 0 < a₁ * (a₁ * a₂ - a₃) := mul_pos ha1 hd
    have h33 : 0 < a₁ ^ 2 * (a₁ * a₂ - a₃) * (a₃ * (a₁ * a₂ - a₃) - a₁ ^ 2 * a₄) :=
      mul_pos (mul_pos (sq_pos_of_pos ha1) hd) h3
    have h44 : 0 < (a₁ ^ 2 * (a₁ * a₂ - a₃) * (a₃ * (a₁ * a₂ - a₃) - a₁ ^ 2 * a₄)) ^ 2 *
        (a₁ ^ 2 * a₄) :=
      mul_pos (sq_pos_of_pos h33) (mul_pos (sq_pos_of_pos ha1) ha4)
    exact ⟨ha1, h22, h33, h44⟩

end QuarticFrankReduction

/-! ### 4. Non-Vacuity Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive Hurwitz witnesses for `Polynomial.complexQuartic`:
1. The real benchmark `(z + 1)^4 = z^4 + 4 z^3 + 6 z^2 + 4 z + 1`.
2. The genuinely complex quartic `(z + 1)^3 * (z + (1 + i))` with
   `(a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄) = (4, 1, 6, 3, 4, 3, 1, 1)` (`b_j ≠ 0` for all `j`),
   satisfying all four strict Hastir–Muolo inequalities and `IsComplexHurwitz`. -/
theorem exists_complexQuartic_positive_witnesses :
    ((complexQuartic 4 0 6 0 4 0 1 0).IsComplexHurwitz ∧
      0 < rhA11 (4 : ℝ) 0 6 0 4 0 1 0 ∧
      0 < rhA22 (4 : ℝ) 0 6 0 4 0 1 0 ∧
      0 < rhA33 (4 : ℝ) 0 6 0 4 0 1 0 ∧
      0 < rhA44 (4 : ℝ) 0 6 0 4 0 1 0) ∧
    ((complexQuartic 4 1 6 3 4 3 1 1).IsComplexHurwitz ∧
      0 < rhA11 (4 : ℝ) 1 6 3 4 3 1 1 ∧
      0 < rhA22 (4 : ℝ) 1 6 3 4 3 1 1 ∧
      0 < rhA33 (4 : ℝ) 1 6 3 4 3 1 1 ∧
      0 < rhA44 (4 : ℝ) 1 6 3 4 3 1 1) := by
  have hreal : 0 < rhA11 (4 : ℝ) 0 6 0 4 0 1 0 ∧ 0 < rhA22 (4 : ℝ) 0 6 0 4 0 1 0 ∧
      0 < rhA33 (4 : ℝ) 0 6 0 4 0 1 0 ∧ 0 < rhA44 (4 : ℝ) 0 6 0 4 0 1 0 := by
    rw [rhA11_def, rhA22_real, rhA44_real, rhA33_real]; norm_num
  have hcmplx : 0 < rhA11 (4 : ℝ) 1 6 3 4 3 1 1 ∧ 0 < rhA22 (4 : ℝ) 1 6 3 4 3 1 1 ∧
      0 < rhA33 (4 : ℝ) 1 6 3 4 3 1 1 ∧ 0 < rhA44 (4 : ℝ) 1 6 3 4 3 1 1 := by
    simp only [rhA11_def, rhA22_def, rhA21_def, rhB11_def, rhA33_def, rhA32_def, rhA42_def,
      rhA41_def, rhB22_def, rhB32_def, rhB31_def, rhA44_def, rhA43_def, rhB33_def, rhB43_def,
      rhB42_def]
    norm_num
  exact ⟨⟨(isComplexHurwitz_complexQuartic_iff 4 0 6 0 4 0 1 0).mpr hreal, hreal⟩,
    ⟨(isComplexHurwitz_complexQuartic_iff 4 1 6 3 4 3 1 1).mpr hcmplx, hcmplx⟩⟩

/-- Sharpness counterexamples isolating each of the four conditions `rhA11 > 0`, `rhA22 > 0`,
`rhA33 > 0`, and `rhA44 > 0` individually (violating one while the remaining three hold strictly):
1. `(-1, 0, 1, 0, 1, 0, 1, 0)`: `rhA11 = -1 < 0` while `rhA22 = 2`, `rhA33 = 6`, `rhA44 = 36`.
2. `(1, 0, 0, 0, 1, 0, 1, 0)`: `rhA22 = -1 < 0` while `rhA11 = 1`, `rhA33 = 2`, `rhA44 = 4`.
3. `(1, 0, 2, 0, 1, 0, 2, 0)`: `rhA33 = -1 < 0` while `rhA11 = 1`, `rhA22 = 1`, `rhA44 = 2`.
4. `(1, 0, 3, 0, 1, 0, 1, 1)`: `rhA44 = -20 < 0` while `rhA11 = 1`, `rhA22 = 2`, `rhA33 = 1`. -/
theorem exists_complexQuartic_sharpness_witnesses :
    (rhA11 (-1 : ℝ) 0 1 0 1 0 1 0 < 0 ∧ 0 < rhA22 (-1 : ℝ) 0 1 0 1 0 1 0 ∧
      0 < rhA33 (-1 : ℝ) 0 1 0 1 0 1 0 ∧ 0 < rhA44 (-1 : ℝ) 0 1 0 1 0 1 0 ∧
      ¬ (complexQuartic (-1) 0 1 0 1 0 1 0).IsComplexHurwitz) ∧
    (0 < rhA11 (1 : ℝ) 0 0 0 1 0 1 0 ∧ rhA22 (1 : ℝ) 0 0 0 1 0 1 0 < 0 ∧
      0 < rhA33 (1 : ℝ) 0 0 0 1 0 1 0 ∧ 0 < rhA44 (1 : ℝ) 0 0 0 1 0 1 0 ∧
      ¬ (complexQuartic 1 0 0 0 1 0 1 0).IsComplexHurwitz) ∧
    (0 < rhA11 (1 : ℝ) 0 2 0 1 0 2 0 ∧ 0 < rhA22 (1 : ℝ) 0 2 0 1 0 2 0 ∧
      rhA33 (1 : ℝ) 0 2 0 1 0 2 0 < 0 ∧ 0 < rhA44 (1 : ℝ) 0 2 0 1 0 2 0 ∧
      ¬ (complexQuartic 1 0 2 0 1 0 2 0).IsComplexHurwitz) ∧
    (0 < rhA11 (1 : ℝ) 0 3 0 1 0 1 1 ∧ 0 < rhA22 (1 : ℝ) 0 3 0 1 0 1 1 ∧
      0 < rhA33 (1 : ℝ) 0 3 0 1 0 1 1 ∧ rhA44 (1 : ℝ) 0 3 0 1 0 1 1 < 0 ∧
      ¬ (complexQuartic 1 0 3 0 1 0 1 1).IsComplexHurwitz) := by
  have hc1 : rhA11 (-1 : ℝ) 0 1 0 1 0 1 0 < 0 ∧ 0 < rhA22 (-1 : ℝ) 0 1 0 1 0 1 0 ∧
      0 < rhA33 (-1 : ℝ) 0 1 0 1 0 1 0 ∧ 0 < rhA44 (-1 : ℝ) 0 1 0 1 0 1 0 := by
    rw [rhA11_def, rhA22_real, rhA44_real, rhA33_real]; norm_num
  have hc2 : 0 < rhA11 (1 : ℝ) 0 0 0 1 0 1 0 ∧ rhA22 (1 : ℝ) 0 0 0 1 0 1 0 < 0 ∧
      0 < rhA33 (1 : ℝ) 0 0 0 1 0 1 0 ∧ 0 < rhA44 (1 : ℝ) 0 0 0 1 0 1 0 := by
    rw [rhA11_def, rhA22_real, rhA44_real, rhA33_real]; norm_num
  have hc3 : 0 < rhA11 (1 : ℝ) 0 2 0 1 0 2 0 ∧ 0 < rhA22 (1 : ℝ) 0 2 0 1 0 2 0 ∧
      rhA33 (1 : ℝ) 0 2 0 1 0 2 0 < 0 ∧ 0 < rhA44 (1 : ℝ) 0 2 0 1 0 2 0 := by
    rw [rhA11_def, rhA22_real, rhA44_real, rhA33_real]; norm_num
  have hc4 : 0 < rhA11 (1 : ℝ) 0 3 0 1 0 1 1 ∧ 0 < rhA22 (1 : ℝ) 0 3 0 1 0 1 1 ∧
      0 < rhA33 (1 : ℝ) 0 3 0 1 0 1 1 ∧ rhA44 (1 : ℝ) 0 3 0 1 0 1 1 < 0 := by
    simp only [rhA11_def, rhA22_def, rhA21_def, rhB11_def, rhA33_def, rhA32_def, rhA42_def,
      rhA41_def, rhB22_def, rhB32_def, rhB31_def, rhA44_def, rhA43_def, rhB33_def, rhB43_def,
      rhB42_def]
    norm_num
  refine ⟨⟨hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, ?_⟩,
    ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2, ?_⟩,
    ⟨hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2, ?_⟩,
    ⟨hc4.1, hc4.2.1, hc4.2.2.1, hc4.2.2.2, ?_⟩⟩
  · rw [isComplexHurwitz_complexQuartic_iff]; rintro ⟨h1, _, _, _⟩; linarith [hc1.1, h1]
  · rw [isComplexHurwitz_complexQuartic_iff]; rintro ⟨_, h2, _, _⟩; linarith [hc2.2.1, h2]
  · rw [isComplexHurwitz_complexQuartic_iff]; rintro ⟨_, _, h3, _⟩; linarith [hc3.2.2.1, h3]
  · rw [isComplexHurwitz_complexQuartic_iff]; rintro ⟨_, _, _, h4⟩; linarith [hc4.2.2.2, h4]

end Witnesses

end Polynomial

end

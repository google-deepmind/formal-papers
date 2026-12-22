module

public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Zamolodchikov Upsilon Function

This module develops Zamolodchikov's Upsilon function `Υ_b(z) = (Γ_b(z) Γ_b(Q - z))⁻¹`,
where `Q = b + b⁻¹` is the background charge and `Γ_b` is the Barnes/Zamolodchikov double
gamma function (`PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension`).

## Main declarations

* `Complex.upsilonB`, `Real.upsilonB`: Zamolodchikov's Upsilon function `Υ_b`, definition
  unfoldings, and real-complex compatibility (`Complex.upsilonB_ofReal`,
  `Real.upsilonB_eq_inv_mul_doubleGamma`).
* `Complex.upsilonBIntegrand`, `Real.upsilonBIntegrand`, `Complex.upsilonBLog`,
  `Real.upsilonBLog`: Zamolodchikov strip integral representation on `0 < Re(z) < Q`,
  exact integrand decomposition
  `upsilonBIntegrand_eq_neg_doubleGammaIntegrand_add`, strip integrability, exponential
  formula `upsilonB_eq_exp_upsilonBLog`, `Real.log_upsilonB_eq_upsilonBLog`, and holomorphy
  (`Complex.differentiableOn_upsilonBLog`, `Complex.analyticOnNhd_upsilonBLog`).
* `Complex.upsilonB_symm`, `Complex.upsilonB_inv`, `Complex.upsilonB_half_Q`,
  `Complex.upsilonB_shift_add`, `Real.upsilonB_pos_of_mem_Ioo`, `Complex.doubleGamma_zero`,
  `Complex.upsilonB_zero`, `Complex.upsilonB_Q`, `Complex.upsilonB_ne_zero`: reflection
  symmetry, `b ↔ b⁻¹` duality, normalization `Υ_b(Q / 2) = 1`, shift recurrences, strip
  positivity, zero locus, and nonvanishing away from the lattice zeros.
* `Complex.hasDerivAt_upsilonB_zero`, `Real.hasDerivAt_upsilonB_zero`,
  `Complex.deriv_upsilonB_zero`, `Real.deriv_upsilonB_zero`,
  `Complex.deriv_upsilonB_zero_ne_zero`, `Real.deriv_upsilonB_zero_pos`: derivative
  `Υ_b'(0) = 2π / Γ_b(Q)²` and its positivity for `b > 0`.

## References

* Christian Ferko, James Halverson, Aaron Mutchler, *Universality of Neural Network Field
  Theory*, arXiv:2601.14453 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped Topology

/-! ### Definitions and real-complex compatibility -/

namespace Complex

/-- Zamolodchikov Upsilon function `Υ_b(z) = (Γ_b(z) Γ_b(Q - z))⁻¹` for parameter `b`
and argument `z : ℂ`. -/
noncomputable def upsilonB (b : ℝ) (z : ℂ) : ℂ :=
  (doubleGamma b z * doubleGamma b (doubleGammaQ b - z))⁻¹

/-- Definitional unfolding of `Complex.upsilonB`. -/
theorem upsilonB_def (b : ℝ) (z : ℂ) :
    upsilonB b z = (doubleGamma b z * doubleGamma b (doubleGammaQ b - z))⁻¹ := by
  rfl

end Complex

namespace Real

/-- Real Zamolodchikov Upsilon function `Υ_b(x)` on `ℝ`. -/
noncomputable def upsilonB (b x : ℝ) : ℝ := (Complex.upsilonB b x).re

/-- Definitional unfolding of `Real.upsilonB`. -/
theorem upsilonB_def (b x : ℝ) : upsilonB b x = (Complex.upsilonB b x).re := by
  rfl

/-- Explicit double-gamma formula for `Real.upsilonB` on `ℝ`. -/
theorem upsilonB_eq_inv_mul_doubleGamma (b x : ℝ) :
    upsilonB b x = (doubleGamma b x * doubleGamma b (doubleGammaQ b - x))⁻¹ := by
  rw [upsilonB_def, Complex.upsilonB_def, ← Complex.doubleGammaQ_ofReal, ← Complex.ofReal_sub,
    ← Real.doubleGamma_ofReal, ← Real.doubleGamma_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_inv, Complex.ofReal_re]

end Real

namespace Complex

/-- Coercion compatibility between `Real.upsilonB` and `Complex.upsilonB`. -/
theorem upsilonB_ofReal (b x : ℝ) :
    upsilonB b (x : ℂ) = (Real.upsilonB b x : ℂ) := by
  rw [upsilonB_def, Real.upsilonB_eq_inv_mul_doubleGamma, ← doubleGammaQ_ofReal,
    ← Complex.ofReal_sub, ← Real.doubleGamma_ofReal, ← Real.doubleGamma_ofReal]
  push_cast; rfl

end Complex

namespace Real

/-- Real Zamolodchikov Upsilon integrand on `(0, ∞)` for `log Υ_b(x)` in the strip
`0 < x < Q`. -/
noncomputable def upsilonBIntegrand (b x t : ℝ) : ℝ :=
  ((doubleGammaQ b / 2 - x) ^ 2 * exp (-t) -
    (sinh ((doubleGammaQ b / 2 - x) * t / 2)) ^ 2 /
      (sinh (b * t / 2) * sinh (b⁻¹ * t / 2))) / t

/-- Definitional unfolding of `Real.upsilonBIntegrand`. -/
theorem upsilonBIntegrand_def (b x t : ℝ) :
    upsilonBIntegrand b x t =
      ((doubleGammaQ b / 2 - x) ^ 2 * exp (-t) -
        (sinh ((doubleGammaQ b / 2 - x) * t / 2)) ^ 2 /
          (sinh (b * t / 2) * sinh (b⁻¹ * t / 2))) / t := by
  rfl

@[simp, grind =]
theorem upsilonBIntegrand_inv (b x t : ℝ) :
    upsilonBIntegrand b⁻¹ x t = upsilonBIntegrand b x t := by
  simp only [upsilonBIntegrand_def, doubleGammaQ_inv, inv_inv]
  ring_nf

@[simp, grind =]
theorem upsilonBIntegrand_symm (b x t : ℝ) :
    upsilonBIntegrand b (doubleGammaQ b - x) t = upsilonBIntegrand b x t := by
  simp only [upsilonBIntegrand_def]
  have hdiff : doubleGammaQ b / 2 - (doubleGammaQ b - x) = -(doubleGammaQ b / 2 - x) := by
    ring
  rw [hdiff, neg_sq, neg_mul, neg_div, sinh_neg, neg_sq]

@[simp, grind =]
theorem upsilonBIntegrand_half_Q (b t : ℝ) :
    upsilonBIntegrand b (doubleGammaQ b / 2) t = 0 := by
  simp [upsilonBIntegrand_def]

end Real

namespace Complex

/-- Complex Zamolodchikov Upsilon integrand on `(0, ∞)` for `log Υ_b(z)` in the strip
`0 < z.re < Q`. -/
noncomputable def upsilonBIntegrand (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((doubleGammaQ b / 2 - z) ^ 2 * Complex.exp (-(t : ℂ)) -
    (Complex.sinh ((doubleGammaQ b / 2 - z) * (t : ℂ) / 2)) ^ 2 /
      (Complex.sinh ((b : ℂ) * (t : ℂ) / 2) *
        Complex.sinh (((b⁻¹ : ℝ) : ℂ) * (t : ℂ) / 2))) / (t : ℂ)

/-- Definitional unfolding of `Complex.upsilonBIntegrand`. -/
theorem upsilonBIntegrand_def (b : ℝ) (z : ℂ) (t : ℝ) :
    upsilonBIntegrand b z t =
      ((doubleGammaQ b / 2 - z) ^ 2 * Complex.exp (-(t : ℂ)) -
        (Complex.sinh ((doubleGammaQ b / 2 - z) * (t : ℂ) / 2)) ^ 2 /
          (Complex.sinh ((b : ℂ) * (t : ℂ) / 2) *
            Complex.sinh (((b⁻¹ : ℝ) : ℂ) * (t : ℂ) / 2))) / (t : ℂ) := by
  rfl

@[simp, grind =]
theorem upsilonBIntegrand_inv (b : ℝ) (z : ℂ) (t : ℝ) :
    upsilonBIntegrand b⁻¹ z t = upsilonBIntegrand b z t := by
  simp only [upsilonBIntegrand_def, doubleGammaQ_inv, Complex.ofReal_inv, inv_inv]
  ring_nf

@[simp, grind =]
theorem upsilonBIntegrand_symm (b : ℝ) (z : ℂ) (t : ℝ) :
    upsilonBIntegrand b (doubleGammaQ b - z) t = upsilonBIntegrand b z t := by
  simp only [upsilonBIntegrand_def]
  have hdiff : doubleGammaQ b / 2 - (doubleGammaQ b - z) = -(doubleGammaQ b / 2 - z) := by
    ring
  rw [hdiff, neg_sq, neg_mul, neg_div, Complex.sinh_neg, neg_sq]

@[simp, grind =]
theorem upsilonBIntegrand_half_Q (b t : ℝ) :
    upsilonBIntegrand b (doubleGammaQ b / 2) t = 0 := by
  simp [upsilonBIntegrand_def]

/-- Coercion compatibility between `Real.upsilonBIntegrand` and
`Complex.upsilonBIntegrand`. -/
theorem upsilonBIntegrand_ofReal (b x t : ℝ) :
    upsilonBIntegrand b (x : ℂ) t = (Real.upsilonBIntegrand b x t : ℂ) := by
  simp only [upsilonBIntegrand_def, Real.upsilonBIntegrand_def, ← doubleGammaQ_ofReal]
  push_cast; rfl

end Complex

namespace Real

/-- Real Zamolodchikov Upsilon logarithm `log Υ_b(x)` on the strip `0 < x < Q` (totalized
to `0` outside `0 < b ∧ 0 < x ∧ x < doubleGammaQ b`). -/
noncomputable def upsilonBLog (b x : ℝ) : ℝ :=
  if 0 < b ∧ 0 < x ∧ x < doubleGammaQ b then ∫ t in Ioi (0 : ℝ), upsilonBIntegrand b x t else 0

/-- Definitional unfolding of `Real.upsilonBLog`. -/
theorem upsilonBLog_def (b x : ℝ) :
    upsilonBLog b x =
      if 0 < b ∧ 0 < x ∧ x < doubleGammaQ b then
        ∫ t in Ioi (0 : ℝ), upsilonBIntegrand b x t
      else 0 := by
  rfl

@[simp, grind =]
theorem upsilonBLog_inv (b x : ℝ) : upsilonBLog b⁻¹ x = upsilonBLog b x := by
  simp only [upsilonBLog_def, inv_pos, doubleGammaQ_inv]
  split_ifs
  · exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ upsilonBIntegrand_inv b x t
  · rfl

@[simp, grind =]
theorem upsilonBLog_symm (b x : ℝ) :
    upsilonBLog b (doubleGammaQ b - x) = upsilonBLog b x := by
  simp only [upsilonBLog_def]
  have hiff : (0 < b ∧ 0 < doubleGammaQ b - x ∧ doubleGammaQ b - x < doubleGammaQ b) ↔
      (0 < b ∧ 0 < x ∧ x < doubleGammaQ b) := by
    constructor <;> rintro ⟨hb, h1, h2⟩ <;> exact ⟨hb, by linarith, by linarith⟩
  simp only [hiff]
  split_ifs
  · exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ upsilonBIntegrand_symm b x t
  · rfl

@[simp, grind =]
theorem upsilonBLog_half_Q (b : ℝ) : upsilonBLog b (doubleGammaQ b / 2) = 0 := by
  rw [upsilonBLog_def]; split_ifs <;> simp

end Real

namespace Complex

/-- Complex Zamolodchikov Upsilon logarithm `log Υ_b(z)` on the strip `0 < z.re < Q`
(totalized to `0` outside `0 < b ∧ 0 < z.re ∧ z.re < Real.doubleGammaQ b`). -/
noncomputable def upsilonBLog (b : ℝ) (z : ℂ) : ℂ :=
  if 0 < b ∧ 0 < z.re ∧ z.re < Real.doubleGammaQ b then
    ∫ t in Ioi (0 : ℝ), upsilonBIntegrand b z t
  else 0

/-- Definitional unfolding of `Complex.upsilonBLog`. -/
theorem upsilonBLog_def (b : ℝ) (z : ℂ) :
    upsilonBLog b z =
      if 0 < b ∧ 0 < z.re ∧ z.re < Real.doubleGammaQ b then
        ∫ t in Ioi (0 : ℝ), upsilonBIntegrand b z t
      else 0 := by
  rfl

@[simp, grind =]
theorem upsilonBLog_inv (b : ℝ) (z : ℂ) : upsilonBLog b⁻¹ z = upsilonBLog b z := by
  simp only [upsilonBLog_def, inv_pos, Real.doubleGammaQ_inv]
  split_ifs
  · exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ upsilonBIntegrand_inv b z t
  · rfl

@[simp, grind =]
theorem upsilonBLog_symm (b : ℝ) (z : ℂ) :
    upsilonBLog b (doubleGammaQ b - z) = upsilonBLog b z := by
  simp only [upsilonBLog_def]
  have hre : (doubleGammaQ b - z).re = Real.doubleGammaQ b - z.re := by
    rw [sub_re, ← doubleGammaQ_ofReal, Complex.ofReal_re]
  have hiff : (0 < b ∧ 0 < (doubleGammaQ b - z).re ∧
        (doubleGammaQ b - z).re < Real.doubleGammaQ b) ↔
      (0 < b ∧ 0 < z.re ∧ z.re < Real.doubleGammaQ b) := by
    rw [hre]
    constructor <;> rintro ⟨hb, h1, h2⟩ <;> exact ⟨hb, by linarith, by linarith⟩
  simp only [hiff]
  split_ifs
  · exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ upsilonBIntegrand_symm b z t
  · rfl

@[simp, grind =]
theorem upsilonBLog_half_Q (b : ℝ) : upsilonBLog b (doubleGammaQ b / 2) = 0 := by
  rw [upsilonBLog_def]; split_ifs <;> simp

/-- Coercion compatibility between `Real.upsilonBLog` and `Complex.upsilonBLog`. -/
theorem upsilonBLog_ofReal (b x : ℝ) :
    upsilonBLog b (x : ℂ) = (Real.upsilonBLog b x : ℂ) := by
  simp only [upsilonBLog_def, Real.upsilonBLog_def, Complex.ofReal_re]
  split_ifs
  · rw [show (fun t ↦ upsilonBIntegrand b (x : ℂ) t) =
      fun t ↦ (Real.upsilonBIntegrand b x t : ℂ) from funext (upsilonBIntegrand_ofReal b x)]
    exact integral_ofReal
  · simp

/-! ### Exact integrand identity and strip integral representation -/

private theorem sinh_real_mul_ne_zero {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    Complex.sinh ((c : ℂ) * (t : ℂ) / 2) ≠ 0 := by
  rw [show (c : ℂ) * (t : ℂ) / 2 = ((c * t / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sinh, Complex.ofReal_ne_zero, ne_eq, Real.sinh_eq_zero]
  exact div_ne_zero (mul_ne_zero hc ht) two_ne_zero

/-- Exact pointwise decomposition of `Complex.upsilonBIntegrand` in terms of
`Complex.doubleGammaIntegrand` at `z` and `Q - z`. -/
theorem upsilonBIntegrand_eq_neg_doubleGammaIntegrand_add {b : ℝ} (hb : 0 < b) (z : ℂ)
    (t : ℝ) :
    upsilonBIntegrand b z t =
      -(doubleGammaIntegrand b z t + doubleGammaIntegrand b (doubleGammaQ b - z) t) := by
  by_cases ht : t = 0
  · subst ht; simp [upsilonBIntegrand_def, doubleGammaIntegrand_def]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hs1 : Complex.sinh ((b : ℂ) * (t : ℂ) / 2) ≠ 0 :=
    sinh_real_mul_ne_zero hb.ne' ht
  have hs2 : Complex.sinh (((b⁻¹ : ℝ) : ℂ) * (t : ℂ) / 2) ≠ 0 :=
    sinh_real_mul_ne_zero (inv_pos.mpr hb).ne' ht
  have hexp_den1 : 1 - Complex.exp (-(b : ℂ) * (t : ℂ)) =
      Complex.exp (-((b : ℂ) * (t : ℂ) / 2)) * (2 * Complex.sinh ((b : ℂ) * (t : ℂ) / 2)) := by
    rw [Complex.two_sinh, mul_sub, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero]
    congr 2; ring
  have hexp_den2 : 1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)) =
      Complex.exp (-((b⁻¹ : ℂ) * (t : ℂ) / 2)) *
        (2 * Complex.sinh (((b⁻¹ : ℝ) : ℂ) * (t : ℂ) / 2)) := by
    rw [Complex.two_sinh, Complex.ofReal_inv, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero]
    congr 2; ring
  have hQ_exp : Complex.exp (-((b : ℂ) * (t : ℂ) / 2)) *
      Complex.exp (-((b⁻¹ : ℂ) * (t : ℂ) / 2)) =
      Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) := by
    rw [← Complex.exp_add, doubleGammaQ_def]
    congr 1; push_cast; ring
  have hden_eq : (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
      (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))) =
      4 * Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) *
        (Complex.sinh ((b : ℂ) * (t : ℂ) / 2) *
          Complex.sinh (((b⁻¹ : ℝ) : ℂ) * (t : ℂ) / 2)) := by
    rw [hexp_den1, hexp_den2]
    calc _ = (Complex.exp (-((b : ℂ) * (t : ℂ) / 2)) *
          Complex.exp (-((b⁻¹ : ℂ) * (t : ℂ) / 2))) *
          (4 * (Complex.sinh ((b : ℂ) * (t : ℂ) / 2) *
            Complex.sinh (((b⁻¹ : ℝ) : ℂ) * (t : ℂ) / 2))) := by ring
      _ = _ := by rw [hQ_exp]; ring
  set w : ℂ := doubleGammaQ b / 2 - z
  have hz_eq : z = doubleGammaQ b / 2 - w := by dsimp only [w]; ring
  have hQz_eq : doubleGammaQ b - z = doubleGammaQ b / 2 + w := by dsimp only [w]; ring
  have hnum_eq : (Complex.exp (-z * (t : ℂ)) - Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) +
      (Complex.exp (-(doubleGammaQ b - z) * (t : ℂ)) -
        Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) =
      4 * Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) *
        (Complex.sinh (w * (t : ℂ) / 2)) ^ 2 := by
    have he1 : Complex.exp (-z * (t : ℂ)) =
        Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) * Complex.exp (w * (t : ℂ)) := by
      rw [← Complex.exp_add, hz_eq]; congr 1; ring
    have he2 : Complex.exp (-(doubleGammaQ b - z) * (t : ℂ)) =
        Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) * Complex.exp (-(w * (t : ℂ))) := by
      rw [← Complex.exp_add, hQz_eq]; congr 1; ring
    have he3 : (Complex.exp (w * (t : ℂ) / 2)) ^ 2 = Complex.exp (w * (t : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have he4 : (Complex.exp (-(w * (t : ℂ) / 2))) ^ 2 = Complex.exp (-(w * (t : ℂ))) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have he5 : Complex.exp (w * (t : ℂ) / 2) * Complex.exp (-(w * (t : ℂ) / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [he1, he2]
    calc Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) * Complex.exp (w * (t : ℂ)) -
          Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) +
          (Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) * Complex.exp (-(w * (t : ℂ))) -
            Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)))
        = Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) *
            (Complex.exp (w * (t : ℂ)) + Complex.exp (-(w * (t : ℂ))) - 2) := by ring
      _ = Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) *
            ((Complex.exp (w * (t : ℂ) / 2)) ^ 2 + (Complex.exp (-(w * (t : ℂ) / 2))) ^ 2 -
              2 * (Complex.exp (w * (t : ℂ) / 2) * Complex.exp (-(w * (t : ℂ) / 2)))) := by
            rw [he3, he4, he5]; ring
      _ = Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) *
            (2 * Complex.sinh (w * (t : ℂ) / 2)) ^ 2 := by
            rw [Complex.two_sinh]; ring
      _ = 4 * Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) *
            (Complex.sinh (w * (t : ℂ) / 2)) ^ 2 := by
            ring
  have hQne : Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hden_ne : (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
      (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))) ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero (mul_ne_zero (by norm_num) hQne) (mul_ne_zero hs1 hs2)
  rw [upsilonBIntegrand_def, doubleGammaIntegrand_def, doubleGammaIntegrand_def]
  have hcomb :
      -((t : ℂ)⁻¹ * ((Complex.exp (-z * (t : ℂ)) -
            Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) /
            ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
              (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
          w ^ 2 / 2 * Complex.exp (-(t : ℂ)) + (-w) / (t : ℂ)) +
        (t : ℂ)⁻¹ * ((Complex.exp (-(doubleGammaQ b - z) * (t : ℂ)) -
            Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) /
            ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
              (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
          (-w) ^ 2 / 2 * Complex.exp (-(t : ℂ)) + w / (t : ℂ))) =
      -((t : ℂ)⁻¹ * (((Complex.exp (-z * (t : ℂ)) -
            Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) +
            (Complex.exp (-(doubleGammaQ b - z) * (t : ℂ)) -
              Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)))) /
            ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
              (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
          w ^ 2 * Complex.exp (-(t : ℂ)))) := by
    field_simp [htC, hden_ne]; ring
  have hdiff1 : doubleGammaQ b / 2 - z = w := rfl
  have hdiff2 : z - doubleGammaQ b / 2 = -w := by dsimp only [w]; ring
  have hdiff3 : doubleGammaQ b / 2 - (doubleGammaQ b - z) = -w := by dsimp only [w]; ring
  have hdiff4 : doubleGammaQ b - z - doubleGammaQ b / 2 = w := by dsimp only [w]; ring
  rw [hdiff1, hdiff2, hdiff3, hdiff4, hcomb, hnum_eq, hden_eq]
  field_simp [htC, hQne, hs1, hs2]
  ring

/-- Integrability of `Complex.upsilonBIntegrand b z` on `(0, ∞)` in the strip
`0 < z.re < Q`. -/
theorem integrableOn_upsilonBIntegrand {b : ℝ} (hb : 0 < b) {z : ℂ} (hz0 : 0 < z.re)
    (hzQ : z.re < Real.doubleGammaQ b) :
    IntegrableOn (upsilonBIntegrand b z) (Ioi 0) := by
  have hzQ' : 0 < (doubleGammaQ b - z).re := by
    rw [sub_re, ← doubleGammaQ_ofReal, Complex.ofReal_re]; linarith
  have hsum :=
    ((integrableOn_doubleGammaIntegrand hb hz0).add
      (integrableOn_doubleGammaIntegrand hb hzQ')).neg
  exact hsum.congr_fun
    (fun t _ ↦ (upsilonBIntegrand_eq_neg_doubleGammaIntegrand_add hb z t).symm)
    measurableSet_Ioi

/-- Strip logarithmic identity `upsilonBLog b z = -(doubleGammaLog b z + doubleGammaLog b (Q - z))`
for `0 < b` and `0 < z.re < Q`. -/
theorem upsilonBLog_eq_neg_add_doubleGammaLog {b : ℝ} (hb : 0 < b) {z : ℂ} (hz0 : 0 < z.re)
    (hzQ : z.re < Real.doubleGammaQ b) :
    upsilonBLog b z = -(doubleGammaLog b z + doubleGammaLog b (doubleGammaQ b - z)) := by
  have hzQ' : 0 < (doubleGammaQ b - z).re := by
    rw [sub_re, ← doubleGammaQ_ofReal, Complex.ofReal_re]; linarith
  simp only [upsilonBLog_def, doubleGammaLog_def, hb, hz0, hzQ, hzQ', and_self, ↓reduceIte]
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t _ ↦ upsilonBIntegrand_eq_neg_doubleGammaIntegrand_add hb z t),
    integral_neg,
    integral_add (integrableOn_doubleGammaIntegrand hb hz0)
      (integrableOn_doubleGammaIntegrand hb hzQ')]

/-- Exponential integral representation `Υ_b(z) = exp (upsilonBLog b z)` on the strip
`0 < z.re < Q`. -/
theorem upsilonB_eq_exp_upsilonBLog {b : ℝ} (hb : 0 < b) {z : ℂ} (hz0 : 0 < z.re)
    (hzQ : z.re < Real.doubleGammaQ b) :
    upsilonB b z = Complex.exp (upsilonBLog b z) := by
  have hzQ' : 0 < (doubleGammaQ b - z).re := by
    rw [sub_re, ← doubleGammaQ_ofReal, Complex.ofReal_re]; linarith
  rw [upsilonB_def, doubleGamma_eq_exp_doubleGammaLog hb hz0,
    doubleGamma_eq_exp_doubleGammaLog hb hzQ', ← Complex.exp_add, ← Complex.exp_neg,
    upsilonBLog_eq_neg_add_doubleGammaLog hb hz0 hzQ]

/-- Holomorphy of `Complex.upsilonBLog b` on the open strip `{z : ℂ | 0 < z.re ∧ z.re < Q}`
for `0 < b`. -/
theorem differentiableOn_upsilonBLog {b : ℝ} (hb : 0 < b) :
    DifferentiableOn ℂ (upsilonBLog b) {z : ℂ | 0 < z.re ∧ z.re < Real.doubleGammaQ b} := by
  let S : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < Real.doubleGammaQ b}
  let g : ℂ → ℂ := fun z ↦ -(doubleGammaLog b z + doubleGammaLog b (doubleGammaQ b - z))
  have hg : DifferentiableOn ℂ g S := by
    have h1 : DifferentiableOn ℂ (doubleGammaLog b) S :=
      (differentiableOn_doubleGammaLog hb).mono fun _ hz ↦ hz.1
    have hsub : MapsTo (fun z : ℂ ↦ doubleGammaQ b - z) S {w : ℂ | 0 < w.re} := fun z hz ↦ by
      change 0 < (doubleGammaQ b - z).re
      rw [sub_re, ← doubleGammaQ_ofReal, Complex.ofReal_re]; exact sub_pos.mpr hz.2
    have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ doubleGammaLog b (doubleGammaQ b - z)) S :=
      (differentiableOn_doubleGammaLog hb).comp
        (differentiableOn_const _ |>.sub differentiableOn_id) hsub
    exact (h1.add h2).neg
  exact hg.congr fun z hz ↦ upsilonBLog_eq_neg_add_doubleGammaLog hb hz.1 hz.2

/-- Analyticity of `Complex.upsilonBLog b` on `{z : ℂ | 0 < z.re ∧ z.re < Q}` for `0 < b`. -/
theorem analyticOnNhd_upsilonBLog {b : ℝ} (hb : 0 < b) :
    AnalyticOnNhd ℂ (upsilonBLog b) {z : ℂ | 0 < z.re ∧ z.re < Real.doubleGammaQ b} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < Real.doubleGammaQ b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  exact (differentiableOn_upsilonBLog hb).analyticOnNhd hopen

end Complex

namespace Real

/-- Exact pointwise decomposition of `Real.upsilonBIntegrand` in terms of
`Real.doubleGammaIntegrand` at `x` and `Q - x`. -/
theorem upsilonBIntegrand_eq_neg_doubleGammaIntegrand_add {b : ℝ} (hb : 0 < b) (x t : ℝ) :
    upsilonBIntegrand b x t =
      -(doubleGammaIntegrand b x t + doubleGammaIntegrand b (doubleGammaQ b - x) t) := by
  apply Complex.ofReal_injective
  have h := Complex.upsilonBIntegrand_eq_neg_doubleGammaIntegrand_add hb (x : ℂ) t
  rw [Complex.upsilonBIntegrand_ofReal, Complex.doubleGammaIntegrand_ofReal,
    ← Complex.doubleGammaQ_ofReal, ← Complex.ofReal_sub, Complex.doubleGammaIntegrand_ofReal] at h
  push_cast at h ⊢
  exact h

/-- Integrability of `Real.upsilonBIntegrand b x` on `(0, ∞)` in the strip `0 < x < Q`. -/
theorem integrableOn_upsilonBIntegrand {b x : ℝ} (hb : 0 < b) (hx0 : 0 < x)
    (hxQ : x < doubleGammaQ b) :
    IntegrableOn (upsilonBIntegrand b x) (Ioi 0) := by
  have hz0 : 0 < (x : ℂ).re := by simpa using hx0
  have hzQ : (x : ℂ).re < doubleGammaQ b := by simpa using hxQ
  have hre : IntegrableOn (fun t ↦ (Complex.upsilonBIntegrand b (x : ℂ) t).re) (Ioi 0) :=
    Complex.reCLM.integrable_comp (Complex.integrableOn_upsilonBIntegrand hb hz0 hzQ)
  exact hre.congr_fun
    (fun t _ ↦ by simp [Complex.upsilonBIntegrand_ofReal]) measurableSet_Ioi

/-- Strip logarithmic identity `upsilonBLog b x = -(doubleGammaLog b x + doubleGammaLog b (Q - x))`
for `0 < b` and `0 < x < Q`. -/
theorem upsilonBLog_eq_neg_add_doubleGammaLog {b x : ℝ} (hb : 0 < b) (hx0 : 0 < x)
    (hxQ : x < doubleGammaQ b) :
    upsilonBLog b x = -(doubleGammaLog b x + doubleGammaLog b (doubleGammaQ b - x)) := by
  apply Complex.ofReal_injective
  have hz0 : 0 < (x : ℂ).re := by simpa using hx0
  have hzQ : (x : ℂ).re < doubleGammaQ b := by simpa using hxQ
  have h := Complex.upsilonBLog_eq_neg_add_doubleGammaLog hb hz0 hzQ
  rw [Complex.upsilonBLog_ofReal, Complex.doubleGammaLog_ofReal, ← Complex.doubleGammaQ_ofReal,
    ← Complex.ofReal_sub, Complex.doubleGammaLog_ofReal] at h
  push_cast at h ⊢
  exact h

/-- Exponential integral representation `Real.upsilonB b x = exp (upsilonBLog b x)` on the
strip `0 < x < Q`. -/
theorem upsilonB_eq_exp_upsilonBLog {b x : ℝ} (hb : 0 < b) (hx0 : 0 < x)
    (hxQ : x < doubleGammaQ b) :
    upsilonB b x = exp (upsilonBLog b x) := by
  apply Complex.ofReal_injective
  have hz0 : 0 < (x : ℂ).re := by simpa using hx0
  have hzQ : (x : ℂ).re < doubleGammaQ b := by simpa using hxQ
  have h := Complex.upsilonB_eq_exp_upsilonBLog hb hz0 hzQ
  rw [Complex.upsilonB_ofReal, Complex.upsilonBLog_ofReal, ← Complex.ofReal_exp] at h
  exact h

/-- Logarithm of `Real.upsilonB` on the strip `0 < x < Q`. -/
theorem log_upsilonB_eq_upsilonBLog {b x : ℝ} (hb : 0 < b) (hx0 : 0 < x)
    (hxQ : x < doubleGammaQ b) :
    log (upsilonB b x) = upsilonBLog b x := by
  rw [upsilonB_eq_exp_upsilonBLog hb hx0 hxQ, log_exp]

end Real

/-! ### Functional identities, positivity, zeros, and derivative at zero -/

namespace Complex

/-- Reflection symmetry `Υ_b(Q - z) = Υ_b(z)` for all `b : ℝ` and `z : ℂ`. -/
@[simp, grind =]
theorem upsilonB_symm (b : ℝ) (z : ℂ) : upsilonB b (doubleGammaQ b - z) = upsilonB b z := by
  simp only [upsilonB_def, sub_sub_cancel, mul_comm]

/-- Duality `Υ_{b⁻¹}(z) = Υ_b(z)` for all `b : ℝ` and `z : ℂ`. -/
@[simp, grind =]
theorem upsilonB_inv (b : ℝ) (z : ℂ) : upsilonB b⁻¹ z = upsilonB b z := by
  simp [upsilonB_def]

/-- Normalization `Υ_b(Q / 2) = 1` for `0 < b`. -/
@[simp, grind =]
theorem upsilonB_half_Q {b : ℝ} (hb : 0 < b) : upsilonB b (doubleGammaQ b / 2) = 1 := by
  rw [upsilonB_def, show doubleGammaQ b - doubleGammaQ b / 2 = doubleGammaQ b / 2 by ring,
    doubleGamma_half_Q hb, mul_one, inv_one]

/-- Concrete witness `Υ₁(1) = 1`. -/
@[simp, grind =]
theorem upsilonB_one_one : upsilonB 1 1 = 1 := by
  simpa using upsilonB_half_Q (b := 1) zero_lt_one

/-- Nonvanishing of `Complex.upsilonB b z` on the open strip `0 < z.re < Q` for `0 < b`. -/
theorem upsilonB_ne_zero_of_strip {b : ℝ} (hb : 0 < b) {z : ℂ} (hz0 : 0 < z.re)
    (hzQ : z.re < Real.doubleGammaQ b) :
    upsilonB b z ≠ 0 := by
  rw [upsilonB_eq_exp_upsilonBLog hb hz0 hzQ]
  exact Complex.exp_ne_zero _

/-- Totalized value `Γ_b(0) = 0` at the simple pole `z = 0` for `0 < b` (matching
`Complex.Gamma_zero`). -/
theorem doubleGamma_zero {b : ℝ} (hb : 0 < b) : doubleGamma b 0 = 0 := by
  rw [doubleGamma_eq_mul_shift hb 0, doubleGammaShiftFactor_def, mul_zero, Complex.Gamma_zero,
    mul_zero, zero_mul, mul_zero]

/-- Totalized value `Γ_b(-m * b - n * b⁻¹) = 0` at the poles on the negative lattice
`{-(m * b + n * b⁻¹) | m, n : ℕ}` for `0 < b` (matching Lean's totalization of `Complex.Gamma`
at its poles). -/
theorem doubleGamma_neg_lattice {b : ℝ} (hb : 0 < b) (m n : ℕ) :
    doubleGamma b (-(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) = 0 := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_sub]
    induction n with
    | zero => simpa using doubleGamma_zero hb
    | succ n ih =>
      rw [doubleGamma_eq_mul_shift_inv hb,
        show -(((n + 1 : ℕ) : ℂ) * ((b⁻¹ : ℝ) : ℂ)) + ((b⁻¹ : ℝ) : ℂ) =
          -((n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) by push_cast; ring,
        ih, zero_mul]
  | succ m ih =>
    rw [doubleGamma_eq_mul_shift hb,
      show -((m + 1 : ℕ) : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) + (b : ℂ) =
        -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) by push_cast; ring,
      ih, zero_mul]

/-- Zero `Υ_b(0) = 0` for `0 < b`. -/
@[simp, grind =]
theorem upsilonB_zero {b : ℝ} (hb : 0 < b) : upsilonB b 0 = 0 := by
  rw [upsilonB_def, doubleGamma_zero hb, zero_mul, inv_zero]

/-- Zero `Υ_b(Q) = 0` for `0 < b`. -/
@[simp, grind =]
theorem upsilonB_Q {b : ℝ} (hb : 0 < b) : upsilonB b (doubleGammaQ b) = 0 := by
  rw [show doubleGammaQ b = doubleGammaQ b - 0 from (sub_zero _).symm, upsilonB_symm,
    upsilonB_zero hb]

/-- Vanishing of `Complex.upsilonB` on the negative lattice `{-(m * b + n * b⁻¹) | m, n : ℕ}`
for `0 < b`. -/
theorem upsilonB_neg_lattice {b : ℝ} (hb : 0 < b) (m n : ℕ) :
    upsilonB b (-(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) = 0 := by
  rw [upsilonB_def, doubleGamma_neg_lattice hb m n, zero_mul, inv_zero]

/-- Vanishing of `Complex.upsilonB` on the positive shifted lattice
`{Q + m * b + n * b⁻¹ | m, n : ℕ}` for `0 < b`. -/
theorem upsilonB_Q_add_lattice {b : ℝ} (hb : 0 < b) (m n : ℕ) :
    upsilonB b (doubleGammaQ b + (m : ℂ) * (b : ℂ) + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) = 0 := by
  rw [← upsilonB_symm,
    show doubleGammaQ b - (doubleGammaQ b + (m : ℂ) * (b : ℂ) + (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) =
      -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) by ring]
  exact upsilonB_neg_lattice hb m n

/-- Nonvanishing of `Complex.upsilonB b z` for `0 < b` when neither `z` nor `Q - z` lies on
the zero lattice `{-(m * b + n * b⁻¹) | m, n : ℕ}`. -/
theorem upsilonB_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz1 : ∀ m n : ℕ, z ≠ -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ))
    (hz2 : ∀ m n : ℕ, doubleGammaQ b - z ≠ -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ)) :
    upsilonB b z ≠ 0 := by
  rw [upsilonB_def]
  exact inv_ne_zero (mul_ne_zero (doubleGamma_ne_zero hb hz1) (doubleGamma_ne_zero hb hz2))

/-- Shift equation `Υ_b(z + b) = (Γ(b * z) / Γ(1 - b * z)) * b ^ (1 - 2 * b * z) * Υ_b(z)`
for `0 < b` when `b * z ∉ -ℕ`. -/
theorem upsilonB_shift_add {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : ∀ n : ℕ, (b : ℂ) * z ≠ -(n : ℂ)) :
    upsilonB b (z + b) =
      (Complex.Gamma ((b : ℂ) * z) / Complex.Gamma (1 - (b : ℂ) * z)) *
        (b : ℂ) ^ (1 - 2 * (b : ℂ) * z) * upsilonB b z := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hs_ne : doubleGammaShiftFactor b z ≠ 0 := by
    refine doubleGammaShiftFactor_ne_zero hb fun n hn ↦ hz n ?_
    rw [hn]; field_simp [hbC]
  have hdg1 : doubleGamma b (z + b) = doubleGamma b z / doubleGammaShiftFactor b z :=
    eq_div_of_mul_eq hs_ne (doubleGamma_eq_mul_shift hb z).symm
  have hdg2 : doubleGamma b (doubleGammaQ b - (z + b)) =
      doubleGamma b (doubleGammaQ b - z) * doubleGammaShiftFactor b (doubleGammaQ b - (z + b)) := by
    have hsum : doubleGammaQ b - (z + b) + b = doubleGammaQ b - z := by ring
    simpa [hsum] using doubleGamma_eq_mul_shift hb (doubleGammaQ b - (z + b))
  have hbz_shift : (b : ℂ) * (doubleGammaQ b - (z + b)) = 1 - (b : ℂ) * z := by
    rw [doubleGammaQ_def]; push_cast; field_simp [hbC]; ring
  have hnbz_shift : -(b : ℂ) * (doubleGammaQ b - (z + b)) = -(1 - (b : ℂ) * z) := by
    rw [neg_mul, hbz_shift]
  have hpow : (b : ℂ) ^ (-(b : ℂ) * z + 1 / 2) / (b : ℂ) ^ (-(1 - (b : ℂ) * z) + 1 / 2) =
      (b : ℂ) ^ (1 - 2 * (b : ℂ) * z) := by
    rw [← Complex.cpow_sub _ _ hbC]
    congr 1; ring
  have hratio : doubleGammaShiftFactor b z / doubleGammaShiftFactor b (doubleGammaQ b - (z + b)) =
      (Complex.Gamma ((b : ℂ) * z) / Complex.Gamma (1 - (b : ℂ) * z)) *
        (b : ℂ) ^ (1 - 2 * (b : ℂ) * z) := by
    rw [doubleGammaShiftFactor_def, doubleGammaShiftFactor_def, hbz_shift, hnbz_shift]
    have h2pi_ne : (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hpiC)
    have hbp_ne : (b : ℂ) ^ (-(1 - (b : ℂ) * z) + 1 / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hbC)
    by_cases hG : Complex.Gamma (1 - (b : ℂ) * z) = 0
    · simp [hG]
    · rw [← hpow]; field_simp [h2pi_ne, hbp_ne, hG]
  rw [upsilonB_def, upsilonB_def, hdg1, hdg2, ← hratio]
  by_cases hsf2 : doubleGammaShiftFactor b (doubleGammaQ b - (z + b)) = 0
  · simp [hsf2]
  · rw [show doubleGamma b z / doubleGammaShiftFactor b z *
          (doubleGamma b (doubleGammaQ b - z) *
            doubleGammaShiftFactor b (doubleGammaQ b - (z + b))) =
        (doubleGamma b z * doubleGamma b (doubleGammaQ b - z)) *
          (doubleGammaShiftFactor b (doubleGammaQ b - (z + b)) / doubleGammaShiftFactor b z) by
        ring,
      mul_inv, inv_div]
    ring

/-- Dual shift equation
`Υ_b(z + b⁻¹) = (Γ(b⁻¹ * z) / Γ(1 - b⁻¹ * z)) * b ^ (2 * b⁻¹ * z - 1) * Υ_b(z)`
for `0 < b` when `b⁻¹ * z ∉ -ℕ`. -/
theorem upsilonB_shift_add_inv {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : ∀ n : ℕ, ((b⁻¹ : ℝ) : ℂ) * z ≠ -(n : ℂ)) :
    upsilonB b (z + (b⁻¹ : ℝ)) =
      (Complex.Gamma (((b⁻¹ : ℝ) : ℂ) * z) / Complex.Gamma (1 - ((b⁻¹ : ℝ) : ℂ) * z)) *
        (b : ℂ) ^ (2 * ((b⁻¹ : ℝ) : ℂ) * z - 1) * upsilonB b z := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hbiC : ((b⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hb).ne'
  have hpow : ((b⁻¹ : ℝ) : ℂ) ^ (1 - 2 * ((b⁻¹ : ℝ) : ℂ) * z) =
      (b : ℂ) ^ (2 * ((b⁻¹ : ℝ) : ℂ) * z - 1) := by
    rw [Complex.cpow_def_of_ne_zero hbiC, Complex.cpow_def_of_ne_zero hbC,
      ← Complex.ofReal_log (inv_pos.mpr hb).le, ← Complex.ofReal_log hb.le, Real.log_inv]
    congr 1; push_cast; ring
  have h := upsilonB_shift_add (inv_pos.mpr hb) (z := z) (by simpa using hz)
  simpa only [upsilonB_inv, hpow] using h

end Complex

namespace Real

/-- Reflection symmetry `Real.upsilonB b (Q - x) = Real.upsilonB b x`. -/
@[simp, grind =]
theorem upsilonB_symm (b x : ℝ) : upsilonB b (doubleGammaQ b - x) = upsilonB b x := by
  apply Complex.ofReal_injective
  rw [← Complex.upsilonB_ofReal, ← Complex.upsilonB_ofReal, Complex.ofReal_sub,
    Complex.doubleGammaQ_ofReal, Complex.upsilonB_symm]

/-- Duality `Real.upsilonB b⁻¹ x = Real.upsilonB b x`. -/
@[simp, grind =]
theorem upsilonB_inv (b x : ℝ) : upsilonB b⁻¹ x = upsilonB b x := by
  rw [upsilonB_def, upsilonB_def, Complex.upsilonB_inv]

/-- Normalization `Real.upsilonB b (Q / 2) = 1` for `0 < b`. -/
@[simp, grind =]
theorem upsilonB_half_Q {b : ℝ} (hb : 0 < b) : upsilonB b (doubleGammaQ b / 2) = 1 := by
  apply Complex.ofReal_injective
  rw [← Complex.upsilonB_ofReal, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.doubleGammaQ_ofReal, Complex.ofReal_one]
  exact Complex.upsilonB_half_Q hb

/-- Concrete witness `Real.upsilonB 1 1 = 1`. -/
@[simp, grind =]
theorem upsilonB_one_one : upsilonB 1 1 = 1 := by
  simpa using upsilonB_half_Q (b := 1) zero_lt_one

/-- Strict positivity `0 < Real.upsilonB b x` for `x ∈ (0, Q)` and `0 < b`. -/
theorem upsilonB_pos_of_mem_Ioo {b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioo 0 (doubleGammaQ b)) :
    0 < upsilonB b x := by
  rw [upsilonB_eq_exp_upsilonBLog hb hx.1 hx.2]
  exact exp_pos _

/-- Strict positivity `0 < Real.upsilonB b x` for `0 < b`, `0 < x`, and `x < Q`. -/
theorem upsilonB_pos {b x : ℝ} (hb : 0 < b) (hx0 : 0 < x) (hxQ : x < doubleGammaQ b) :
    0 < upsilonB b x :=
  upsilonB_pos_of_mem_Ioo hb ⟨hx0, hxQ⟩

/-- Totalized value `Real.doubleGamma b 0 = 0` at the pole `x = 0` for `0 < b` (matching
`Real.Gamma_zero`). -/
theorem doubleGamma_zero {b : ℝ} (hb : 0 < b) : doubleGamma b 0 = 0 := by
  rw [doubleGamma_def, Complex.ofReal_zero, Complex.doubleGamma_zero hb, Complex.zero_re]

/-- Zero `Real.upsilonB b 0 = 0` for `0 < b`. -/
@[simp, grind =]
theorem upsilonB_zero {b : ℝ} (hb : 0 < b) : upsilonB b 0 = 0 := by
  rw [upsilonB_def, Complex.ofReal_zero, Complex.upsilonB_zero hb, Complex.zero_re]

/-- Zero `Real.upsilonB b Q = 0` for `0 < b`. -/
@[simp, grind =]
theorem upsilonB_Q {b : ℝ} (hb : 0 < b) : upsilonB b (doubleGammaQ b) = 0 := by
  rw [show doubleGammaQ b = doubleGammaQ b - 0 from (sub_zero _).symm, upsilonB_symm,
    upsilonB_zero hb]

/-- Shift equation `Υ_b(x + b) = (Γ(b * x) / Γ(1 - b * x)) * b ^ (1 - 2 * b * x) * Υ_b(x)`
for `0 < b` when `b * x ∉ -ℕ`. -/
theorem upsilonB_shift_add {b x : ℝ} (hb : 0 < b) (hx : ∀ n : ℕ, b * x ≠ -(n : ℝ)) :
    upsilonB b (x + b) =
      (Real.Gamma (b * x) / Real.Gamma (1 - b * x)) * b ^ (1 - 2 * b * x) * upsilonB b x := by
  apply Complex.ofReal_injective
  have hxC : ∀ n : ℕ, (b : ℂ) * (x : ℂ) ≠ -(n : ℂ) := fun n hn ↦
    hx n (Complex.ofReal_injective (by simpa using hn))
  have h := Complex.upsilonB_shift_add hb hxC
  have hpow : (b : ℂ) ^ (1 - 2 * (b : ℂ) * (x : ℂ)) = ((b ^ (1 - 2 * b * x) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow hb.le (1 - 2 * b * x)).symm
  rw [← Complex.upsilonB_ofReal, Complex.ofReal_add, h, hpow, Complex.upsilonB_ofReal]
  have hg1 : Complex.Gamma ((b : ℂ) * (x : ℂ)) = (Real.Gamma (b * x) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.Gamma_ofReal]
  have hg2 : Complex.Gamma (1 - (b : ℂ) * (x : ℂ)) = (Real.Gamma (1 - b * x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.Gamma_ofReal]
  rw [hg1, hg2]
  push_cast; rfl

/-- Dual shift equation
`Υ_b(x + b⁻¹) = (Γ(b⁻¹ * x) / Γ(1 - b⁻¹ * x)) * b ^ (2 * b⁻¹ * x - 1) * Υ_b(x)`
for `0 < b` when `b⁻¹ * x ∉ -ℕ`. -/
theorem upsilonB_shift_add_inv {b x : ℝ} (hb : 0 < b)
    (hx : ∀ n : ℕ, b⁻¹ * x ≠ -(n : ℝ)) :
    upsilonB b (x + b⁻¹) =
      (Real.Gamma (b⁻¹ * x) / Real.Gamma (1 - b⁻¹ * x)) *
        b ^ (2 * b⁻¹ * x - 1) * upsilonB b x := by
  have hpow : (b⁻¹ : ℝ) ^ (1 - 2 * b⁻¹ * x) = b ^ (2 * b⁻¹ * x - 1) := by
    rw [Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]; congr 1; ring
  simpa only [upsilonB_inv, hpow] using upsilonB_shift_add (inv_pos.mpr hb) hx

end Real

namespace Complex

/-- Special value `Υ_b(b) = 2π / Γ_b(Q)²` for `0 < b`. -/
theorem upsilonB_self {b : ℝ} (hb : 0 < b) :
    upsilonB b (b : ℂ) = (2 * Real.pi : ℂ) / (doubleGamma b (doubleGammaQ b)) ^ 2 := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hQb : doubleGammaQ b - (b : ℂ) = ((b⁻¹ : ℝ) : ℂ) := by
    rw [doubleGammaQ_def]; push_cast; ring
  have h1 : doubleGamma b ((b⁻¹ : ℝ) : ℂ) =
      doubleGamma b (doubleGammaQ b) *
        ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (b : ℂ) ^ (-(1 / 2 : ℂ))) := by
    have h := doubleGamma_eq_mul_shift hb ((b⁻¹ : ℝ) : ℂ)
    rw [show ((b⁻¹ : ℝ) : ℂ) + (b : ℂ) = doubleGammaQ b by rw [doubleGammaQ_def]; push_cast; ring,
      doubleGammaShiftFactor_def] at h
    have harg : (b : ℂ) * ((b⁻¹ : ℝ) : ℂ) = 1 := by push_cast; exact mul_inv_cancel₀ hbC
    rwa [harg, Complex.Gamma_one, mul_one,
      show -(b : ℂ) * ((b⁻¹ : ℝ) : ℂ) + 1 / 2 = -(1 / 2 : ℂ) by rw [neg_mul, harg]; ring] at h
  have h2 : doubleGamma b (b : ℂ) = (b : ℂ) * doubleGamma b ((b⁻¹ : ℝ) : ℂ) := by
    rw [doubleGamma_b_inv_eq hb]; field_simp [hbC]
  have hpow_b : (b : ℂ) ^ (-(1 / 2 : ℂ)) * (b : ℂ) ^ (-(1 / 2 : ℂ)) = (b : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hbC, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring,
      Complex.cpow_neg_one]
  have hpow_pi : (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hpiC, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring,
      Complex.cpow_neg_one]
  rw [upsilonB_def, hQb, h2, h1]
  have hprod : ((b : ℂ) * (doubleGamma b (doubleGammaQ b) *
        ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (b : ℂ) ^ (-(1 / 2 : ℂ))))) *
      (doubleGamma b (doubleGammaQ b) *
        ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (b : ℂ) ^ (-(1 / 2 : ℂ)))) =
      (doubleGamma b (doubleGammaQ b)) ^ 2 / (2 * Real.pi : ℂ) := by
    calc _ = (doubleGamma b (doubleGammaQ b)) ^ 2 *
          ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) *
          ((b : ℂ) * ((b : ℂ) ^ (-(1 / 2 : ℂ)) * (b : ℂ) ^ (-(1 / 2 : ℂ)))) := by ring
      _ = (doubleGamma b (doubleGammaQ b)) ^ 2 * (2 * Real.pi : ℂ)⁻¹ * ((b : ℂ) * (b : ℂ)⁻¹) := by
          rw [hpow_pi, hpow_b]
      _ = _ := by rw [mul_inv_cancel₀ hbC, mul_one, div_eq_mul_inv]
  rw [hprod, inv_div]

/-- Complex differentiability and exact derivative of `Complex.upsilonB b` at `0`:
`Υ_b'(0) = 2π / Γ_b(Q)²` for `0 < b`. -/
theorem hasDerivAt_upsilonB_zero {b : ℝ} (hb : 0 < b) :
    HasDerivAt (upsilonB b) ((2 * Real.pi : ℂ) / (doubleGamma b (doubleGammaQ b)) ^ 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hQ_pos : 0 < (doubleGammaQ b).re := by
    rw [← doubleGammaQ_ofReal, Complex.ofReal_re]; exact Real.doubleGammaQ_pos hb
  have hdg_Q_ne : doubleGamma b (doubleGammaQ b) ≠ 0 := by
    rw [doubleGamma_eq_exp_doubleGammaLog hb hQ_pos]; exact Complex.exp_ne_zero _
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hcont_dg_sub : ContinuousAt (fun z : ℂ ↦ doubleGamma b (doubleGammaQ b - z)) 0 := by
    have hsub : Continuous (fun z : ℂ ↦ doubleGammaQ b - z) := continuous_const.sub continuous_id
    have hre0 : 0 < (doubleGammaQ b - (0 : ℂ)).re := by simpa using hQ_pos
    have hlog : ContinuousAt (fun z : ℂ ↦ doubleGammaLog b (doubleGammaQ b - z)) 0 :=
      ContinuousAt.comp (g := doubleGammaLog b) (f := fun z : ℂ ↦ doubleGammaQ b - z)
        ((differentiableOn_doubleGammaLog hb).continuousOn.continuousAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre0))
        (hsub.continuousAt (x := 0))
    refine hlog.cexp.congr ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).preimage
      hsub |>.mem_nhds hre0] with w hw
    exact (doubleGamma_eq_exp_doubleGammaLog hb hw).symm
  have hlim_mul : Tendsto
      (fun z : ℂ ↦ (z * doubleGamma b z) * doubleGamma b (doubleGammaQ b - z))
      (𝓝[≠] 0)
      (𝓝 ((doubleGamma b (doubleGammaQ b) / (2 * Real.pi : ℂ)) *
        doubleGamma b (doubleGammaQ b))) :=
    (tendsto_mul_doubleGamma_zero hb).mul
      (by simpa using hcont_dg_sub.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_ne :
      (doubleGamma b (doubleGammaQ b) / (2 * Real.pi : ℂ)) *
        doubleGamma b (doubleGammaQ b) ≠ 0 :=
    mul_ne_zero (div_ne_zero hdg_Q_ne hpiC) hdg_Q_ne
  have hlim_inv : Tendsto
      (fun z : ℂ ↦ ((z * doubleGamma b z) * doubleGamma b (doubleGammaQ b - z))⁻¹)
      (𝓝[≠] 0)
      (𝓝 ((2 * Real.pi : ℂ) / (doubleGamma b (doubleGammaQ b)) ^ 2)) := by
    have h := hlim_mul.inv₀ hlim_ne
    rwa [show ((doubleGamma b (doubleGammaQ b) / (2 * Real.pi : ℂ)) *
        doubleGamma b (doubleGammaQ b))⁻¹ =
      (2 * Real.pi : ℂ) / (doubleGamma b (doubleGammaQ b)) ^ 2 by field_simp] at h
  refine hlim_inv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  rw [slope_def_field, sub_zero, upsilonB_zero hb, sub_zero, upsilonB_def,
    inv_eq_one_div, div_eq_mul_inv, mul_inv]
  ring

/-- Derivative formula `deriv (Complex.upsilonB b) 0 = 2π / Γ_b(Q)²` for `0 < b`. -/
theorem deriv_upsilonB_zero {b : ℝ} (hb : 0 < b) :
    deriv (upsilonB b) 0 = (2 * Real.pi : ℂ) / (doubleGamma b (doubleGammaQ b)) ^ 2 :=
  (hasDerivAt_upsilonB_zero hb).deriv

/-- Nonvanishing of `deriv (Complex.upsilonB b) 0` for `0 < b`. -/
theorem deriv_upsilonB_zero_ne_zero {b : ℝ} (hb : 0 < b) :
    deriv (upsilonB b) 0 ≠ 0 := by
  have hQ_pos : 0 < (doubleGammaQ b).re := by
    rw [← doubleGammaQ_ofReal, Complex.ofReal_re]; exact Real.doubleGammaQ_pos hb
  have hdg_Q_ne : doubleGamma b (doubleGammaQ b) ≠ 0 := by
    rw [doubleGamma_eq_exp_doubleGammaLog hb hQ_pos]; exact Complex.exp_ne_zero _
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [deriv_upsilonB_zero hb]
  exact div_ne_zero hpiC (pow_ne_zero 2 hdg_Q_ne)

/-- Identity `deriv (Complex.upsilonB b) 0 = Complex.upsilonB b b` for `0 < b`. -/
theorem deriv_upsilonB_zero_eq_upsilonB_self {b : ℝ} (hb : 0 < b) :
    deriv (upsilonB b) 0 = upsilonB b (b : ℂ) := by
  rw [deriv_upsilonB_zero hb, upsilonB_self hb]

/-- Concrete derivative witness `deriv (Complex.upsilonB 1) 0 = 1`. -/
theorem deriv_upsilonB_one_zero : deriv (upsilonB 1) 0 = 1 := by
  rw [deriv_upsilonB_zero_eq_upsilonB_self zero_lt_one, Complex.ofReal_one, upsilonB_one_one]

end Complex

namespace Real

/-- Special value `Real.upsilonB b b = 2π / Γ_b(Q)²` for `0 < b`. -/
theorem upsilonB_self {b : ℝ} (hb : 0 < b) :
    upsilonB b b = (2 * Real.pi) / (doubleGamma b (doubleGammaQ b)) ^ 2 := by
  apply Complex.ofReal_injective
  rw [← Complex.upsilonB_ofReal, Complex.upsilonB_self hb, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Real.doubleGamma_ofReal,
    Complex.doubleGammaQ_ofReal]

/-- Real differentiability and exact derivative of `Real.upsilonB b` at `0`:
`Υ_b'(0) = 2π / Γ_b(Q)²` for `0 < b`. -/
theorem hasDerivAt_upsilonB_zero {b : ℝ} (hb : 0 < b) :
    HasDerivAt (upsilonB b) ((2 * Real.pi) / (doubleGamma b (doubleGammaQ b)) ^ 2) 0 := by
  have h := (Complex.hasDerivAt_upsilonB_zero hb).real_of_complex
  have hfun : (fun x : ℝ ↦ (Complex.upsilonB b (x : ℂ)).re) = upsilonB b := rfl
  have hval : ((2 * Real.pi : ℂ) / (Complex.doubleGamma b (Complex.doubleGammaQ b)) ^ 2).re =
      (2 * Real.pi) / (doubleGamma b (doubleGammaQ b)) ^ 2 := by
    rw [← Complex.doubleGammaQ_ofReal, ← Real.doubleGamma_ofReal]
    have hc : (2 * Real.pi : ℂ) / ((doubleGamma b (doubleGammaQ b) : ℝ) : ℂ) ^ 2 =
        (((2 * Real.pi) / (doubleGamma b (doubleGammaQ b)) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.ofReal_re]
  rwa [hfun, hval] at h

/-- Derivative formula `deriv (Real.upsilonB b) 0 = 2π / Γ_b(Q)²` for `0 < b`. -/
theorem deriv_upsilonB_zero {b : ℝ} (hb : 0 < b) :
    deriv (upsilonB b) 0 = (2 * Real.pi) / (doubleGamma b (doubleGammaQ b)) ^ 2 :=
  (hasDerivAt_upsilonB_zero hb).deriv

/-- Strict positivity `0 < deriv (Real.upsilonB b) 0` for `0 < b`. -/
theorem deriv_upsilonB_zero_pos {b : ℝ} (hb : 0 < b) : 0 < deriv (upsilonB b) 0 := by
  rw [deriv_upsilonB_zero hb]
  exact div_pos (by positivity) (sq_pos_of_pos (doubleGamma_pos hb (doubleGammaQ_pos hb)))

/-- Identity `deriv (Real.upsilonB b) 0 = Real.upsilonB b b` for `0 < b`. -/
theorem deriv_upsilonB_zero_eq_upsilonB_self {b : ℝ} (hb : 0 < b) :
    deriv (upsilonB b) 0 = upsilonB b b := by
  rw [deriv_upsilonB_zero hb, upsilonB_self hb]

/-- Concrete derivative witness `deriv (Real.upsilonB 1) 0 = 1`. -/
theorem deriv_upsilonB_one_zero : deriv (upsilonB 1) 0 = 1 := by
  rw [deriv_upsilonB_zero_eq_upsilonB_self zero_lt_one, upsilonB_one_one]

end Real

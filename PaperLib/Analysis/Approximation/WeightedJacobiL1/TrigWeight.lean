module

public import PaperLib.Analysis.Approximation.Jackson.Basic
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Trigonometric Jacobi Weights and Unweighted Trigonometric Bernstein Inequality

Develops the trigonometric-coordinate infrastructure needed for weighted $L^1([-1, 1])$ Jacobi
polynomial inequalities:

1. Exact change of variables $x = \cos\theta$ on $[-1, 1] \leftrightarrow [-\pi, \pi]$ linking
   `Polynomial.weightedL1Norm` with `jacobiWeight α β` and `jacobiPhi * jacobiWeight α β` to
   periodic integrals against `Polynomial.jacobiTrigWeight (2 * α + 1) (2 * β + 1)`.
2. Unweighted $L^1([-\pi, \pi])$ Bernstein inequality for trigonometric polynomials on
   `AddCircle (2 * π)` via Riesz's interpolation identity.

## Main declarations

* `Polynomial.jacobiTrigWeight`, `Polynomial.jacobiTrigWeight_def`,
  `Polynomial.jacobiTrigWeight_apply`, `Polynomial.jacobiTrigWeight_nonneg`,
  `Polynomial.jacobiTrigWeight_neg`, `Polynomial.jacobiTrigWeight_periodic`,
  `Polynomial.jacobiTrigWeight_add_pi`, `Polynomial.intervalIntegrable_jacobiTrigWeight`,
  `Polynomial.intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight`.
* `Polynomial.weightedL1Norm_jacobiWeight_eq_integral_trig`,
  `Polynomial.weightedL1Norm_jacobiPhi_mul_jacobiWeight_eq_integral_trig`.
* `Polynomial.eval_cos_mem_trigPolySubspace`, `Polynomial.trigPolySubspace_comp_add`,
  `Polynomial.continuous_deriv_trigPoly`, `Polynomial.intervalIntegral_norm_deriv_trigPoly_le`.

## References

* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* A. Zygmund, *Trigonometric Series*, 3rd ed., Cambridge University Press, 2002.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Polynomial Real Topology

namespace Polynomial

/-! ### Section 1: Trigonometric change of variables and weight integrability -/

section TrigSubstitution

private lemma intervalIntegral_neg_one_one_eq_zero_pi (g : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, g x = ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ := by
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := g)
    Real.continuous_cos.continuousOn (fun θ _ ↦ Real.hasDerivAt_cos θ) fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)
  simp only [Real.cos_zero, Real.cos_pi, Function.comp_apply, smul_eq_mul, neg_mul] at hsub
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  simpa [mul_comm] using (neg_inj.mp hsub).symm

private lemma intervalIntegral_neg_pi_pi_even {F : ℝ → ℝ} (hF_even : ∀ θ, F (-θ) = F θ)
    (hF_int : IntervalIntegrable F volume 0 Real.pi) :
    ∫ θ in (-Real.pi)..Real.pi, F θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, F θ := by
  have heven : (fun x ↦ F (-x)) = F := _root_.funext hF_even
  have hleft_int : IntervalIntegrable F volume (-Real.pi) 0 := by
    simpa only [neg_zero, heven] using ((IntervalIntegrable.iff_comp_neg).mp hF_int).symm
  have hleft : ∫ θ in (-Real.pi)..0, F θ = ∫ θ in (0 : ℝ)..Real.pi, F θ := by
    simpa only [neg_zero, hF_even] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) F).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hF_int, hleft, two_mul]

private lemma periodic_integral_add_right {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    ∫ u in (-Real.pi)..Real.pi, f (u + c) = ∫ u in (-Real.pi)..Real.pi, f u := by
  rw [intervalIntegral.integral_comp_add_right f c]
  have hpeq := hf.intervalIntegral_add_eq (-Real.pi + c) (-Real.pi)
  rwa [show -Real.pi + c + 2 * Real.pi = Real.pi + c by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hpeq

/-- Trigonometric Jacobi weight `|sin (θ / 2)| ^ A * |cos (θ / 2)| ^ B`. -/
def jacobiTrigWeight (A B θ : ℝ) : ℝ := |Real.sin (θ / 2)| ^ A * |Real.cos (θ / 2)| ^ B

/-- Definitional unfolding of `Polynomial.jacobiTrigWeight`. -/
theorem jacobiTrigWeight_def (A B : ℝ) :
    jacobiTrigWeight A B = fun θ ↦ |Real.sin (θ / 2)| ^ A * |Real.cos (θ / 2)| ^ B := rfl

/-- Pointwise evaluation formula for `Polynomial.jacobiTrigWeight`. -/
@[simp, grind =] theorem jacobiTrigWeight_apply (A B θ : ℝ) :
    jacobiTrigWeight A B θ = |Real.sin (θ / 2)| ^ A * |Real.cos (θ / 2)| ^ B := rfl

/-- Nonnegativity of `Polynomial.jacobiTrigWeight`. -/
theorem jacobiTrigWeight_nonneg (A B θ : ℝ) : 0 ≤ jacobiTrigWeight A B θ :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Evenness of `Polynomial.jacobiTrigWeight`. -/
@[grind =] theorem jacobiTrigWeight_neg (A B θ : ℝ) :
    jacobiTrigWeight A B (-θ) = jacobiTrigWeight A B θ := by simp [jacobiTrigWeight, neg_div]

/-- `2π`-periodicity of `Polynomial.jacobiTrigWeight`. -/
theorem jacobiTrigWeight_periodic (A B : ℝ) :
    Function.Periodic (jacobiTrigWeight A B) (2 * Real.pi) := fun θ ↦ by
  simp only [jacobiTrigWeight, show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.cos_add_pi, abs_neg]

/-- Half-period shift `θ ↦ θ + π` swaps parameters `(A, B) ↦ (B, A)` in `jacobiTrigWeight`. -/
theorem jacobiTrigWeight_add_pi (A B θ : ℝ) :
    jacobiTrigWeight A B (θ + Real.pi) = jacobiTrigWeight B A θ := by
  simp only [jacobiTrigWeight, show (θ + Real.pi) / 2 = θ / 2 + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg, mul_comm]

private lemma jacobiWeight_cos_mul_abs_sin (α β : ℝ) {θ : ℝ}
    (hsin : Real.sin (θ / 2) ≠ 0) (hcos : Real.cos (θ / 2) ≠ 0) :
    |jacobiWeight α β (Real.cos θ) * Real.sin θ| =
      2 ^ (α + β + 1) * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
  have h1 : 0 < |Real.sin (θ / 2)| := abs_pos.mpr hsin
  have h2 : 0 < |Real.cos (θ / 2)| := abs_pos.mpr hcos
  have hs : 1 - Real.cos θ = 2 * |Real.sin (θ / 2)| ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    rw [sq_abs]; linarith
  have hc : 1 + Real.cos θ = 2 * |Real.cos (θ / 2)| ^ 2 := by
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    rw [sq_abs]; linarith
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
  have hw_nn : 0 ≤ (1 - Real.cos θ) ^ α * (1 + Real.cos θ) ^ β :=
    mul_nonneg (Real.rpow_nonneg (by rw [hs]; positivity) _)
      (Real.rpow_nonneg (by rw [hc]; positivity) _)
  rw [abs_mul, jacobiWeight_def, abs_of_nonneg hw_nn, hs, hc,
    Real.mul_rpow two_pos.le (sq_nonneg _), Real.mul_rpow two_pos.le (sq_nonneg _),
    ← Real.rpow_natCast |Real.sin (θ / 2)| 2, ← Real.rpow_natCast |Real.cos (θ / 2)| 2,
    ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le, hsin_eq, abs_mul, abs_mul,
    show |(2 : ℝ)| = 2 by norm_num, jacobiTrigWeight]
  have h2a : (2 : ℝ) ^ α * (2 : ℝ) ^ β * 2 = (2 : ℝ) ^ (α + β + 1) := by
    rw [show (2 : ℝ) ^ α * (2 : ℝ) ^ β * 2 = (2 : ℝ) ^ α * (2 : ℝ) ^ β * (2 : ℝ) ^ (1 : ℝ) by
      norm_num, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  have hsa : |Real.sin (θ / 2)| ^ ((2 : ℝ) * α) * |Real.sin (θ / 2)| =
      |Real.sin (θ / 2)| ^ (2 * α + 1) := by
    nth_rw 2 [← Real.rpow_one |Real.sin (θ / 2)|]; rw [← Real.rpow_add h1]
  have hca : |Real.cos (θ / 2)| ^ ((2 : ℝ) * β) * |Real.cos (θ / 2)| =
      |Real.cos (θ / 2)| ^ (2 * β + 1) := by
    nth_rw 2 [← Real.rpow_one |Real.cos (θ / 2)|]; rw [← Real.rpow_add h2]
  calc (2 : ℝ) ^ α * |Real.sin (θ / 2)| ^ ((2 : ℝ) * α) *
        ((2 : ℝ) ^ β * |Real.cos (θ / 2)| ^ ((2 : ℝ) * β)) *
        (2 * |Real.sin (θ / 2)| * |Real.cos (θ / 2)|)
      = ((2 : ℝ) ^ α * (2 : ℝ) ^ β * 2) *
          (|Real.sin (θ / 2)| ^ ((2 : ℝ) * α) * |Real.sin (θ / 2)|) *
          (|Real.cos (θ / 2)| ^ ((2 : ℝ) * β) * |Real.cos (θ / 2)|) := by ring
    _ = _ := by rw [h2a, hsa, hca, mul_assoc]

private lemma ae_jacobiWeight_cos_mul_abs_sin_Ioo (α β : ℝ) :
    (fun θ ↦ |jacobiWeight α β (Real.cos θ) * Real.sin θ|) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun θ ↦ 2 ^ (α + β + 1) * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun θ hθ ↦ jacobiWeight_cos_mul_abs_sin α β
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])).ne'
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'

/-- Interval integrability of `Polynomial.jacobiTrigWeight A B` on every `[a, b]` when `-1 < A`
and `-1 < B`. -/
theorem intervalIntegrable_jacobiTrigWeight {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    (a b : ℝ) : IntervalIntegrable (jacobiTrigWeight A B) volume a b := by
  set α : ℝ := (A - 1) / 2; set β : ℝ := (B - 1) / 2
  have hα : -1 < α := by dsimp [α]; linarith
  have hβ : -1 < β := by dsimp [β]; linarith
  have hw_int : IntervalIntegrable (fun x ↦ |1 * jacobiWeight α β x|) volume (-1) 1 := by
    simpa only [Polynomial.eval_one] using (weightedL1Norm_poly_mem hα hβ 1).intervalIntegrable_abs
  have htrig_int : IntervalIntegrable
      (fun θ ↦ (-Real.sin θ) • |1 * jacobiWeight α β (Real.cos θ)|) volume 0 Real.pi := by
    refine (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos (a := (0 : ℝ))
      (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
      (g := fun x ↦ |1 * jacobiWeight α β x|) Real.continuous_cos.continuousOn
      (fun θ _ ↦ Real.hasDerivAt_cos θ) fun θ hθ ↦ by
        rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)).mpr ?_
    simpa only [Real.cos_zero, Real.cos_pi] using hw_int.symm
  have htrig_abs : IntervalIntegrable
      (fun θ ↦ |jacobiWeight α β (Real.cos θ) * Real.sin θ|) volume 0 Real.pi := by
    refine htrig_int.abs.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_pos.le]
    refine Eventually.of_forall fun θ hθ ↦ ?_
    have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
    simp only [smul_eq_mul, one_mul, abs_mul, abs_neg, abs_abs, abs_of_nonneg hsn]; ring
  have hscaled : IntervalIntegrable
      (fun θ ↦ 2 ^ (α + β + 1) * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ) volume 0 Real.pi := by
    refine htrig_abs.congr_ae ?_
    rw [uIoc_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_jacobiWeight_cos_mul_abs_sin_Ioo α β
  have h0 : IntervalIntegrable (jacobiTrigWeight A B) volume 0 Real.pi := by
    refine (hscaled.const_mul (2 ^ (α + β + 1))⁻¹).congr fun θ _ ↦ ?_
    rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos two_pos _).ne',
      show 2 * α + 1 = A by dsimp [α]; ring, show 2 * β + 1 = B by dsimp [β]; ring]
  have hneg : IntervalIntegrable (jacobiTrigWeight A B) volume (-Real.pi) 0 := by
    simpa only [neg_zero, _root_.funext (jacobiTrigWeight_neg A B)] using
      ((IntervalIntegrable.iff_comp_neg).mp h0).symm
  have hfull : IntervalIntegrable (jacobiTrigWeight A B) volume (-Real.pi)
      (-Real.pi + 2 * Real.pi) := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]; exact hneg.trans h0
  exact (jacobiTrigWeight_periodic A B).intervalIntegrable Real.two_pi_pos.ne' hfull a b

/-- Interval integrability of `θ ↦ ‖V θ‖ * jacobiTrigWeight A B θ` for continuous periodic `V`. -/
theorem intervalIntegrable_norm_trigPoly_mul_jacobiTrigWeight {A B : ℝ}
    (hA : -1 < A) (hB : -1 < B) (V : C(AddCircle (2 * Real.pi), ℂ)) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ ‖V (θ : AddCircle (2 * Real.pi))‖ * jacobiTrigWeight A B θ)
      volume a b :=
  (intervalIntegrable_jacobiTrigWeight hA hB a b).continuousOn_mul
    (V.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).norm.continuousOn

private lemma weightedL1Norm_eq_integral_trig_aux {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_even : ∀ θ, |F (-θ)| = |F θ|) :
    2 ^ (α + β + 1) * ∫ θ in (0 : ℝ)..Real.pi,
        |F θ| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ =
      2 ^ (α + β) * ∫ θ in (-Real.pi)..Real.pi,
        |F θ| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
  have hint : IntervalIntegrable
      (fun θ ↦ |F θ| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ) volume 0 Real.pi :=
    (intervalIntegrable_jacobiTrigWeight (by linarith) (by linarith) 0 Real.pi).continuousOn_mul
      hF_cont.abs.continuousOn
  have heven : ∀ θ : ℝ, |F (-θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) (-θ) =
      |F θ| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := fun θ ↦ by
    rw [hF_even θ, jacobiTrigWeight_neg]
  rw [intervalIntegral_neg_pi_pi_even heven hint,
    show (2 : ℝ) ^ (α + β + 1) = 2 ^ (α + β) * 2 by rw [Real.rpow_add two_pos, Real.rpow_one]]
  ring

/-- Trigonometric substitution identity expressing `weightedL1Norm (jacobiWeight α β) P` as
`2 ^ (α + β) * ∫ θ in (-π)..π, |P (cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ`. -/
theorem weightedL1Norm_jacobiWeight_eq_integral_trig {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (P : ℝ[X]) :
    weightedL1Norm (jacobiWeight α β) (fun t ↦ P.eval t) =
      2 ^ (α + β) * ∫ θ in (-Real.pi)..Real.pi,
        |P.eval (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
  rw [weightedL1Norm_def, intervalIntegral_neg_one_one_eq_zero_pi]
  have h0pi_eq : ∫ θ in (0 : ℝ)..Real.pi, |P.eval (Real.cos θ) * jacobiWeight α β (Real.cos θ)| *
      Real.sin θ =
      2 ^ (α + β + 1) * ∫ θ in (0 : ℝ)..Real.pi,
        |P.eval (Real.cos θ)| * jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hae := ae_jacobiWeight_cos_mul_abs_sin_Ioo α β
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
    refine setIntegral_congr_ae measurableSet_Ioo (hae.mono fun θ hθ_eq hθ_mem ↦ ?_)
    have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1.le hθ_mem.2.le
    rw [abs_mul, mul_assoc, ← abs_of_nonneg hsn, ← abs_mul (jacobiWeight α β (Real.cos θ)),
      hθ_eq hθ_mem]; ring
  rw [h0pi_eq]
  exact weightedL1Norm_eq_integral_trig_aux hα hβ (P.continuous.comp Real.continuous_cos)
    fun θ ↦ by rw [Real.cos_neg]

/-- Trigonometric substitution identity expressing the `jacobiPhi * jacobiWeight α β`-weighted
$L^1$ norm of `P.derivative` as the integral of `|d/dθ (P (cos θ))|` against
`jacobiTrigWeight (2 * α + 1) (2 * β + 1)`. -/
theorem weightedL1Norm_jacobiPhi_mul_jacobiWeight_eq_integral_trig {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (P : ℝ[X]) :
    weightedL1Norm (fun t ↦ jacobiPhi t * jacobiWeight α β t) (fun t ↦ P.derivative.eval t) =
      2 ^ (α + β) * ∫ θ in (-Real.pi)..Real.pi,
        |P.derivative.eval (Real.cos θ) * (-Real.sin θ)| *
          jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
  rw [weightedL1Norm_def, intervalIntegral_neg_one_one_eq_zero_pi]
  have h0pi_eq : ∫ θ in (0 : ℝ)..Real.pi,
      |P.derivative.eval (Real.cos θ) * (jacobiPhi (Real.cos θ) * jacobiWeight α β (Real.cos θ))| *
        Real.sin θ =
      2 ^ (α + β + 1) * ∫ θ in (0 : ℝ)..Real.pi,
        |P.derivative.eval (Real.cos θ) * (-Real.sin θ)| *
          jacobiTrigWeight (2 * α + 1) (2 * β + 1) θ := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hae := ae_jacobiWeight_cos_mul_abs_sin_Ioo α β
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
    refine setIntegral_congr_ae measurableSet_Ioo (hae.mono fun θ hθ_eq hθ_mem ↦ ?_)
    have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1.le hθ_mem.2.le
    rw [jacobiPhi_cos, abs_of_nonneg hsn, show P.derivative.eval (Real.cos θ) *
      (Real.sin θ * jacobiWeight α β (Real.cos θ)) =
      (P.derivative.eval (Real.cos θ) * (-Real.sin θ)) * (-(jacobiWeight α β (Real.cos θ))) by
        ring, abs_mul, abs_neg, mul_assoc, ← abs_of_nonneg hsn,
      ← abs_mul (jacobiWeight α β (Real.cos θ)), hθ_eq hθ_mem]; ring
  rw [h0pi_eq]
  exact weightedL1Norm_eq_integral_trig_aux hα hβ
    ((P.derivative.continuous.comp Real.continuous_cos).mul Real.continuous_sin.neg)
    fun θ ↦ by simp only [Real.cos_neg, Real.sin_neg, neg_neg, mul_neg, abs_neg]

end TrigSubstitution

/-! ### Section 2: Unweighted $L^1$ trigonometric Bernstein via Riesz's identity -/

section UnweightedTrigBernstein

/-- Representation of `θ ↦ P.eval (Real.cos θ)` inside
`AddCircle.trigPolySubspace (2 * π) P.natDegree`. -/
theorem eval_cos_mem_trigPolySubspace (P : ℝ[X]) :
    ∃ Q : C(AddCircle (2 * Real.pi), ℂ),
      Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) P.natDegree ∧
      ∀ θ : ℝ, Q (θ : AddCircle (2 * Real.pi)) = ((P.eval (Real.cos θ) : ℝ) : ℂ) := by
  have hpow_mem : ∀ k : ℕ,
      AddCircle.trigCosine (2 * Real.pi) 1 ^ k ∈ AddCircle.trigPolySubspace (2 * Real.pi) k := by
    intro k; induction k with
    | zero => simpa using AddCircle.one_mem_trigPolySubspace (2 * Real.pi) 0
    | succ m ih =>
      rw [pow_succ]; exact AddCircle.mul_mem_trigPolySubspace ih
        (AddCircle.trigCosine_mem_trigPolySubspace (T := 2 * Real.pi) 1)
  let Q : C(AddCircle (2 * Real.pi), ℂ) := ∑ i ∈ Finset.range (P.natDegree + 1),
    (P.coeff i : ℂ) • AddCircle.trigCosine (2 * Real.pi) 1 ^ i
  refine ⟨Q, Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (AddCircle.trigPolySubspace_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (hpow_mem i)),
    fun θ ↦ ?_⟩
  simp only [Q, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    FunLike.coe_pow, Pi.pow_apply, smul_eq_mul]
  have hcos1 : ∀ i : ℕ, (AddCircle.trigCosine (2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi))) ^ i =
      ((Real.cos θ ^ i : ℝ) : ℂ) := fun i ↦ by
    rw [AddCircle.trigCosine_coe, Nat.cast_one, mul_one,
      show 2 * Real.pi * θ / (2 * Real.pi) = θ by field_simp [Real.two_pi_pos.ne'],
      Complex.ofReal_pow]
  simp_rw [hcos1, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1; rw [P.eval_eq_sum_range]

/-- Spatial translation invariance of `AddCircle.trigPolySubspace (2 * π) N`. -/
theorem trigPolySubspace_comp_add (N : ℕ) (c : ℝ) {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) N) :
    ∃ Q' : C(AddCircle (2 * Real.pi), ℂ),
      Q' ∈ AddCircle.trigPolySubspace (2 * Real.pi) N ∧
      ∀ θ : ℝ, Q' (θ : AddCircle (2 * Real.pi)) = Q ((θ + c : ℝ) : AddCircle (2 * Real.pi)) := by
  let shift : C(AddCircle (2 * Real.pi), AddCircle (2 * Real.pi)) :=
    ⟨fun x ↦ x + (c : AddCircle (2 * Real.pi)), continuous_id.add continuous_const⟩
  refine ⟨Q.comp shift, ?_, fun θ ↦ by simp [shift]⟩
  rw [AddCircle.trigPolySubspace_def] at hQ
  induction hQ using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨k, hk, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at hk
    have hcomp : (AddCircle.fourier (T := 2 * Real.pi) k).comp shift =
        AddCircle.fourier (T := 2 * Real.pi) k (c : AddCircle (2 * Real.pi)) •
          AddCircle.fourier (T := 2 * Real.pi) k := by
      ext x
      simp only [ContinuousMap.comp_apply, shift, ContinuousMap.coe_mk, smul_apply,
        smul_eq_mul]
      rw [← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul,
        TauCeti.fourierAddChar_apply, TauCeti.fourierAddChar_apply, mul_comm]
    rw [hcomp]
    exact Submodule.smul_mem _ _ (AddCircle.fourier_mem_trigPolySubspace (abs_le.mpr hk))
  | zero =>
    change (0 : C(AddCircle (2 * Real.pi), ℂ)).comp shift ∈
      AddCircle.trigPolySubspace (2 * Real.pi) N
    rw [show (0 : C(AddCircle (2 * Real.pi), ℂ)).comp shift = 0 by ext; simp]
    exact (AddCircle.trigPolySubspace (2 * Real.pi) N).zero_mem
  | add f g _ _ ihf ihg =>
    rw [show (f + g).comp shift = f.comp shift + g.comp shift by ext; simp]
    exact Submodule.add_mem _ ihf ihg
  | smul a f _ ihf =>
    rw [show (a • f).comp shift = a • f.comp shift by ext; simp]
    exact Submodule.smul_mem _ a ihf

/-- Continuity of the real derivative `θ ↦ deriv (fun t ↦ Q (t : AddCircle (2 * π))) θ` for
trigonometric polynomials `Q ∈ AddCircle.trigPolySubspace (2 * π) N`. -/
theorem continuous_deriv_trigPoly (N : ℕ) {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) N) :
    Continuous (fun θ : ℝ ↦ deriv (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi))) θ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let dQ : C(AddCircle (2 * Real.pi), ℂ) := AddCircle.trigPolyDeriv (T := 2 * Real.pi) N ⟨Q, hQ⟩
  rw [show (fun θ : ℝ ↦ deriv (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi))) θ) =
      fun θ : ℝ ↦ dQ (θ : AddCircle (2 * Real.pi)) from
    _root_.funext fun θ ↦ AddCircle.deriv_coe_trigPoly (T := 2 * Real.pi) ⟨Q, hQ⟩ θ]
  exact dQ.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))

/-- Unweighted $L^1([-\pi, \pi])$ Bernstein inequality for trigonometric polynomials in
`AddCircle.trigPolySubspace (2 * π) N`, proved via Riesz's interpolation identity. -/
theorem intervalIntegral_norm_deriv_trigPoly_le (N : ℕ)
    {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) N) :
    ∫ θ in (-Real.pi)..Real.pi, ‖deriv (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi))) θ‖ ≤
      (N : ℝ) * ∫ θ in (-Real.pi)..Real.pi, ‖Q (θ : AddCircle (2 * Real.pi))‖ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : ∀ θ : ℝ, deriv (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi))) θ = 0 :=
      fun θ ↦ by
        rw [AddCircle.deriv_coe_trigPoly (T := 2 * Real.pi) ⟨Q, hQ⟩ θ,
          AddCircle.trigPolyDeriv_zero]
        simp
    simp only [hzero, norm_zero, intervalIntegral.integral_zero, Nat.cast_zero, zero_mul, le_refl]
  · have hpt : ∀ θ : ℝ, ‖deriv (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi))) θ‖ ≤
        ∑ m ∈ Finset.range (2 * N), |AddCircle.rieszWeight N m| *
          ‖Q ((θ + AddCircle.rieszNode (2 * Real.pi) N m : ℝ) : AddCircle (2 * Real.pi))‖ :=
      fun θ ↦ by
        rw [AddCircle.deriv_coe_eq_sum_rieszWeight (T := 2 * Real.pi) hN hQ θ,
          show 2 * (Real.pi : ℂ) / (2 * Real.pi : ℝ) = 1 by
            push_cast; field_simp [Real.pi_ne_zero], one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hint_lhs : IntervalIntegrable
        (fun θ : ℝ ↦ ‖deriv (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi))) θ‖)
        volume (-Real.pi) Real.pi :=
      (continuous_deriv_trigPoly N hQ).norm.intervalIntegrable _ _
    have hint_term : ∀ m ∈ Finset.range (2 * N), IntervalIntegrable
        (fun θ : ℝ ↦ |AddCircle.rieszWeight N m| *
          ‖Q ((θ + AddCircle.rieszNode (2 * Real.pi) N m : ℝ) : AddCircle (2 * Real.pi))‖)
        volume (-Real.pi) Real.pi := fun m _ ↦
      (continuous_const.mul ((Q.continuous.comp ((AddCircle.continuous_mk' (2 * Real.pi)).comp
        (continuous_id.add continuous_const))).norm)).intervalIntegrable _ _
    have hsum_int : IntervalIntegrable (fun u : ℝ ↦ ∑ m ∈ Finset.range (2 * N),
        |AddCircle.rieszWeight N m| *
          ‖Q ((u + AddCircle.rieszNode (2 * Real.pi) N m : ℝ) : AddCircle (2 * Real.pi))‖)
        volume (-Real.pi) Real.pi := by
      convert IntervalIntegrable.sum (Finset.range (2 * N)) hint_term; simp [Finset.sum_apply]
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_lhs
      hsum_int fun θ _ ↦ hpt θ
    rw [intervalIntegral.integral_finsetSum hint_term] at hmono
    have hper : Function.Periodic (fun θ : ℝ ↦ ‖Q (θ : AddCircle (2 * Real.pi))‖) (2 * Real.pi) :=
      fun θ ↦ by simp
    have hshift : ∀ m ∈ Finset.range (2 * N),
        ∫ θ in (-Real.pi)..Real.pi, |AddCircle.rieszWeight N m| *
          ‖Q ((θ + AddCircle.rieszNode (2 * Real.pi) N m : ℝ) : AddCircle (2 * Real.pi))‖ =
          |AddCircle.rieszWeight N m| *
            ∫ θ in (-Real.pi)..Real.pi, ‖Q (θ : AddCircle (2 * Real.pi))‖ := fun m _ ↦ by
      rw [intervalIntegral.integral_const_mul, periodic_integral_add_right hper]
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul, AddCircle.sum_abs_rieszWeight hN] at hmono
    exact hmono

end UnweightedTrigBernstein

end Polynomial
end

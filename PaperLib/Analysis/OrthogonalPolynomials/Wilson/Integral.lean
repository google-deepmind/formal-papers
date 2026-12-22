module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Wilson Weight, Exponential Moments, and the Wilson Beta Integral

This module develops the analytic measure theory and exact normalization integral for the Wilson
weight on `(0, ∞)` and `ℝ` with positive real parameters `a, b, c, d > 0`:
$$w(x; a, b, c, d) = \frac{1}{2\pi}
  \left|\frac{\Gamma(a + i x)\,\Gamma(b + i x)\,\Gamma(c + i x)\,\Gamma(d + i x)}
    {\Gamma(2 i x)}\right|^2.$$

Using vertical-line Stirling asymptotics from
`PaperLib.Analysis.SpecialFunctions.VerticalStirling`, we establish continuity on `ℝ`
(including at `x = 0`), exponential tail decay
`w(x; a, b, c, d) = O(|x|^{2(a+b+c+d)-3} e^{-2\pi |x|})`, finiteness of exponential moments
`∫ e^{\pi |x|} dw < ∞`, finiteness of all polynomial moments, and the exact Wilson beta integral
$$\int_0^\infty w(x; a, b, c, d)\,dx
  = \frac{\Gamma(a+b)\,\Gamma(a+c)\,\Gamma(a+d)\,\Gamma(b+c)\,\Gamma(b+d)\,\Gamma(c+d)}
    {\Gamma(a+b+c+d)}.$$
The proof proceeds in three (under standard Lean axioms) stages:
1. A Cauchy-Goursat rectangle contour integral on the vertical strip `|Re s| ≤ 1 / 2` yields the
   one-step parameter-shift recurrence
   `(a + b + c + d) I(a + 1, b, c, d) = (a + b)(a + c)(a + d) I(a, b, c, d)`.
2. Iterating the shift `a ↦ a + k` and applying dominated convergence with the sectorial Stirling
   asymptotics from `TauCeti.Analysis.SpecialFunctions.Gamma.Stirling` shows that the ratio of the
   integral to its Gamma formula is independent of all four parameters `(a, b, c, d)`.
3. Evaluating the resulting three-parameter constant at `b = c = d = 1 / 2` reduces via Euler's
   reflection formula to the elementary integral `2 π ∫_0^∞ x sinh(π x) / cosh(π x)^2 dx = 1`.

## Main declarations

* `Polynomial.wilsonWeight`, `Polynomial.wilsonWeight_def`, `Polynomial.wilsonMeasure`,
  `Polynomial.wilsonMeasure_def`, `Polynomial.wilsonEvenMeasure`,
  `Polynomial.wilsonEvenMeasure_def`: the Wilson weight and its half-line and even measures.
* `Polynomial.wilsonWeight_nonneg`, `Polynomial.wilsonWeight_zero`, `Polynomial.wilsonWeight_even`,
  `Polynomial.wilsonWeight_pos`, `Polynomial.wilsonWeight_swap_ab`,
  `Polynomial.wilsonWeight_swap_bc`, `Polynomial.wilsonWeight_swap_cd`,
  `Polynomial.wilsonWeight_shift_a`, `Polynomial.continuous_wilsonWeight`,
  `Polynomial.measurable_wilsonWeight`: algebraic symmetries, shift identity, and regularity.
* `Polynomial.integrable_exp_mul_abs_wilsonEvenMeasure`,
  `Polynomial.exists_pos_integrable_exp_mul_abs_wilsonEvenMeasure`,
  `Polynomial.integrable_wilsonWeight`, `Polynomial.integrableOn_Ioi_wilsonWeight`,
  `Polynomial.integrable_pow_mul_wilsonWeight`, `Polynomial.isFiniteMeasure_wilsonMeasure`,
  `Polynomial.isFiniteMeasure_wilsonEvenMeasure`: exponential moments, polynomial moments,
  integrability, and measure finiteness.
* `Polynomial.integral_Ioi_wilsonWeight`, `Polynomial.integral_wilsonWeight`,
  `Polynomial.integral_Ioi_wilsonWeight_shift_a`: the Wilson beta integral and its Pochhammer
  parameter-shift ratio.
* `Polynomial.wilsonWeight_pos_witness`, `Polynomial.integral_Ioi_wilsonWeight_half_witness`:
  non-vacuity witnesses.

## References

* Hongrui Yuan, *The Casimir on the $K$-fixed tensor square of the minimal representation of
  $G_{2(2)}$*, arXiv:2610.24656 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real ComplexConjugate Nat

namespace Polynomial

/-! ### Section 1: Wilson Weight, Measures, Symmetries, and Regularity -/

section Basic

/-- The Wilson weight function on `ℝ` with real parameters `a, b, c, d`:
`w(x; a, b, c, d) = (1 / (2 * π)) * ‖Γ(a + i x) Γ(b + i x) Γ(c + i x) Γ(d + i x) / Γ(2 i x)‖ ^ 2`.
At `x = 0`, Mathlib's convention `Γ(0) = 0` gives `w(0; a, b, c, d) = 0`, matching the continuous
extension for positive parameters `a, b, c, d > 0`. -/
noncomputable def wilsonWeight (a b c d x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ‖Complex.Gamma (a + x * Complex.I) * Complex.Gamma (b + x * Complex.I) *
      Complex.Gamma (c + x * Complex.I) * Complex.Gamma (d + x * Complex.I) /
      Complex.Gamma (2 * x * Complex.I)‖ ^ 2

/-- Definitional unfolding of `Polynomial.wilsonWeight`. -/
theorem wilsonWeight_def (a b c d x : ℝ) :
    wilsonWeight a b c d x =
      (1 / (2 * Real.pi)) *
        ‖Complex.Gamma (a + x * Complex.I) * Complex.Gamma (b + x * Complex.I) *
          Complex.Gamma (c + x * Complex.I) * Complex.Gamma (d + x * Complex.I) /
          Complex.Gamma (2 * x * Complex.I)‖ ^ 2 := by rfl

/-- The Wilson orthogonality measure on `(0, ∞)` with density `wilsonWeight a b c d`. -/
noncomputable def wilsonMeasure (a b c d : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (wilsonWeight a b c d x))

/-- Definitional unfolding of `Polynomial.wilsonMeasure`. -/
theorem wilsonMeasure_def (a b c d : ℝ) :
    wilsonMeasure a b c d =
      (volume.restrict (Set.Ioi 0)).withDensity
        (fun x ↦ ENNReal.ofReal (wilsonWeight a b c d x)) := by rfl

/-- The symmetric (even) Wilson measure on `ℝ` with density `wilsonWeight a b c d`. -/
noncomputable def wilsonEvenMeasure (a b c d : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (wilsonWeight a b c d x))

/-- Definitional unfolding of `Polynomial.wilsonEvenMeasure`. -/
theorem wilsonEvenMeasure_def (a b c d : ℝ) :
    wilsonEvenMeasure a b c d =
      volume.withDensity (fun x ↦ ENNReal.ofReal (wilsonWeight a b c d x)) := by rfl

/-- The Wilson weight is everywhere nonnegative. -/
theorem wilsonWeight_nonneg (a b c d x : ℝ) : 0 ≤ wilsonWeight a b c d x := by
  rw [wilsonWeight_def]; positivity

/-- The Wilson weight vanishes at `x = 0`. -/
@[simp]
theorem wilsonWeight_zero (a b c d : ℝ) : wilsonWeight a b c d 0 = 0 := by
  simp [wilsonWeight_def]

/-- The Wilson weight is an even function of `x`. -/
@[simp]
theorem wilsonWeight_even (a b c d x : ℝ) :
    wilsonWeight a b c d (-x) = wilsonWeight a b c d x := by
  simp only [wilsonWeight_def, norm_div, norm_mul]
  have h2 : ‖Complex.Gamma (2 * ((-x : ℝ) : ℂ) * Complex.I)‖ =
      ‖Complex.Gamma (2 * (x : ℂ) * Complex.I)‖ := by
    simpa [mul_assoc] using Complex.norm_Gamma_add_neg_mul_I 0 (2 * x)
  rw [Complex.norm_Gamma_add_neg_mul_I a x, Complex.norm_Gamma_add_neg_mul_I b x,
    Complex.norm_Gamma_add_neg_mul_I c x, Complex.norm_Gamma_add_neg_mul_I d x, h2]

/-- The Wilson weight is strictly positive for all real parameters `a, b, c, d` and every
nonzero `x ≠ 0`. -/
theorem wilsonWeight_pos {a b c d x : ℝ} (hx : x ≠ 0) :
    0 < wilsonWeight a b c d x := by
  rw [wilsonWeight_def]
  have hga := Complex.Gamma_add_mul_I_ne_zero (a := a) hx
  have hgb := Complex.Gamma_add_mul_I_ne_zero (a := b) hx
  have hgc := Complex.Gamma_add_mul_I_ne_zero (a := c) hx
  have hgd := Complex.Gamma_add_mul_I_ne_zero (a := d) hx
  have hg2 : Complex.Gamma (2 * (x : ℂ) * Complex.I) ≠ 0 := by
    simpa [mul_assoc] using Complex.Gamma_add_mul_I_ne_zero (a := 0) (mul_ne_zero two_ne_zero hx)
  have hpos : 0 < ‖Complex.Gamma (a + x * Complex.I) * Complex.Gamma (b + x * Complex.I) *
      Complex.Gamma (c + x * Complex.I) * Complex.Gamma (d + x * Complex.I) /
      Complex.Gamma (2 * x * Complex.I)‖ :=
    norm_pos_iff.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hga hgb) hgc) hgd) hg2)
  positivity

/-- Symmetry of the Wilson weight under swapping `a` and `b`. -/
theorem wilsonWeight_swap_ab (a b c d x : ℝ) :
    wilsonWeight b a c d x = wilsonWeight a b c d x := by
  simp only [wilsonWeight_def]; congr 3; ring

/-- Symmetry of the Wilson weight under swapping `b` and `c`. -/
theorem wilsonWeight_swap_bc (a b c d x : ℝ) :
    wilsonWeight a c b d x = wilsonWeight a b c d x := by
  simp only [wilsonWeight_def]; congr 3; ring

/-- Symmetry of the Wilson weight under swapping `c` and `d`. -/
theorem wilsonWeight_swap_cd (a b c d x : ℝ) :
    wilsonWeight a b d c x = wilsonWeight a b c d x := by
  simp only [wilsonWeight_def]; congr 3; ring

/-- Shifting the first parameter by `1` multiplies `wilsonWeight a b c d x` by `a ^ 2 + x ^ 2`
for `a > 0`. -/
theorem wilsonWeight_shift_a {a : ℝ} (ha : 0 < a) (b c d x : ℝ) :
    wilsonWeight (a + 1) b c d x = (a ^ 2 + x ^ 2) * wilsonWeight a b c d x := by
  have hne : (a : ℂ) + x * Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hG : Complex.Gamma (((a + 1 : ℝ) : ℂ) + x * Complex.I) =
      ((a : ℂ) + x * Complex.I) * Complex.Gamma ((a : ℂ) + x * Complex.I) := by
    rw [show (((a + 1 : ℝ) : ℂ) + x * Complex.I) = ((a : ℂ) + x * Complex.I) + 1 by
      push_cast; ring]
    exact Complex.Gamma_add_one _ hne
  have hnorm : ‖(a : ℂ) + x * Complex.I‖ ^ 2 = a ^ 2 + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  simp only [wilsonWeight_def, hG, norm_div, norm_mul, mul_pow, div_pow, hnorm]
  ring

private lemma div_Gamma_two_mul_I_eq (x : ℝ) :
    (1 : ℂ) / Complex.Gamma (2 * (x : ℂ) * Complex.I) =
      (2 * (x : ℂ) * Complex.I) / Complex.Gamma (1 + 2 * (x : ℂ) * Complex.I) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h2x : (2 * (x : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hx)) Complex.I_ne_zero
    have hG : Complex.Gamma (1 + 2 * (x : ℂ) * Complex.I) =
        (2 * (x : ℂ) * Complex.I) * Complex.Gamma (2 * (x : ℂ) * Complex.I) := by
      rw [add_comm, Complex.Gamma_add_one _ h2x]
    rw [hG, div_mul_eq_div_div, div_self h2x]

private lemma continuous_Gamma_ofReal_add_mul_I {p : ℝ} (hp : 0 < p) :
    Continuous (fun x : ℝ ↦ Complex.Gamma ((p : ℂ) + x * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hd : DifferentiableAt ℂ Complex.Gamma ((p : ℂ) + x * Complex.I) :=
    Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have harg : Continuous (fun t : ℝ ↦ (p : ℂ) + t * Complex.I) := by fun_prop
  exact hd.continuousAt.comp (f := fun t : ℝ ↦ (p : ℂ) + t * Complex.I) harg.continuousAt

private lemma continuous_inv_Gamma_two_mul_I_factor :
    Continuous (fun x : ℝ ↦
      (2 * (x : ℂ) * Complex.I) / Complex.Gamma (1 + 2 * (x : ℂ) * Complex.I)) := by
  have hden : Continuous (fun x : ℝ ↦ Complex.Gamma (1 + 2 * (x : ℂ) * Complex.I)) := by
    have h2 : Continuous (fun x : ℝ ↦ 2 * x) := continuous_const.mul continuous_id
    have heq : (fun x : ℝ ↦ Complex.Gamma (1 + 2 * (x : ℂ) * Complex.I)) =
        (fun y : ℝ ↦ Complex.Gamma (((1 : ℝ) : ℂ) + y * Complex.I)) ∘ (fun x : ℝ ↦ 2 * x) := by
      ext x; simp [mul_assoc]
    rw [heq]
    exact (continuous_Gamma_ofReal_add_mul_I one_pos).comp h2
  refine Continuous.div (by fun_prop) hden fun x ↦ Complex.Gamma_ne_zero fun m hm ↦ ?_
  have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- For positive parameters `a, b, c, d > 0`, the Wilson weight is continuous on all of `ℝ`
(including at `x = 0`, where `1 / Γ(2 i x) = 2 i x / Γ(1 + 2 i x)`). -/
theorem continuous_wilsonWeight {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Continuous (wilsonWeight a b c d) := by
  have heq : wilsonWeight a b c d = fun x : ℝ ↦
      (1 / (2 * Real.pi)) *
        ‖Complex.Gamma (a + x * Complex.I) * Complex.Gamma (b + x * Complex.I) *
          Complex.Gamma (c + x * Complex.I) * Complex.Gamma (d + x * Complex.I) *
          ((2 * (x : ℂ) * Complex.I) / Complex.Gamma (1 + 2 * (x : ℂ) * Complex.I))‖ ^ 2 := by
    ext x; rw [wilsonWeight_def, ← div_Gamma_two_mul_I_eq x, mul_one_div]
  rw [heq]
  exact continuous_const.mul
    ((((((continuous_Gamma_ofReal_add_mul_I ha).mul (continuous_Gamma_ofReal_add_mul_I hb)).mul
      (continuous_Gamma_ofReal_add_mul_I hc)).mul (continuous_Gamma_ofReal_add_mul_I hd)).mul
      continuous_inv_Gamma_two_mul_I_factor).norm.pow 2)

/-- The Wilson weight is Borel measurable for all real parameters `a, b, c, d`. -/
theorem measurable_wilsonWeight (a b c d : ℝ) : Measurable (wilsonWeight a b c d) := by
  have hcont_ne : ContinuousOn (wilsonWeight a b c d) ({0}ᶜ : Set ℝ) := by
    have hgamma : ∀ p : ℝ, ContinuousOn
        (fun x : ℝ ↦ Complex.Gamma ((p : ℂ) + x * Complex.I)) ({0}ᶜ : Set ℝ) := fun p x hx ↦ by
      have hd : DifferentiableAt ℂ Complex.Gamma ((p : ℂ) + x * Complex.I) :=
        Complex.differentiableAt_Gamma _ fun _ hm ↦ hx (by simpa using congrArg Complex.im hm)
      have harg : Continuous (fun t : ℝ ↦ (p : ℂ) + t * Complex.I) := by fun_prop
      exact (hd.continuousAt.comp (f := fun t : ℝ ↦ (p : ℂ) + t * Complex.I)
        harg.continuousAt).continuousWithinAt
    have hden_cont : ContinuousOn
        (fun x : ℝ ↦ Complex.Gamma (2 * (x : ℂ) * Complex.I)) ({0}ᶜ : Set ℝ) := fun x hx ↦ by
      have h2x : (2 * x : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hx
      have hd : DifferentiableAt ℂ Complex.Gamma (2 * (x : ℂ) * Complex.I) :=
        Complex.differentiableAt_Gamma _ fun _ hm ↦ h2x (by simpa using congrArg Complex.im hm)
      have harg : Continuous (fun t : ℝ ↦ 2 * (t : ℂ) * Complex.I) := by fun_prop
      exact (hd.continuousAt.comp (f := fun t : ℝ ↦ 2 * (t : ℂ) * Complex.I)
        harg.continuousAt).continuousWithinAt
    have hden_ne : ∀ x ∈ ({0}ᶜ : Set ℝ), Complex.Gamma (2 * (x : ℂ) * Complex.I) ≠ 0 :=
      fun x hx ↦ by
        simpa [mul_assoc] using Complex.Gamma_add_mul_I_ne_zero (a := 0)
          (mul_ne_zero two_ne_zero hx)
    refine continuousOn_const.mul ((ContinuousOn.div
      ((((hgamma a).mul (hgamma b)).mul (hgamma c)).mul (hgamma d)) hden_cont hden_ne).norm.pow 2)
  exact hcont_ne.measurable_of_countable_compl (by simp)

end Basic

/-! ### Section 2: Vertical Decay, Exponential Moments, and Integrability -/

section Integrability

private noncomputable def wilsonThreeWeight (b c d x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ‖Complex.Gamma (b + x * Complex.I) * Complex.Gamma (c + x * Complex.I) *
      Complex.Gamma (d + x * Complex.I) / Complex.Gamma (2 * x * Complex.I)‖ ^ 2

private lemma wilsonWeight_eq_norm_sq_mul_three (a b c d x : ℝ) :
    wilsonWeight a b c d x =
      ‖Complex.Gamma ((a : ℂ) + x * Complex.I)‖ ^ 2 * wilsonThreeWeight b c d x := by
  simp only [wilsonWeight_def, wilsonThreeWeight, norm_div, norm_mul, div_pow, mul_pow]
  ring

private lemma continuous_wilsonThreeWeight {b c d : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Continuous (wilsonThreeWeight b c d) := by
  have heq : wilsonThreeWeight b c d = fun x : ℝ ↦
      (1 / (2 * Real.pi)) *
        ‖Complex.Gamma (b + x * Complex.I) * Complex.Gamma (c + x * Complex.I) *
          Complex.Gamma (d + x * Complex.I) *
          ((2 * (x : ℂ) * Complex.I) / Complex.Gamma (1 + 2 * (x : ℂ) * Complex.I))‖ ^ 2 := by
    ext x; rw [wilsonThreeWeight, ← div_Gamma_two_mul_I_eq x, mul_one_div]
  rw [heq]
  exact continuous_const.mul
    (((((continuous_Gamma_ofReal_add_mul_I hb).mul (continuous_Gamma_ofReal_add_mul_I hc)).mul
      (continuous_Gamma_ofReal_add_mul_I hd)).mul
      continuous_inv_Gamma_two_mul_I_factor).norm.pow 2)

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx; dsimp only; rw [abs_of_pos hx]
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Set.Iic 0) volume := by
    have h0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |-x|)) (Set.Ici 0) volume := by
      simpa only [abs_neg] using hpos.congr_set_ae Ioi_ae_eq_Ici.symm
    have hpre : (Neg.neg ⁻¹' Set.Ici (0 : ℝ)) = Set.Iic 0 := by ext x; simp
    simpa [hpre] using h0.comp_neg
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma integrable_of_continuous_of_exp_decay {f : ℝ → ℝ} (hf : Continuous f)
    {C M c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : ℝ, 1 ≤ |x| → ‖f x‖ ≤ C * |x| ^ M * Real.exp (-c * |x|)) :
    Integrable f volume := by
  let N : ℕ := Nat.ceil (max M 0)
  have hMN : M ≤ (N : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
  have hc2 : 0 < c / 2 := half_pos hc
  let K : ℝ := max C 0 * ((N ! : ℝ) / (c / 2) ^ N)
  have htail : ∀ x : ℝ, 1 ≤ |x| → ‖f x‖ ≤ K * Real.exp (-(c / 2) * |x|) := by
    intro x hx
    have hxpos : 0 < |x| := lt_of_lt_of_le one_pos hx
    have hrpow : |x| ^ M ≤ |x| ^ N := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx hMN
    have hexp_le : ((c / 2) * |x|) ^ N / (N ! : ℝ) ≤ Real.exp ((c / 2) * |x|) :=
      Real.pow_div_factorial_le_exp _ (by positivity) N
    have hpow_le : |x| ^ N * Real.exp (-c * |x|) ≤
        ((N ! : ℝ) / (c / 2) ^ N) * Real.exp (-(c / 2) * |x|) := by
      have h1 : |x| ^ N ≤ ((N ! : ℝ) / (c / 2) ^ N) * Real.exp ((c / 2) * |x|) := by
        rw [mul_pow] at hexp_le
        have h2 : (c / 2) ^ N * |x| ^ N ≤ Real.exp ((c / 2) * |x|) * (N ! : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp hexp_le
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc2 N)]; linarith
      calc |x| ^ N * Real.exp (-c * |x|)
          ≤ (((N ! : ℝ) / (c / 2) ^ N) * Real.exp ((c / 2) * |x|)) * Real.exp (-c * |x|) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = ((N ! : ℝ) / (c / 2) ^ N) * Real.exp (-(c / 2) * |x|) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc ‖f x‖
        ≤ C * |x| ^ M * Real.exp (-c * |x|) := hbound x hx
      _ ≤ max C 0 * |x| ^ M * Real.exp (-c * |x|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_pos_of_pos hxpos _).le)
            (Real.exp_pos _).le
      _ ≤ max C 0 * (|x| ^ N * Real.exp (-c * |x|)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow (le_max_right C 0)) (Real.exp_pos _).le
      _ ≤ K * Real.exp (-(c / 2) * |x|) := by
          simpa [K, mul_assoc] using mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  let D : ℝ := max (max B 0 * Real.exp (c / 2)) K
  refine ((integrable_exp_neg_mul_abs hc2).const_mul D).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : 1 ≤ |x|
  · exact (htail x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · push Not at hx
    have hfx : ‖f x‖ ≤ max B 0 := (hB x (abs_le.mp hx.le)).trans (le_max_left B 0)
    have hexp_ge : Real.exp (-(c / 2)) ≤ Real.exp (-(c / 2) * |x|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : ‖f x‖ ≤ (max B 0 * Real.exp (c / 2)) * Real.exp (-(c / 2) * |x|) := by
      calc ‖f x‖ ≤ max B 0 := hfx
        _ = (max B 0 * Real.exp (c / 2)) * Real.exp (-(c / 2)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (max B 0 * Real.exp (c / 2)) * Real.exp (-(c / 2) * |x|) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private lemma exists_wilsonThreeWeight_tail_bound (b c d : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ |x| →
      wilsonThreeWeight b c d x ≤
        C * |x| ^ (2 * (b + c + d) - 2) * Real.exp (-Real.pi * |x|) := by
  obtain ⟨_, ub, _, hub, hgb⟩ := Complex.exists_vertical_Gamma_bounds b
  obtain ⟨_, uc, _, huc, hgc⟩ := Complex.exists_vertical_Gamma_bounds c
  obtain ⟨_, ud, _, hud, hgd⟩ := Complex.exists_vertical_Gamma_bounds d
  let C : ℝ := (1 / (2 * Real.pi)) * (ub * uc * ud / Real.sqrt Real.pi) ^ 2
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hxpos : 0 < |x| := lt_of_lt_of_le one_pos hx
  have h2x0 : (2 * x : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (abs_pos.mp hxpos)
  have hden_lo : Real.sqrt Real.pi * |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.pi * |x|) ≤
      ‖Complex.Gamma (2 * (x : ℂ) * Complex.I)‖ := by
    have h := (Complex.sqrt_two_pi_mul_lt_norm_Gamma_mul_I h2x0).le
    rw [show ((2 * x : ℝ) : ℂ) * Complex.I = 2 * (x : ℂ) * Complex.I by push_cast; ring,
      abs_mul, abs_of_pos two_pos] at h
    refine le_trans (le_of_eq ?_) h
    rw [Real.mul_rpow two_pos.le hxpos.le, Real.sqrt_mul two_pos.le,
      show (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ by
        rw [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow],
      show -Real.pi * (2 * |x|) / 2 = -Real.pi * |x| by ring]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  have hnum_hi :
      ‖Complex.Gamma (b + x * Complex.I) * Complex.Gamma (c + x * Complex.I) *
        Complex.Gamma (d + x * Complex.I)‖ ≤
      (ub * uc * ud) * |x| ^ (b + c + d - 3 / 2) * Real.exp (-3 * Real.pi * |x| / 2) := by
    simp only [norm_mul]
    have hprod : ‖Complex.Gamma (b + x * Complex.I)‖ * ‖Complex.Gamma (c + x * Complex.I)‖ *
        ‖Complex.Gamma (d + x * Complex.I)‖ ≤
        (ub * |x| ^ (b - 1 / 2) * Real.exp (-Real.pi * |x| / 2)) *
        (uc * |x| ^ (c - 1 / 2) * Real.exp (-Real.pi * |x| / 2)) *
        (ud * |x| ^ (d - 1 / 2) * Real.exp (-Real.pi * |x| / 2)) :=
      mul_le_mul (mul_le_mul (hgb x hx).2 (hgc x hx).2 (norm_nonneg _) (by positivity))
        (hgd x hx).2 (norm_nonneg _) (by positivity)
    refine hprod.trans (le_of_eq ?_)
    have hrpow : |x| ^ (b - 1 / 2) * |x| ^ (c - 1 / 2) * |x| ^ (d - 1 / 2) =
        |x| ^ (b + c + d - 3 / 2) := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
    have hexp : Real.exp (-Real.pi * |x| / 2) * Real.exp (-Real.pi * |x| / 2) *
        Real.exp (-Real.pi * |x| / 2) = Real.exp (-3 * Real.pi * |x| / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← hrpow, ← hexp]; ring
  have hquot :
      ‖Complex.Gamma (b + x * Complex.I) * Complex.Gamma (c + x * Complex.I) *
        Complex.Gamma (d + x * Complex.I) / Complex.Gamma (2 * x * Complex.I)‖ ≤
      (ub * uc * ud / Real.sqrt Real.pi) * |x| ^ (b + c + d - 1) *
        Real.exp (-Real.pi * |x| / 2) := by
    rw [norm_div]
    refine (div_le_div₀ (by positivity) hnum_hi (by positivity) hden_lo).trans (le_of_eq ?_)
    have hrpow : |x| ^ (b + c + d - 3 / 2) / |x| ^ (-(1 / 2 : ℝ)) = |x| ^ (b + c + d - 1) := by
      rw [← Real.rpow_sub hxpos]; congr 1; ring
    have hexp : Real.exp (-3 * Real.pi * |x| / 2) / Real.exp (-Real.pi * |x|) =
        Real.exp (-Real.pi * |x| / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [← hrpow, ← hexp]; field_simp
  rw [wilsonThreeWeight]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hquot 2
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (le_of_eq ?_)
  have hrpow2 : (|x| ^ (b + c + d - 1)) ^ 2 = |x| ^ (2 * (b + c + d) - 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
  have hexp2 : (Real.exp (-Real.pi * |x| / 2)) ^ 2 = Real.exp (-Real.pi * |x|) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  simp only [C, mul_pow, hrpow2, hexp2]; ring

private lemma integrableOn_Ioi_wilsonThreeWeight {b c d : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    IntegrableOn (wilsonThreeWeight b c d) (Set.Ioi 0) volume := by
  obtain ⟨C, _, hC⟩ := exists_wilsonThreeWeight_tail_bound b c d
  refine (integrable_of_continuous_of_exp_decay (continuous_wilsonThreeWeight hb hc hd)
    (C := C) (M := 2 * (b + c + d) - 2) (c := Real.pi) Real.pi_pos fun x hx ↦ ?_).integrableOn
  rw [Real.norm_of_nonneg (by rw [wilsonThreeWeight]; positivity)]
  exact hC x hx

private lemma exists_wilsonWeight_tail_bound (a b c d : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ |x| →
      wilsonWeight a b c d x ≤
        C * |x| ^ (2 * (a + b + c + d) - 3) * Real.exp (-2 * Real.pi * |x|) := by
  obtain ⟨_, ua, _, hua, ha⟩ := Complex.exists_vertical_Gamma_bounds a
  obtain ⟨C3, hC3, h3⟩ := exists_wilsonThreeWeight_tail_bound b c d
  refine ⟨ua ^ 2 * C3, by positivity, fun x hx ↦ ?_⟩
  have hxpos : 0 < |x| := lt_of_lt_of_le one_pos hx
  rw [wilsonWeight_eq_norm_sq_mul_three]
  have hsq : ‖Complex.Gamma (a + x * Complex.I)‖ ^ 2 ≤
      ua ^ 2 * |x| ^ (2 * a - 1) * Real.exp (-Real.pi * |x|) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (ha x hx).2 2).trans (le_of_eq ?_)
    have hrp : (|x| ^ (a - 1 / 2)) ^ 2 = |x| ^ (2 * a - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
    have hexp : (Real.exp (-Real.pi * |x| / 2)) ^ 2 = Real.exp (-Real.pi * |x|) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [mul_pow, hrp, hexp]
  have hw3_nn : 0 ≤ wilsonThreeWeight b c d x := by rw [wilsonThreeWeight]; positivity
  refine (mul_le_mul hsq (h3 x hx) hw3_nn (by positivity)).trans (le_of_eq ?_)
  have hrp : |x| ^ (2 * a - 1) * |x| ^ (2 * (b + c + d) - 2) =
      |x| ^ (2 * (a + b + c + d) - 3) := by
    rw [← Real.rpow_add hxpos]; congr 1; ring
  have hexp : Real.exp (-Real.pi * |x|) * Real.exp (-Real.pi * |x|) =
      Real.exp (-2 * Real.pi * |x|) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hrp, ← hexp]; ring

private lemma integrable_exp_mul_abs_mul_wilsonWeight {a b c d β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hβ : β < 2 * Real.pi) :
    Integrable (fun x : ℝ ↦ Real.exp (β * |x|) * wilsonWeight a b c d x) volume := by
  obtain ⟨C, _, hC⟩ := exists_wilsonWeight_tail_bound a b c d
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (β * |x|) * wilsonWeight a b c d x) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (continuous_wilsonWeight ha hb hc hd)
  refine integrable_of_continuous_of_exp_decay hcont (C := C) (M := 2 * (a + b + c + d) - 3)
    (c := 2 * Real.pi - β) (sub_pos.mpr hβ) fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (wilsonWeight_nonneg a b c d x))]
  calc Real.exp (β * |x|) * wilsonWeight a b c d x
      ≤ Real.exp (β * |x|) *
          (C * |x| ^ (2 * (a + b + c + d) - 3) * Real.exp (-2 * Real.pi * |x|)) :=
        mul_le_mul_of_nonneg_left (hC x hx) (Real.exp_pos _).le
    _ = C * |x| ^ (2 * (a + b + c + d) - 3) * Real.exp (-(2 * Real.pi - β) * |x|) := by
        rw [mul_left_comm, ← mul_assoc, mul_assoc (C * _), ← Real.exp_add]; congr 2; ring

/-- The exponential function `x ↦ exp (π * |x|)` is integrable with respect to the even Wilson
measure `wilsonEvenMeasure a b c d` for all `a, b, c, d > 0`. -/
theorem integrable_exp_mul_abs_wilsonEvenMeasure {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Integrable (fun x : ℝ ↦ Real.exp (Real.pi * |x|)) (wilsonEvenMeasure a b c d) := by
  rw [wilsonEvenMeasure_def, integrable_withDensity_iff
    ((measurable_wilsonWeight a b c d).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h := integrable_exp_mul_abs_mul_wilsonWeight ha hb hc hd (by linarith [Real.pi_pos])
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (wilsonWeight_nonneg a b c d x), mul_comm]

/-- The even Wilson measure admits a positive exponential moment `∫ exp (α * |x|) dμ < ∞` for all
`a, b, c, d > 0`. -/
theorem exists_pos_integrable_exp_mul_abs_wilsonEvenMeasure {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ α > 0, Integrable (fun x : ℝ ↦ Real.exp (α * |x|)) (wilsonEvenMeasure a b c d) :=
  ⟨Real.pi, Real.pi_pos, integrable_exp_mul_abs_wilsonEvenMeasure ha hb hc hd⟩

/-- For positive parameters `a, b, c, d > 0`, the Wilson weight is integrable on `ℝ`. -/
theorem integrable_wilsonWeight {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Integrable (wilsonWeight a b c d) volume := by
  simpa using integrable_exp_mul_abs_mul_wilsonWeight ha hb hc hd
    (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)

/-- For positive parameters `a, b, c, d > 0`, the Wilson weight is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_wilsonWeight {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    IntegrableOn (wilsonWeight a b c d) (Set.Ioi 0) volume :=
  (integrable_wilsonWeight ha hb hc hd).integrableOn

/-- Every polynomial moment `x ↦ x ^ k * wilsonWeight a b c d x` is integrable on `ℝ` for
`a, b, c, d > 0`. -/
theorem integrable_pow_mul_wilsonWeight {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * wilsonWeight a b c d x) volume := by
  have hexp := integrable_exp_mul_abs_mul_wilsonWeight ha hb hc hd
    (by linarith [Real.two_le_pi] : (1 : ℝ) < 2 * Real.pi)
  refine (hexp.const_mul (k ! : ℝ)).mono'
    ((continuous_pow k).mul (continuous_wilsonWeight ha hb hc hd)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (wilsonWeight_nonneg a b c d x)]
  have h1 : |x| ^ k ≤ (k ! : ℝ) * Real.exp (1 * |x|) := by
    rw [one_mul, mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k)
  calc |x| ^ k * wilsonWeight a b c d x
      ≤ ((k ! : ℝ) * Real.exp (1 * |x|)) * wilsonWeight a b c d x :=
        mul_le_mul_of_nonneg_right h1 (wilsonWeight_nonneg a b c d x)
    _ = (k ! : ℝ) * (Real.exp (1 * |x|) * wilsonWeight a b c d x) := by ring

/-- The even Wilson measure `wilsonEvenMeasure a b c d` is a finite measure for `a, b, c, d > 0`. -/
theorem isFiniteMeasure_wilsonEvenMeasure {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    IsFiniteMeasure (wilsonEvenMeasure a b c d) := by
  rw [wilsonEvenMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal (integrable_wilsonWeight ha hb hc hd).hasFiniteIntegral

/-- The Wilson measure `wilsonMeasure a b c d` on `(0, ∞)` is a finite measure for
`a, b, c, d > 0`. -/
theorem isFiniteMeasure_wilsonMeasure {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    IsFiniteMeasure (wilsonMeasure a b c d) := by
  rw [wilsonMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal
    (integrableOn_Ioi_wilsonWeight ha hb hc hd).hasFiniteIntegral

end Integrability

/-! ### Section 3: Proof of the Wilson Beta Integral -/

section WilsonIntegral

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  have h : (fun x : ℝ ↦ f |x|) = f := by
    ext x; rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, heven]
  simpa [h] using integral_comp_abs (f := f)

/-! #### Step 1: Shift Recurrence via Cauchy-Goursat on `|Re s| ≤ 1 / 2` -/

private noncomputable def wilsonContourIntegrand (a b c d : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma (a + 1 / 2 + s) * Complex.Gamma (b + 1 / 2 + s) *
    Complex.Gamma (c + 1 / 2 + s) * Complex.Gamma (d + 1 / 2 + s) *
    Complex.Gamma (a + 1 / 2 - s) * Complex.Gamma (b + 1 / 2 - s) *
    Complex.Gamma (c + 1 / 2 - s) * Complex.Gamma (d + 1 / 2 - s) *
    (Complex.sin (2 * Real.pi * s) / Real.pi)

private lemma differentiableAt_wilsonContourIntegrand {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {s : ℂ} (hs : |s.re| ≤ 1 / 2) :
    DifferentiableAt ℂ (wilsonContourIntegrand a b c d) s := by
  have hG_add : ∀ {p : ℝ}, 0 < p →
      DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((p : ℂ) + 1 / 2 + z)) s := fun {p} hp ↦ by
    have hd : DifferentiableAt ℂ Complex.Gamma ((p : ℂ) + 1 / 2 + s) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre
        linarith [(abs_le.mp hs).1, Nat.cast_nonneg (α := ℝ) m]
    exact hd.comp s ((differentiableAt_const _).add differentiableAt_id)
  have hG_sub : ∀ {p : ℝ}, 0 < p →
      DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((p : ℂ) + 1 / 2 - z)) s := fun {p} hp ↦ by
    have hd : DifferentiableAt ℂ Complex.Gamma ((p : ℂ) + 1 / 2 - s) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre
        linarith [(abs_le.mp hs).2, Nat.cast_nonneg (α := ℝ) m]
    exact hd.comp s ((differentiableAt_const _).sub differentiableAt_id)
  have hsin : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sin (2 * Real.pi * z) / Real.pi) s :=
    ((Complex.differentiable_sin.comp
      ((differentiable_const _).mul differentiable_id)).div_const _).differentiableAt
  exact (((((((((hG_add ha).mul (hG_add hb)).mul (hG_add hc)).mul (hG_add hd)).mul
    (hG_sub ha)).mul (hG_sub hb)).mul (hG_sub hc)).mul (hG_sub hd)).mul hsin)

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by simp
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) two_pos.le
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        linarith [Real.exp_le_exp.mpr (le_abs_self z.im), Real.exp_le_exp.mpr (neg_le_abs z.im)]
    _ = Real.exp |z.im| := by ring

private lemma wilsonContourIntegrand_horizontal_bound (a b c d : ℝ) :
    ∃ C > 0, ∀ u y : ℝ, |u| ≤ 1 / 2 → 1 ≤ |y| →
      ‖wilsonContourIntegrand a b c d ((u : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * |y| ^ (2 * (a + b + c + d) + 4) * Real.exp (-2 * Real.pi * |y|) := by
  obtain ⟨_, ua, _, hua, ha⟩ := Complex.exists_vertical_strip_Gamma_bounds a (a + 1)
  obtain ⟨_, ub, _, hub, hb⟩ := Complex.exists_vertical_strip_Gamma_bounds b (b + 1)
  obtain ⟨_, uc, _, huc, hc⟩ := Complex.exists_vertical_strip_Gamma_bounds c (c + 1)
  obtain ⟨_, ud, _, hud, hd⟩ := Complex.exists_vertical_strip_Gamma_bounds d (d + 1)
  refine ⟨(ua * ub * uc * ud) ^ 2 / Real.pi, by positivity, fun u y hu hy ↦ ?_⟩
  have hypos : 0 < |y| := lt_of_lt_of_le one_pos hy
  have hpm : ∀ (p M : ℝ), 0 ≤ M →
      (∀ r ∈ Set.Icc p (p + 1), ∀ t : ℝ, 1 ≤ |t| →
        ‖Complex.Gamma ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          M * |t| ^ (r - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) →
      ‖Complex.Gamma ((p : ℂ) + 1 / 2 + ((u : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        M * |y| ^ (p + 1 / 2) * Real.exp (-Real.pi * |y| / 2) ∧
      ‖Complex.Gamma ((p : ℂ) + 1 / 2 - ((u : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        M * |y| ^ (p + 1 / 2) * Real.exp (-Real.pi * |y| / 2) := fun p M hM0 hM ↦ by
    constructor
    · rw [show (p : ℂ) + 1 / 2 + ((u : ℂ) + (y : ℂ) * Complex.I) =
          (((p + 1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * Complex.I) by push_cast; ring]
      refine (hM _ ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩ y hy).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith [(abs_le.mp hu).2])) hM0)
        (Real.exp_pos _).le
    · rw [show (p : ℂ) + 1 / 2 - ((u : ℂ) + (y : ℂ) * Complex.I) =
          (((p + 1 / 2 - u : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      have hbd := hM (p + 1 / 2 - u)
        ⟨by linarith [(abs_le.mp hu).2], by linarith [(abs_le.mp hu).1]⟩ (-y) (by rwa [abs_neg])
      rw [abs_neg] at hbd
      refine hbd.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith [(abs_le.mp hu).1])) hM0)
        (Real.exp_pos _).le
  have ⟨ha1, ha2⟩ := hpm a ua hua.le (fun r hr t ht ↦ (ha r hr t ht).2)
  have ⟨hb1, hb2⟩ := hpm b ub hub.le (fun r hr t ht ↦ (hb r hr t ht).2)
  have ⟨hc1, hc2⟩ := hpm c uc huc.le (fun r hr t ht ↦ (hc r hr t ht).2)
  have ⟨hd1, hd2⟩ := hpm d ud hud.le (fun r hr t ht ↦ (hd r hr t ht).2)
  have hsin : ‖Complex.sin (2 * Real.pi * ((u : ℂ) + (y : ℂ) * Complex.I)) / Real.pi‖ ≤
      Real.exp (2 * Real.pi * |y|) / Real.pi := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine div_le_div_of_nonneg_right ((norm_sin_le_exp_abs_im _).trans (le_of_eq ?_))
      Real.pi_pos.le
    have him : (2 * (Real.pi : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)).im = 2 * Real.pi * y := by
      simp [Complex.mul_im, Complex.add_im]
    rw [him, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  rw [wilsonContourIntegrand]; simp only [norm_mul]
  have hprod :
      ‖Complex.Gamma (a + 1 / 2 + (u + y * Complex.I))‖ *
      ‖Complex.Gamma (b + 1 / 2 + (u + y * Complex.I))‖ *
      ‖Complex.Gamma (c + 1 / 2 + (u + y * Complex.I))‖ *
      ‖Complex.Gamma (d + 1 / 2 + (u + y * Complex.I))‖ *
      ‖Complex.Gamma (a + 1 / 2 - (u + y * Complex.I))‖ *
      ‖Complex.Gamma (b + 1 / 2 - (u + y * Complex.I))‖ *
      ‖Complex.Gamma (c + 1 / 2 - (u + y * Complex.I))‖ *
      ‖Complex.Gamma (d + 1 / 2 - (u + y * Complex.I))‖ *
      ‖Complex.sin (2 * Real.pi * (u + y * Complex.I)) / Real.pi‖ ≤
      (ua * |y| ^ (a + 1 / 2) * Real.exp (-Real.pi * |y| / 2)) *
      (ub * |y| ^ (b + 1 / 2) * Real.exp (-Real.pi * |y| / 2)) *
      (uc * |y| ^ (c + 1 / 2) * Real.exp (-Real.pi * |y| / 2)) *
      (ud * |y| ^ (d + 1 / 2) * Real.exp (-Real.pi * |y| / 2)) *
      (ua * |y| ^ (a + 1 / 2) * Real.exp (-Real.pi * |y| / 2)) *
      (ub * |y| ^ (b + 1 / 2) * Real.exp (-Real.pi * |y| / 2)) *
      (uc * |y| ^ (c + 1 / 2) * Real.exp (-Real.pi * |y| / 2)) *
      (ud * |y| ^ (d + 1 / 2) * Real.exp (-Real.pi * |y| / 2)) *
      (Real.exp (2 * Real.pi * |y|) / Real.pi) := by gcongr
  refine hprod.trans (le_of_eq ?_)
  have hrpow : |y| ^ (a + 1 / 2) * |y| ^ (b + 1 / 2) * |y| ^ (c + 1 / 2) * |y| ^ (d + 1 / 2) *
      |y| ^ (a + 1 / 2) * |y| ^ (b + 1 / 2) * |y| ^ (c + 1 / 2) * |y| ^ (d + 1 / 2) =
      |y| ^ (2 * (a + b + c + d) + 4) := by
    repeat rw [← Real.rpow_add hypos]
    congr 1; ring
  have hexp : Real.exp (-Real.pi * |y| / 2) * Real.exp (-Real.pi * |y| / 2) *
      Real.exp (-Real.pi * |y| / 2) * Real.exp (-Real.pi * |y| / 2) *
      Real.exp (-Real.pi * |y| / 2) * Real.exp (-Real.pi * |y| / 2) *
      Real.exp (-Real.pi * |y| / 2) * Real.exp (-Real.pi * |y| / 2) *
      Real.exp (2 * Real.pi * |y|) = Real.exp (-2 * Real.pi * |y|) := by
    repeat rw [← Real.exp_add]
    congr 1; ring
  rw [← hrpow, ← hexp]; ring

private lemma wilsonContourIntegrand_diff_eq {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (x : ℝ) :
    wilsonContourIntegrand a b c d ((1 / 2 : ℝ) + x * Complex.I) -
      wilsonContourIntegrand a b c d ((-1 / 2 : ℝ) + x * Complex.I) =
      ((2 * Real.pi *
        ((a + b) * (a + c) * (a + d) - (a + b + c + d) * (a ^ 2 + x ^ 2)) *
        wilsonWeight a b c d x : ℝ) : ℂ) := by
  by_cases hx : x = 0
  · subst hx
    have hs1 : Complex.sin (2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 0 := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = Real.pi by push_cast; ring,
        Complex.sin_pi]
    have hs2 : Complex.sin (2 * (Real.pi : ℂ) * ((-1 / 2 : ℝ) : ℂ)) = 0 := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) * ((-1 / 2 : ℝ) : ℂ) = -(Real.pi : ℂ) by push_cast; ring,
        Complex.sin_neg, Complex.sin_pi, neg_zero]
    simp only [wilsonContourIntegrand, wilsonWeight_zero, mul_zero, Complex.ofReal_zero,
      zero_mul, add_zero, hs1, hs2, zero_div, sub_self]
  · have hsin_pos : Complex.sin (2 * Real.pi * (((1 / 2 : ℝ) : ℂ) + x * Complex.I)) =
        -Complex.sin (2 * Real.pi * (x * Complex.I)) := by
      rw [show 2 * (Real.pi : ℂ) * (((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * ((x : ℂ) * Complex.I) + Real.pi by push_cast; ring,
        Complex.sin_add_pi]
    have hsin_neg : Complex.sin (2 * Real.pi * (((-1 / 2 : ℝ) : ℂ) + x * Complex.I)) =
        -Complex.sin (2 * Real.pi * (x * Complex.I)) := by
      rw [show 2 * (Real.pi : ℂ) * (((-1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * ((x : ℂ) * Complex.I) - Real.pi by push_cast; ring,
        Complex.sin_sub_pi]
    have hshift : ∀ {p : ℝ}, 0 < p →
        Complex.Gamma ((p : ℂ) + 1 / 2 + (((1 / 2 : ℝ) : ℂ) + x * Complex.I)) =
          ((p : ℂ) + x * Complex.I) * Complex.Gamma ((p : ℂ) + x * Complex.I) ∧
        Complex.Gamma ((p : ℂ) + 1 / 2 - (((1 / 2 : ℝ) : ℂ) + x * Complex.I)) =
          Complex.Gamma ((p : ℂ) - x * Complex.I) ∧
        Complex.Gamma ((p : ℂ) + 1 / 2 + (((-1 / 2 : ℝ) : ℂ) + x * Complex.I)) =
          Complex.Gamma ((p : ℂ) + x * Complex.I) ∧
        Complex.Gamma ((p : ℂ) + 1 / 2 - (((-1 / 2 : ℝ) : ℂ) + x * Complex.I)) =
          ((p : ℂ) - x * Complex.I) * Complex.Gamma ((p : ℂ) - x * Complex.I) := fun {p} hp ↦ by
      have hne1 : (p : ℂ) + x * Complex.I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hne2 : (p : ℂ) - x * Complex.I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      refine ⟨?_, by congr 1; push_cast; ring, by congr 1; push_cast; ring, ?_⟩
      · rw [show (p : ℂ) + 1 / 2 + (((1 / 2 : ℝ) : ℂ) + x * Complex.I) =
            ((p : ℂ) + x * Complex.I) + 1 by push_cast; ring, Complex.Gamma_add_one _ hne1]
      · rw [show (p : ℂ) + 1 / 2 - (((-1 / 2 : ℝ) : ℂ) + x * Complex.I) =
            ((p : ℂ) - x * Complex.I) + 1 by push_cast; ring, Complex.Gamma_add_one _ hne2]
    have ⟨ha1, ha2, ha3, ha4⟩ := hshift ha
    have ⟨hb1, hb2, hb3, hb4⟩ := hshift hb
    have ⟨hc1, hc2, hc3, hc4⟩ := hshift hc
    have ⟨hd1, hd2, hd3, hd4⟩ := hshift hd
    have hprod_conj : ∀ p : ℝ,
        Complex.Gamma ((p : ℂ) + x * Complex.I) * Complex.Gamma ((p : ℂ) - x * Complex.I) =
          ((‖Complex.Gamma ((p : ℂ) + x * Complex.I)‖ ^ 2 : ℝ) : ℂ) := fun p ↦ by
      have hconj : (p : ℂ) - x * Complex.I = conj ((p : ℂ) + x * Complex.I) := by
        apply Complex.ext <;> simp
      rw [hconj, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hrefl : -(2 * (x : ℂ) * Complex.I) *
        (Complex.sin (2 * Real.pi * (x * Complex.I)) / Real.pi) =
        ((1 / ‖Complex.Gamma (2 * (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      have h2x : (2 * x : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hx
      have h2xI : -(2 * (x : ℂ) * Complex.I) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hx))
          Complex.I_ne_zero)
      have href := Complex.Gamma_mul_Gamma_one_sub (2 * (x : ℂ) * Complex.I)
      have hG1 : Complex.Gamma (1 - 2 * (x : ℂ) * Complex.I) =
          -(2 * (x : ℂ) * Complex.I) * conj (Complex.Gamma (2 * (x : ℂ) * Complex.I)) := by
        have hconj : -(2 * (x : ℂ) * Complex.I) = conj (2 * (x : ℂ) * Complex.I) := by
          apply Complex.ext <;> simp
        rw [show (1 : ℂ) - 2 * (x : ℂ) * Complex.I = -(2 * (x : ℂ) * Complex.I) + 1 by ring,
          Complex.Gamma_add_one _ h2xI, ← Complex.Gamma_conj, ← hconj]
      rw [hG1, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        show (Real.pi : ℂ) * (2 * (x : ℂ) * Complex.I) =
          2 * Real.pi * (x * Complex.I) by ring] at href
      have hGne : ((‖Complex.Gamma (2 * (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (by
          simpa [mul_assoc] using Complex.Gamma_add_mul_I_ne_zero (a := 0) h2x)))
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hsin_ne : Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) * Complex.I)) ≠ 0 := fun h0 ↦ by
        rw [h0, div_zero] at href; exact mul_ne_zero h2xI hGne href
      have hcross : (-(2 * (x : ℂ) * Complex.I) *
          ((‖Complex.Gamma (2 * (x : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) *
          Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) * Complex.I)) = Real.pi := by
        rw [href, div_mul_cancel₀ _ hsin_ne]
      rw [Complex.ofReal_div, Complex.ofReal_one, eq_div_iff hGne, mul_div_assoc',
        div_mul_eq_mul_div, div_eq_iff hpi_ne, one_mul]
      linear_combination hcross
    have hpoly :
        ((a : ℂ) + x * Complex.I) * ((b : ℂ) + x * Complex.I) *
          ((c : ℂ) + x * Complex.I) * ((d : ℂ) + x * Complex.I) -
        ((a : ℂ) - x * Complex.I) * ((b : ℂ) - x * Complex.I) *
          ((c : ℂ) - x * Complex.I) * ((d : ℂ) - x * Complex.I) =
        (2 * (x : ℂ) * Complex.I) *
          (((a + b) * (a + c) * (a + d) - (a + b + c + d) * (a ^ 2 + x ^ 2) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [pow_two] <;> ring
    have hmain :
        wilsonContourIntegrand a b c d ((1 / 2 : ℝ) + x * Complex.I) -
        wilsonContourIntegrand a b c d ((-1 / 2 : ℝ) + x * Complex.I) =
        (((a + b) * (a + c) * (a + d) - (a + b + c + d) * (a ^ 2 + x ^ 2) : ℝ) : ℂ) *
          (((‖Complex.Gamma (a + x * Complex.I)‖ ^ 2 * ‖Complex.Gamma (b + x * Complex.I)‖ ^ 2 *
            ‖Complex.Gamma (c + x * Complex.I)‖ ^ 2 * ‖Complex.Gamma (d + x * Complex.I)‖ ^ 2 *
            (1 / ‖Complex.Gamma (2 * (x : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ)) := by
      simp only [wilsonContourIntegrand, ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4,
        hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4, hsin_pos, hsin_neg]
      calc _ = (((a : ℂ) + x * Complex.I) * ((b : ℂ) + x * Complex.I) *
              ((c : ℂ) + x * Complex.I) * ((d : ℂ) + x * Complex.I) -
            ((a : ℂ) - x * Complex.I) * ((b : ℂ) - x * Complex.I) *
              ((c : ℂ) - x * Complex.I) * ((d : ℂ) - x * Complex.I)) *
          ((Complex.Gamma (a + x * Complex.I) * Complex.Gamma (a - x * Complex.I)) *
            (Complex.Gamma (b + x * Complex.I) * Complex.Gamma (b - x * Complex.I)) *
            (Complex.Gamma (c + x * Complex.I) * Complex.Gamma (c - x * Complex.I)) *
            (Complex.Gamma (d + x * Complex.I) * Complex.Gamma (d - x * Complex.I))) *
          (-Complex.sin (2 * Real.pi * (x * Complex.I)) / Real.pi) := by ring
        _ = (((a + b) * (a + c) * (a + d) - (a + b + c + d) * (a ^ 2 + x ^ 2) : ℝ) : ℂ) *
            ((((‖Complex.Gamma (a + x * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
              ((‖Complex.Gamma (b + x * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
              ((‖Complex.Gamma (c + x * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
              ((‖Complex.Gamma (d + x * Complex.I)‖ ^ 2 : ℝ) : ℂ)) *
              (-(2 * (x : ℂ) * Complex.I) *
                (Complex.sin (2 * Real.pi * (x * Complex.I)) / Real.pi))) := by
            rw [hpoly, hprod_conj a, hprod_conj b, hprod_conj c, hprod_conj d]; ring
        _ = _ := by rw [hrefl]; push_cast; ring
    rw [hmain, wilsonWeight_def]
    simp only [norm_div, norm_mul, div_pow, mul_pow]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp

private lemma wilson_shift_recurrence {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (a + b + c + d) * ∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + 1) b c d x =
      (a + b) * (a + c) * (a + d) * ∫ x in Set.Ioi (0 : ℝ), wilsonWeight a b c d x := by
  let f : ℝ → ℝ := fun x ↦
    2 * Real.pi * ((a + b) * (a + c) * (a + d) - (a + b + c + d) * (a ^ 2 + x ^ 2)) *
      wilsonWeight a b c d x
  have hf_int : Integrable f volume := by
    refine (((integrable_wilsonWeight ha hb hc hd).const_mul
      (2 * Real.pi * ((a + b) * (a + c) * (a + d) - (a + b + c + d) * a ^ 2))).add
      ((integrable_pow_mul_wilsonWeight ha hb hc hd 2).const_mul
        (-(2 * Real.pi * (a + b + c + d))))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply, f]; ring
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          wilsonContourIntegrand a b c d (u + (-R : ℝ) * Complex.I)) -
      (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          wilsonContourIntegrand a b c d (u + (R : ℝ) * Complex.I)) +
      Complex.I • (∫ x in (-R)..R, ((f x : ℝ) : ℂ)) = 0 := fun R _ ↦ by
    let z : ℂ := (-1 / 2 : ℝ) + (-R : ℝ) * Complex.I
    let w : ℂ := (1 / 2 : ℝ) + (R : ℝ) * Complex.I
    have hzre : z.re = -1 / 2 := by simp [z]
    have hwre : w.re = 1 / 2 := by simp [w]
    have hzim : z.im = -R := by simp [z]
    have hwim : w.im = R := by simp [w]
    have hdiff : DifferentiableOn ℂ (wilsonContourIntegrand a b c d)
        (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := fun s hs ↦ by
      have hmem : s.re ∈ Set.uIcc z.re w.re := hs.1
      rw [hzre, hwre, Set.uIcc_of_le (by norm_num)] at hmem
      exact (differentiableAt_wilsonContourIntegrand ha hb hc hd
        (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩)).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (wilsonContourIntegrand a b c d) z w hdiff
    rw [hzre, hwre, hzim, hwim] at hcauchy
    have hcont : ∀ c0 : ℝ, |c0| ≤ 1 / 2 → Continuous (fun x : ℝ ↦
        wilsonContourIntegrand a b c d ((c0 : ℂ) + x * Complex.I)) := fun c0 hc0 ↦
      continuous_iff_continuousAt.mpr fun x ↦
        (differentiableAt_wilsonContourIntegrand ha hb hc hd (by simpa using hc0)).continuousAt.comp
          (f := fun t : ℝ ↦ (c0 : ℂ) + t * Complex.I) (by fun_prop : Continuous _).continuousAt
    have hint_diff :
        (∫ x in (-R)..R, wilsonContourIntegrand a b c d ((1 / 2 : ℝ) + x * Complex.I)) -
        (∫ x in (-R)..R, wilsonContourIntegrand a b c d ((-1 / 2 : ℝ) + x * Complex.I)) =
        ∫ x in (-R)..R, ((f x : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_sub
        ((hcont (1 / 2) (by norm_num)).intervalIntegrable _ _)
        ((hcont (-1 / 2) (by norm_num)).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun x _ ↦ wilsonContourIntegrand_diff_eq ha hb hc hd x
    rw [← hint_diff, smul_sub, ← add_sub_assoc]
    simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using hcauchy
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦
        ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          wilsonContourIntegrand a b c d (u + (sgn * R : ℝ) * Complex.I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    obtain ⟨C, hC, hbd⟩ := wilsonContourIntegrand_horizontal_bound a b c d
    let N : ℕ := Nat.ceil (max (2 * (a + b + c + d) + 4) 0)
    have hMN : 2 * (a + b + c + d) + 4 ≤ (N : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have hzero : Tendsto (fun R : ℝ ↦ C * R ^ N * Real.exp (-2 * Real.pi * R)) atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
        (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi))).const_mul
        (C / (2 * Real.pi) ^ N)
      rw [mul_zero] at h
      refine h.congr fun R ↦ ?_
      simp only [Function.comp_apply, id_eq, mul_pow, show -(2 * Real.pi * R) = -2 * Real.pi * R by
        ring]
      have hpi : (2 * Real.pi) ^ N ≠ 0 := by positivity
      field_simp
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    have hsgnR : |sgn * R| = R := by
      rw [abs_mul, hsgn, one_mul, abs_of_pos (lt_of_lt_of_le one_pos hR)]
    have hbound_u : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ‖wilsonContourIntegrand a b c d (u + (sgn * R : ℝ) * Complex.I)‖ ≤
          C * R ^ N * Real.exp (-2 * Real.pi * R) := fun u hu ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      have h1 := hbd u (sgn * R) (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩) (by rwa [hsgnR])
      rw [hsgnR] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le)
        (Real.exp_pos _).le)
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hR hMN
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_u
    have hlen : |(1 / 2 : ℝ) - (-1 / 2)| = 1 := by norm_num
    rw [hlen, mul_one] at hnorm
    exact hnorm
  have htop := hhoriz 1 (by norm_num)
  have hbot := hhoriz (-1) (by norm_num)
  simp only [one_mul, neg_mul] at htop hbot
  have hvert := (MeasureTheory.intervalIntegral_tendsto_integral
    (hf_int.ofReal (𝕜 := ℂ)) tendsto_neg_atTop_atBot tendsto_id).const_smul Complex.I
  have hsum0 : Tendsto (fun R : ℝ ↦
      (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        wilsonContourIntegrand a b c d (u + (-R : ℝ) * Complex.I)) -
      (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        wilsonContourIntegrand a b c d (u + (R : ℝ) * Complex.I)) +
      Complex.I • ∫ x in (-R)..R, ((f x : ℝ) : ℂ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR; exact (hrect R hR).symm)
  have hzero_c : Complex.I • ∫ x : ℝ, ((f x : ℝ) : ℂ) = 0 := by
    simpa using tendsto_nhds_unique ((hbot.sub htop).add hvert) hsum0
  have hzero_r : ∫ x : ℝ, f x = 0 := by
    rw [smul_eq_mul, mul_eq_zero] at hzero_c
    rcases hzero_c with hI | hI
    · exact absurd hI Complex.I_ne_zero
    · exact Complex.ofReal_eq_zero.mp (by rwa [integral_complex_ofReal] at hI)
  rw [integral_even_eq_two_mul_Ioi (fun x ↦ by simp only [f, neg_sq, wilsonWeight_even])] at hzero_r
  have hIoi0 : ∫ x in Set.Ioi (0 : ℝ), f x = 0 := by linarith
  have hrewrite : ∀ x : ℝ, f x =
      (2 * Real.pi * ((a + b) * (a + c) * (a + d))) * wilsonWeight a b c d x -
      (2 * Real.pi * (a + b + c + d)) * wilsonWeight (a + 1) b c d x := fun x ↦ by
    dsimp only [f]; rw [wilsonWeight_shift_a ha b c d x]; ring
  simp_rw [hrewrite] at hIoi0
  rw [MeasureTheory.integral_sub
    ((integrableOn_Ioi_wilsonWeight ha hb hc hd).const_mul _)
    ((integrableOn_Ioi_wilsonWeight (by linarith) hb hc hd).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hIoi0
  nlinarith [Real.pi_pos]

/-! #### Step 2: Stirling Ratios and Dominated Convergence as `a + k → ∞` -/

private lemma norm_Gamma_add_mul_I_le_Gamma {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ‖Complex.Gamma ((t : ℂ) + x * Complex.I)‖ ≤ Real.Gamma t := by
  rw [Complex.Gamma_eq_integral (by simp [ht]), Complex.GammaIntegral, Real.Gamma_eq_integral ht]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

private lemma abs_log_norm_Gamma_sub_stirling_le_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Real.log ‖Complex.Gamma z‖ - ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re +
      Real.log (2 * Real.pi) / 2)| ≤ 1 / (6 * ‖z‖) := by
  rw [← TauCeti.stirlingRemainder_re (Or.inl hz)]
  exact ((Complex.abs_re_le_norm _).trans_lt
    (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hz.le fun h ↦ by simp [h] at hz)).le

private lemma tendsto_norm_Gamma_add_mul_I_div_Gamma (x : ℝ) :
    Tendsto (fun t : ℝ ↦ ‖Complex.Gamma ((t : ℂ) + x * Complex.I)‖ / Real.Gamma t)
      atTop (𝓝 1) := by
  suffices hlog : Tendsto
      (fun t : ℝ ↦ Real.log ‖Complex.Gamma ((t : ℂ) + x * Complex.I)‖ - Real.log (Real.Gamma t))
      atTop (𝓝 0) by
    refine ((Real.continuous_exp.tendsto 0).comp hlog).congr' ?_ |> fun h ↦ by
      rwa [Real.exp_zero] at h
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hGs : 0 < ‖Complex.Gamma ((t : ℂ) + x * Complex.I)‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])
    simp only [Function.comp_apply, Real.exp_sub, Real.exp_log hGs,
      Real.exp_log (Real.Gamma_pos_of_pos ht)]
  let main : ℝ → ℝ := fun t ↦
    (t - 1 / 2) * Real.log (Real.sqrt (t ^ 2 + x ^ 2) / t) -
      x * Complex.arg ((t : ℂ) + x * Complex.I)
  have hmain : Tendsto main atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (t - 1 / 2) * Real.log (Real.sqrt (t ^ 2 + x ^ 2) / t))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos) :
          Tendsto (fun t : ℝ ↦ x ^ 2 / (2 * t)) atTop (𝓝 0))
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have htpos : 0 < t := lt_of_lt_of_le one_pos ht
      have hsq : Real.sqrt (t ^ 2 + x ^ 2) / t = Real.sqrt (1 + x ^ 2 / t ^ 2) := by
        nth_rw 2 [← Real.sqrt_sq htpos.le]
        rw [← Real.sqrt_div (by positivity), add_div, div_self (pow_ne_zero 2 htpos.ne')]
      have hlog_nn : 0 ≤ Real.log (Real.sqrt (1 + x ^ 2 / t ^ 2)) :=
        Real.log_nonneg (Real.one_le_sqrt.mpr
          (by linarith [div_nonneg (sq_nonneg x) (sq_nonneg t)]))
      have hlog_le : Real.log (Real.sqrt (1 + x ^ 2 / t ^ 2)) ≤ x ^ 2 / (2 * t ^ 2) := by
        rw [Real.log_sqrt (by positivity)]
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2 / t ^ 2)
        have hdiv : (x ^ 2 / t ^ 2) / 2 = x ^ 2 / (2 * t ^ 2) := by ring
        linarith
      rw [hsq, Real.norm_of_nonneg (mul_nonneg (by linarith) hlog_nn)]
      calc (t - 1 / 2) * Real.log (Real.sqrt (1 + x ^ 2 / t ^ 2))
          ≤ t * (x ^ 2 / (2 * t ^ 2)) := mul_le_mul (by linarith) hlog_le hlog_nn htpos.le
        _ = x ^ 2 / (2 * t) := by field_simp
    have h2 : Tendsto (fun t : ℝ ↦ x * Complex.arg ((t : ℂ) + x * Complex.I)) atTop (𝓝 0) := by
      have harctan : Tendsto (fun t : ℝ ↦ x * Real.arctan (x / t)) atTop (𝓝 0) := by
        simpa using ((Real.continuous_arctan.tendsto 0).comp
          (tendsto_const_nhds.div_atTop tendsto_id)).const_mul x
      refine harctan.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      congr 1
      have harg_lt : |Complex.arg ((t : ℂ) + x * Complex.I)| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [ht]))
      have htan : Real.tan (Complex.arg ((t : ℂ) + x * Complex.I)) = x / t := by
        rw [Complex.tan_arg]; simp
      rw [← htan, Real.arctan_tan (abs_lt.mp harg_lt).1 (abs_lt.mp harg_lt).2]
    simpa [main] using h1.sub h2
  have herr : Tendsto (fun t : ℝ ↦
      (Real.log ‖Complex.Gamma ((t : ℂ) + x * Complex.I)‖ - Real.log (Real.Gamma t)) - main t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun t : ℝ ↦ (1 / 3 : ℝ) / t) atTop (𝓝 0))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hst1 := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := (t : ℂ) + x * Complex.I)
      (by simp [ht])
    have hst2 := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := (t : ℂ)) (by simp [ht])
    have hnorm_s : ‖(t : ℂ) + x * Complex.I‖ = Real.sqrt (t ^ 2 + x ^ 2) :=
      Complex.norm_add_mul_I t x
    have hnorm_s_ge : t ≤ Real.sqrt (t ^ 2 + x ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq ht.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos ht).le,
      Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.arg_ofReal_of_nonneg ht.le] at hst2
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hst2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, hnorm_s] at hst1
    have hlog_div : Real.log (Real.sqrt (t ^ 2 + x ^ 2) / t) =
        Real.log (Real.sqrt (t ^ 2 + x ^ 2)) - Real.log t :=
      Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' ht.ne'
    have hdiff_eq :
        (Real.log ‖Complex.Gamma ((t : ℂ) + x * Complex.I)‖ - Real.log (Real.Gamma t)) - main t =
        (Real.log ‖Complex.Gamma ((t : ℂ) + x * Complex.I)‖ -
          ((t - 1 / 2) * Real.log (Real.sqrt (t ^ 2 + x ^ 2)) -
            x * Complex.arg ((t : ℂ) + x * Complex.I) - t + Real.log (2 * Real.pi) / 2)) -
        (Real.log (Real.Gamma t) -
          ((t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2)) := by
      dsimp only [main]; rw [hlog_div]; ring
    rw [Real.norm_eq_abs, hdiff_eq]
    have hdiv : 1 / (6 * Real.sqrt (t ^ 2 + x ^ 2)) ≤ 1 / (6 * t) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    calc _ ≤ |Real.log ‖Complex.Gamma ((t : ℂ) + x * Complex.I)‖ - _| +
            |Real.log (Real.Gamma t) - _| := abs_sub _ _
      _ ≤ 1 / (6 * Real.sqrt (t ^ 2 + x ^ 2)) + 1 / (6 * t) := add_le_add hst1 hst2
      _ ≤ 1 / (6 * t) + 1 / (6 * t) := add_le_add hdiv le_rfl
      _ = (1 / 3 : ℝ) / t := by ring
  simpa using herr.add hmain

private lemma tendsto_Gamma_add_div_Gamma_mul_rpow (u : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.Gamma (t + u) / (Real.Gamma t * t ^ u)) atTop (𝓝 1) := by
  suffices hlog : Tendsto
      (fun t : ℝ ↦ Real.log (Real.Gamma (t + u)) - Real.log (Real.Gamma t) - u * Real.log t)
      atTop (𝓝 0) by
    refine ((Real.continuous_exp.tendsto 0).comp hlog).congr' ?_ |> fun h ↦ by
      rwa [Real.exp_zero] at h
    filter_upwards [Filter.eventually_gt_atTop (max 0 (-u))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htu : 0 < t + u := by linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) (-u)) ht]
    simp only [Function.comp_apply, Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos htu),
      Real.exp_log (Real.Gamma_pos_of_pos ht0), Real.rpow_def_of_pos ht0, div_div, mul_comm u]
  let main : ℝ → ℝ := fun t ↦ (t + u - 1 / 2) * Real.log (1 + u / t) - u
  have hmain : Tendsto main atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.log (1 + u / t)) atTop (𝓝 u) := by
      by_cases hu : u = 0
      · subst hu; simp
      · have hderiv := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
        simp only [Real.log_one, sub_zero, inv_one, smul_eq_mul] at hderiv
        have hcomp : Tendsto (fun t : ℝ ↦ (u / t)⁻¹ * Real.log (1 + u / t)) atTop (𝓝 1) :=
          hderiv.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.div_atTop tendsto_id) (by
              filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
              exact div_ne_zero hu ht.ne'))
        have hmul := hcomp.const_mul u
        rw [mul_one] at hmul
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht; field_simp
    have h2 : Tendsto (fun t : ℝ ↦ (u - 1 / 2) * Real.log (1 + u / t)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ 1 + u / t) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp harg).const_mul (u - 1 / 2)
    have h3 := (h1.sub (tendsto_const_nhds (x := u))).add h2
    simp only [sub_self, zero_add] at h3
    exact h3.congr fun t ↦ by dsimp only [main]; ring
  have herr : Tendsto (fun t : ℝ ↦
      (Real.log (Real.Gamma (t + u)) - Real.log (Real.Gamma t) - u * Real.log t) - main t)
      atTop (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ ↦ (1 / 6 : ℝ) / (t + u) + (1 / 6 : ℝ) / t) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 / 6 : ℝ))).div_atTop
        (tendsto_id.atTop_add (tendsto_const_nhds (x := u)))).add
        ((tendsto_const_nhds (x := (1 / 6 : ℝ))).div_atTop tendsto_id)
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [Filter.eventually_gt_atTop (max 0 (-u))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htu : 0 < t + u := by linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) (-u)) ht]
    have hst : ∀ {r : ℝ}, 0 < r →
        |Real.log (Real.Gamma r) - ((r - 1 / 2) * Real.log r - r + Real.log (2 * Real.pi) / 2)| ≤
          (1 / 6 : ℝ) / r := fun {r} hr ↦ by
      have h := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := (r : ℂ)) (by simp [hr])
      rw [Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hr).le, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Complex.arg_ofReal_of_nonneg hr.le] at h
      simpa only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        show (1 : ℝ) / (6 * r) = (1 / 6 : ℝ) / r by ring] using h
    have hlog_div : Real.log (1 + u / t) = Real.log (t + u) - Real.log t := by
      rw [show 1 + u / t = (t + u) / t by field_simp, Real.log_div htu.ne' ht0.ne']
    have hdiff_eq :
        (Real.log (Real.Gamma (t + u)) - Real.log (Real.Gamma t) - u * Real.log t) - main t =
        (Real.log (Real.Gamma (t + u)) -
          ((t + u - 1 / 2) * Real.log (t + u) - (t + u) + Real.log (2 * Real.pi) / 2)) -
        (Real.log (Real.Gamma t) -
          ((t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2)) := by
      dsimp only [main]; rw [hlog_div]; ring
    rw [Real.norm_eq_abs, hdiff_eq]
    exact (abs_sub _ _).trans (add_le_add (hst htu) (hst ht0))
  simpa using herr.add hmain

private noncomputable def wilsonGammaFormula (a b c d : ℝ) : ℝ :=
  Real.Gamma (a + b) * Real.Gamma (a + c) * Real.Gamma (a + d) *
    Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d) /
    Real.Gamma (a + b + c + d)

private lemma wilsonGammaFormula_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < wilsonGammaFormula a b c d := by
  rw [wilsonGammaFormula]
  have h1 := Real.Gamma_pos_of_pos (add_pos ha hb)
  have h2 := Real.Gamma_pos_of_pos (add_pos ha hc)
  have h3 := Real.Gamma_pos_of_pos (add_pos ha hd)
  have h4 := Real.Gamma_pos_of_pos (add_pos hb hc)
  have h5 := Real.Gamma_pos_of_pos (add_pos hb hd)
  have h6 := Real.Gamma_pos_of_pos (add_pos hc hd)
  have h7 := Real.Gamma_pos_of_pos (by linarith : 0 < a + b + c + d)
  positivity

private lemma wilson_ratio_eq_three_integral {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∫ x in Set.Ioi (0 : ℝ), wilsonWeight a b c d x) / wilsonGammaFormula a b c d =
      (∫ x in Set.Ioi (0 : ℝ), wilsonThreeWeight b c d x) /
        (Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d)) := by
  have hconst : ∀ k : ℕ,
      (∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + k) b c d x) / wilsonGammaFormula (a + k) b c d =
        (∫ x in Set.Ioi (0 : ℝ), wilsonWeight a b c d x) / wilsonGammaFormula a b c d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hak : 0 < a + k := by positivity
      have hrec := wilson_shift_recurrence hak hb hc hd
      have hR : wilsonGammaFormula (a + k + 1) b c d =
          ((a + k + b) * (a + k + c) * (a + k + d) / (a + k + b + c + d)) *
            wilsonGammaFormula (a + k) b c d := by
        simp only [wilsonGammaFormula]
        rw [show a + k + 1 + b + c + d = (a + k + b + c + d) + 1 by ring,
          show a + k + 1 + b = (a + k + b) + 1 by ring,
          show a + k + 1 + c = (a + k + c) + 1 by ring,
          show a + k + 1 + d = (a + k + d) + 1 by ring,
          Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith),
          Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]
        have hGden : Real.Gamma (a + k + b + c + d) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith)).ne'
        have hsum : a + k + b + c + d ≠ 0 := by linarith
        field_simp
      rw [Nat.cast_succ, ← add_assoc, hR]
      have hpos1 : a + k + b + c + d ≠ 0 := by linarith
      have hpos2 : (a + k + b) * (a + k + c) * (a + k + d) ≠ 0 := by positivity
      have hI : ∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + k + 1) b c d x =
          ((a + k + b) * (a + k + c) * (a + k + d) / (a + k + b + c + d)) *
            ∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + k) b c d x := by
        rw [div_mul_eq_mul_div, eq_div_iff hpos1]; linarith
      rw [hI, mul_div_mul_left _ _ (div_ne_zero hpos2 hpos1), ih]
  have hshift_top : Tendsto (fun k : ℕ ↦ a + (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop
  have hnum_lim : Tendsto
      (fun k : ℕ ↦ (∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + k) b c d x) /
        Real.Gamma (a + k) ^ 2)
      atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), wilsonThreeWeight b c d x)) := by
    let F : ℕ → ℝ → ℝ := fun k x ↦
      (‖Complex.Gamma (((a + k : ℝ) : ℂ) + x * Complex.I)‖ / Real.Gamma (a + k)) ^ 2 *
        wilsonThreeWeight b c d x
    have hF_eq : ∀ k : ℕ,
        (∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + k) b c d x) / Real.Gamma (a + k) ^ 2 =
          ∫ x in Set.Ioi (0 : ℝ), F k x := fun k ↦ by
      rw [← MeasureTheory.integral_div]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [F, wilsonWeight_eq_norm_sq_mul_three]; ring
    simp_rw [hF_eq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (wilsonThreeWeight b c d) ?_ (integrableOn_Ioi_wilsonThreeWeight hb hc hd) ?_ ?_
    · intro k
      exact ((((continuous_Gamma_ofReal_add_mul_I (by positivity : 0 < a + k)).norm.div_const
        _).pow 2).mul (continuous_wilsonThreeWeight hb hc hd)).aestronglyMeasurable
    · intro k
      refine ae_of_all _ fun x ↦ ?_
      have hak : 0 < a + k := by positivity
      have hGt : 0 < Real.Gamma (a + k) := Real.Gamma_pos_of_pos hak
      have hle1 : ‖Complex.Gamma (((a + k : ℝ) : ℂ) + x * Complex.I)‖ / Real.Gamma (a + k) ≤ 1 :=
        (div_le_one hGt).mpr (norm_Gamma_add_mul_I_le_Gamma hak x)
      have hsq1 : (‖Complex.Gamma (((a + k : ℝ) : ℂ) + x * Complex.I)‖ /
          Real.Gamma (a + k)) ^ 2 ≤ 1 := by
        nlinarith [div_nonneg
          (norm_nonneg (Complex.Gamma (((a + k : ℝ) : ℂ) + x * Complex.I))) hGt.le]
      have hw3_nn : 0 ≤ wilsonThreeWeight b c d x := by rw [wilsonThreeWeight]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw3_nn)]
      simpa using mul_le_mul_of_nonneg_right hsq1 hw3_nn
    · refine ae_of_all _ fun x ↦ ?_
      have h := (((tendsto_norm_Gamma_add_mul_I_div_Gamma x).comp hshift_top).pow 2).mul_const
        (wilsonThreeWeight b c d x)
      simpa only [one_pow, one_mul, Function.comp_apply, F] using h
  have hden_lim : Tendsto
      (fun k : ℕ ↦ wilsonGammaFormula (a + k) b c d / Real.Gamma (a + k) ^ 2)
      atTop (𝓝 (Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d))) := by
    have hcomp : ∀ u : ℝ, Tendsto
        (fun k : ℕ ↦ Real.Gamma ((a + k) + u) / (Real.Gamma (a + k) * (a + k) ^ u))
        atTop (𝓝 1) := fun u ↦ (tendsto_Gamma_add_div_Gamma_mul_rpow u).comp hshift_top
    have hlim := ((((hcomp b).mul (hcomp c)).mul (hcomp d)).div (hcomp (b + c + d))
      one_ne_zero).mul_const (Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d))
    simp only [mul_one, div_one, one_mul] at hlim
    refine hlim.congr fun k ↦ ?_
    have hak : 0 < a + (k : ℝ) := by positivity
    have hGk : Real.Gamma (a + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hak).ne'
    have hGsum : Real.Gamma (a + (k : ℝ) + (b + c + d)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hrpow : (a + (k : ℝ)) ^ b * (a + (k : ℝ)) ^ c * (a + (k : ℝ)) ^ d =
        (a + (k : ℝ)) ^ (b + c + d) := by
      rw [← Real.rpow_add hak, ← Real.rpow_add hak]
    have hrb : (a + (k : ℝ)) ^ b ≠ 0 := (Real.rpow_pos_of_pos hak _).ne'
    have hrc : (a + (k : ℝ)) ^ c ≠ 0 := (Real.rpow_pos_of_pos hak _).ne'
    have hrd : (a + (k : ℝ)) ^ d ≠ 0 := (Real.rpow_pos_of_pos hak _).ne'
    have hrne : (a + (k : ℝ)) ^ (b + c + d) ≠ 0 := (Real.rpow_pos_of_pos hak _).ne'
    dsimp only [Pi.div_apply, Pi.mul_apply]
    simp only [wilsonGammaFormula,
      show a + (k : ℝ) + b + c + d = a + (k : ℝ) + (b + c + d) by ring]
    field_simp [hGk, hGsum, hrb, hrc, hrd, hrne]
    rw [hrpow]
  have hden_ne : Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d) ≠ 0 := by
    have h1 := Real.Gamma_pos_of_pos (add_pos hb hc)
    have h2 := Real.Gamma_pos_of_pos (add_pos hb hd)
    have h3 := Real.Gamma_pos_of_pos (add_pos hc hd)
    positivity
  have hconst_lim : Tendsto
      (fun k : ℕ ↦ ((∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + k) b c d x) /
        Real.Gamma (a + k) ^ 2) / (wilsonGammaFormula (a + k) b c d / Real.Gamma (a + k) ^ 2))
      atTop (𝓝 ((∫ x in Set.Ioi (0 : ℝ), wilsonWeight a b c d x) /
        wilsonGammaFormula a b c d)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [div_div_div_cancel_right₀ (pow_ne_zero 2 (Real.Gamma_pos_of_pos (by positivity)).ne'),
      hconst k]
  exact tendsto_nhds_unique hconst_lim (hnum_lim.div hden_lim hden_ne)

/-! #### Step 3: Elementary Evaluation `J(1/2, 1/2, 1/2) = 1` -/

private lemma norm_Gamma_half_add_mul_I_sq (x : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℝ) + x * Complex.I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * x) := by
  have href := Complex.Gamma_mul_Gamma_one_sub (((1 / 2 : ℝ) : ℂ) + x * Complex.I)
  have hconj : (1 : ℂ) - (((1 / 2 : ℝ) : ℂ) + x * Complex.I) =
      conj (((1 / 2 : ℝ) : ℂ) + x * Complex.I) := by
    apply Complex.ext <;> simp; norm_num
  have hsin : Complex.sin ((Real.pi : ℂ) * (((1 / 2 : ℝ) : ℂ) + x * Complex.I)) =
      (Real.cosh (Real.pi * x) : ℂ) := by
    rw [show (Real.pi : ℂ) * (((1 / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I) =
        ((Real.pi * x : ℝ) : ℂ) * Complex.I + Real.pi / 2 by push_cast; ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hconj, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
    hsin] at href
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_div] using href)

private lemma wilsonThreeWeight_half_eq {x : ℝ} (hx : 0 < x) :
    wilsonThreeWeight (1 / 2) (1 / 2) (1 / 2) x =
      2 * Real.pi * x * Real.sinh (Real.pi * x) / Real.cosh (Real.pi * x) ^ 2 := by
  have hden : ‖Complex.Gamma (2 * (x : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (4 * x * Real.sinh (Real.pi * x) * Real.cosh (Real.pi * x)) := by
    have h := Complex.norm_Gamma_mul_I_sq (mul_pos two_pos hx).ne'
    rw [show ((2 * x : ℝ) : ℂ) * Complex.I = 2 * (x : ℂ) * Complex.I by push_cast; ring,
      abs_of_pos (mul_pos two_pos hx), show Real.pi * (2 * x) = 2 * (Real.pi * x) by ring,
      Real.sinh_two_mul] at h
    rw [h]; ring
  rw [wilsonThreeWeight]
  simp only [norm_div, norm_mul, div_pow, mul_pow, norm_Gamma_half_add_mul_I_sq, hden]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcosh : Real.cosh (Real.pi * x) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh : Real.sinh (Real.pi * x) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx)).ne'
  field_simp; norm_num

private lemma integral_Ioi_wilsonThreeWeight_half :
    ∫ x in Set.Ioi (0 : ℝ), wilsonThreeWeight (1 / 2) (1 / 2) (1 / 2) x = 1 := by
  let F : ℝ → ℝ := fun x ↦
    (2 / Real.pi) * Real.arctan (Real.sinh (Real.pi * x)) - 2 * x / Real.cosh (Real.pi * x)
  let f' : ℝ → ℝ := fun x ↦
    2 * Real.pi * x * Real.sinh (Real.pi * x) / Real.cosh (Real.pi * x) ^ 2
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (f' x) x := fun x _ ↦ by
    have hpx : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hsinh := (Real.hasDerivAt_sinh (Real.pi * x)).comp x hpx
    have hcosh := (Real.hasDerivAt_cosh (Real.pi * x)).comp x hpx
    have h1 := ((Real.hasDerivAt_arctan (Real.sinh (Real.pi * x))).comp x hsinh).const_mul
      (2 / Real.pi)
    have h2 := (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ) :
      HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x).div hcosh (Real.cosh_pos _).ne'
    refine (h1.sub h2).congr_deriv ?_
    have hch_sq : 1 + Real.sinh (Real.pi * x) ^ 2 = Real.cosh (Real.pi * x) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * x)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hch : Real.cosh (Real.pi * x) ≠ 0 := (Real.cosh_pos _).ne'
    dsimp only [f', Function.comp_apply]
    rw [hch_sq]; field_simp; ring
  have hf'_int : IntegrableOn f' (Set.Ioi 0) volume :=
    (integrableOn_Ioi_wilsonThreeWeight (by norm_num) (by norm_num)
      (by norm_num)).congr_fun (fun _ hx ↦ wilsonThreeWeight_half_eq hx) measurableSet_Ioi
  have hF_lim : Tendsto F atTop (𝓝 1) := by
    have hsinh_top : Tendsto (fun x : ℝ ↦ Real.sinh (Real.pi * x)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        (((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)).atTop_div_const
          two_pos).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      simp only [Function.comp_apply, id_eq, Real.sinh_eq]
      have hle : Real.exp (-(Real.pi * x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      linarith
    have h1 : Tendsto (fun x : ℝ ↦ (2 / Real.pi) * Real.arctan (Real.sinh (Real.pi * x)))
        atTop (𝓝 1) := by
      have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        hsinh_top).const_mul (2 / Real.pi)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      simpa [show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp] using h
    have h2 : Tendsto (fun x : ℝ ↦ 2 * x / Real.cosh (Real.pi * x)) atTop (𝓝 0) := by
      have hzero : Tendsto (fun x : ℝ ↦ (4 / Real.pi) * ((Real.pi * x) * Real.exp (-(Real.pi * x))))
          atTop (𝓝 0) := by
        simpa [pow_one] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul (4 / Real.pi)
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (Real.cosh_pos _).le)]
      have hcosh_ge : Real.exp (Real.pi * x) / 2 ≤ Real.cosh (Real.pi * x) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi * x))]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      calc 2 * x / Real.cosh (Real.pi * x)
          ≤ 2 * x / (Real.exp (Real.pi * x) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hcosh_ge
        _ = (4 / Real.pi) * ((Real.pi * x) * Real.exp (-(Real.pi * x))) := by
            rw [Real.exp_neg]; field_simp; ring
    simpa [F] using h1.sub h2
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun _ hx ↦ wilsonThreeWeight_half_eq hx),
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int hF_lim]
  simp [F]

/-- **Wilson's beta integral**: for all positive real parameters `a, b, c, d > 0`,
$$\int_0^\infty w(x; a, b, c, d)\,dx
  = \frac{\Gamma(a+b)\,\Gamma(a+c)\,\Gamma(a+d)\,\Gamma(b+c)\,\Gamma(b+d)\,\Gamma(c+d)}
    {\Gamma(a+b+c+d)}.$$ -/
theorem integral_Ioi_wilsonWeight {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∫ x in Set.Ioi (0 : ℝ), wilsonWeight a b c d x =
      Real.Gamma (a + b) * Real.Gamma (a + c) * Real.Gamma (a + d) *
        Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d) /
        Real.Gamma (a + b + c + d) := by
  let Q : ℝ → ℝ → ℝ → ℝ → ℝ := fun p q r s ↦
    (∫ x in Set.Ioi (0 : ℝ), wilsonWeight p q r s x) / wilsonGammaFormula p q r s
  have hQ_a : ∀ {p p' q r s : ℝ}, 0 < p → 0 < p' → 0 < q → 0 < r → 0 < s →
      Q p q r s = Q p' q r s := fun hp hp' hq hr hs ↦ by
    dsimp only [Q]
    rw [wilson_ratio_eq_three_integral hp hq hr hs, wilson_ratio_eq_three_integral hp' hq hr hs]
  have hQ_ab : ∀ p q r s : ℝ, Q q p r s = Q p q r s := fun p q r s ↦ by
    dsimp only [Q, wilsonGammaFormula]
    simp_rw [wilsonWeight_swap_ab]
    congr 1; rw [show q + p = p + q by ring]; ring
  have hQ_bc : ∀ p q r s : ℝ, Q p r q s = Q p q r s := fun p q r s ↦ by
    dsimp only [Q, wilsonGammaFormula]
    simp_rw [wilsonWeight_swap_bc]
    congr 1
    rw [show r + q = q + r by ring, show p + r + q + s = p + q + r + s by ring]; ring
  have hQ_cd : ∀ p q r s : ℝ, Q p q s r = Q p q r s := fun p q r s ↦ by
    dsimp only [Q, wilsonGammaFormula]
    simp_rw [wilsonWeight_swap_cd]
    congr 1
    rw [show s + r = r + s by ring, show p + q + s + r = p + q + r + s by ring]; ring
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hQ_eq : Q a b c d = 1 := by
    calc Q a b c d
        = Q (1 / 2) b c d := hQ_a ha hhalf hb hc hd
      _ = Q b (1 / 2) c d := (hQ_ab (1 / 2) b c d).symm
      _ = Q (1 / 2) (1 / 2) c d := hQ_a hb hhalf hhalf hc hd
      _ = Q (1 / 2) c (1 / 2) d := (hQ_bc (1 / 2) (1 / 2) c d).symm
      _ = Q c (1 / 2) (1 / 2) d := (hQ_ab (1 / 2) c (1 / 2) d).symm
      _ = Q (1 / 2) (1 / 2) (1 / 2) d := hQ_a hc hhalf hhalf hhalf hd
      _ = Q (1 / 2) (1 / 2) d (1 / 2) := (hQ_cd (1 / 2) (1 / 2) (1 / 2) d).symm
      _ = Q (1 / 2) d (1 / 2) (1 / 2) := (hQ_bc (1 / 2) (1 / 2) d (1 / 2)).symm
      _ = Q d (1 / 2) (1 / 2) (1 / 2) := (hQ_ab (1 / 2) d (1 / 2) (1 / 2)).symm
      _ = Q (1 / 2) (1 / 2) (1 / 2) (1 / 2) := hQ_a hd hhalf hhalf hhalf hhalf
      _ = (∫ x in Set.Ioi (0 : ℝ), wilsonThreeWeight (1 / 2) (1 / 2) (1 / 2) x) /
            (Real.Gamma (1 / 2 + 1 / 2) * Real.Gamma (1 / 2 + 1 / 2) *
              Real.Gamma (1 / 2 + 1 / 2)) :=
          wilson_ratio_eq_three_integral hhalf hhalf hhalf hhalf
      _ = 1 := by
          rw [integral_Ioi_wilsonThreeWeight_half, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
            Real.Gamma_one]; norm_num
  exact (div_eq_one_iff_eq (wilsonGammaFormula_pos ha hb hc hd).ne').mp hQ_eq

/-- Full-line form of Wilson's beta integral: for all `a, b, c, d > 0`, the integral over `ℝ`
equals twice the half-line Wilson integral. -/
theorem integral_wilsonWeight {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∫ x : ℝ, wilsonWeight a b c d x =
      2 * (Real.Gamma (a + b) * Real.Gamma (a + c) * Real.Gamma (a + d) *
        Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d) /
        Real.Gamma (a + b + c + d)) := by
  rw [integral_even_eq_two_mul_Ioi (wilsonWeight_even a b c d),
    integral_Ioi_wilsonWeight ha hb hc hd]

/-- Pochhammer shift ratio for the Wilson beta integral under integer shifts `a ↦ a + k`:
for all `a, b, c, d > 0` and `k : ℕ`,
$$\int_0^\infty w(x; a + k, b, c, d)\,dx
  = \frac{(a + b)_k (a + c)_k (a + d)_k}{(a + b + c + d)_k}
    \int_0^\infty w(x; a, b, c, d)\,dx.$$ -/
theorem integral_Ioi_wilsonWeight_shift_a {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + k) b c d x =
      ((ascPochhammer ℝ k).eval (a + b) * (ascPochhammer ℝ k).eval (a + c) *
        (ascPochhammer ℝ k).eval (a + d) / (ascPochhammer ℝ k).eval (a + b + c + d)) *
        ∫ x in Set.Ioi (0 : ℝ), wilsonWeight a b c d x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := wilson_shift_recurrence (by positivity : 0 < a + (k : ℝ)) hb hc hd
    have hstep : ∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + (k : ℝ) + 1) b c d x =
        ((a + (k : ℝ) + b) * (a + (k : ℝ) + c) * (a + (k : ℝ) + d) /
          (a + (k : ℝ) + b + c + d)) *
        ∫ x in Set.Ioi (0 : ℝ), wilsonWeight (a + (k : ℝ)) b c d x := by
      rw [div_mul_eq_mul_div, eq_div_iff (by linarith)]; linarith
    rw [Nat.cast_succ, ← add_assoc, hstep, ih, ← mul_assoc, div_mul_div_comm]
    congr 1
    simp only [ascPochhammer_succ_eval]
    rw [show a + (k : ℝ) + b + c + d = a + b + c + d + k by ring,
      show a + (k : ℝ) + b = a + b + k by ring,
      show a + (k : ℝ) + c = a + c + k by ring,
      show a + (k : ℝ) + d = a + d + k by ring]
    congr 1 <;> ring

end WilsonIntegral

/-! ### Section 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness: the Wilson weight with parameters `(1/2, 1/2, 1/2, 1/2)` is strictly
positive at `x = 1`. -/
theorem wilsonWeight_pos_witness :
    0 < wilsonWeight (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 :=
  wilsonWeight_pos one_ne_zero

/-- Concrete normalization witness: at `(a, b, c, d) = (1/2, 1/2, 1/2, 1/2)`, the Wilson beta
integral evaluates to `1`. -/
theorem integral_Ioi_wilsonWeight_half_witness :
    ∫ x in Set.Ioi (0 : ℝ), wilsonWeight (1 / 2) (1 / 2) (1 / 2) (1 / 2) x = 1 := by
  rw [integral_Ioi_wilsonWeight (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.Gamma_one, show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

end Witnesses

end Polynomial

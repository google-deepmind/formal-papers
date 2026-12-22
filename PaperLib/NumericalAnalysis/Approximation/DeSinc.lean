module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Double-Exponential Strip Decay and Infinite DE-Sinc Discretization

This module develops the reusable infrastructure for `Approximation.normSinc`,
the double-exponential analytic strip class
$\mathbf{L}^{\mathrm{DE}}_{L, R, \alpha, \beta}(\mathscr{D}_d)$ (`Approximation.HasDEStripDecay`),
the infinite DE-Sinc interpolation series (`Approximation.deSincInf`), horizontal strip $L^1$
bounds, and Okayama's infinite DE-Sinc discretization error bound.

## Main declarations

* `Approximation.normSinc`, `Approximation.normSinc_def`, `Approximation.normSinc_zero`,
  `Approximation.normSinc_of_ne_zero`, `Approximation.normSinc_neg`,
  `Approximation.normSinc_intCast`, `Approximation.abs_normSinc_le_one`,
  `Approximation.continuous_normSinc`: normalized sinc function $\mathrm{sinc}(x)$ and properties.
* `Approximation.HasDEStripDecay`, `Approximation.hasDEStripDecay_def`,
  `Approximation.hasDEStripDecay_iff`, `Approximation.HasDEStripDecay.differentiableOn`,
  `Approximation.HasDEStripDecay.norm_strip_le`, `Approximation.HasDEStripDecay.norm_real_le`,
  `Approximation.HasDEStripDecay.continuousOn_strip`: double-exponential strip decay class
  $\mathbf{L}^{\mathrm{DE}}_{L, R, \alpha, \beta}(\mathscr{D}_d)$.
* `Approximation.deSincInf`, `Approximation.deSincInf_def`,
  `Approximation.deSincInf_mul_intCast`: infinite DE-Sinc series and cardinal interpolation.
* `Approximation.norm_one_add_exp_sinh_ge`, `Approximation.norm_one_add_exp_neg_sinh_ge`: strip
  denominator lower bounds on $|\mathrm{Im}\,\zeta| < \pi / 2$.
* `Approximation.HasDEStripDecay.integrable_horiz`,
  `Approximation.HasDEStripDecay.integral_norm_horiz_le`: horizontal $L^1$ integrability and bound.
* `Approximation.HasDEStripDecay.summable_deSincInf`, `Approximation.norm_sub_deSincInf_le`,
  `Approximation.bddAbove_range_norm_sub_deSincInf`,
  `Approximation.sSup_norm_sub_deSincInf_le`: grid summability and infinite DE-Sinc error bound.
* `Approximation.hasDEStripDecay_inv_cosh_pi_div_two_sinh`,
  `Approximation.not_hasDEStripDecay_const_one`, `Approximation.not_hasDEStripDecay_inv_sub_I`:
  `[Nontrivial]` membership and sharpness witnesses.

## References

* Tomoaki Okayama, Shota Ogawa, *Improvement of selection formulas of mesh size and truncation
  numbers for the DE-Sinc approximation and its theoretical error bound*, arXiv:2303.08334
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Approximation

/-! ### 1. Normalized Sinc Function -/

/-- Normalized cardinal sine function $\mathrm{sinc}(x) = \sin(\pi x) / (\pi x)$, extended by $1$
at $x = 0$. -/
noncomputable def normSinc (x : ℝ) : ℝ := Real.sinc (Real.pi * x)

/-- Defining formula for `Approximation.normSinc`. -/
theorem normSinc_def (x : ℝ) : normSinc x = Real.sinc (Real.pi * x) := rfl

/-- Value of `Approximation.normSinc` at `0`. -/
@[simp, grind =]
theorem normSinc_zero : normSinc 0 = 1 := by
  simp [normSinc_def]

/-- Evaluation of `Approximation.normSinc` away from `0`. -/
theorem normSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normSinc x = Real.sin (Real.pi * x) / (Real.pi * x) := by
  rw [normSinc_def, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)]

/-- Evenness of `Approximation.normSinc`. -/
@[simp, grind =]
theorem normSinc_neg (x : ℝ) : normSinc (-x) = normSinc x := by
  simp [normSinc_def, mul_neg]

/-- Cardinal property on integers: `normSinc k` is `1` when `k = 0` and `0` otherwise. -/
theorem normSinc_intCast (k : ℤ) : normSinc k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · rw [normSinc_of_ne_zero (Int.cast_ne_zero.mpr hk), mul_comm Real.pi (k : ℝ),
      Real.sin_int_mul_pi, zero_div]

/-- Uniform bound `|normSinc x| ≤ 1` for all `x : ℝ`. -/
theorem abs_normSinc_le_one (x : ℝ) : |normSinc x| ≤ 1 :=
  Real.abs_sinc_le_one (Real.pi * x)

/-- Continuity of `Approximation.normSinc`. -/
@[fun_prop]
theorem continuous_normSinc : Continuous normSinc :=
  Real.continuous_sinc.comp (continuous_const.mul continuous_id)

/-! ### 2. Double-Exponential Analytic Strip Class and DE-Sinc Series -/

/-- Double-exponential analytic strip class
$\mathbf{L}^{\mathrm{DE}}_{L, R, \alpha, \beta}(\mathscr{D}_d)$: `F` is complex-differentiable
on $\{\zeta \in \mathbb{C} : |\mathrm{Im}\,\zeta| < d\}$, satisfies the complex strip bound with
constant `L`, and satisfies the real-line decay bound with constant `R`. -/
def HasDEStripDecay (F : ℂ → ℂ) (L R α β d : ℝ) : Prop :=
  DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d} ∧
    (∀ ζ : ℂ, |ζ.im| < d →
      ‖F ζ‖ ≤ L / (‖1 + Complex.exp (-Real.pi * Complex.sinh ζ)‖ ^ α *
        ‖1 + Complex.exp (Real.pi * Complex.sinh ζ)‖ ^ β)) ∧
    (∀ x : ℝ,
      ‖F (x : ℂ)‖ ≤ R / ((1 + Real.exp (-Real.pi * Real.sinh x)) ^ α *
        (1 + Real.exp (Real.pi * Real.sinh x)) ^ β))

/-- Defining predicate formula for `Approximation.HasDEStripDecay`. -/
theorem hasDEStripDecay_def (F : ℂ → ℂ) (L R α β d : ℝ) :
    HasDEStripDecay F L R α β d =
      (DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d} ∧
        (∀ ζ : ℂ, |ζ.im| < d →
          ‖F ζ‖ ≤ L / (‖1 + Complex.exp (-Real.pi * Complex.sinh ζ)‖ ^ α *
            ‖1 + Complex.exp (Real.pi * Complex.sinh ζ)‖ ^ β)) ∧
        (∀ x : ℝ,
          ‖F (x : ℂ)‖ ≤ R / ((1 + Real.exp (-Real.pi * Real.sinh x)) ^ α *
            (1 + Real.exp (Real.pi * Real.sinh x)) ^ β))) := rfl

/-- Characterization of `Approximation.HasDEStripDecay`. -/
@[simp, grind =]
theorem hasDEStripDecay_iff {F : ℂ → ℂ} {L R α β d : ℝ} :
    HasDEStripDecay F L R α β d ↔
      DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d} ∧
        (∀ ζ : ℂ, |ζ.im| < d →
          ‖F ζ‖ ≤ L / (‖1 + Complex.exp (-Real.pi * Complex.sinh ζ)‖ ^ α *
            ‖1 + Complex.exp (Real.pi * Complex.sinh ζ)‖ ^ β)) ∧
        (∀ x : ℝ,
          ‖F (x : ℂ)‖ ≤ R / ((1 + Real.exp (-Real.pi * Real.sinh x)) ^ α *
            (1 + Real.exp (Real.pi * Real.sinh x)) ^ β)) := Iff.rfl

/-- Holomorphy on the open strip $\{\zeta \in \mathbb{C} : |\mathrm{Im}\,\zeta| < d\}$ from
`HasDEStripDecay`. -/
theorem HasDEStripDecay.differentiableOn {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : HasDEStripDecay F L R α β d) :
    DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d} :=
  (hasDEStripDecay_iff.mp hF).1

/-- Strip pointwise norm bound from `HasDEStripDecay`. -/
theorem HasDEStripDecay.norm_strip_le {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : HasDEStripDecay F L R α β d) {ζ : ℂ} (hζ : |ζ.im| < d) :
    ‖F ζ‖ ≤ L / (‖1 + Complex.exp (-Real.pi * Complex.sinh ζ)‖ ^ α *
      ‖1 + Complex.exp (Real.pi * Complex.sinh ζ)‖ ^ β) :=
  (hasDEStripDecay_iff.mp hF).2.1 ζ hζ

/-- Real-line pointwise norm bound from `HasDEStripDecay`. -/
theorem HasDEStripDecay.norm_real_le {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : HasDEStripDecay F L R α β d) (x : ℝ) :
    ‖F (x : ℂ)‖ ≤ R / ((1 + Real.exp (-Real.pi * Real.sinh x)) ^ α *
      (1 + Real.exp (Real.pi * Real.sinh x)) ^ β) :=
  (hasDEStripDecay_iff.mp hF).2.2 x

/-- Continuity on the open strip $\{\zeta \in \mathbb{C} : |\mathrm{Im}\,\zeta| < d\}$ from
`HasDEStripDecay`. -/
theorem HasDEStripDecay.continuousOn_strip {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : HasDEStripDecay F L R α β d) :
    ContinuousOn F {ζ : ℂ | |ζ.im| < d} :=
  hF.differentiableOn.continuousOn

/-- Infinite DE-Sinc interpolation series
$\sum_{k \in \mathbb{Z}} F(k h)\,\mathrm{sinc}((x - k h) / h)$. -/
noncomputable def deSincInf (F : ℂ → ℂ) (h x : ℝ) : ℂ :=
  ∑' k : ℤ, F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ)

/-- Defining formula for `Approximation.deSincInf`. -/
theorem deSincInf_def (F : ℂ → ℂ) (h x : ℝ) :
    deSincInf F h x = ∑' k : ℤ, F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ) := rfl

/-- Cardinal interpolation identity: for any nonzero step `h ≠ 0` and integer `k : ℤ`,
`deSincInf F h (k * h) = F (k * h)`. -/
theorem deSincInf_mul_intCast (F : ℂ → ℂ) {h : ℝ} (hh : h ≠ 0) (k : ℤ) :
    deSincInf F h (k * h) = F ((k * h : ℝ) : ℂ) := by
  rw [deSincInf_def, show (fun m : ℤ ↦ F ((m * h : ℝ) : ℂ) *
      (normSinc ((k * h - m * h) / h) : ℂ)) =
      fun m : ℤ ↦ if m = k then F ((k * h : ℝ) : ℂ) else 0 by
    ext m
    rw [show ((k : ℝ) * h - (m : ℝ) * h) / h = ((k - m : ℤ) : ℝ) by push_cast; field_simp [hh],
      normSinc_intCast]
    by_cases hmk : m = k
    · simp [hmk]
    · simp [hmk, sub_ne_zero.mpr (Ne.symm hmk)], tsum_ite_eq]

/-! ### 3. Strip Denominator Lower Bounds -/

private lemma re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma sinh_ofReal_add_ofReal_mul_I (x y : ℝ) :
    Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.sinh x * Real.cos y : ℝ) : ℂ) + ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  push_cast; ring

private lemma sq_norm_one_add_exp_add_mul_I (u v : ℝ) :
    ‖1 + Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
      (1 + Real.exp u) ^ 2 - 4 * Real.exp u * Real.sin (v / 2) ^ 2 := by
  have hexp : 1 + Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((1 + Real.exp u * Real.cos v : ℝ) : ℂ) +
        ((Real.exp u * Real.sin v : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  rw [Complex.sq_norm, hexp, Complex.normSq_apply, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  have hcs : Real.cos v ^ 2 + Real.sin v ^ 2 = 1 := Real.cos_sq_add_sin_sq v
  have hhalf : 2 * Real.sin (v / 2) ^ 2 = 1 - Real.cos v := by
    have h := Real.sin_sq_eq_half_sub (v / 2)
    rw [show 2 * (v / 2) = v by ring] at h
    linarith
  linear_combination (Real.exp u ^ 2) * hcs + (2 * Real.exp u) * hhalf

private lemma one_add_sq_div_two_le_cosh (w : ℝ) : 1 + w ^ 2 / 2 ≤ Real.cosh w := by
  have hpow := pow_le_pow_left₀ (abs_nonneg (w / 2)) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  rw [sq_abs] at hpow
  have hsq : (w / 2) ^ 2 ≤ Real.sinh (w / 2) ^ 2 := by
    rcases le_total 0 (w / 2) with hw | hw
    · rwa [abs_of_nonneg hw] at hpow
    · rwa [abs_of_nonpos hw, Real.sinh_neg, neg_sq] at hpow
  have hdouble : Real.cosh w = 1 + 2 * Real.sinh (w / 2) ^ 2 := by
    rw [show Real.cosh w = Real.cosh (2 * (w / 2)) by ring_nf, Real.cosh_two_mul, Real.cosh_sq']
    ring
  linarith

private lemma sin_sub_sin_le_sub_mul_cos {u v : ℝ} (hv0 : 0 ≤ v) (hvu : v ≤ u)
    (hu : u ≤ Real.pi / 2) :
    Real.sin u - Real.sin v ≤ (u - v) * Real.cos v := by
  rw [Real.sin_sub_sin]
  have hsin_le : Real.sin ((u - v) / 2) ≤ (u - v) / 2 := Real.sin_le (by linarith)
  have hcos_le : Real.cos ((u + v) / 2) ≤ Real.cos v :=
    Real.cos_le_cos_of_nonneg_of_le_pi hv0 (by linarith [Real.pi_pos]) (by linarith)
  have hcos_nn : 0 ≤ Real.cos ((u + v) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hmul := mul_le_mul hsin_le hcos_le hcos_nn (by linarith)
  linarith

private lemma abs_sin_mul_cosh_le_cosh_mul_sin (x y : ℝ) (hy : |y| < Real.pi / 2) :
    |Real.sin (Real.pi / 2 * Real.cosh x * Real.sin y)| ≤
      Real.cosh (Real.pi / 2 * Real.sinh x * Real.cos y) *
        Real.sin (Real.pi / 2 * Real.sin |y|) := by
  set s : ℝ := Real.sin |y|
  have hs_nn : 0 ≤ s :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [abs_nonneg y, hy, Real.pi_pos])
  have hs_lt_one : s < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [abs_nonneg y, Real.pi_pos], hy.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hy
  have habs_sin_y : |Real.sin y| = s := by
    rcases le_total 0 y with hy0 | hy0
    · dsimp [s]
      rw [abs_of_nonneg hy0, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [abs_of_nonneg hy0, hy, Real.pi_pos]))]
    · have hsin_neg : Real.sin y = -s := by
        dsimp [s]; rw [abs_of_nonpos hy0, Real.sin_neg, neg_neg]
      rw [hsin_neg, abs_neg, abs_of_nonneg hs_nn]
  have hcos_y_pos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo (abs_lt.mp hy)
  have hcosh_eq : Real.cosh (Real.pi / 2 * Real.sinh x * Real.cos y) =
      Real.cosh (Real.pi / 2 * Real.cos y * |Real.sinh x|) := by
    rw [← Real.cosh_abs]
    congr 1
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_div_two_pos, abs_of_pos hcos_y_pos]; ring
  have hsin_lhs_eq : |Real.sin (Real.pi / 2 * Real.cosh x * Real.sin y)| =
      |Real.sin (Real.pi / 2 * Real.cosh x * s)| := by
    rcases le_total 0 (Real.sin y) with hsy | hsy
    · have h1 : Real.sin y = s := by rw [← habs_sin_y, abs_of_nonneg hsy]
      rw [h1]
    · have h1 : Real.sin y = -s := by rw [← habs_sin_y, abs_of_nonpos hsy, neg_neg]
      rw [h1, mul_neg, Real.sin_neg, abs_neg]
  rw [hcosh_eq, hsin_lhs_eq]
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · simp [← hs0]
  set t : ℝ := s * Real.cosh x
  set w : ℝ := Real.pi / 2 * Real.cos y * |Real.sinh x|
  have hts : s ≤ t := le_mul_of_one_le_right hs_pos.le (Real.one_le_cosh x)
  rw [show Real.pi / 2 * Real.cosh x * s = Real.pi / 2 * t by dsimp [t]; ring]
  have hw_sq : w ^ 2 = (Real.pi / 2) ^ 2 * (1 - s ^ 2) * (t ^ 2 - s ^ 2) / s ^ 2 := by
    have hcos_sq : Real.cos y ^ 2 = 1 - s ^ 2 := by
      have h1 : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
      have h2 : Real.sin y ^ 2 = s ^ 2 := by rw [← sq_abs (Real.sin y), habs_sin_y]
      linarith
    have hsinh_sq : |Real.sinh x| ^ 2 = (t ^ 2 - s ^ 2) / s ^ 2 := by
      rw [sq_abs, Real.sinh_sq]; dsimp [t]; field_simp [hs_pos.ne']
    dsimp [w]; rw [mul_pow, mul_pow, hcos_sq, hsinh_sq]; ring
  rcases le_or_gt 1 t with ht1 | ht1
  · set w₀ : ℝ := Real.pi / 2 * (1 - s ^ 2) / s
    have h1s_nn : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hw₀_le_w : w₀ ^ 2 ≤ w ^ 2 := by
      rw [hw_sq]
      have hnum : (Real.pi / 2) ^ 2 * (1 - s ^ 2) ^ 2 ≤
          (Real.pi / 2) ^ 2 * (1 - s ^ 2) * (t ^ 2 - s ^ 2) :=
        calc (Real.pi / 2) ^ 2 * (1 - s ^ 2) ^ 2
            = (Real.pi / 2) ^ 2 * (1 - s ^ 2) * (1 - s ^ 2) := by ring
          _ ≤ (Real.pi / 2) ^ 2 * (1 - s ^ 2) * (t ^ 2 - s ^ 2) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (sq_nonneg _) h1s_nn)
      calc w₀ ^ 2 = (Real.pi / 2) ^ 2 * (1 - s ^ 2) ^ 2 / s ^ 2 := by dsimp [w₀]; ring
        _ ≤ (Real.pi / 2) ^ 2 * (1 - s ^ 2) * (t ^ 2 - s ^ 2) / s ^ 2 := by gcongr
    have hcosh_lb : 1 + w₀ ^ 2 / 2 ≤ Real.cosh w :=
      (by linarith : 1 + w₀ ^ 2 / 2 ≤ 1 + w ^ 2 / 2).trans (one_add_sq_div_two_le_cosh w)
    have hprod_ge_one : 1 ≤ (1 + w₀ ^ 2 / 2) * Real.sin (Real.pi / 2 * s) := by
      rcases le_or_gt s (1 / 2) with hs_half | hs_half
      · have hw₀_lb : 9 / (8 * s) ≤ w₀ := by
          have hmul_eq : 9 / (8 * s) * s = 9 / 8 := by field_simp [hs_pos.ne']
          dsimp [w₀]; rw [le_div_iff₀ hs_pos, hmul_eq]
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
          nlinarith
        have hw₀_sq_lb : (9 / (8 * s)) ^ 2 ≤ w₀ ^ 2 := pow_le_pow_left₀ (by positivity) hw₀_lb 2
        have hstep1 : 1 ≤ (1 + w₀ ^ 2 / 2) * s := by
          have h81 : 1 ≤ 81 / (128 * s) := (one_le_div (by positivity)).mpr (by linarith)
          have hcalc : (9 / (8 * s)) ^ 2 / 2 * s = 81 / (128 * s) := by
            field_simp [hs_pos.ne']; ring
          nlinarith
        exact hstep1.trans
          (mul_le_mul_of_nonneg_left (Real.le_sin_mul hs_pos.le hs_lt_one.le) (by positivity))
      · set θ : ℝ := Real.pi / 2 * (1 - s)
        have hθ_lt_one : θ < 1 := by
          have hpi4 : Real.pi < 4 := Real.pi_lt_four; dsimp [θ]; nlinarith
        have hcos_lb : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
        have hw₀_lb : 2 * θ ≤ w₀ := by
          dsimp [w₀, θ]; rw [le_div_iff₀ hs_pos,
            show Real.pi / 2 * (1 - s ^ 2) = Real.pi / 2 * (1 - s) * (1 + s) by ring]
          have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 * s ≤ 1 + s)
            (mul_nonneg Real.pi_div_two_pos.le (sub_nonneg.mpr hs_lt_one.le))
          linarith
        have hw₀_sq_lb : (2 * θ) ^ 2 ≤ w₀ ^ 2 := pow_le_pow_left₀ (by positivity) hw₀_lb 2
        have hθ_pos : 0 < θ := mul_pos Real.pi_div_two_pos (sub_pos.mpr hs_lt_one)
        have hθ_sq : θ ^ 2 < 1 := by nlinarith
        have h32 : 0 ≤ θ ^ 2 * (3 / 2 - θ ^ 2) := mul_nonneg (sq_nonneg θ) (by linarith)
        have hpoly : 1 ≤ (1 + 2 * θ ^ 2) * (1 - θ ^ 2 / 2) := by
          linarith [show (1 + 2 * θ ^ 2) * (1 - θ ^ 2 / 2) = 1 + θ ^ 2 * (3 / 2 - θ ^ 2) by ring]
        have hsin_eq_cos : Real.sin (Real.pi / 2 * s) = Real.cos θ := by
          rw [show Real.pi / 2 * s = Real.pi / 2 - θ by dsimp [θ]; ring, Real.sin_pi_div_two_sub]
        calc 1 ≤ (1 + 2 * θ ^ 2) * (1 - θ ^ 2 / 2) := hpoly
          _ ≤ (1 + w₀ ^ 2 / 2) * (1 - θ ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ ≤ (1 + w₀ ^ 2 / 2) * Real.sin (Real.pi / 2 * s) := by
              rw [hsin_eq_cos]; exact mul_le_mul_of_nonneg_left hcos_lb (by positivity)
    exact (Real.abs_sin_le_one _).trans (hprod_ge_one.trans (mul_le_mul_of_nonneg_right hcosh_lb
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))))
  · have hpi_t_pos : 0 < Real.pi / 2 * t := mul_pos Real.pi_div_two_pos (hs_pos.trans_le hts)
    have hpi_t_lt : Real.pi / 2 * t < Real.pi / 2 := mul_lt_of_lt_one_right Real.pi_div_two_pos ht1
    rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpi_t_pos (by linarith [Real.pi_pos]))]
    have hsin_s_pos : 0 < Real.sin (Real.pi / 2 * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_div_two_pos hs_pos) (by nlinarith [Real.pi_pos])
    have hdiff : Real.sin (Real.pi / 2 * t) - Real.sin (Real.pi / 2 * s) ≤
        (Real.pi / 2 * (t - s)) * Real.cos (Real.pi / 2 * s) := by
      simpa [mul_sub] using sin_sub_sin_le_sub_mul_cos (mul_pos Real.pi_div_two_pos hs_pos).le
        (mul_le_mul_of_nonneg_left hts Real.pi_div_two_pos.le) hpi_t_lt.le
    have hcos_s_le : Real.cos (Real.pi / 2 * s) ≤
        Real.pi / 2 * (1 - s ^ 2) / s * Real.sin (Real.pi / 2 * s) := by
      calc Real.cos (Real.pi / 2 * s)
          = Real.sin (Real.pi / 2 * (1 - s)) := by rw [mul_sub, mul_one, Real.sin_pi_div_two_sub]
        _ ≤ Real.pi / 2 * (1 - s) :=
            Real.sin_le (mul_nonneg Real.pi_div_two_pos.le (sub_nonneg.mpr hs_lt_one.le))
        _ ≤ Real.pi / 2 * (1 - s ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) Real.pi_div_two_pos.le
        _ ≤ (Real.pi / 2 * (1 - s ^ 2)) * (Real.sin (Real.pi / 2 * s) / s) :=
            le_mul_of_one_le_right (mul_nonneg Real.pi_div_two_pos.le (by nlinarith))
              ((one_le_div hs_pos).mpr (Real.le_sin_mul hs_pos.le hs_lt_one.le))
        _ = Real.pi / 2 * (1 - s ^ 2) / s * Real.sin (Real.pi / 2 * s) := by ring
    have hts_div : t - s ≤ (t ^ 2 - s ^ 2) / (2 * s) := by
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left (by linarith : 2 * s ≤ t + s) (sub_nonneg.mpr hts)
      linarith [show (t - s) * (t + s) = t ^ 2 - s ^ 2 by ring]
    have hpi_s_nn : 0 ≤ Real.pi / 2 * s := by positivity
    have hpi_s_le : Real.pi / 2 * s ≤ Real.pi / 2 :=
      mul_le_of_le_one_right Real.pi_div_two_pos.le hs_lt_one.le
    have hts2_nn : 0 ≤ t ^ 2 - s ^ 2 := by nlinarith
    have hcomb : Real.sin (Real.pi / 2 * t) - Real.sin (Real.pi / 2 * s) ≤
        (w ^ 2 / 2) * Real.sin (Real.pi / 2 * s) := by
      calc Real.sin (Real.pi / 2 * t) - Real.sin (Real.pi / 2 * s)
          ≤ (Real.pi / 2 * (t - s)) * Real.cos (Real.pi / 2 * s) := hdiff
        _ ≤ (Real.pi / 2 * ((t ^ 2 - s ^ 2) / (2 * s))) * Real.cos (Real.pi / 2 * s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts_div Real.pi_div_two_pos.le)
              (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi_s_le⟩)
        _ ≤ (Real.pi / 2 * ((t ^ 2 - s ^ 2) / (2 * s))) *
              (Real.pi / 2 * (1 - s ^ 2) / s * Real.sin (Real.pi / 2 * s)) :=
            mul_le_mul_of_nonneg_left hcos_s_le
              (mul_nonneg Real.pi_div_two_pos.le (div_nonneg hts2_nn (by positivity)))
        _ = (w ^ 2 / 2) * Real.sin (Real.pi / 2 * s) := by rw [hw_sq]; ring
    calc Real.sin (Real.pi / 2 * t)
        ≤ (1 + w ^ 2 / 2) * Real.sin (Real.pi / 2 * s) := by linarith
      _ ≤ Real.cosh w * Real.sin (Real.pi / 2 * s) :=
          mul_le_mul_of_nonneg_right (one_add_sq_div_two_le_cosh w) hsin_s_pos.le

/-- Strip denominator lower bound for `1 + Complex.exp (π * Complex.sinh (x + y * I))` when
`|y| < π / 2`. -/
theorem norm_one_add_exp_sinh_ge (x y : ℝ) (hy : |y| < Real.pi / 2) :
    (1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) *
        Real.cos (Real.pi / 2 * Real.sin |y|) ≤
      ‖1 + Complex.exp (Real.pi * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
  set U : ℝ := Real.pi * Real.sinh x * Real.cos y
  set V : ℝ := Real.pi * Real.cosh x * Real.sin y
  have harg : (Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) =
      (U : ℂ) + (V : ℂ) * Complex.I := by
    rw [sinh_ofReal_add_ofReal_mul_I]; dsimp [U, V]; push_cast; ring
  rw [harg]
  have hcos_nn : 0 ≤ Real.cos (Real.pi / 2 * Real.sin |y|) := by
    have hbound : |Real.pi / 2 * Real.sin (|y|)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_div_two_pos]
      exact mul_le_of_le_one_right Real.pi_div_two_pos.le (Real.abs_sin_le_one (|y|))
    exact Real.cos_nonneg_of_mem_Icc (abs_le.mp hbound)
  have hsq : ((1 + Real.exp U) * Real.cos (Real.pi / 2 * Real.sin |y|)) ^ 2 ≤
      ‖1 + Complex.exp ((U : ℂ) + (V : ℂ) * Complex.I)‖ ^ 2 := by
    rw [sq_norm_one_add_exp_add_mul_I U V, mul_pow, Real.cos_sq']
    have hsin_bound : Real.sin (V / 2) ^ 2 ≤
        Real.cosh (U / 2) ^ 2 * Real.sin (Real.pi / 2 * Real.sin |y|) ^ 2 := by
      have h1 : |Real.sin (V / 2)| ≤
          Real.cosh (U / 2) * Real.sin (Real.pi / 2 * Real.sin |y|) := by
        simpa [U, V, mul_div_assoc, div_mul_eq_mul_div, mul_assoc] using
          abs_sin_mul_cosh_le_cosh_mul_sin x y hy
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, mul_pow] at h2
    have hcosh_id : 4 * Real.exp U * Real.cosh (U / 2) ^ 2 = (1 + Real.exp U) ^ 2 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (U / 2) * Real.exp (-(U / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : Real.exp (U / 2) ^ 2 = Real.exp U := by rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(U / 2)) ^ 2 = Real.exp (-U) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h4 : Real.exp U * Real.exp (-U) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (Real.exp U) * h2 + (Real.exp U) * h3 + (2 * Real.exp U) * h1 + h4
    nlinarith [Real.exp_pos U]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Strip denominator lower bound for `1 + Complex.exp (-π * Complex.sinh (x + y * I))` when
`|y| < π / 2`. -/
theorem norm_one_add_exp_neg_sinh_ge (x y : ℝ) (hy : |y| < Real.pi / 2) :
    (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) *
        Real.cos (Real.pi / 2 * Real.sin |y|) ≤
      ‖1 + Complex.exp (-Real.pi * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
  have h := norm_one_add_exp_sinh_ge (-x) (-y) (by simpa [abs_neg] using hy)
  rw [show Real.pi * Real.sinh (-x) * Real.cos (-y) = -Real.pi * Real.sinh x * Real.cos y by
      rw [Real.sinh_neg, Real.cos_neg]; ring, abs_neg,
    show (Real.pi : ℂ) * Complex.sinh (((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
        (-Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) by
      push_cast; rw [show (-x : ℂ) + (-y : ℂ) * Complex.I = -((x : ℂ) + (y : ℂ) * Complex.I) by
        ring, Complex.sinh_neg]; ring] at h
  simpa using h

/-! ### 4. Strip Uniform Bound and Horizontal $L^1$ Bound -/

private lemma cos_pi_div_two_mul_sin_pos_of_nonneg {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y < Real.pi / 2) : 0 < Real.cos (Real.pi / 2 * Real.sin y) := by
  have hsin_lt : Real.sin y < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hy.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hy
  have hsin_nn : 0 ≤ Real.sin y :=
    Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
  exact Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], mul_lt_of_lt_one_right Real.pi_div_two_pos hsin_lt⟩

private lemma cos_pi_div_two_mul_sin_pos {y : ℝ} (hy : |y| < Real.pi / 2) :
    0 < Real.cos (Real.pi / 2 * Real.sin |y|) :=
  cos_pi_div_two_mul_sin_pos_of_nonneg (abs_nonneg y) hy

private lemma norm_strip_denom_ge {α β : ℝ} (x y : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hy : |y| < Real.pi / 2) :
    ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ^ α *
        (1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) ^ β) *
        Real.cos (Real.pi / 2 * Real.sin |y|) ^ (α + β) ≤
      ‖1 + Complex.exp (-Real.pi * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ ^ α *
        ‖1 + Complex.exp (Real.pi * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ ^ β := by
  set c : ℝ := Real.cos (Real.pi / 2 * Real.sin |y|)
  have hc_pos : 0 < c := cos_pi_div_two_mul_sin_pos hy
  have h1p : ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) * c) ^ α ≤
      ‖1 + Complex.exp (-Real.pi * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ ^ α :=
    Real.rpow_le_rpow (by positivity) (norm_one_add_exp_neg_sinh_ge x y hy) hα
  have h2p : ((1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) * c) ^ β ≤
      ‖1 + Complex.exp (Real.pi * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ ^ β :=
    Real.rpow_le_rpow (by positivity) (norm_one_add_exp_sinh_ge x y hy) hβ
  rw [Real.mul_rpow (by positivity) hc_pos.le] at h1p h2p
  calc ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ^ α *
          (1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) ^ β) * c ^ (α + β)
      = ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ^ α * c ^ α) *
          ((1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) ^ β * c ^ β) := by
        rw [Real.rpow_add hc_pos]; ring
    _ ≤ _ := mul_le_mul h1p h2p (by positivity) (by positivity)

private lemma norm_le_div_cos_of_strip {F : ℂ → ℂ} {L R α β d b : ℝ}
    (hF : HasDEStripDecay F L R α β d) (hL : 0 ≤ L) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hd : d < Real.pi / 2) (hb : b < d) {ζ : ℂ} (hζ : |ζ.im| ≤ b) :
    ‖F ζ‖ ≤ L / Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) := by
  have hζd : |ζ.im| < d := hζ.trans_lt hb
  have hζpi : |ζ.im| < Real.pi / 2 := hζd.trans hd
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hζ
  have hbpi : b < Real.pi / 2 := hb.trans hd
  have hsin_le : Real.sin |ζ.im| ≤ Real.sin b :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [abs_nonneg ζ.im, Real.pi_pos], hζpi.le⟩
      ⟨by linarith [Real.pi_pos], hbpi.le⟩ hζ
  have hcos_ge :
      Real.cos (Real.pi / 2 * Real.sin b) ≤ Real.cos (Real.pi / 2 * Real.sin |ζ.im|) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_div_two_pos.le
        (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [abs_nonneg ζ.im, hζpi, Real.pi_pos]))
    · exact (mul_le_of_le_one_right Real.pi_div_two_pos.le (Real.sin_le_one b)).trans
        (by linarith [Real.pi_pos])
    · exact mul_le_mul_of_nonneg_left hsin_le Real.pi_div_two_pos.le
  have hcb_pos : 0 < Real.cos (Real.pi / 2 * Real.sin b) :=
    cos_pi_div_two_mul_sin_pos_of_nonneg ((abs_nonneg _).trans hζ) (hb.trans hd)
  have hc_pos : 0 < Real.cos (Real.pi / 2 * Real.sin |ζ.im|) := cos_pi_div_two_mul_sin_pos hζpi
  have hden_ge : Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) ≤
      ‖1 + Complex.exp (-Real.pi * Complex.sinh ζ)‖ ^ α *
        ‖1 + Complex.exp (Real.pi * Complex.sinh ζ)‖ ^ β := by
    have hbase := norm_strip_denom_ge ζ.re ζ.im hα hβ hζpi
    rw [Complex.re_add_im ζ] at hbase
    have h1a : 1 ≤ (1 + Real.exp (-Real.pi * Real.sinh ζ.re * Real.cos ζ.im)) ^ α :=
      Real.one_le_rpow (by linarith [Real.exp_pos (-Real.pi * Real.sinh ζ.re * Real.cos ζ.im)]) hα
    have h1b : 1 ≤ (1 + Real.exp (Real.pi * Real.sinh ζ.re * Real.cos ζ.im)) ^ β :=
      Real.one_le_rpow (by linarith [Real.exp_pos (Real.pi * Real.sinh ζ.re * Real.cos ζ.im)]) hβ
    exact (Real.rpow_le_rpow hcb_pos.le hcos_ge (add_nonneg hα hβ)).trans
      ((le_mul_of_one_le_left (Real.rpow_pos_of_pos hc_pos _).le
        (one_le_mul_of_one_le_of_one_le h1a h1b)).trans hbase)
  exact (hF.norm_strip_le hζd).trans
    (div_le_div_of_nonneg_left hL (Real.rpow_pos_of_pos hcb_pos _) hden_ge)

private lemma norm_horiz_le_exp_neg_sinh {F : ℂ → ℂ} {L R α β d x b : ℝ}
    (hF : HasDEStripDecay F L R α β d) (hα : 0 < α) (hβ : 0 < β)
    (hd : d < Real.pi / 2) (hb : |b| < d) :
    ‖F ((x : ℂ) + (b : ℂ) * Complex.I)‖ ≤
      (max L 0 / Real.cos (Real.pi / 2 * Real.sin |b|) ^ (α + β)) *
        Real.exp (-(Real.pi * min α β * Real.cos b) * Real.sinh |x|) := by
  have hbpi : |b| < Real.pi / 2 := hb.trans hd
  have hcos_b_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo (abs_lt.mp hbpi)
  have hc_pos : 0 < Real.cos (Real.pi / 2 * Real.sin |b|) := cos_pi_div_two_mul_sin_pos hbpi
  have hζim : |((x : ℂ) + (b : ℂ) * Complex.I).im| < d := by simpa using hb
  set U : ℝ := Real.pi * Real.sinh x * Real.cos b
  set μ : ℝ := min α β
  have hmain_exp : Real.exp (Real.pi * μ * Real.cos b * Real.sinh |x|) ≤
      (1 + Real.exp (-U)) ^ α * (1 + Real.exp U) ^ β := by
    rcases le_total 0 x with hx | hx
    · have hU_nn : 0 ≤ U :=
        mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sinh_nonneg_iff.mpr hx)) hcos_b_pos.le
      have h1a : 1 ≤ (1 + Real.exp (-U)) ^ α :=
        Real.one_le_rpow (by linarith [Real.exp_pos (-U)]) hα.le
      have h2b : Real.exp (μ * U) ≤ (1 + Real.exp U) ^ β :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right α β) hU_nn)).trans
          ((by rw [mul_comm, Real.exp_mul] : Real.exp (β * U) ≤ (Real.exp U) ^ β).trans
            (Real.rpow_le_rpow (Real.exp_pos U).le (by linarith) hβ.le))
      rw [abs_of_nonneg hx, show Real.pi * μ * Real.cos b * Real.sinh x = μ * U by dsimp [U]; ring]
      exact (le_mul_of_one_le_left (Real.exp_pos _).le h1a).trans
        (mul_le_mul_of_nonneg_left h2b (by positivity))
    · have hU_np : U ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (Real.sinh_nonpos_iff.mpr hx))
        hcos_b_pos.le
      have h1a : Real.exp (μ * (-U)) ≤ (1 + Real.exp (-U)) ^ α :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left α β)
          (neg_nonneg.mpr hU_np))).trans
          ((by rw [mul_comm, Real.exp_mul] : Real.exp (α * (-U)) ≤ (Real.exp (-U)) ^ α).trans
            (Real.rpow_le_rpow (Real.exp_pos (-U)).le (by linarith) hα.le))
      have h2b : 1 ≤ (1 + Real.exp U) ^ β := Real.one_le_rpow (by linarith [Real.exp_pos U]) hβ.le
      rw [abs_of_nonpos hx, Real.sinh_neg,
        show Real.pi * μ * Real.cos b * -Real.sinh x = μ * (-U) by dsimp [U]; ring]
      exact (le_mul_of_one_le_right (Real.exp_pos _).le h2b).trans
        (mul_le_mul_of_nonneg_right h1a (by positivity))
  have hden_ge : Real.exp (Real.pi * μ * Real.cos b * Real.sinh |x|) *
        Real.cos (Real.pi / 2 * Real.sin |b|) ^ (α + β) ≤
      ‖1 + Complex.exp (-Real.pi * Complex.sinh ((x : ℂ) + (b : ℂ) * Complex.I))‖ ^ α *
        ‖1 + Complex.exp (Real.pi * Complex.sinh ((x : ℂ) + (b : ℂ) * Complex.I))‖ ^ β :=
    (mul_le_mul_of_nonneg_right hmain_exp (Real.rpow_pos_of_pos hc_pos _).le).trans
      (by simpa [U] using norm_strip_denom_ge x b hα.le hβ.le hbpi)
  have hstrip := (hF.norm_strip_le hζim).trans
    (div_le_div_of_nonneg_right (le_max_left L 0) (by positivity))
  have hdiv := hstrip.trans (div_le_div_of_nonneg_left (le_max_right L 0)
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hc_pos _)) hden_ge)
  refine hdiv.trans_eq ?_
  rw [show -(Real.pi * μ * Real.cos b) * Real.sinh |x| =
      -(Real.pi * μ * Real.cos b * Real.sinh |x|) by ring, Real.exp_neg]
  field_simp [hc_pos.ne']

private lemma integrable_exp_neg_mul_sinh_abs {A : ℝ} (hA : 0 < A) :
    Integrable (fun t : ℝ ↦ Real.exp (-A * Real.sinh |t|)) ∧
      ∫ t : ℝ, Real.exp (-A * Real.sinh |t|) ≤ 2 / A := by
  let g : ℝ → ℝ := fun t ↦ -(1 / A) * Real.exp (-A * Real.sinh t)
  let g' : ℝ → ℝ := fun t ↦ Real.cosh t * Real.exp (-A * Real.sinh t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t := fun t _ ↦ by
    convert ((Real.hasDerivAt_sinh t).const_mul (-A)).exp.const_mul (-(1 / A)) using 1
    dsimp [g']; field_simp [hA.ne']
  have hg'_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g' t := fun t _ ↦
    mul_nonneg (Real.cosh_pos t).le (Real.exp_pos _).le
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hsinh_top : Tendsto Real.sinh atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun _ ht ↦
        Real.self_le_sinh_iff.mpr ht) tendsto_id
    simpa [g] using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (hsinh_top.const_mul_atTop hA)).congr fun t ↦ (neg_mul A (Real.sinh t)).symm)).const_mul
      (-(1 / A))
  have hg'_int := integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nn hlim
  have hg'_val : ∫ t in Set.Ioi (0 : ℝ), g' t = 1 / A := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nn hlim]; simp [g]
  have hf_int_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-A * Real.sinh t)) (Set.Ioi 0) :=
    hg'_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_cosh t))
  have hf_val_Ioi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-A * Real.sinh t) ≤ 1 / A :=
    hg'_val ▸ setIntegral_mono_on hf_int_Ioi hg'_int measurableSet_Ioi fun t _ ↦
      le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_cosh t)
  let H : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-A * Real.sinh t))
  have hH_int : Integrable H := (integrable_indicator_iff measurableSet_Ici).mpr
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hf_int_Ioi)
  have hH_val : ∫ t : ℝ, H t ≤ 1 / A := by
    rw [integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    exact hf_val_Ioi
  have hdom : ∀ t : ℝ, Real.exp (-A * Real.sinh |t|) ≤ H t + H (-t) := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, show H t = Real.exp (-A * Real.sinh t) from
        Set.indicator_of_mem (ht : t ∈ Set.Ici 0) _]
      linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ))
        (fun s _ ↦ (Real.exp_pos (-A * Real.sinh s)).le) (-t)]
    · rw [abs_of_nonpos ht, show H (-t) = Real.exp (-A * Real.sinh (-t)) from
        Set.indicator_of_mem (neg_nonneg.mpr ht : -t ∈ Set.Ici 0) _]
      linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ))
        (fun s _ ↦ (Real.exp_pos (-A * Real.sinh s)).le) t]
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-A * Real.sinh |t|)) :=
    (hH_int.add hH_int.comp_neg).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hdom t)
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, Real.exp (-A * Real.sinh |t|)
      ≤ ∫ t : ℝ, (H t + H (-t)) := integral_mono hint (hH_int.add hH_int.comp_neg) hdom
    _ = (∫ t : ℝ, H t) + ∫ t : ℝ, H (-t) := integral_add hH_int hH_int.comp_neg
    _ ≤ 1 / A + 1 / A := add_le_add hH_val (by rw [integral_neg_eq_self H]; exact hH_val)
    _ = 2 / A := by ring

/-- Horizontal line integrability of `F ∈ L^{DE}_{L, R, α, β}(D_d)` along `ζ = t + b * I` for
`|b| < d < π / 2`. -/
theorem HasDEStripDecay.integrable_horiz {F : ℂ → ℂ} {L R α β d b : ℝ}
    (hF : HasDEStripDecay F L R α β d) (hα : 0 < α) (hβ : 0 < β)
    (hd : d < Real.pi / 2) (hb : |b| < d) :
    Integrable (fun t : ℝ ↦ F ((t : ℂ) + (b : ℂ) * Complex.I)) := by
  have hbpi : |b| < Real.pi / 2 := hb.trans hd
  have hA : 0 < Real.pi * min α β * Real.cos b :=
    mul_pos (mul_pos Real.pi_pos (lt_min hα hβ)) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hbpi))
  have hint_exp := (integrable_exp_neg_mul_sinh_abs hA).1
  have hcont : Continuous (fun t : ℝ ↦ F ((t : ℂ) + (b : ℂ) * Complex.I)) :=
    hF.continuousOn_strip.comp_continuous (by fun_prop) fun t ↦ by simpa using hb
  exact (hint_exp.const_mul (max L 0 / Real.cos (Real.pi / 2 * Real.sin |b|) ^ (α + β))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ norm_horiz_le_exp_neg_sinh hF hα hβ hd hb)

/-- Explicit horizontal $L^1$ bound along `ζ = t + b * I` for `|b| < d < π / 2`:
`∫ t : ℝ, ‖F (t + b * I)‖ ≤ 2 * L / (π * min α β * cos (π / 2 * sin |b|) ^ (α + β) * cos b)`. -/
theorem HasDEStripDecay.integral_norm_horiz_le {F : ℂ → ℂ} {L R α β d b : ℝ}
    (hF : HasDEStripDecay F L R α β d) (hL : 0 ≤ L) (hα : 0 < α) (hβ : 0 < β)
    (hd : d < Real.pi / 2) (hb : |b| < d) :
    ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖ ≤
      2 * L /
        (Real.pi * min α β * Real.cos (Real.pi / 2 * Real.sin |b|) ^ (α + β) * Real.cos b) := by
  have hbpi : |b| < Real.pi / 2 := hb.trans hd
  have hcos_b_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo (abs_lt.mp hbpi)
  set A : ℝ := Real.pi * min α β * Real.cos b
  have hA : 0 < A := mul_pos (mul_pos Real.pi_pos (lt_min hα hβ)) hcos_b_pos
  obtain ⟨hint_exp, hint_exp_le⟩ := integrable_exp_neg_mul_sinh_abs hA
  have hint_F : Integrable (fun t : ℝ ↦ ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖) :=
    (hF.integrable_horiz hα hβ hd hb).norm
  have hc_pos : 0 < Real.cos (Real.pi / 2 * Real.sin |b|) := cos_pi_div_two_mul_sin_pos hbpi
  set C : ℝ := L / Real.cos (Real.pi / 2 * Real.sin |b|) ^ (α + β)
  have hC_nn : 0 ≤ C := div_nonneg hL (Real.rpow_pos_of_pos hc_pos _).le
  have hdom : ∀ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖ ≤ C * Real.exp (-A * Real.sinh |t|) :=
    fun t ↦ by simpa [C, A, max_eq_left hL] using norm_horiz_le_exp_neg_sinh hF hα hβ hd hb (x := t)
  have hint_mono := integral_mono hint_F (hint_exp.const_mul C) hdom
  rw [integral_const_mul] at hint_mono
  calc ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖
      ≤ C * ∫ t : ℝ, Real.exp (-A * Real.sinh |t|) := hint_mono
    _ ≤ C * (2 / A) := mul_le_mul_of_nonneg_left hint_exp_le hC_nn
    _ = 2 * L /
          (Real.pi * min α β * Real.cos (Real.pi / 2 * Real.sin |b|) ^ (α + β) * Real.cos b) := by
      dsimp [C, A]; ring

/-! ### 5. Infinite DE-Sinc Summability and Discretization Error Bound (`thm:discrete`) -/

private lemma summable_exp_neg_mul_nat {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ ↦ Real.exp (-a * (j : ℝ))) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr fun j ↦ by
      rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma exp_le_one_add_exp_sinh_rpow {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) :
    Real.exp (Real.pi * α * u) ≤ (1 + Real.exp (Real.pi * Real.sinh u)) ^ α := by
  calc Real.exp (Real.pi * α * u)
      = (Real.exp (Real.pi * u)) ^ α := by rw [← Real.exp_mul]; ring_nf
    _ ≤ (Real.exp (Real.pi * Real.sinh u)) ^ α :=
        Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr hu) Real.pi_pos.le)) hα
    _ ≤ (1 + Real.exp (Real.pi * Real.sinh u)) ^ α :=
        Real.rpow_le_rpow (Real.exp_pos _).le (by linarith) hα

/-- Grid summability of the DE-Sinc terms $k \mapsto F(k h) \mathrm{sinc}((x - k h)/h)$ for any
$F \in \mathbf{L}^{\mathrm{DE}}_{L, R, \alpha, \beta}(\mathscr{D}_d)$ with $R, \alpha, \beta > 0$
and step `h > 0`. -/
theorem HasDEStripDecay.summable_deSincInf {F : ℂ → ℂ} {L R α β d h : ℝ}
    (hF : HasDEStripDecay F L R α β d) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h)
    (x : ℝ) :
    Summable (fun k : ℤ ↦ F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ)) := by
  refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_mul_nat (mul_pos (mul_pos Real.pi_pos hβ) hh)).mul_left R)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_of_le_one_right (norm_nonneg (F (((n : ℝ) * h : ℝ) : ℂ)))
      (abs_normSinc_le_one ((x - (n : ℝ) * h) / h))
    have h1a : 1 ≤ (1 + Real.exp (-Real.pi * Real.sinh ((n : ℝ) * h))) ^ α :=
      Real.one_le_rpow (by linarith [Real.exp_pos (-Real.pi * Real.sinh ((n : ℝ) * h))]) hα.le
    have hden := (le_mul_of_one_le_left (Real.exp_pos _).le h1a).trans
      (mul_le_mul_of_nonneg_left
        (exp_le_one_add_exp_sinh_rpow hβ.le (mul_nonneg (Nat.cast_nonneg n) hh.le))
        (by positivity))
    calc ‖F ((((n : ℤ) : ℝ) * h : ℝ) : ℂ)‖ * |normSinc ((x - ((n : ℤ) : ℝ) * h) / h)|
        ≤ ‖F (((n : ℝ) * h : ℝ) : ℂ)‖ := by simpa using h1
      _ ≤ R / Real.exp (Real.pi * β * ((n : ℝ) * h)) :=
          (hF.norm_real_le ((n : ℝ) * h)).trans
            (div_le_div_of_nonneg_left hR.le (Real.exp_pos _) hden)
      _ = R * Real.exp (-(Real.pi * β * h) * (n : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_mul_nat (mul_pos (mul_pos Real.pi_pos hα) hh)).mul_left
        (R * Real.exp (-(Real.pi * α * h))))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set u : ℝ := ((n : ℝ) + 1) * h
    have hcast : (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) = -u := by dsimp [u]; push_cast; ring
    have h1 : ‖F (((-((n : ℤ) + 1) : ℤ) * h : ℝ) : ℂ)‖ *
          |normSinc ((x - (-((n : ℤ) + 1) : ℤ) * h) / h)| ≤ ‖F ((-u : ℝ) : ℂ)‖ := by
      rw [hcast]; exact mul_le_of_le_one_right (norm_nonneg _) (abs_normSinc_le_one _)
    have h1a : Real.exp (Real.pi * α * u) ≤ (1 + Real.exp (-Real.pi * Real.sinh (-u))) ^ α := by
      rw [Real.sinh_neg, show -Real.pi * -Real.sinh u = Real.pi * Real.sinh u by ring]
      exact exp_le_one_add_exp_sinh_rpow hα.le (mul_nonneg (by positivity) hh.le)
    have h2b : 1 ≤ (1 + Real.exp (Real.pi * Real.sinh (-u))) ^ β :=
      Real.one_le_rpow (by linarith [Real.exp_pos (Real.pi * Real.sinh (-u))]) hβ.le
    have hden := (le_mul_of_one_le_right (Real.exp_pos _).le h2b).trans
      (mul_le_mul_of_nonneg_right h1a (by positivity))
    calc ‖F (((-((n : ℤ) + 1) : ℤ) * h : ℝ) : ℂ)‖ *
          |normSinc ((x - (-((n : ℤ) + 1) : ℤ) * h) / h)|
        ≤ ‖F ((-u : ℝ) : ℂ)‖ := h1
      _ ≤ R / Real.exp (Real.pi * α * u) :=
          (hF.norm_real_le (-u)).trans (div_le_div_of_nonneg_left hR.le (Real.exp_pos _) hden)
      _ = R * (Real.exp (-(Real.pi * α * h)) * Real.exp (-(Real.pi * α * h) * (n : ℝ))) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; congr 2; dsimp [u]; ring
      _ = R * Real.exp (-(Real.pi * α * h)) * Real.exp (-(Real.pi * α * h) * (n : ℝ)) := by ring

private noncomputable def deSincKer (F : ℂ → ℂ) (h x ζ : ℂ) : ℂ :=
  (F ζ * Complex.sin ((Real.pi : ℂ) * x / h)) /
    ((ζ - x) * Complex.sin ((Real.pi : ℂ) * ζ / h))

private lemma sq_norm_complex_sin (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hsin : Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
    have hz := Complex.sin_add_mul_I (z.re : ℂ) (z.im : ℂ)
    rw [Complex.re_add_im] at hz
    rw [hz, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
    push_cast; ring
  rw [Complex.sq_norm, hsin, Complex.normSq_apply, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  have h1 : Real.cos z.re ^ 2 + Real.sin z.re ^ 2 = 1 := Real.cos_sq_add_sin_sq z.re
  have h2 : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := Real.cosh_sq' z.im
  nlinarith

private lemma abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs, sq_norm_complex_sin]
  linarith [sq_nonneg (Real.sin z.re)]

private lemma one_le_norm_sin_of_abs_sin_re_eq_one {z : ℂ} (h : |Real.sin z.re| = 1) :
    1 ≤ ‖Complex.sin z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [one_pow, sq_norm_complex_sin, ← sq_abs (Real.sin z.re), h, one_pow]
  linarith [sq_nonneg (Real.sinh z.im)]

private lemma norm_sin_ofReal_pi_mul_div_le_one (x h : ℝ) :
    ‖Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ))‖ ≤ 1 := by
  rw [show (Real.pi : ℂ) * (x : ℂ) / (h : ℂ) = ((Real.pi * x / h : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma tendsto_sum_symmetricIcc {α : Type*} [NormedAddCommGroup α] {a : ℤ → α}
    (ha : Summable a) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), a k) atTop (𝓝 (∑' k : ℤ, a k)) := by
  have hIcc : Tendsto (fun K : ℕ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun K hK k hk ↦ Finset.mem_Icc.mpr ?_⟩
    have hnat : k.natAbs ≤ K := (Finset.le_sup hk).trans hK
    omega
  exact ha.hasSum.comp hIcc

private lemma analyticAt_of_im_lt {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : HasDEStripDecay F L R α β d) {ζ : ℂ} (hζ : |ζ.im| < d) : AnalyticAt ℂ F ζ :=
  hF.differentiableOn.analyticAt
    ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hζ)

private lemma analyticAt_sin_pi_mul_div (h : ℝ) (hh : 0 < h) (ζ : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w / (h : ℂ))) ζ :=
  Complex.analyticAt_sin.comp
    ((analyticAt_const.mul analyticAt_id).div analyticAt_const (Complex.ofReal_ne_zero.mpr hh.ne'))

private lemma deSinc_residue_at_x {F : ℂ → ℂ} {L R α β d h x : ℝ}
    (hF : HasDEStripDecay F L R α β d) (hd0 : 0 < d) (hh : 0 < h)
    (hsin_x_ne : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) ≠ 0) :
    MeromorphicAt (deSincKer F h x) (x : ℂ) ∧
      TauCeti.Contour.residue (deSincKer F h x) (x : ℂ) = F (x : ℂ) := by
  have hG_eq : deSincKer F h x = fun ζ ↦
      (F ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ))) / (ζ - (x : ℂ)) := by
    ext ζ; dsimp [deSincKer]; rw [div_div, mul_comm (ζ - (x : ℂ))]
  have hg_ana : AnalyticAt ℂ
      (fun ζ ↦ F ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ))) (x : ℂ) :=
    ((analyticAt_of_im_lt hF (by simpa using hd0)).mul analyticAt_const).div
      (analyticAt_sin_pi_mul_div h hh (x : ℂ)) hsin_x_ne
  have hh_ana : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ - (x : ℂ)) (x : ℂ) :=
    analyticAt_id.sub analyticAt_const
  have hder : deriv (fun ζ : ℂ ↦ ζ - (x : ℂ)) (x : ℂ) = 1 :=
    ((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).deriv
  rw [hG_eq]
  refine ⟨hg_ana.meromorphicAt.fun_div hh_ana.meromorphicAt, ?_⟩
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_ana hh_ana (sub_self _)
    (by rw [hder]; exact one_ne_zero), hder, div_one]
  field_simp [hsin_x_ne]

private lemma deSinc_residue_at_grid {F : ℂ → ℂ} {L R α β d h x : ℝ}
    (hF : HasDEStripDecay F L R α β d) (hd0 : 0 < d) (hh : 0 < h)
    (hx : ∀ k : ℤ, x ≠ k * h) (k : ℤ) :
    MeromorphicAt (deSincKer F h x) ((k * h : ℝ) : ℂ) ∧
      TauCeti.Contour.residue (deSincKer F h x) ((k * h : ℝ) : ℂ) =
        -(F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ)) := by
  have hG_eq : deSincKer F h x = fun ζ ↦
      (F ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) / (ζ - (x : ℂ))) /
        Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)) := by
    ext ζ; dsimp [deSincKer]; rw [div_div]
  have hsx : ((k * h : ℝ) : ℂ) - (x : ℂ) ≠ 0 :=
    fun h0 ↦ hx k (Complex.ofReal_inj.mp (sub_eq_zero.mp h0)).symm
  have hg_ana : AnalyticAt ℂ
      (fun ζ ↦ F ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) / (ζ - (x : ℂ)))
      ((k * h : ℝ) : ℂ) :=
    ((analyticAt_of_im_lt hF (by simpa using hd0)).mul analyticAt_const).div
      (analyticAt_id.sub analyticAt_const) hsx
  have hh_ana := analyticAt_sin_pi_mul_div h hh ((k * h : ℝ) : ℂ)
  rw [hG_eq]
  refine ⟨hg_ana.meromorphicAt.fun_div hh_ana.meromorphicAt, ?_⟩
  have harg_k : (Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ) = (k : ℂ) * (Real.pi : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  have hh0 : Complex.sin ((Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ)) = 0 := by
    rw [harg_k]; exact_mod_cast Real.sin_int_mul_pi k
  have hlin : HasDerivAt (fun ζ : ℂ ↦ (Real.pi : ℂ) * ζ / (h : ℂ))
      ((Real.pi : ℂ) / (h : ℂ)) ((k * h : ℝ) : ℂ) := by
    convert (hasDerivAt_id ((k * h : ℝ) : ℂ)).const_mul ((Real.pi : ℂ) / (h : ℂ)) using 1
    · ext ζ; dsimp; ring
    · ring
  have hhd : HasDerivAt (fun ζ : ℂ ↦ Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)))
      (Complex.cos ((Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ)) * ((Real.pi : ℂ) / (h : ℂ)))
      ((k * h : ℝ) : ℂ) := (Complex.hasDerivAt_sin _).comp _ hlin
  set c : ℂ := Complex.cos ((Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ))
  have hcos_ne : c ≠ 0 := by
    dsimp [c]
    rw [harg_k, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
    intro h0; have hc0 := Complex.ofReal_eq_zero.mp h0
    have h1 := Real.abs_cos_int_mul_pi k; rw [hc0, abs_zero] at h1; norm_num at h1
  have hder_ne : deriv (fun ζ : ℂ ↦ Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)))
      ((k * h : ℝ) : ℂ) ≠ 0 := by
    rw [hhd.deriv]
    exact mul_ne_zero hcos_ne (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (Complex.ofReal_ne_zero.mpr hh.ne'))
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_ana hh_ana hh0 hder_ne, hhd.deriv]
  have hsin_shift : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) =
      Complex.sin ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ) * c := by
    have hsplit : (Real.pi : ℂ) * (x : ℂ) / (h : ℂ) =
        ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ) +
          (Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']; ring
    rw [hsplit, Complex.sin_add, hh0, mul_zero, add_zero]
  rw [normSinc_of_ne_zero (div_ne_zero (sub_ne_zero.mpr (hx k)) hh.ne'), Complex.ofReal_div,
    Complex.ofReal_sin, hsin_shift]
  set Sx : ℂ := Complex.sin ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ)
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hxkh_c : (x : ℂ) - (k : ℂ) * (h : ℂ) ≠ 0 :=
    fun h0 ↦ hx k (Complex.ofReal_inj.mp (by push_cast; linear_combination h0))
  have hden_c : ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ) =
      (Real.pi : ℂ) * (((x : ℂ) - (k : ℂ) * (h : ℂ)) / (h : ℂ)) := by push_cast; rfl
  rw [hden_c, show ((k * h : ℝ) : ℂ) - (x : ℂ) = -((x : ℂ) - (k : ℂ) * (h : ℂ)) by push_cast; ring,
    show ((k * h : ℝ) : ℂ) = (k : ℂ) * (h : ℂ) by push_cast; rfl]
  field_simp [hcos_ne, hpi_c, hh_c, hxkh_c]

private lemma sinh_pi_div_le_norm_sin (t y h : ℝ) (hh : 0 < h) :
    Real.sinh (Real.pi * |y| / h) ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ))‖ := by
  have him := abs_sinh_im_le_norm_sin
    ((Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ))
  have him_eq : ((Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ)).im =
      Real.pi * y / h := by
    rw [show (Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ) =
      ((Real.pi * t / h : ℝ) : ℂ) + ((Real.pi * y / h : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact im_ofReal_add_mul_I _ _
  have hsinh_eq : Real.sinh (Real.pi * |y| / h) = |Real.sinh (Real.pi * y / h)| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
    · have hnp : Real.pi * y / h ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hy) hh.le
      rw [abs_of_nonpos hy, mul_neg, neg_div, Real.sinh_neg,
        abs_of_nonpos (Real.sinh_nonpos_iff.mpr hnp)]
  rwa [him_eq, ← hsinh_eq] at him

private lemma deSinc_rect_eq {F : ℂ → ℂ} {L R α β d h x b : ℝ}
    (hF : HasDEStripDecay F L R α β d) (hh : 0 < h) (hx : ∀ k : ℤ, x ≠ k * h)
    (hb : b ∈ Set.Ioo 0 d) (hsin_x_ne : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) ≠ 0)
    {K : ℕ} (hXK : |x| < ((K : ℝ) + 1 / 2) * h) :
    let X := ((K : ℝ) + 1 / 2) * h
    F (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ t in (-X)..X, deSincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
          (∫ t in (-X)..X, deSincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-b)..b, deSincKer F h x ((X : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-b)..b,
            deSincKer F h x (((-X : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
  intro X
  have hX_pos : 0 < X := by dsimp [X]; positivity
  let zK : ℂ := -(X : ℂ) - (b : ℂ) * Complex.I
  let wK : ℂ := (X : ℂ) + (b : ℂ) * Complex.I
  let U : Set ℂ := {ζ : ℂ | |ζ.re| < ((K : ℝ) + 3 / 4) * h ∧ |ζ.im| < d}
  let S : Finset ℂ :=
    insert (x : ℂ) ((Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)))
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hRect_sub : Complex.Rectangle zK wK ⊆ U := fun ζ hζ ↦
    ⟨(abs_le.mpr (by simpa [zK, wK, Set.uIcc_of_le (by linarith : -X ≤ X)] using hζ.1)).trans_lt
        (by dsimp [X]; linarith),
      (abs_le.mpr (by
        simpa [zK, wK, Set.uIcc_of_le (by linarith [hb.1] : -b ≤ b)] using hζ.2)).trans_lt hb.2⟩
  have hsin_zero_mem : ∀ {ζ : ℂ}, ζ ∈ U → Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)) = 0 →
      ζ ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)) := by
    intro ζ hζU hsin0; rw [Complex.sin_eq_zero_iff] at hsin0; obtain ⟨k, hk⟩ := hsin0
    have hζ_eq : ζ = ((k * h : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      push_cast; field_simp [hpi, hh'] at hk ⊢; rw [hk]
    have hre_lt : |(k : ℝ)| * h < ((K : ℝ) + 3 / 4) * h := by
      simpa [hζ_eq, abs_mul, abs_of_pos hh] using hζU.1
    have hk_abs : |(k : ℝ)| < (K : ℝ) + 3 / 4 := by
      simpa [mul_div_cancel_right₀ _ hh.ne'] using (lt_div_iff₀ hh).mpr hre_lt
    have hnat : k.natAbs < K + 1 := by
      have hreal : (k.natAbs : ℝ) < (K : ℝ) + 1 := by
        have hcast : |(k : ℝ)| = (k.natAbs : ℝ) := by simp [← Int.cast_abs]
        linarith
      exact_mod_cast hreal
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr (by omega), hζ_eq.symm⟩
  have hG_diff : DifferentiableOn ℂ (deSincKer F h x) (U \ (S : Set ℂ)) := fun ζ hζ ↦ by
    have hζ_ne_x : ζ - (x : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦ hζ.2 (by simp [S, heq])
    have hζ_sin_ne : Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)) ≠ 0 :=
      fun h0 ↦ hζ.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hsin_zero_mem hζ.1 h0)))
    have hF_diff := hF.differentiableOn.differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hζ.1.2)
    exact ((hF_diff.mul (differentiableAt_const _)).div
      ((differentiableAt_id.sub (differentiableAt_const _)).mul
        (analyticAt_sin_pi_mul_div h hh ζ).differentiableAt)
      (mul_ne_zero hζ_ne_x hζ_sin_ne)).differentiableWithinAt
  have hS_interior : ∀ s ∈ S, s ∈ Set.Ioo zK.re wK.re ×ℂ Set.Ioo zK.im wK.im := fun s hs ↦ by
    have hzre : zK.re = -X := by simp [zK]
    have hwre : wK.re = X := by simp [wK]
    have hzim : zK.im = -b := by simp [zK]
    have hwim : wK.im = b := by simp [wK]
    rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim]
    dsimp [X] at *
    rcases Finset.mem_insert.mp hs with rfl | hs_img
    · exact ⟨⟨by simpa using (abs_lt.mp hXK).1, by simpa using (abs_lt.mp hXK).2⟩,
        ⟨by simpa using neg_lt_zero.mpr hb.1, by simpa using hb.1⟩⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs_img
      have hk_nat : (k.natAbs : ℝ) ≤ K := by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; exact_mod_cast (by omega : k.natAbs ≤ K)
      have hkh_abs : |(k : ℝ) * h| < ((K : ℝ) + 1 / 2) * h := by
        rw [abs_mul, abs_of_pos hh]
        have hkab : |(k : ℝ)| ≤ K := by simpa [← Int.cast_abs] using hk_nat
        nlinarith
      exact ⟨⟨by simpa using (abs_lt.mp hkh_abs).1, by simpa using (abs_lt.mp hkh_abs).2⟩,
        ⟨by simpa using neg_lt_zero.mpr hb.1, by simpa using hb.1⟩⟩
  have hoff :
      ∀ t ∈ Set.uIcc (0 : ℝ) 4, Complex.rectBoundary zK wK t ∉ (S : Set ℂ) := fun t _ hmem ↦ by
    have hint : Complex.rectBoundary zK wK t ∈ interior (Complex.Rectangle zK wK) := by
      rw [Complex.interior_rectangle (by simp [zK, wK]; linarith)
        (by simp [zK, wK]; linarith [hb.1])]
      exact hS_interior _ hmem
    exact disjoint_left.1 disjoint_interior_frontier hint (Complex.rectBoundary_mem_frontier t)
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hG_diff
    (Complex.isPiecewiseC1On_rectBoundary zK wK).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp) hoff
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hx_not_img : (x : ℂ) ∉
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)) := by
    intro hmem; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact hx k (Complex.ofReal_inj.mp hk).symm
  have hinj : Function.Injective (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)) := fun _ _ heq ↦ by
    exact_mod_cast mul_right_cancel₀ hh.ne' (Complex.ofReal_inj.mp heq)
  have hsum_eval :
      (∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary zK wK) 0 4 s *
          TauCeti.Contour.residue (deSincKer F h x) s) =
        F (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ) := by
    have hwn : ∀ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary zK wK) 0 4 s *
        TauCeti.Contour.residue (deSincKer F h x) s =
        TauCeti.Contour.residue (deSincKer F h x) s := fun s hs ↦ by
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hS_interior s hs), one_mul]
    rw [Finset.sum_congr rfl hwn, Finset.sum_insert hx_not_img,
      Finset.sum_image (fun _ _ _ _ heq ↦ hinj heq),
      (deSinc_residue_at_x hF (hb.1.trans hb.2) hh hsin_x_ne).2]
    simp_rw [(deSinc_residue_at_grid hF (hb.1.trans hb.2) hh hx _).2,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hrect_split := Complex.integral_rectBoundary (z := zK) (w := wK)
    (f := deSincKer F h x) (hG_diff.continuousOn.mono fun ζ hζ ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle _ _).frontier_subset hζ), fun hS ↦ by
        have := hS_interior ζ (Finset.mem_coe.mp hS)
        rw [← Complex.interior_rectangle (by simp [zK, wK]; linarith)
          (by simp [zK, wK]; linarith [hb.1])] at this
        exact disjoint_left.1 disjoint_interior_frontier this hζ⟩)
  have hzre : zK.re = -X := by simp [zK]
  have hwre : wK.re = X := by simp [wK]
  have hzim : zK.im = -b := by simp [zK]
  have hwim : wK.im = b := by simp [wK]
  rw [hres_thm] at hrect_split
  simp only [smul_eq_mul] at hrect_split
  rw [hsum_eval, hzre, hwre, hzim, hwim] at hrect_split
  have hrect_clean :
      (2 * (Real.pi : ℂ) * Complex.I) *
          (F (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ)) =
        (∫ t in (-X)..X, deSincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
          (∫ t in (-X)..X, deSincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-b)..b, deSincKer F h x ((X : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-b)..b,
            deSincKer F h x (((-X : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    simpa [sub_eq_add_neg, neg_mul, Complex.ofReal_mul] using hrect_split
  rw [← hrect_clean, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

private lemma deSinc_horiz_bound {F : ℂ → ℂ} {L R α β d h x b sgn : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β) (hd : d < Real.pi / 2)
    (hF : HasDEStripDecay F L R α β d) (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d) (hsgn : |sgn| = 1) :
    Integrable (fun t : ℝ ↦ deSincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)) ∧
      ∫ t : ℝ, ‖deSincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ ≤
        2 * L / (Real.pi * b * min α β * Real.sinh (Real.pi * b / h) *
          Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) * Real.cos b) := by
  have hb_abs : |b| = b := abs_of_pos hb.1
  have hsb_abs : |sgn * b| = b := by rw [abs_mul, hsgn, one_mul, hb_abs]
  have hsb_lt : |sgn * b| < d := hsb_abs.symm ▸ hb.2
  have hb0 : 0 < b := hb.1
  have hsinh_pos : 0 < Real.sinh (Real.pi * b / h) := Real.sinh_pos_iff.mpr (by positivity)
  have hintF := hF.integrable_horiz hα hβ hd hsb_lt
  have hcontG : Continuous
      (fun t : ℝ ↦ deSincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)) := by
    refine Continuous.div (Continuous.mul
        (hF.continuousOn_strip.comp_continuous (by fun_prop) fun t ↦ by simpa using hsb_lt)
        continuous_const)
      (Continuous.mul (by fun_prop) (Complex.continuous_sin.comp (by fun_prop))) fun t ↦ ?_
    have hne1 : ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ) ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, sub_zero] at him
      rcases mul_eq_zero.mp him with hs0 | hb_zero
      · simp [hs0] at hsgn
      · exact hb.1.ne' hb_zero
    have hne2 : Complex.sin ((Real.pi : ℂ) * ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) /
        (h : ℂ)) ≠ 0 := by
      intro h0
      have hlb := sinh_pi_div_le_norm_sin t (sgn * b) h hh
      rw [h0, norm_zero, hsb_abs] at hlb
      linarith
    exact mul_ne_zero hne1 hne2
  have hpt_G : ∀ t : ℝ,
      ‖deSincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ ≤
        (b * Real.sinh (Real.pi * b / h))⁻¹ *
          ‖F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ := fun t ↦ by
    dsimp [deSincKer]; rw [norm_div, norm_mul, norm_mul]
    have hsub_ge : b ≤ ‖((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ)‖ := by
      simpa [hsb_abs] using
        Complex.abs_im_le_norm (((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ))
    have hsin_ge : Real.sinh (Real.pi * b / h) ≤
        ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) /
          (h : ℂ))‖ := by
      simpa [hsb_abs] using sinh_pi_div_le_norm_sin t (sgn * b) h hh
    have hnum_le := mul_le_of_le_one_right
      (norm_nonneg (F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)))
      (norm_sin_ofReal_pi_mul_div_le_one x h)
    have hden_ge := mul_le_mul hsub_ge hsin_ge hsinh_pos.le (norm_nonneg _)
    exact (div_le_div₀ (norm_nonneg _) hnum_le (mul_pos hb.1 hsinh_pos) hden_ge).trans_eq
      (div_eq_inv_mul _ _)
  have hintG := (hintF.norm.const_mul (b * Real.sinh (Real.pi * b / h))⁻¹).mono'
    hcontG.aestronglyMeasurable (ae_of_all _ hpt_G)
  refine ⟨hintG, ?_⟩
  have hL1 := hF.integral_norm_horiz_le hL.le hα hβ hd hsb_lt
  have hcos_eq : Real.cos (sgn * b) = Real.cos b := by rw [← Real.cos_abs (sgn * b), hsb_abs]
  rw [hsb_abs, hcos_eq] at hL1
  have hmono := integral_mono hintG.norm
    (hintF.norm.const_mul (b * Real.sinh (Real.pi * b / h))⁻¹) hpt_G
  rw [integral_const_mul] at hmono
  calc ∫ t : ℝ, ‖deSincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖
      ≤ (b * Real.sinh (Real.pi * b / h))⁻¹ *
          ∫ t : ℝ, ‖F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ := hmono
    _ ≤ (b * Real.sinh (Real.pi * b / h))⁻¹ * (2 * L / (Real.pi * min α β *
          Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) * Real.cos b)) :=
        mul_le_mul_of_nonneg_left hL1 (inv_nonneg.mpr (mul_pos hb.1 hsinh_pos).le)
    _ = 2 * L / (Real.pi * b * min α β * Real.sinh (Real.pi * b / h) *
          Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) * Real.cos b) := by ring

private lemma deSinc_vert_tendsto_zero {F : ℂ → ℂ} {L R α β d h x b : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β) (hd : d < Real.pi / 2)
    (hF : HasDEStripDecay F L R α β d) (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d)
    {sgn : ℝ} (hsgn : |sgn| = 1) :
    Tendsto (fun K : ℕ ↦
        ∫ y in (-b)..b, deSincKer F h x (((sgn * (((K : ℝ) + 1 / 2) * h) : ℝ) : ℂ) +
          (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  let X : ℕ → ℝ := fun K ↦ ((K : ℝ) + 1 / 2) * h
  have hcb_pos := cos_pi_div_two_mul_sin_pos_of_nonneg hb.1.le (hb.2.trans hd)
  set M : ℝ := L / Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β)
  have hM_nn : 0 ≤ M := div_nonneg hL.le (Real.rpow_pos_of_pos hcb_pos _).le
  have hX_top : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hh
  have hlim_bound : Tendsto (fun K : ℕ ↦ (2 * b * M) / (X K - |x|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (by simpa [sub_eq_add_neg] using hX_top.atTop_add (tendsto_const_nhds (x := -|x|)))
  refine squeeze_zero_norm' ?_ hlim_bound
  filter_upwards [hX_top (Filter.Ioi_mem_atTop |x|)] with K (hXK : |x| < X K)
  have hside : ∀ y ∈ Set.uIoc (-b) b,
      ‖deSincKer F h x (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M / (X K - |x|) := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith [hb.1])] at hy
    have hF_le := norm_le_div_cos_of_strip hF hL.le hα.le hβ.le hd hb.2
      (ζ := ((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (by simpa [im_ofReal_add_mul_I] using abs_le.mpr ⟨hy.1.le, hy.2⟩)
    have hsub_ge : X K - |x| ≤ ‖((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I - (x : ℂ)‖ := by
      have hre := Complex.abs_re_le_norm (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I - (x : ℂ))
      rw [show (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I - (x : ℂ)).re = sgn * X K - x by
        simp] at hre
      have htri := abs_sub_abs_le_abs_sub (sgn * X K) x
      rw [abs_mul, hsgn, one_mul, abs_of_pos (by dsimp [X]; positivity)] at htri
      exact htri.trans hre
    have hsin_ge : 1 ≤ ‖Complex.sin ((Real.pi : ℂ) *
        (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ))‖ := by
      refine one_le_norm_sin_of_abs_sin_re_eq_one ?_
      have hre_eq : ((Real.pi : ℂ) * (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ)).re =
          sgn * (Real.pi * ((K : ℝ) + 1 / 2)) := by
        have hce : (Real.pi : ℂ) * (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ) =
            ((sgn * (Real.pi * ((K : ℝ) + 1 / 2)) : ℝ) : ℂ) +
              ((Real.pi * y / h : ℝ) : ℂ) * Complex.I := by
          dsimp [X]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
        rw [hce]; exact re_ofReal_add_mul_I _ _
      have hsin_sgn : |Real.sin (sgn * (Real.pi * ((K : ℝ) + 1 / 2)))| =
          |Real.sin (Real.pi * ((K : ℝ) + 1 / 2))| := by
        rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl <;> simp
      rw [hre_eq, hsin_sgn, mul_add, mul_one_div, mul_comm Real.pi (K : ℝ),
        Real.sin_add_pi_div_two]
      simpa using Real.abs_cos_int_mul_pi K
    dsimp [deSincKer]; rw [norm_div, norm_mul, norm_mul]
    exact div_le_div₀ hM_nn ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_sin_ofReal_pi_mul_div_le_one x h)).trans hF_le) (sub_pos.mpr hXK)
      ((le_mul_of_one_le_right (sub_pos.mpr hXK).le hsin_ge).trans
        (mul_le_mul_of_nonneg_right hsub_ge (norm_nonneg _)))
  change ‖∫ y in (-b)..b, deSincKer F h x (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hside).trans_eq ?_
  rw [show |b - -b| = 2 * b by rw [sub_neg_eq_add, abs_of_pos (by linarith [hb.1])]; ring]; ring

private lemma inv_two_sinh_eq (u : ℝ) :
    (2 * Real.sinh u)⁻¹ = Real.exp (-u) / (1 - Real.exp (-2 * u)) := by
  have hsinh_exp : 2 * Real.sinh u = Real.exp u * (1 - Real.exp (-2 * u)) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show 2 * ((Real.exp u - Real.exp (-u)) / 2) = Real.exp u - Real.exp (-u) by ring,
      mul_sub, mul_one, h1]
  rw [hsinh_exp, Real.exp_neg, div_eq_mul_inv, mul_inv, mul_comm (Real.exp u)⁻¹]

private lemma norm_sub_deSincInf_le_of_mem_Ioo {F : ℂ → ℂ} {L R α β d h x b : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd : d < Real.pi / 2)
    (hF : HasDEStripDecay F L R α β d) (hh : 0 < h)
    (hx : ∀ k : ℤ, x ≠ k * h) (hb : b ∈ Set.Ioo 0 d) :
    ‖F (x : ℂ) - deSincInf F h x‖ ≤
      (4 * L / (Real.pi ^ 2 * b * min α β * (1 - Real.exp (-2 * Real.pi * b / h)) *
        Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) * Real.cos b)) *
        Real.exp (-Real.pi * b / h) := by
  have hb0 : 0 < b := hb.1
  have hcos_b_pos : 0 < Real.cos b :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, Real.pi_pos], hb.2.trans hd⟩
  have hcb_pos : 0 < Real.cos (Real.pi / 2 * Real.sin b) :=
    cos_pi_div_two_mul_sin_pos_of_nonneg hb.1.le (hb.2.trans hd)
  have hsinh_pos : 0 < Real.sinh (Real.pi * b / h) := Real.sinh_pos_iff.mpr (by positivity)
  have hsin_x_ne : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) ≠ 0 := by
    intro h0; rw [Complex.sin_eq_zero_iff] at h0; obtain ⟨k, hk⟩ := h0
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hceq : (x : ℂ) = ((k * h : ℝ) : ℂ) := by
      push_cast; field_simp [hpi, hh'] at hk ⊢; rw [hk]
    exact hx k (Complex.ofReal_inj.mp hceq)
  obtain ⟨hint_bot, hL1_bot⟩ := deSinc_horiz_bound (x := x) hL hα hβ hd hF hh hb (sgn := -1)
    (by norm_num)
  obtain ⟨hint_top, hL1_top⟩ := deSinc_horiz_bound (x := x) hL hα hβ hd hF hh hb (sgn := 1)
    (by norm_num)
  simp only [neg_one_mul, one_mul, Complex.ofReal_neg] at hint_bot hL1_bot hint_top hL1_top
  let X : ℕ → ℝ := fun K ↦ ((K : ℝ) + 1 / 2) * h
  have hX_top : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hh
  have hrect_id : ∀ᶠ K : ℕ in atTop,
      F (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t in (-X K)..(X K), deSincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
            (∫ t in (-X K)..(X K), deSincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-b)..b, deSincKer F h x ((X K : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-b)..b,
              deSincKer F h x (((-X K : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    filter_upwards [hX_top (Filter.Ioi_mem_atTop |x|)] with K hXK
    exact deSinc_rect_eq hF hh hx hb hsin_x_ne hXK
  have hvert_p := deSinc_vert_tendsto_zero (x := x) hL hα hβ hd hF hh hb (sgn := 1) (by norm_num)
  have hvert_m := deSinc_vert_tendsto_zero (x := x) hL hα hβ hd hF hh hb (sgn := -1) (by norm_num)
  have hlim_rhs :
      Tendsto (fun K : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t in (-X K)..(X K), deSincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
            (∫ t in (-X K)..(X K), deSincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-b)..b, deSincKer F h x ((X K : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-b)..b,
              deSincKer F h x (((-X K : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
        atTop (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t : ℝ, deSincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
            ∫ t : ℝ, deSincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)))) := by
    have hbot_eq : (fun t : ℝ ↦ deSincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) =
        fun t : ℝ ↦ deSincKer F h x ((t : ℂ) + (-(b : ℝ) : ℂ) * Complex.I) := by
      ext t; simp [neg_mul]
    rw [hbot_eq]
    have h3 : Tendsto (fun K : ℕ ↦ Complex.I * ∫ y in (-b)..b,
        deSincKer F h x ((X K : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [X, mul_zero] using (tendsto_const_nhds (x := Complex.I)).mul hvert_p
    have h4 : Tendsto (fun K : ℕ ↦ Complex.I * ∫ y in (-b)..b,
        deSincKer F h x (((-X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [X, mul_zero] using (tendsto_const_nhds (x := Complex.I)).mul hvert_m
    simpa [add_zero, sub_zero] using (((intervalIntegral_tendsto_integral hint_bot
        (tendsto_neg_atTop_atBot.comp hX_top) hX_top).sub
      (intervalIntegral_tendsto_integral hint_top
        (tendsto_neg_atTop_atBot.comp hX_top) hX_top)).add h3 |>.sub h4).const_mul
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have heq_lim := tendsto_nhds_unique ((tendsto_const_nhds.sub (tendsto_sum_symmetricIcc
    (hF.summable_deSincInf hR hα hβ hh x))).congr' hrect_id) hlim_rhs
  have hnorm_2piI : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [deSincInf_def, heq_lim, norm_mul, norm_inv, hnorm_2piI]
  have hnorm_diff : ‖(∫ t : ℝ, deSincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
        ∫ t : ℝ, deSincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)‖ ≤
      (∫ t : ℝ, ‖deSincKer F h x ((t : ℂ) + (-(b : ℝ) : ℂ) * Complex.I)‖) +
        ∫ t : ℝ, ‖deSincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)‖ := by
    simpa [neg_mul] using (norm_sub_le _ _).trans (add_le_add (norm_integral_le_integral_norm _)
      (norm_integral_le_integral_norm _))
  have hkey := inv_two_sinh_eq (Real.pi * b / h)
  rw [show -(Real.pi * b / h) = -Real.pi * b / h by ring,
    show -2 * (Real.pi * b / h) = -2 * Real.pi * b / h by ring] at hkey
  have hμ_ne : min α β ≠ 0 := (lt_min hα hβ).ne'
  have hcb_ne : Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) ≠ 0 :=
    (Real.rpow_pos_of_pos hcb_pos _).ne'
  have hexp_ne : 1 - Real.exp (-2 * Real.pi * b / h) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi * b / h = -(2 * Real.pi * b / h) by ring]
      exact neg_lt_zero.mpr (by positivity)))).ne'
  calc (2 * Real.pi)⁻¹ * ‖(∫ t : ℝ, deSincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
          ∫ t : ℝ, deSincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ((2 * L / (Real.pi * b * min α β * Real.sinh (Real.pi * b / h) *
            Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) * Real.cos b)) +
          (2 * L / (Real.pi * b * min α β * Real.sinh (Real.pi * b / h) *
            Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) * Real.cos b))) :=
        mul_le_mul_of_nonneg_left (hnorm_diff.trans (add_le_add hL1_bot hL1_top)) (by positivity)
    _ = (4 * L / (Real.pi ^ 2 * b * min α β *
          Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) * Real.cos b)) *
          (2 * Real.sinh (Real.pi * b / h))⁻¹ := by
        field_simp [Real.pi_ne_zero, hb.1.ne', hμ_ne, hcb_ne, hcos_b_pos.ne', hsinh_pos.ne']; ring
    _ = (4 * L / (Real.pi ^ 2 * b * min α β * (1 - Real.exp (-2 * Real.pi * b / h)) *
          Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) * Real.cos b)) *
          Real.exp (-Real.pi * b / h) := by
        rw [hkey]
        field_simp [Real.pi_ne_zero, hb.1.ne', hμ_ne, hcb_ne, hcos_b_pos.ne', hexp_ne]

/-- **Infinite DE-Sinc discretization error bound** (Okayama): for
$F \in \mathbf{L}^{\mathrm{DE}}_{L, R, \alpha, \beta}(\mathscr{D}_d)$ with
$L, R, \alpha, \beta > 0$, $0 < d < \pi / 2$, and step size $h > 0$,
$$\left|F(x) - \sum_{k \in \mathbb{Z}} F(k h)\,\mathrm{sinc}\!\left(\frac{x - k h}{h}\right)\right|
\le \frac{4 L}{\pi^2 d \min\{\alpha, \beta\} (1 - e^{-2 \pi d / h})
\cos^{\alpha + \beta}((\pi / 2) \sin d) \cos d} e^{-\pi d / h}$$
for every $x \in \mathbb{R}$. -/
theorem norm_sub_deSincInf_le {F : ℂ → ℂ} {L R α β d : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : HasDEStripDecay F L R α β d) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ‖F (x : ℂ) - deSincInf F h x‖ ≤
      (4 * L / (Real.pi ^ 2 * d * min α β * (1 - Real.exp (-2 * Real.pi * d / h)) *
        Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d)) *
        Real.exp (-Real.pi * d / h) := by
  have hcd_pos := cos_pi_div_two_mul_sin_pos_of_nonneg hd0.le hd
  have hcos_d_pos : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩
  have hexp_pos : 0 < 1 - Real.exp (-2 * Real.pi * d / h) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring]
      exact neg_lt_zero.mpr (by positivity)))
  have hμ_pos : 0 < min α β := lt_min hα hβ
  by_cases hx : ∃ k : ℤ, x = k * h
  · obtain ⟨k, rfl⟩ := hx; rw [deSincInf_mul_intCast F hh.ne' k, sub_self, norm_zero]; positivity
  · push Not at hx
    let B : ℝ → ℝ := fun b ↦
      (4 * L / (Real.pi ^ 2 * b * min α β * (1 - Real.exp (-2 * Real.pi * b / h)) *
        Real.cos (Real.pi / 2 * Real.sin b) ^ (α + β) * Real.cos b)) *
        Real.exp (-Real.pi * b / h)
    have hcont_B : ContinuousAt B d := by
      refine ContinuousAt.mul (ContinuousAt.div continuousAt_const ?_ (by positivity)) (by fun_prop)
      exact ((((continuous_const.mul continuous_id).continuousAt.mul continuousAt_const).mul
        (ContinuousAt.sub continuousAt_const
          (Real.continuous_exp.continuousAt.comp (by fun_prop)))).mul
        (ContinuousAt.rpow (Real.continuous_cos.continuousAt.comp
          (continuousAt_const.mul Real.continuous_sin.continuousAt))
          continuousAt_const (Or.inl hcd_pos.ne'))).mul Real.continuous_cos.continuousAt
    exact ge_of_tendsto hcont_B.continuousWithinAt
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hd0) fun b hb ↦
        norm_sub_deSincInf_le_of_mem_Ioo hL hR hα hβ hd hF hh hx hb)

/-- Boundedness of the pointwise DE-Sinc discretization error over `x : ℝ`. -/
theorem bddAbove_range_norm_sub_deSincInf {F : ℂ → ℂ} {L R α β d : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : HasDEStripDecay F L R α β d) {h : ℝ} (hh : 0 < h) :
    BddAbove (Set.range fun x : ℝ ↦ ‖F (x : ℂ) - deSincInf F h x‖) :=
  ⟨_, Set.forall_mem_range.mpr fun x ↦ norm_sub_deSincInf_le hL hR hα hβ hd0 hd hF hh x⟩

/-- Uniform supremum form of the infinite DE-Sinc discretization error bound over $x \in \mathbb{R}$
for $F \in \mathbf{L}^{\mathrm{DE}}_{L, R, \alpha, \beta}(\mathscr{D}_d)$ with
$L, R, \alpha, \beta > 0$, $0 < d < \pi / 2$, and step size $h > 0$. -/
theorem sSup_norm_sub_deSincInf_le {F : ℂ → ℂ} {L R α β d : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : HasDEStripDecay F L R α β d) {h : ℝ} (hh : 0 < h) :
    sSup (Set.range fun x : ℝ ↦ ‖F (x : ℂ) - deSincInf F h x‖) ≤
      (4 * L / (Real.pi ^ 2 * d * min α β * (1 - Real.exp (-2 * Real.pi * d / h)) *
        Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d)) *
        Real.exp (-Real.pi * d / h) :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun x ↦
    norm_sub_deSincInf_le hL hR hα hβ hd0 hd hF hh x)

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

private lemma rpow_half_four_mul_sq {a : ℝ} (ha : 0 ≤ a) : (4 * a ^ 2) ^ (1 / 2 : ℝ) = 2 * a := by
  rw [Real.mul_rpow (by positivity) (sq_nonneg a),
    show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]; norm_num,
    show (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a by rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num]

private lemma sq_id_one_add_exp_cosh (w : ℂ) :
    (1 + Complex.exp (-w)) * (1 + Complex.exp w) = 4 * Complex.cosh (w / 2) ^ 2 := by
  rw [Complex.cosh]
  have h1 : Complex.exp (w / 2) * Complex.exp (-(w / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (w / 2) ^ 2 = Complex.exp w := by rw [sq, ← Complex.exp_add]; congr 1; ring
  have h3 : Complex.exp (-(w / 2)) ^ 2 = Complex.exp (-w) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have h4 : Complex.exp (-w) * Complex.exp w = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination h4 - h2 - h3 - 2 * h1

/-- Positive `[Nontrivial]` witness: $\zeta \mapsto (\cosh((\pi / 2) \sinh \zeta))^{-1}$ belongs
to `HasDEStripDecay` with $L = R = 2$, $\alpha = \beta = 1/2$, and $d = 3/2$. -/
theorem hasDEStripDecay_inv_cosh_pi_div_two_sinh :
    HasDEStripDecay (fun ζ : ℂ ↦ (Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh ζ))⁻¹)
      2 2 (1 / 2) (1 / 2) (3 / 2) := by
  have hd_lt : (3 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hne : ∀ ζ : ℂ, |ζ.im| < 3 / 2 →
      Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh ζ) ≠ 0 := by
    intro ζ hζ hzero
    have hζpi : |ζ.im| < Real.pi / 2 := hζ.trans hd_lt
    have hc_pos := cos_pi_div_two_mul_sin_pos hζpi
    have hn1 := norm_one_add_exp_sinh_ge ζ.re ζ.im hζpi
    have hn2 := norm_one_add_exp_neg_sinh_ge ζ.re ζ.im hζpi
    rw [Complex.re_add_im ζ] at hn1 hn2
    have hid := sq_id_one_add_exp_cosh ((Real.pi : ℂ) * Complex.sinh ζ)
    rw [show (Real.pi : ℂ) * Complex.sinh ζ / 2 = (Real.pi / 2 : ℂ) * Complex.sinh ζ by ring,
      hzero, show (4 : ℂ) * (0 : ℂ) ^ 2 = 0 by norm_num] at hid
    have hnorm := congrArg norm hid
    rw [norm_mul, norm_zero,
      show -((Real.pi : ℂ) * Complex.sinh ζ) = -(Real.pi : ℂ) * Complex.sinh ζ by ring] at hnorm
    exact mul_ne_zero (lt_of_lt_of_le (mul_pos (by positivity) hc_pos) hn2).ne'
      (lt_of_lt_of_le (mul_pos (by positivity) hc_pos) hn1).ne' hnorm
  refine ⟨DifferentiableOn.inv (Complex.differentiable_cosh.comp
      ((differentiable_const _).mul Complex.differentiable_sinh)).differentiableOn hne, ?_, ?_⟩
  · intro ζ hζ
    have hid := sq_id_one_add_exp_cosh ((Real.pi : ℂ) * Complex.sinh ζ)
    rw [show (Real.pi : ℂ) * Complex.sinh ζ / 2 = (Real.pi / 2 : ℂ) * Complex.sinh ζ by ring] at hid
    have hnorm : ‖1 + Complex.exp (-Real.pi * Complex.sinh ζ)‖ *
          ‖1 + Complex.exp (Real.pi * Complex.sinh ζ)‖ =
        4 * ‖Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh ζ)‖ ^ 2 := by
      have hneg : (-Real.pi : ℂ) * Complex.sinh ζ = -((Real.pi : ℂ) * Complex.sinh ζ) := by ring
      simpa [hneg, norm_mul, norm_pow] using congrArg norm hid
    rw [norm_inv, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hnorm,
      rpow_half_four_mul_sq (norm_nonneg _)]
    field_simp [norm_ne_zero_iff.mpr (hne ζ hζ)]; rfl
  · intro x
    have hc_eq : Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh (x : ℂ)) =
        (Real.cosh (Real.pi / 2 * Real.sinh x) : ℂ) := by
      rw [← Complex.ofReal_sinh,
        show (Real.pi / 2 : ℂ) * (Real.sinh x : ℂ) = ((Real.pi / 2 * Real.sinh x : ℝ) : ℂ) by
          push_cast; rfl, ← Complex.ofReal_cosh]
    rw [norm_inv, hc_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    have hid := sq_id_one_add_exp_cosh ((Real.pi * Real.sinh x : ℝ) : ℂ)
    rw [show ((Real.pi * Real.sinh x : ℝ) : ℂ) / 2 =
      ((Real.pi / 2 * Real.sinh x : ℝ) : ℂ) by push_cast; ring] at hid
    have hreal : (1 + Real.exp (-Real.pi * Real.sinh x)) * (1 + Real.exp (Real.pi * Real.sinh x)) =
        4 * Real.cosh (Real.pi / 2 * Real.sinh x) ^ 2 := by
      rw [← Complex.ofReal_inj]
      simpa [Complex.ofReal_cosh, Complex.ofReal_exp, Complex.ofReal_mul,
        Complex.ofReal_neg] using hid
    rw [← Real.mul_rpow (by positivity) (by positivity), hreal,
      rpow_half_four_mul_sq (Real.cosh_pos _).le]
    field_simp [(Real.cosh_pos _).ne']; rfl

/-- Negative `[Nontrivial]` witness: the constant function `1` fails `HasDEStripDecay` whenever
`0 ≤ α` and `0 < β`. -/
theorem not_hasDEStripDecay_const_one {L R α β d : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    ¬ HasDEStripDecay (fun _ : ℂ ↦ (1 : ℂ)) L R α β d := by
  intro hF
  have hsinh_top : Tendsto Real.sinh atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun _ hx ↦
      Real.self_le_sinh_iff.mpr hx) tendsto_id
  have hbase : Tendsto (fun x : ℝ ↦ (1 : ℝ) + Real.exp (Real.pi * Real.sinh x)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      (Real.tendsto_exp_atTop.comp (hsinh_top.const_mul_atTop Real.pi_pos))
  have hden_top : Tendsto (fun x : ℝ ↦ (1 + Real.exp (-Real.pi * Real.sinh x)) ^ α *
      (1 + Real.exp (Real.pi * Real.sinh x)) ^ β) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hβ).comp hbase)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    exact le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _)
      (Real.one_le_rpow (by linarith [Real.exp_pos (-Real.pi * Real.sinh x)]) hα)
  have hlim := (tendsto_const_nhds (x := R)).div_atTop hden_top
  have hle : ∀ x : ℝ, (1 : ℝ) ≤ R / ((1 + Real.exp (-Real.pi * Real.sinh x)) ^ α *
      (1 + Real.exp (Real.pi * Real.sinh x)) ^ β) := fun x ↦ by simpa using hF.norm_real_le x
  linarith [ge_of_tendsto hlim (Eventually.of_forall hle)]

/-- Sharpness witness for strip holomorphy: $\zeta \mapsto (\zeta - (d/2)i)^{-1}$ fails
`HasDEStripDecay` for every $d > 0$ because it has a pole inside $\mathscr{D}_d$. -/
theorem not_hasDEStripDecay_inv_sub_I {L R α β d : ℝ} (hd0 : 0 < d) :
    ¬ HasDEStripDecay (fun ζ : ℂ ↦ (ζ - ((d / 2 : ℝ) : ℂ) * Complex.I)⁻¹) L R α β d := by
  intro hF
  set ζ₀ : ℂ := ((d / 2 : ℝ) : ℂ) * Complex.I
  have hcont : ContinuousAt (fun ζ : ℂ ↦ (ζ - ζ₀)⁻¹) ζ₀ :=
    hF.continuousOn_strip.continuousAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (by simp [ζ₀, abs_of_pos (half_pos hd0), hd0]))
  have h0 : Tendsto (fun ζ : ℂ ↦ ζ - ζ₀) (𝓝[≠] ζ₀) (𝓝 0) :=
    ((continuous_id.sub continuous_const).tendsto ζ₀ |>.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp [ζ₀])
  have hprod : Tendsto (fun ζ : ℂ ↦ (ζ - ζ₀) * (ζ - ζ₀)⁻¹) (𝓝[≠] ζ₀) (𝓝 0) := by
    simpa using h0.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have h1 : Tendsto (fun ζ : ℂ ↦ (ζ - ζ₀) * (ζ - ζ₀)⁻¹) (𝓝[≠] ζ₀) (𝓝 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hζ ↦
      (mul_inv_cancel₀ (sub_ne_zero.mpr hζ)).symm)
  exact zero_ne_one (tendsto_nhds_unique hprod h1)

end Approximation

end
